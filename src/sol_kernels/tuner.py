"""A grid-search tuner that keeps its results in a CSV, one row per (arch, *keys).

Ported from minoya1220/kernels (utils/tuner.py, and benchmark from utils/measure.py, at 8c1a7cd),
the kernels repo of this repo's owner. Changes from there:
- `prune(config)` drops a config before it is compiled or timed, where the original tried every
  combination of the params' options and skipped the ones that raised;
- `fallback(*args, **kwargs)` gives the config for keys the CSV lacks, where the original used
  each param's default;
- gen_configs takes the candidates to time, in order, and keeps every time in `timings`;
- `lookup(*args, **kwargs)` returns the config the wrapped function would get, without running it;
- errors to skip default to none: Triton's OutOfResources and PTXASError do not apply here;
- benchmark drops the NVML clock sampler, which the tuner does not use;
- without a GPU, the arch comes from CUTE_DSL_ARCH, so that a compile on the CPU finds the rows.

A kernel that changes after tuning keeps its old rows until they are tuned again.
"""

import csv
import functools
import gc
import inspect
import itertools
import os
import pathlib
from collections import deque
from collections.abc import Callable
from dataclasses import dataclass
from statistics import median

import torch
from torch.utils._pytree import tree_map_only

L2_BUFFER_SIZE = 1024 * 2**20  # larger than the L2 cache of any current GPU


def benchmark(bench_fn: Callable, *args, bench_warmup_iters=20, bench_iters=100, bench_repeats=5,
              bench_rotate_L2=True, **kwargs):
    """Median time in ms of one call, replayed from a CUDA graph; with bench_rotate_L2, the calls
    cycle through copies of the inputs that together exceed the L2 cache."""
    packed_args = (args, kwargs)
    args_buffer = [packed_args]

    if bench_rotate_L2:
        args_buffer = []
        buffer_size = 0
        args_size = -1

        def clone_helper(tensor):
            tensor_id = id(tensor)
            if tensor_id not in alias_table:
                alias_table[tensor_id] = tensor.detach().clone().requires_grad_(tensor.requires_grad)
            return alias_table[tensor_id]

        idx = 0
        while buffer_size < L2_BUFFER_SIZE and idx < bench_iters:
            alias_table = {}
            args_buffer.append(tree_map_only(torch.Tensor, clone_helper, packed_args))
            if idx == 0:
                args_size = sum(tensor.nbytes for tensor in alias_table.values())
            buffer_size += args_size
            idx += 1

    outs = deque(maxlen=len(args_buffer))
    s = torch.cuda.Stream()
    s.wait_stream(torch.cuda.current_stream())
    with torch.cuda.stream(s):
        for i in range(bench_warmup_iters):
            args_i, kwargs_i = args_buffer[i % len(args_buffer)]
            outs.append(bench_fn(*args_i, **kwargs_i))
    torch.cuda.current_stream().wait_stream(s)
    torch.cuda.synchronize()

    start = torch.cuda.Event(enable_timing=True)
    end = torch.cuda.Event(enable_timing=True)
    g = torch.cuda.CUDAGraph()
    outs = deque(maxlen=len(args_buffer))
    with torch.cuda.graph(g):
        for i in range(bench_iters):
            args_i, kwargs_i = args_buffer[i % len(args_buffer)]
            outs.append(bench_fn(*args_i, **kwargs_i))

    g.replay()
    torch.cuda.synchronize()
    times = []
    for _ in range(bench_repeats):
        start.record()
        g.replay()
        end.record()
        torch.cuda.synchronize()
        times.append(start.elapsed_time(end) / bench_iters)
    return median(times)


@dataclass(frozen=True)
class Param:
    options: tuple[int, ...]
    default: int | None = None


class Tuner:
    """Wraps fn, whose params are keyword arguments. Columns of the CSV are arch, *keys, *params."""

    def __init__(self, fn, path, params: dict[str, Param], args2keys: Callable | None = None, errors_to_skip=(), *,
                 invalidate_cache=False, autotune=True, benchmark_settings=None,
                 prune: Callable | None = None, fallback: Callable | None = None):
        self.fn = fn
        self.args2keys = args2keys if args2keys is not None else (dict)
        self._fn_sig = inspect.signature(fn)
        self._args2keys_params = inspect.signature(self.args2keys).parameters
        self.path = pathlib.Path(path)
        self.params = params
        self.configs = {}
        self.benchmark_settings = {} if benchmark_settings is None else benchmark_settings
        self.keys = None
        self.errors_to_skip = errors_to_skip
        self.names = tuple(params.keys())
        self.autotune = autotune
        self.prune = prune if prune is not None else (lambda config: True)
        self.fallback = fallback
        self.defaults = {name: self.params[name].default for name in self.names if self.params[name].default is not None}
        functools.update_wrapper(self, fn)

        invalid_params = set(self._args2keys_params) - set(self._fn_sig.parameters)
        if invalid_params:
            raise ValueError(f"args2keys has arguments not in tuned function signature: {invalid_params}")
        if not self.path.exists() or invalidate_cache:
            return
        # a file that does not parse is overwritten by the next tuning, as the kernel is assumed changed
        with self.path.open(newline="") as f:
            r = csv.DictReader(f)
            if r.fieldnames is None:
                return
            keys = tuple(col for col in r.fieldnames if col not in self.names)
            if not keys or keys[0] != "arch" or any(name not in r.fieldnames for name in self.names):
                return
            self.keys = keys
            for row in r:
                row = {key: int(value) for key, value in row.items()}
                self.configs[tuple(row[key] for key in self.keys)] = {name: row[name] for name in self.names}

    def __call__(self, *args, **kwargs):
        explicit = {name: kwargs.pop(name) for name in self.names if name in kwargs}
        return self.fn(*args, **kwargs, **(self.lookup(*args, **kwargs) | explicit))

    def lookup(self, *args, **kwargs):
        """The config fn gets for these arguments: tuned, else tuned now if autotune is on, else the fallback."""
        keys = self._prep_keys(*args, **kwargs)
        if keys not in self.configs and self.autotune:
            self.gen_configs(*args, **kwargs)
        if keys in self.configs:
            return self.configs[keys]
        return self.fallback(*args, **kwargs) if self.fallback is not None else self.defaults

    @staticmethod
    def _arch():
        """The GPU's compute capability as one int, 120 for sm_120; without a GPU, as CUTE_DSL_ARCH
        names it (sm_120a is 120), so that a compile on the CPU picks the tuned config."""
        if torch.cuda.is_available():
            major, minor = torch.cuda.get_device_capability()
            return major * 10 + minor
        digits = "".join(c for c in os.environ.get("CUTE_DSL_ARCH", "") if c.isdigit())
        return int(digits) if digits else 0

    def _prep_keys(self, *inputs, **kwargs):
        bound_args = self._fn_sig.bind_partial(*inputs, **kwargs)
        bound_args.apply_defaults()
        keys = self.args2keys(**{param: bound_args.arguments[param] for param in self._args2keys_params})
        for key, value in keys.items():
            if not isinstance(value, int):
                raise TypeError(f"key {key} is not an int")
            keys[key] = int(value)
        if self.keys is None:
            self.keys = ("arch", *keys)
            collisions = set(self.keys) & set(self.names)
            assert not collisions, f"params and keys name collision: {collisions}"
        if set(keys) != set(self.keys[1:]):
            raise ValueError(f"expected keys {self.keys[1:]}, got {tuple(keys)}")
        return (self._arch(), *(keys[k] for k in self.keys[1:]))

    def save_configs(self):
        if self.keys is None:
            return
        self.path.parent.mkdir(parents=True, exist_ok=True)
        with self.path.open("w", newline="") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow((*self.keys, *self.names))
            for key in sorted(self.configs):
                w.writerow((*key, *(self.configs[key][name] for name in self.names)))

    def clear_configs(self, all_archs=False):
        arch = self._arch()
        self.configs = {} if all_archs else {keys: value for keys, value in self.configs.items() if keys[0] != arch}
        self.save_configs()

    def candidates(self):
        """Every combination of the params' options that prune keeps."""
        for cfg in itertools.product(*(param.options for param in self.params.values())):
            config = dict(zip(self.names, cfg, strict=True))
            if self.prune(config):
                yield config

    def gen_configs(self, *args, autosave_config=True, candidates=None, **kwargs):
        """Time every candidate (or the given ones, in their order) on these arguments and keep the
        fastest for their keys. self.timings holds each one's time in ms, by its values."""
        keys = self._prep_keys(*args, **kwargs)
        fastest = (None, float("inf"))
        self.timings = {}
        for config in self.candidates() if candidates is None else candidates:
            try:
                measured_time = benchmark(self.fn, *args, **(kwargs | config), **self.benchmark_settings)
                self.timings[tuple(config.values())] = measured_time
                if measured_time < fastest[1]:
                    fastest = (config, measured_time)
            except self.errors_to_skip:
                continue
            finally:
                gc.collect()
        if fastest[0] is None:
            raise RuntimeError(f"no config ran for {keys}")
        self.configs[keys] = fastest[0]
        if autosave_config:
            self.save_configs()
        return self.configs[keys]


def tuner(path, params: dict[str, Param], args2keys: Callable, errors_to_skip=(), invalidate_cache=False,
          autotune=True, benchmark_settings=None, prune=None, fallback=None):
    return lambda fn: Tuner(fn, path, params, args2keys, errors_to_skip, invalidate_cache=invalidate_cache,
                            autotune=autotune, benchmark_settings=benchmark_settings, prune=prune, fallback=fallback)
