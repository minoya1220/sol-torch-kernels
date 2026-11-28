"""A lock that lets several processes check ops on one GPU while each timed run has the
machine to itself.

Everything but timing takes the lock shared: making inputs, compiling, checking, and
torch.compile's first call. Shared holders run together, so one process compiles or checks
while another checks. Timing takes it exclusive, so while a case is timed no other process
runs on the GPU or keeps a CPU core busy: a busy core could delay the replay that the
timing events bracket. A waiting exclusive holder blocks new shared holders (the turnstile),
so a stream of shared holders cannot starve it.

Built on flock, so it holds across processes and is released if a process dies."""

import fcntl
from contextlib import contextmanager


class GpuLock:
    def __init__(self, path: str):
        self.path = path

    @contextmanager
    def _hold(self, suffix: str, mode: int):
        with open(self.path + suffix, "a") as f:
            fcntl.flock(f, mode)
            try:
                yield
            finally:
                fcntl.flock(f, fcntl.LOCK_UN)

    @contextmanager
    def shared(self):
        with self._hold(".turnstile", fcntl.LOCK_EX):  # wait behind any waiting exclusive holder
            pass
        with self._hold(".gpu", fcntl.LOCK_SH):
            yield

    @contextmanager
    def exclusive(self):
        with self._hold(".turnstile", fcntl.LOCK_EX), self._hold(".gpu", fcntl.LOCK_EX):
            yield


class NoLock:
    """For one process: nothing to share the GPU with."""

    @contextmanager
    def shared(self):
        yield

    exclusive = shared
