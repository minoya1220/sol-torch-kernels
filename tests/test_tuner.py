"""The GEMM's tuned tile table and the tuner that reads it. The table is tuned on the card by
tools/tune_gemm.py; these check that the eval only reads it, that every row is a tile the kernel
can run, and that a shape the table lacks gets the nearest row. The CPU tests need no GPU."""

import csv

import pytest
import torch

from sol_kernels import gemm
from sol_kernels.gemm import (
    TILE_TUNER,
    TILES_CSV,
    Tile,
    as_tile,
    gemm_builder,
    tile_fits,
    tuned_tile,
)
from sol_kernels.tuner import Param, Tuner

ROWS = list(csv.DictReader(TILES_CSV.open(newline="")))
TABLE_TILES = sorted({as_tile({k: int(v) for k, v in row.items()}) for row in ROWS}, key=str)


def test_the_eval_never_tunes():
    assert TILE_TUNER.autotune is False


def test_every_row_is_a_tile_the_kernel_can_run():
    assert ROWS, "the table is empty"
    assert set(ROWS[0]) == {"arch", "log2_m", "log2_n", "log2_k", "wide", *gemm.TILE_PARAMS}
    for row in ROWS:
        tile = as_tile({k: int(v) for k, v in row.items()})
        assert tile_fits(tile), row
        assert all(int(row[name]) in param.options for name, param in gemm.TILE_PARAMS.items()), row
    assert {int(row["arch"]) for row in ROWS} == {120}


def operands(M, N, K):
    a = torch.empty(1, M, K, dtype=torch.bfloat16)
    b = torch.empty(1, K, N, dtype=torch.bfloat16)
    return a, b


def test_a_shape_in_the_table_gets_its_row(monkeypatch):
    monkeypatch.setenv("CUTE_DSL_ARCH", "sm_120a")
    monkeypatch.setattr(torch.cuda, "is_available", lambda: False)
    row = ROWS[0]
    M, N, K = (2 ** int(row[k]) for k in ("log2_m", "log2_n", "log2_k"))
    if not int(row["wide"]):
        M, N, K = M - 1, N + 1, K + 3
    assert tuned_tile(*operands(M, N, K)) == as_tile({k: int(v) for k, v in row.items()})


def test_a_shape_not_in_the_table_gets_the_nearest_row(monkeypatch):
    monkeypatch.setenv("CUTE_DSL_ARCH", "sm_120a")
    monkeypatch.setattr(torch.cuda, "is_available", lambda: False)
    near, far = {"tile_m": 64, "tile_n": 128, "tile_k": 32, "stages": 3, "warps_m": 2, "warps_n": 2}, \
        {"tile_m": 128, "tile_n": 128, "tile_k": 32, "stages": 4, "warps_m": 4, "warps_n": 2}
    monkeypatch.setattr(TILE_TUNER, "configs", {(120, 12, 12, 12, 1): far, (120, 12, 7, 12, 1): near,
                                                (120, 12, 8, 12, 0): far})
    # log2 N of 8 is one from 7 and four from 12; the row with the other `wide` is passed over
    assert tuned_tile(*operands(4096, 256, 4096)) == as_tile(near)
    # no row for this GPU: the untuned default
    monkeypatch.setattr(TILE_TUNER, "configs", {(86, 12, 12, 12, 1): near})
    assert tuned_tile(*operands(4096, 256, 4096)) == gemm.LARGE
    assert tuned_tile(*operands(37, 4096, 4096)) == gemm.SMALL


def test_the_tuner_reads_back_what_it_saves(tmp_path, monkeypatch):
    monkeypatch.setattr(Tuner, "_arch", staticmethod(lambda: 120))

    def fn(x, *, p, q):
        return x * p + q

    path = tmp_path / "t.csv"
    t = Tuner(fn, path, {"p": Param((1, 2), 1), "q": Param((0, 5), 0)}, lambda x: {"size": x}, autotune=False,
              prune=lambda c: c["p"] * c["q"] != 10)
    assert list(t.candidates()) == [{"p": 1, "q": 0}, {"p": 1, "q": 5}, {"p": 2, "q": 0}]
    assert t(3) == 3  # no row: the params' defaults
    t._prep_keys(3)
    t.configs[(120, 3)] = {"p": 2, "q": 5}
    t.save_configs()
    t2 = Tuner(fn, path, t.params, lambda x: {"size": x}, autotune=False)
    assert t2(3) == 11 and t2(3, q=0) == 6 and t2(4) == 4


@pytest.mark.parametrize("tile", TABLE_TILES, ids=str)
def test_table_tiles_build(tile):
    # each tile of the table, with 8-element and 1-element loads (CPU tensors: compile only)
    for M, N, K in ((257, 136, 200), (257, 129, 101)):
        a = torch.randn(1, M, K, dtype=torch.bfloat16)
        b = torch.randn(1, K, N, dtype=torch.bfloat16)
        assert callable(gemm_builder(a, b, out_like=torch.empty(1, M, N, dtype=torch.bfloat16), tile=tile))


@pytest.mark.skipif(not torch.cuda.is_available(), reason="needs the card")
@pytest.mark.parametrize("tile", TABLE_TILES, ids=str)
def test_table_tiles_on_the_card(tile):
    g = torch.Generator("cuda").manual_seed(0)
    for M, N, K in ((257, 136, 200), (257, 129, 101), (1000, 1000, 1000)):
        a = torch.randn(1, M, K, dtype=torch.bfloat16, device="cuda", generator=g)
        b = torch.randn(1, K, N, dtype=torch.bfloat16, device="cuda", generator=g)
        out = torch.empty(1, M, N, dtype=torch.bfloat16, device="cuda")
        gemm_builder(a, b, out_like=out, tile=tile)(a, b, out=out)
        ref = torch.bmm(a.double(), b.double())
        # float32 sums in another order and one rounding to bf16
        assert ((out.double() - ref).abs() <= ref.abs() * 2**-8 + 1e-2 * K**0.5).all(), tile


def test_tile_fits_rejects_what_the_kernel_cannot_run():
    assert tile_fits(gemm.LARGE) and tile_fits(gemm.SMALL)
    assert not tile_fits(Tile(128, 128, 64, 4, 4, 2))  # 128 KiB of shared memory
    assert not tile_fits(Tile(256, 128, 32, 3, 4, 2))  # 128 accumulators per thread
    assert not tile_fits(Tile(64, 64, 32, 3, 4, 4))  # 512 threads
