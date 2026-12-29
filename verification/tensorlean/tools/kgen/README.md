# Per-K GEMM proof trees

These scripts make a copy of the K-dependent GEMM modules (`kdep.txt`, build order in `order.txt`)
for one value of K, as `Sol/TcK<K>/`, and rewrite the constants that depend on K. The PTX body is the
same for every K; K reaches the proof only through the launch parameter and the trace.

Paths in the scripts point at the Lean tree they were written against (`/root/ext/tlA/sol`); edit
`d=` in each script for another checkout.

Order used for K = 192 (T = K/64 = 3 trips, C = K/16 = 12 k-chunks):

1. `mkK.py 192 force`: copy, rename namespaces to `Sol.TcK192`, open `Sol.Tc`, set `KK`.
2. `fixG.py 192 13 98` and `fixE.py 192 13 21`: trace stretches and checkpoints
   (full launch L = 2698 places = 13 stretches of 200 plus 98; edge launch 2621 = 13 + 21).
3. `PosG`: 3276 to 2698, 3277 to 2699. `fixInvG.py 192 p192.json`: barrier, commit, wait and
   copy places from the recording run.
4. `shift.py 192 -578`: epilogue places move by L - 3276.
5. `fixBars.py`, `fixPh.py 192 p192.json`, `fixAddr.py`: phase count (7 barriers), copy slots.
6. `Gen.lean.tmpl`: regenerate the ldmatrix and mma tables (`tab192.txt`), then
   `fixTab.py 192 tab192.txt 2698` and `fixCnt.py 192`.
7. `fixLate.py 192 13 -578`: epilogue store offsets from the last full checkpoint.
8. `fixK.py 192`, `fixOut.py 192`: tile sizes, trips, k-chunk leaves and the error bound's counts.
9. Build in `order.txt` order with `seq.sh`, one module at a time (the output checks need about
   13 GB each).

K = 64 and 128 do not fit this model: the loop's last fragment prefetch reads a shared stage that no
copy wrote (the value is dead), and the ldmatrix table needs a copy for every row it reads.

## K = 512

Places come from the closed form in `p512.json` (L = 5588, 8 trips, 64 copies, 12 barriers); the
build order with the extra modules is `order512.txt`. Steps as for K = 192 (`fixG.py 512 27 188`,
`fixE.py 512 27 111`, `shift.py 512 2312`, `fixLate.py 512 27 2312`), plus what the larger trace
needs to fit in 15 GB:

- The last full-trace stretch (188 steps, the whole epilogue) is checked as two halves of 94
  (`GemmTrG27L`, `GemmTrG27A`, `GemmTrG27B`) and joined by `stretchTabOK_append` in `GemmTrG27`.
  `fixMid.py 512 27 94` then replays the epilogue stores from the middle checkpoint.
- Checks over every place run in chunks of 1000 places: `splitAll.py` (a `(List.range N).all`
  check), `splitAP.py` (an `allPlaces` check, shared trace plus tails), `rechunk.py` (the
  ldmatrix table's place and row checks), `splitList.py` (a check over a list, in 4 pieces).
  Some checks were split by hand in the same way (`GemmFragG/E` source table and rows).
- The output checks run on 4 threads each (`GemmOutPS`, `GemmOutPSE`, then `GemmOutP*G/E`).
- `fixH.py 512`: each output's add tree has 32 leaves, height at most 32, so the error bound uses
  `(1 + u32) ^ 32`, and the tile's magnitude sum is bounded by `2 ^ 89`.
