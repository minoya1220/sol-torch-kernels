import Sol.PathCheck

/-!
# What every elementwise launch assumes

Each family's launch structure is a `Params.Loaded`, a `Sizes`, a `Rows` for each array and the few facts that are its own:
which arrays may not overlap the output, and the element strides. `Sol/OldLaunch/` holds the former structures, which listed
each fact on its own line, and proves that each says the same as the one built from these.
-/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol
open Sol.AddConc IntEval

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- The launch that every template here assumes: 256 threads per CTA, `G` CTAs in a row, no clusters, fewer
than `2^31` threads, and parameter memory that holds `p`, each value nonnegative and fitting its width. -/
structure Params.Loaded (p : Params) (L : Launch 𝕜) (G : ℕ) : Prop where
  ntid : L.ntid = some block
  nctaid : L.nctaid = ⟨G, 1, 1⟩
  cluster : L.cluster = ⟨1, 1, 1⟩
  G1 : 256 * G ≤ 2 ^ 31
  load : ∀ x ∈ p, MemRead.load L.param x.1 x.2.1 = some (.int x.2.2) ∧ 0 ≤ x.2.2 ∧ x.2.2 < 2 ^ x.2.1.bits

/-- The working threads `T`, the windows in a row `W` and the elements in a row `n` fit their 32-bit registers. -/
structure Sizes (n W T : ℤ) : Prop where
  threads : 0 ≤ T ∧ T < 2 ^ 31
  windows : 1 ≤ W ∧ 8 * W < 2 ^ 31
  elements : 0 ≤ n ∧ n < 2 ^ 31

/-- An array at address `x` with up to `Q` rows after the first, `stride` elements of `elem` bytes apart. Every row starts at a
multiple of `align`, and row offsets and addresses don't wrap when a row takes `span` bytes. -/
structure Rows (x elem stride align Q span : ℤ) : Prop where
  start : 0 ≤ x ∧ x % align = 0
  step : 0 ≤ stride ∧ stride < 2 ^ 31 ∧ (elem * stride) % align = 0
  offset : Q * stride < 2 ^ 31
  last : x + elem * (Q * stride) + span + 64 < 2 ^ 62

end Sol
