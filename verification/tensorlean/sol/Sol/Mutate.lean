/-!
# One-line edits of a kernel's PTX, for the calibration modules

A calibration runs a proof's checks on a broken copy of a kernel. `mutate` makes that copy from the
real PTX, so the edit is visible where it is used:
`stmt_of% (mutate (include_str "add_f32.ptx") 105 "{%r21, %r22}" "{%r22, %r21}") "entry"`.
-/

namespace Sol

/-- `ptx` with `old` replaced by `new` in line `line` (counted from 1). If `old` doesn't occur exactly
once in that line, the result is text that `stmt_of%` rejects, naming the edit. -/
def mutate (ptx : String) (line : Nat) (old new : String) : String :=
  let ls := ptx.splitOn "\n"
  match (ls.getD (line - 1) "").splitOn old with
  | [pre, post] => "\n".intercalate (ls.set (line - 1) (pre ++ new ++ post))
  | _ => s!"!! mutate: `{old}` is not in line {line} exactly once"

end Sol
