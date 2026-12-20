import Sol.UnCongr

/-- Proves `AddSym.BCongr 𝕜 u` for a two-operand value function built from `app1`, `app2` of
operand-only functions, selects and constants. -/
macro "bcongr" : tactic => `(tactic| (
  intro env env' M x y x' y' hx hy
  repeat (first
    | exact hx
    | exact hy
    | exact Sol.UnSym.const_congr' _
    | apply Sol.UnSym.app1_congr'
    | apply Sol.UnSym.selp_congr'
    | (refine Sol.UnSym.app2_congr' (fun u v => ?_) ?_ ?_; cases u <;> cases v <;> rfl))))
