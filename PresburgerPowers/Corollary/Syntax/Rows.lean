import PresburgerPowers.Corollary.Syntax.Pat

namespace PresburgerPowers.Build

/-- `Row` and `Pred` for the machine of a program. -/
theorem rows_denote (β : ℕ) (hβ : 0 < β) (p : Program) (v : Fin 9 → ℤ)
    (q' q : Fin (Program.toMachine p).R) :
    let M := Program.toMachine p
    let w : Fin 9 → ℚ := fun k => (v k : ℚ)
    Denotes v (rowF β p.R q'.val q.val (p.getD q'.val (0, 0, 0, 0)))
      (Row β M (w 0) q' q (w 3) (w 8) (w 6) (w 4) (w 5)) ∧
    Denotes v (predF β p q.val) (Pred β M (w 0) q (w 3) (w 8) (w 6) (w 4) (w 5)) := by
  sorry

end PresburgerPowers.Build
