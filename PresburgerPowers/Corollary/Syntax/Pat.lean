import PresburgerPowers.Corollary.Syntax.Atoms
import PresburgerPowers.Corollary.Syntax.Connectives

namespace PresburgerPowers.Build

/-- `Pat_q` with denominators cleared, for `X₁ = x_i β^e / β²` and `X₂ = x_j β^f / β²`. -/
theorem pat_denotes (β : ℕ) (hβ : 0 < β) (M : Machine) (q : Fin M.R) (v : Fin 9 → ℤ)
    (y a c i j : Fin 9) (e f : ℕ) :
    let w : Fin 9 → ℚ := fun k => (v k : ℚ)
    Denotes v (patF β M.R q.val y.val a.val c.val i.val e j.val f)
      (Pat β M (w 0) q (w y) (w a) (w c) (w i * (β : ℚ) ^ e / (β : ℚ) ^ 2)
        (w j * (β : ℚ) ^ f / (β : ℚ) ^ 2)) := by
  sorry

end PresburgerPowers.Build
