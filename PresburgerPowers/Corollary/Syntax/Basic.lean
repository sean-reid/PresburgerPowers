import PresburgerPowers.Corollary.Syntax.Atoms
import PresburgerPowers.Corollary.Syntax.Connectives

namespace PresburgerPowers.Build

/-- `det`, `state_q` and `det_q` with denominators cleared. -/
theorem basic_denote (α β : ℕ) (hβ : 0 < β) (M : Machine) (q : Fin M.R) (v : Fin 9 → ℤ)
    (y a c d e : Fin 9) :
    let w : Fin 9 → ℚ := fun i => (v i : ℚ)
    Denotes v (detF α β y.val a.val c.val) (Det α β (w y) (w a) (w c)) ∧
    Denotes v (stateF β q.val y.val a.val c.val) (State β M (w 0) q (w y) (w a) (w c)) ∧
    Denotes v (detQF β q.val y.val a.val c.val d.val e.val)
      (DetQ β M (w 0) q (w y) (w a) (w c) (w d) (w e)) := by
  sorry

end PresburgerPowers.Build
