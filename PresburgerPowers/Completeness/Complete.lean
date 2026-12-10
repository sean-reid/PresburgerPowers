import PresburgerPowers.Completeness.Place
import PresburgerPowers.Completeness.CorrTagged
import PresburgerPowers.Soundness.Clause

namespace PresburgerPowers

/-- Proposition 6.1: if `M` halts from `(0, 0, 0)`, `Φ_M` holds. -/
theorem phi_of_halts (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β)
    (hB : MatveevBound α β) (M : Machine) (h : M.Halts) : Phi α β M := by
  sorry

end PresburgerPowers
