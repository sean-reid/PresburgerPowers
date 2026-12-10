import PresburgerPowers.Soundness.Sound
import PresburgerPowers.Completeness.Complete

namespace PresburgerPowers

/-! ## The theorem -/

/-- Theorem A of the paper, as a reduction: for multiplicatively independent `α, β > 1`,
`Φ_M` holds in `⟨ℤ; 0, 1, <, +, α^ℕ, β^ℕ⟩` exactly when `M` halts from `(0, 0, 0)`. -/
theorem phi_iff_halts (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β)
    (hB : MatveevBound α β) (M : Machine) : Phi α β M ↔ M.Halts := by
  sorry

end PresburgerPowers
