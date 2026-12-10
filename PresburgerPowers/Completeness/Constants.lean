import PresburgerPowers.Completeness.Defs

namespace PresburgerPowers

/-- Lemma 5.4. -/
theorem constants {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (M : Machine) {μ c C_U : ℝ}
    (hμ : 1 ≤ μ) (hc : 0 < c) (hU : 1 ≤ C_U) : ∃ C_A : ℕ, ConstantsHold α β M μ c C_U C_A := by
  sorry

end PresburgerPowers
