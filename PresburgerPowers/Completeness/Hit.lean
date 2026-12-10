import PresburgerPowers.Completeness.Defs

namespace PresburgerPowers

open Set

/-- Lemma 5.3, for an open interval of length `ε`. -/
theorem hit {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β) {μ c : ℝ}
    (hm : Measure α β μ c) {a ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (m₀ : ℤ) :
    ∃ m : ℤ, m₀ ≤ m ∧ (m : ℝ) ≤ m₀ + L μ c ε ∧ ModIn (m * θ α β) (Ioo a (a + ε)) := by
  sorry

end PresburgerPowers
