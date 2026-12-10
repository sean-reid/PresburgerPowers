import PresburgerPowers.Completeness.Defs

namespace PresburgerPowers

/-- The irrationality measure (2) of the paper, from Lemma 2.2 with `r = 1` and `N₀ = 2`. -/
theorem measure {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β)
    (hB : MatveevBound α β) : ∃ μ c : ℝ, Measure α β μ c := by
  sorry

end PresburgerPowers
