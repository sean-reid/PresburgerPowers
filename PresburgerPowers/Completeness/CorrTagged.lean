import PresburgerPowers.Completeness.Corr

namespace PresburgerPowers

/-- Lemma 5.1, last claim: `β^{n₀+d}` is tagged iff `{n₀θ} ∈ T_d`. -/
theorem corr_tagged {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β)
    {M : Machine} {n₀ : ℕ} (hn₀ : 2 + M.R ≤ n₀) {d : ℕ} (hd : 1 ≤ d) :
    (∃ (A C X₁ X₂ : ℚ) (x : M.Config),
        Block α β M ((β : ℚ) ^ n₀) ((β : ℚ) ^ (n₀ + d)) A C X₁ X₂ x) ↔
      InT α β M d (n₀ * θ α β) := by
  sorry

end PresburgerPowers
