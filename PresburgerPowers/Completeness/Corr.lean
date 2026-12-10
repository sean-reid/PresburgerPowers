import PresburgerPowers.Completeness.Defs
import PresburgerPowers.Soundness.BlockUnique

namespace PresburgerPowers

/-- Lemma 5.1, first claim: `Y = β^{n₀+d}` is tagged with pointer `β^{n₀+d-e}` and
`dec(Y) = P` iff `1 ≤ e ≤ d` and `{(n₀+d)θ} ∈ G_d(e, P)`. -/
theorem corr {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β) {M : Machine}
    {n₀ : ℕ} (hn₀ : 2 + M.R ≤ n₀) {d : ℕ} (hd : 1 ≤ d) (e : ℕ) (P : M.Config) :
    (∃ A X₁ X₂ : ℚ, Block α β M ((β : ℚ) ^ n₀) ((β : ℚ) ^ (n₀ + d)) A ((β : ℚ) ^ (n₀ + d - e))
        X₁ X₂ P) ↔
      1 ≤ e ∧ e ≤ d ∧ Int.fract (((n₀ + d : ℕ) : ℝ) * θ α β) ∈ G α β d e P := by
  sorry

end PresburgerPowers
