import PresburgerPowers.Soundness.ReadA
import PresburgerPowers.Soundness.ReadC

namespace PresburgerPowers

variable {α β : ℕ} {M : Machine} {n₀ : ℕ} {Y₀ Y A C : ℚ}

/-- The state, the block and the encoded configuration of a tagged `Y` are unique. -/
theorem block_unique (hα : 1 < α) (hβ : 1 < β) (hY₀ : Y₀ = (β : ℚ) ^ n₀)
    (hn₀ : 2 + M.R ≤ n₀) (hY : IsPow β Y) {A' C' X₁ X₂ X₁' X₂' : ℚ} {x x' : M.Config}
    (h : Block α β M Y₀ Y A C X₁ X₂ x) (h' : Block α β M Y₀ Y A' C' X₁' X₂' x') :
    A = A' ∧ C = C' ∧ X₁ = X₁' ∧ X₂ = X₂' ∧ x = x' := by
  sorry

end PresburgerPowers
