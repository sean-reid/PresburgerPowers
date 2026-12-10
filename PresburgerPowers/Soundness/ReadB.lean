import PresburgerPowers.Soundness.Defs

namespace PresburgerPowers

variable {α β : ℕ} {M : Machine} {n₀ : ℕ} {Y₀ Y A C : ℚ}

/-- Lemma 4.1(b). -/
theorem read_b (hβ : 1 < β) (hY₀ : Y₀ = (β : ℚ) ^ n₀) (hn₀ : 2 + M.R ≤ n₀) (hY : IsPow β Y)
    (hA : IsPow α A) (hC : IsPow β C) (q : Fin M.R) {X₁ X₂ : ℚ} (h₁ : IsZPow β X₁)
    (h₂ : IsZPow β X₂) :
    Pat β M Y₀ q Y A C X₁ X₂ ↔
      Y₀ ≤ C ∧ C < Y ∧ ∃ c₁ c₂ : ℕ,
        X₁ = Y₀ / (β : ℚ) ^ (4 + M.R + c₁) ∧ X₂ = X₁ / (β : ℚ) ^ (1 + c₂) ∧
        0 ≤ rq β M Y₀ q Y A C - X₁ - X₂ ∧ rq β M Y₀ q Y A C - X₁ - X₂ < X₂ / β := by
  sorry

end PresburgerPowers
