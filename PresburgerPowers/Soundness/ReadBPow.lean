import PresburgerPowers.Soundness.Defs

namespace PresburgerPowers

variable {α β : ℕ} {M : Machine} {n₀ : ℕ} {Y₀ Y A C : ℚ}

/-- Lemma 4.1(b), the last clause: under `Pat`, `X₂ ≥ 1`, so `n₀ ≥ 5 + R + c₁ + c₂` and both
`X₁` and `X₂` are in `β^ℕ`. -/
theorem read_b_pow (hβ : 1 < β) (hY₀ : Y₀ = (β : ℚ) ^ n₀) (hn₀ : 2 + M.R ≤ n₀)
    (hY : IsPow β Y) (hA : IsPow α A) (hC : IsPow β C) (q : Fin M.R) {X₁ X₂ : ℚ} {c₁ c₂ : ℕ}
    (hX₁ : X₁ = Y₀ / (β : ℚ) ^ (4 + M.R + c₁)) (hX₂ : X₂ = X₁ / (β : ℚ) ^ (1 + c₂))
    (h : Pat β M Y₀ q Y A C X₁ X₂) :
    5 + M.R + c₁ + c₂ ≤ n₀ ∧ IsPow β X₁ ∧ IsPow β X₂ := by
  sorry

end PresburgerPowers
