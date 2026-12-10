import PresburgerPowers.Soundness.ReadB
import PresburgerPowers.Soundness.ReadBPow

namespace PresburgerPowers

variable {α β : ℕ} {M : Machine} {n₀ : ℕ} {Y₀ Y A C : ℚ}

/-- Lemma 4.1(c). -/
theorem read_c (hβ : 1 < β) (hY₀ : Y₀ = (β : ℚ) ^ n₀) (hn₀ : 2 + M.R ≤ n₀) (hY : IsPow β Y)
    (hA : IsPow α A) (hC : IsPow β C) (q : Fin M.R) {X₁ X₂ : ℚ} (h₁ : IsZPow β X₁)
    (h₂ : IsZPow β X₂) (h : Pat β M Y₀ q Y A C X₁ X₂) :
    Leading β X₁ (rq β M Y₀ q Y A C) ∧ Leading β X₂ (rq β M Y₀ q Y A C - X₁) ∧
      (∀ q' : Fin M.R, q' ≠ q → ∀ X₁' X₂' : ℚ, IsZPow β X₁' → IsZPow β X₂' →
        ¬ Pat β M Y₀ q' Y A C X₁' X₂') ∧
      State β M Y₀ q Y A C ∧ DetQ β M Y₀ q Y A C ((β : ℚ) * X₁) ((β : ℚ) ^ 2 * X₂) := by
  sorry

end PresburgerPowers
