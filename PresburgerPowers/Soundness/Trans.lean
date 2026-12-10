import PresburgerPowers.Soundness.BlockUnique

namespace PresburgerPowers

variable {α β : ℕ} {M : Machine} {n₀ : ℕ} {Y₀ : ℚ}

/-- Lemma 4.2. -/
theorem trans (hα : 1 < α) (hβ : 1 < β) (hY₀ : Y₀ = (β : ℚ) ^ n₀) (hn₀ : 2 + M.R ≤ n₀)
    {Y A C X₁ X₂ A₂ C₂ : ℚ} {x : M.Config} (hY : IsPow β Y)
    (h : Block α β M Y₀ Y A C X₁ X₂ x) (hA₂ : IsPow α A₂) (hC₂ : IsPow β C₂)
    (hdet : Det α β C A₂ C₂) :
    (Init β M Y₀ x.q X₁ X₂ ↔ x = M.step ⟨M.start, fun _ => 0⟩) ∧
      (Pred β M Y₀ x.q C A₂ C₂ X₁ X₂ ↔
        ∃ (X₁' X₂' : ℚ) (x' : M.Config), x'.q ≠ M.halt ∧
          Block α β M Y₀ C A₂ C₂ X₁' X₂' x' ∧ M.step x' = x) := by
  sorry

end PresburgerPowers
