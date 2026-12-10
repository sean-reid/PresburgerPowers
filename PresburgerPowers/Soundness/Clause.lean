import PresburgerPowers.Soundness.Trans
import PresburgerPowers.Soundness.ReadD

namespace PresburgerPowers

variable {α β : ℕ} {M : Machine} {n₀ : ℕ} {Y₀ : ℚ}

/-- Lemma 4.3. -/
theorem clause (hα : 1 < α) (hβ : 1 < β) (hY₀ : Y₀ = (β : ℚ) ^ n₀) (hn₀ : 2 + M.R ≤ n₀)
    {Yₛ : ℚ} (hYₛ : IsPow β Yₛ) (hlt : Y₀ < Yₛ) :
    PhiAt α β M Y₀ Yₛ ↔
      (∃ (A C X₁ X₂ : ℚ) (x : M.Config), x.q = M.halt ∧ Block α β M Y₀ Yₛ A C X₁ X₂ x) ∧
      ∀ (Y' A C X₁ X₂ : ℚ) (x : M.Config), IsPow β Y' → Y₀ < Y' → Y' ≤ Yₛ →
        Block α β M Y₀ Y' A C X₁ X₂ x →
          (C = Y₀ → x = M.step ⟨M.start, fun _ => 0⟩) ∧
          (Y₀ < C → ∃ (A₂ C₂ X₁' X₂' : ℚ) (x' : M.Config), x'.q ≠ M.halt ∧
            Block α β M Y₀ C A₂ C₂ X₁' X₂' x' ∧ M.step x' = x) := by
  sorry

end PresburgerPowers
