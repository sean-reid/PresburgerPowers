import PresburgerPowers.Completeness.Defs

namespace PresburgerPowers

open Set

/-- Lemma 5.5: some open interval of length `1 / (2 R ℓ²)` meets no `T_d` with `1 ≤ d ≤ ℓ`. -/
theorem base {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (M : Machine) {l : ℕ} (hl : 1 ≤ l) :
    ∃ a : ℝ, ∀ t : ℝ, ModIn t (Ioo a (a + 1 / (2 * M.R * (l : ℝ) ^ 2))) →
      ∀ d : ℕ, 1 ≤ d → d ≤ l → ¬ InT α β M d t := by
  sorry

end PresburgerPowers
