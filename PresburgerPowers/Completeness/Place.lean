import PresburgerPowers.Completeness.Form
import PresburgerPowers.Completeness.Constants
import PresburgerPowers.Completeness.Base
import PresburgerPowers.Completeness.Near
import PresburgerPowers.Completeness.Nest

namespace PresburgerPowers

/-- Theorem 5.8: configurations `P 1, …, P s` whose sizes move by at most one per step get an
`n₀ ≥ 2 + R` and levels `0 = d 0 < d 1 < … < d s` with `n₀θ + d_j θ ∈ G_{d_j}(d_j - d_{j-1}, P_j)`
modulo `1`, and `n₀θ ∉ T_d` for every other `d < d s`. -/
theorem place {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β)
    (hB : MatveevBound α β) {M : Machine} (s : ℕ) (hs : 1 ≤ s) (P : ℕ → M.Config)
    (hP : ∀ j : ℕ, 1 < j → j ≤ s →
      (P j).size ≤ (P (j - 1)).size + 1 ∧ (P (j - 1)).size ≤ (P j).size + 1) :
    ∃ n₀ : ℕ, 2 + M.R ≤ n₀ ∧ ∃ d : ℕ → ℕ, d 0 = 0 ∧ (∀ j : ℕ, j < s → d j < d (j + 1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ s →
        ModIn (n₀ * θ α β + d j * θ α β) (G α β (d j) (d j - d (j - 1)) (P j))) ∧
      ∀ d' : ℕ, d' < d s → (∀ j : ℕ, j ≤ s → d' ≠ d j) → ¬ InT α β M d' (n₀ * θ α β) := by
  sorry

end PresburgerPowers
