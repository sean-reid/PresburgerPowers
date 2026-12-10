import PresburgerPowers.Completeness.Hit

namespace PresburgerPowers

open Set

/-- Lemma 5.7, with `w = d₀ + |P|`, `N = β^{C_A w}` and `ℓ = ℓ(N)`: from an open interval `I` of
length at least `η` meeting no `T_d` with `d₀ < d ≤ ℓ`, some `e' ∈ [N, 2N]` makes
`G_{d₀+e'}(e', P) - (d₀+e')θ` a subset of `I` meeting no `T_d` with `d₀ < d < d₀ + e'`. -/
theorem nest {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β) {M : Machine}
    {μ c C_U : ℝ} {C_A : ℕ} (hm : Measure α β μ c) (hU : FormBound α β C_U)
    (hA : ConstantsHold α β M μ c C_U C_A) (d₀ : ℕ) (P : M.Config) {a b : ℝ}
    (hη : η α β M C_U C_A (d₀ + P.size) ≤ b - a)
    (hI : ∀ t : ℝ, ModIn t (Ioo a b) → ∀ d : ℕ, d₀ < d →
      d ≤ ell α β C_U (β ^ (C_A * (d₀ + P.size))) → ¬ InT α β M d t) :
    ∃ e' : ℕ, β ^ (C_A * (d₀ + P.size)) ≤ e' ∧ e' ≤ 2 * β ^ (C_A * (d₀ + P.size)) ∧
      ∀ t : ℝ, ModIn (t + (d₀ + e' : ℕ) * θ α β) (G α β (d₀ + e') e' P) →
        ModIn t (Ioo a b) ∧ ∀ d : ℕ, d₀ < d → d < d₀ + e' → ¬ InT α β M d t := by
  sorry

end PresburgerPowers
