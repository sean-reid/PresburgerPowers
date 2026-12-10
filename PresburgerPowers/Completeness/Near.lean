import PresburgerPowers.Completeness.Defs

namespace PresburgerPowers

/-- Lemma 5.6: `G_{d₀}(e₀, P') - d₀θ` meets no `T_d` with `d₀ < d ≤ ℓ`. -/
theorem near {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) {M : Machine} {C_U : ℝ}
    (hU : FormBound α β C_U) {e₀ d₀ l : ℕ} (P' : M.Config) (he₀ : 1 ≤ e₀) (hd₀ : e₀ ≤ d₀)
    (hl : 1 ≤ l) (hκ : 2 * κ α β e₀ < δ C_U l) (t : ℝ)
    (ht : ModIn (t + d₀ * θ α β) (G α β d₀ e₀ P')) :
    ∀ d : ℕ, d₀ < d → d ≤ l → ¬ InT α β M d t := by
  sorry

end PresburgerPowers
