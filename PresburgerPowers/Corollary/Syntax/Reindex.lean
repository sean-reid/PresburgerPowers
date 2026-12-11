import PresburgerPowers.Builders

namespace PresburgerPowers

/-- `Φ_M` with its powers read as exponents. -/
theorem phi_iff_matrix (α β : ℕ) (M : Machine) :
    Phi α β M ↔ ∃ y₀ yₛ : ℕ, ∀ (y : Fin 5 → ℕ) (a : Fin 2 → ℕ),
      PhiMatrix α β M fun i => (assign α β y₀ yₛ y a i : ℚ) := by
  sorry

end PresburgerPowers
