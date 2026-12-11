import PresburgerPowers.Builders

namespace PresburgerPowers

/-- The assignment of `assign`, read as a rational function of the exponents. -/
private theorem assign_cast (α β y₀ yₛ : ℕ) (y : Fin 5 → ℕ) (a : Fin 2 → ℕ) :
    (fun i => (assign α β y₀ yₛ y a i : ℚ)) =
      ![(β : ℚ) ^ y₀, (β : ℚ) ^ yₛ, (β : ℚ) ^ (y 0), (β : ℚ) ^ (y 1), (β : ℚ) ^ (y 2),
        (β : ℚ) ^ (y 3), (β : ℚ) ^ (y 4), (α : ℚ) ^ (a 0), (α : ℚ) ^ (a 1)] := by
  funext i
  fin_cases i <;> simp [assign]

/-- `Φ_M` with its powers read as exponents. -/
theorem phi_iff_matrix (α β : ℕ) (M : Machine) :
    Phi α β M ↔ ∃ y₀ yₛ : ℕ, ∀ (y : Fin 5 → ℕ) (a : Fin 2 → ℕ),
      PhiMatrix α β M fun i => (assign α β y₀ yₛ y a i : ℚ) := by
  simp only [Phi]
  constructor
  · rintro ⟨Y₀, Yₛ, ⟨y₀, rfl⟩, ⟨yₛ, rfl⟩, h⟩
    refine ⟨y₀, yₛ, fun y a => ?_⟩
    rw [assign_cast]
    exact h _ _ _ _ _ ⟨y 0, rfl⟩ ⟨y 1, rfl⟩ ⟨y 2, rfl⟩ ⟨y 3, rfl⟩ ⟨y 4, rfl⟩
      _ _ ⟨a 0, rfl⟩ ⟨a 1, rfl⟩
  · rintro ⟨y₀, yₛ, H⟩
    refine ⟨(β : ℚ) ^ y₀, (β : ℚ) ^ yₛ, ⟨y₀, rfl⟩, ⟨yₛ, rfl⟩, ?_⟩
    rintro _ _ _ _ _ ⟨n₁, rfl⟩ ⟨n₂, rfl⟩ ⟨n₃, rfl⟩ ⟨n₄, rfl⟩ ⟨n₅, rfl⟩ _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
    have key := H ![n₁, n₂, n₃, n₄, n₅] ![m₁, m₂]
    rw [assign_cast] at key
    exact key

end PresburgerPowers
