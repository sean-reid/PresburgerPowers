import PresburgerPowers.Statement

/-!
# Soundness

Section 5 of the paper: if `Φ_M` holds, `M` halts from `(0, 0, 0)`. Throughout, `Y₀ = β^{n₀}` with
`n₀ ≥ 2 + R`. Nothing here uses Matveev's bound or the independence of `α` and `β`.
-/

namespace PresburgerPowers

/-- `x` is an integer power of `γ`, negative exponents allowed. -/
def IsZPow (γ : ℕ) (x : ℚ) : Prop :=
  ∃ k : ℤ, x = (γ : ℚ) ^ k

/-- `C` is the leading power of `β` in `g`: `C ∈ β^ℕ` and `C ≤ g < β C`. -/
def Leading (β : ℕ) (C g : ℚ) : Prop :=
  IsPow β C ∧ C ≤ g ∧ g < (β : ℚ) * C

/-- The body of `Φ_M` at fixed `Y₀, Yₛ`. -/
def PhiAt (α β : ℕ) (M : Machine) (Y₀ Yₛ : ℚ) : Prop :=
  let b : ℚ := β
  let last := M.halt
  ∀ Y' C D₁ D₂ C₂ : ℚ, IsPow β Y' → IsPow β C → IsPow β D₁ → IsPow β D₂ → IsPow β C₂ →
    ∀ A A₂ : ℚ, IsPow α A → IsPow α A₂ →
      (b ^ (2 + M.R) ≤ Y₀ ∧ Y₀ < Yₛ) ∧
      (Y' = Yₛ ∧ Det α β Y' A C → State β M Y₀ last Y' A C) ∧
      (Y' = Yₛ ∧ Det α β Y' A C ∧ State β M Y₀ last Y' A C ∧ DetQ β M Y₀ last Y' A C D₁ D₂ →
        Pat β M Y₀ last Y' A C (D₁ / b) (D₂ / b ^ 2)) ∧
      ∀ q : Fin M.R,
        (Y₀ < Y' ∧ Y' ≤ Yₛ ∧ Det α β Y' A C ∧ Det α β C A₂ C₂ ∧ Pat β M Y₀ q Y' A C D₁ D₂ →
          (C = Y₀ → Init β M Y₀ q D₁ D₂) ∧ (C > Y₀ → Pred β M Y₀ q C A₂ C₂ D₁ D₂))

theorem phi_iff_exists_phiAt (α β : ℕ) (M : Machine) :
    Phi α β M ↔ ∃ Y₀ Yₛ : ℚ, IsPow β Y₀ ∧ IsPow β Yₛ ∧ PhiAt α β M Y₀ Yₛ :=
  Iff.rfl

/-- `Y` is tagged in state `x.q` with block `(A, C, X₁, X₂)` and encodes the configuration `x`:
`X₁ = Y₀ β^{-4-R-c₁}` and `X₂ = X₁ β^{-1-c₂}` with `c₁, c₂` the counters of `x`. `C` is the
pointer of `Y`. -/
def Block (α β : ℕ) (M : Machine) (Y₀ Y A C X₁ X₂ : ℚ) (x : M.Config) : Prop :=
  IsPow α A ∧ IsPow β C ∧ IsPow β X₁ ∧ IsPow β X₂ ∧ Det α β Y A C ∧
    Pat β M Y₀ x.q Y A C X₁ X₂ ∧
    X₁ = Y₀ / (β : ℚ) ^ (4 + M.R + x.c 0) ∧ X₂ = X₁ / (β : ℚ) ^ (1 + x.c 1)

end PresburgerPowers
