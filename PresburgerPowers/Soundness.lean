import PresburgerPowers.Statement

/-!
# Soundness

Section 4 of the paper: if `Φ_M` holds, `M` halts from `(0, 0, 0)`. Throughout, `Y₀ = β^{n₀}` with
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

section Read

variable {α β : ℕ} {M : Machine} {n₀ : ℕ} {Y₀ Y A C : ℚ}

/-- Lemma 4.1(a): `det(Y; A, C)` holds for exactly one pair, `A` the power of `α` in `(Y, αY]`
and `C` the leading power of `β` in `A - Y`. -/
theorem read_a (hα : 1 < α) (hβ : 1 < β) (hY : IsPow β Y) :
    ∃! p : ℚ × ℚ, IsPow α p.1 ∧ IsPow β p.2 ∧ Det α β Y p.1 p.2 := by
  sorry

theorem read_a_leading (hY : IsPow β Y) (hA : IsPow α A) (hC : IsPow β C) :
    Det α β Y A C ↔ Y < A ∧ A ≤ (α : ℚ) * Y ∧ Leading β C (A - Y) := by
  sorry

/-- Lemma 4.1(b). -/
theorem read_b (hβ : 1 < β) (hY₀ : Y₀ = (β : ℚ) ^ n₀) (hn₀ : 2 + M.R ≤ n₀) (hY : IsPow β Y)
    (hA : IsPow α A) (hC : IsPow β C) (q : Fin M.R) {X₁ X₂ : ℚ} (h₁ : IsZPow β X₁)
    (h₂ : IsZPow β X₂) :
    Pat β M Y₀ q Y A C X₁ X₂ ↔
      Y₀ ≤ C ∧ C < Y ∧ ∃ c₁ c₂ : ℕ,
        X₁ = Y₀ / (β : ℚ) ^ (4 + M.R + c₁) ∧ X₂ = X₁ / (β : ℚ) ^ (1 + c₂) ∧
        0 ≤ rq β M Y₀ q Y A C - X₁ - X₂ ∧ rq β M Y₀ q Y A C - X₁ - X₂ < X₂ / β := by
  sorry

/-- Lemma 4.1(b), the last clause: under `Pat`, `X₂ ≥ 1`, so `n₀ ≥ 5 + R + c₁ + c₂` and both
`X₁` and `X₂` are in `β^ℕ`. -/
theorem read_b_pow (hβ : 1 < β) (hY₀ : Y₀ = (β : ℚ) ^ n₀) (hn₀ : 2 + M.R ≤ n₀)
    (hY : IsPow β Y) (hA : IsPow α A) (hC : IsPow β C) (q : Fin M.R) {X₁ X₂ : ℚ} {c₁ c₂ : ℕ}
    (hX₁ : X₁ = Y₀ / (β : ℚ) ^ (4 + M.R + c₁)) (hX₂ : X₂ = X₁ / (β : ℚ) ^ (1 + c₂))
    (h : Pat β M Y₀ q Y A C X₁ X₂) :
    5 + M.R + c₁ + c₂ ≤ n₀ ∧ IsPow β X₁ ∧ IsPow β X₂ := by
  sorry

/-- Lemma 4.1(c). -/
theorem read_c (hβ : 1 < β) (hY₀ : Y₀ = (β : ℚ) ^ n₀) (hn₀ : 2 + M.R ≤ n₀) (hY : IsPow β Y)
    (hA : IsPow α A) (hC : IsPow β C) (q : Fin M.R) {X₁ X₂ : ℚ} (h₁ : IsZPow β X₁)
    (h₂ : IsZPow β X₂) (h : Pat β M Y₀ q Y A C X₁ X₂) :
    Leading β X₁ (rq β M Y₀ q Y A C) ∧ Leading β X₂ (rq β M Y₀ q Y A C - X₁) ∧
      (∀ q' : Fin M.R, q' ≠ q → ∀ X₁' X₂' : ℚ, IsZPow β X₁' → IsZPow β X₂' →
        ¬ Pat β M Y₀ q' Y A C X₁' X₂') ∧
      State β M Y₀ q Y A C ∧ DetQ β M Y₀ q Y A C ((β : ℚ) * X₁) ((β : ℚ) ^ 2 * X₂) := by
  sorry

/-- Lemma 4.1(d). -/
theorem read_d (hβ : 1 < β) (hY₀ : Y₀ = (β : ℚ) ^ n₀) (hn₀ : 2 + M.R ≤ n₀) (hY : IsPow β Y)
    (hA : IsPow α A) (hC : IsPow β C) (q : Fin M.R) (h : State β M Y₀ q Y A C) :
    ∃! p : ℚ × ℚ, IsPow β p.1 ∧ IsPow β p.2 ∧ DetQ β M Y₀ q Y A C p.1 p.2 := by
  sorry

/-- The state, the block and the encoded configuration of a tagged `Y` are unique. -/
theorem block_unique (hα : 1 < α) (hβ : 1 < β) (hY₀ : Y₀ = (β : ℚ) ^ n₀)
    (hn₀ : 2 + M.R ≤ n₀) (hY : IsPow β Y) {A' C' X₁ X₂ X₁' X₂' : ℚ} {x x' : M.Config}
    (h : Block α β M Y₀ Y A C X₁ X₂ x) (h' : Block α β M Y₀ Y A' C' X₁' X₂' x') :
    A = A' ∧ C = C' ∧ X₁ = X₁' ∧ X₂ = X₂' ∧ x = x' := by
  sorry

end Read

section Clauses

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

end Clauses

/-- Proposition 4.4: if `Φ_M` holds, `M` halts from `(0, 0, 0)`. -/
theorem halts_of_phi (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) (M : Machine) (h : Phi α β M) :
    M.Halts := by
  sorry

end PresburgerPowers
