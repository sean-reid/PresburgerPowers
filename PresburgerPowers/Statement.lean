import Mathlib

/-!
# The statement

Definitions of two-counter machines, of the sentence `Φ_M` of the paper, read in
`⟨ℤ; 0, 1, <, +, α^ℕ, β^ℕ⟩`, and the main theorem: `Φ_M` holds exactly when `M` halts from
`(0, 0, 0)`, given the bound of Matveev's theorem as a hypothesis.

The atoms are evaluated in `ℚ`, so they read as displayed in the paper, with `Y₀ β^{-3-q}`
written `Y₀ / β ^ (3 + q)`. Every variable ranges over a set of powers, whose elements are
integers.
-/

namespace PresburgerPowers

/-! ## Two-counter machines -/

/-- An instruction of a machine with `R` states. Counter `0` is the paper's first counter and
counter `1` its second. `dec i r r'` goes to `r` when counter `i` is zero and to `r'`, lowering
it, when it isn't. -/
inductive Instr (R : ℕ) where
  | inc (i : Fin 2) (r : Fin R)
  | dec (i : Fin 2) (r r' : Fin R)

/-- A two-counter machine with states `0, …, R - 1`, start state `0` and halting state
`R - 1`. The instruction at the halting state is never read. -/
structure Machine where
  R : ℕ
  two_le : 2 ≤ R
  instr : Fin R → Instr R

namespace Machine

variable (M : Machine)

/-- The start state `0`. -/
def start : Fin M.R := ⟨0, by have := M.two_le; omega⟩

/-- The halting state `R - 1`. -/
def halt : Fin M.R := ⟨M.R - 1, by have := M.two_le; omega⟩

/-- A configuration: a state and the two counters. -/
structure Config where
  q : Fin M.R
  c : Fin 2 → ℕ

/-- One step of the machine. The halting configuration steps to itself. -/
def step (x : M.Config) : M.Config :=
  if x.q = M.halt then x
  else
    match M.instr x.q with
    | .inc i r => ⟨r, Function.update x.c i (x.c i + 1)⟩
    | .dec i r r' => if x.c i = 0 then ⟨r, x.c⟩ else ⟨r', Function.update x.c i (x.c i - 1)⟩

/-- `M` halts from `(0, 0, 0)`: its run reaches the halting state. -/
def Halts : Prop :=
  ∃ n : ℕ, (M.step^[n] ⟨M.start, fun _ => 0⟩).q = M.halt

end Machine

/-! ## The sentence -/

/-- `x ∈ γ^ℕ`; the set contains `1`. -/
def IsPow (γ : ℕ) (x : ℚ) : Prop :=
  ∃ n : ℕ, x = (γ : ℚ) ^ n

section Formulas

variable (α β : ℕ) (M : Machine) (Y₀ : ℚ)

/-- `S_q = Y₀ β^{-3-q}`. -/
def S (q : Fin M.R) : ℚ := Y₀ / (β : ℚ) ^ (3 + q.val)

/-- `r_q = g - C - S_q` with `g = A - Y`. -/
def rq (q : Fin M.R) (Y A C : ℚ) : ℚ := (A - Y) - C - S β M Y₀ q

/-- `ρ_q = β r_q + 1 - D₁`. -/
def ρq (q : Fin M.R) (Y A C D₁ : ℚ) : ℚ := (β : ℚ) * rq β M Y₀ q Y A C + 1 - D₁

/-- `det(Y; A, C)`: `Y < A ≤ αY ∧ C ≤ g < βC`. -/
def Det (Y A C : ℚ) : Prop :=
  Y < A ∧ A ≤ (α : ℚ) * Y ∧ C ≤ A - Y ∧ A - Y < (β : ℚ) * C

/-- `state_q(Y; A, C)`: `S_q ≤ g - C < 2 S_q`. -/
def State (q : Fin M.R) (Y A C : ℚ) : Prop :=
  S β M Y₀ q ≤ (A - Y) - C ∧ (A - Y) - C < 2 * S β M Y₀ q

/-- `det_q(Y; A, C, D₁, D₂)`: `r_q < D₁ ≤ β r_q + 1 ∧ ρ_q < D₂ ≤ β ρ_q + 1`. -/
def DetQ (q : Fin M.R) (Y A C D₁ D₂ : ℚ) : Prop :=
  rq β M Y₀ q Y A C < D₁ ∧ D₁ ≤ (β : ℚ) * rq β M Y₀ q Y A C + 1 ∧
    ρq β M Y₀ q Y A C D₁ < D₂ ∧ D₂ ≤ (β : ℚ) * ρq β M Y₀ q Y A C D₁ + 1

/-- `Pat_q(Y; A, C, X₁, X₂)`: `Y₀ ≤ C < Y`, `β^{3+R} r_q < Y₀`, `β X₂ ≤ X₁`, `X₁ + X₂ ≤ r_q`
and `β (r_q - X₁ - X₂) < X₂`. -/
def Pat (q : Fin M.R) (Y A C X₁ X₂ : ℚ) : Prop :=
  Y₀ ≤ C ∧ C < Y ∧ (β : ℚ) ^ (3 + M.R) * rq β M Y₀ q Y A C < Y₀ ∧ (β : ℚ) * X₂ ≤ X₁ ∧
    X₁ + X₂ ≤ rq β M Y₀ q Y A C ∧ (β : ℚ) * (rq β M Y₀ q Y A C - X₁ - X₂) < X₂

/-- The formulas of the rows at state `q'` with target `q`, joined by `∨`: each branch of the
instruction at `q'` that leads to `q`, with `(ν, ν', Z)` as in the paper. False when no branch
leads to `q`. -/
def Row (q' q : Fin M.R) (C A₂ C₂ D₁ D₂ : ℚ) : Prop :=
  let b : ℚ := β
  match M.instr q' with
  | .inc 0 r => r = q ∧ Pat β M Y₀ q' C A₂ C₂ (b * D₁) (b * D₂)
  | .inc 1 r => r = q ∧ Pat β M Y₀ q' C A₂ C₂ D₁ (b * D₂)
  | .dec 0 r r' =>
      (r = q ∧ b ^ (4 + M.R) * D₁ = Y₀ ∧ Pat β M Y₀ q' C A₂ C₂ D₁ D₂) ∨
        (r' = q ∧ Pat β M Y₀ q' C A₂ C₂ (D₁ / b) (D₂ / b))
  | .dec 1 r r' =>
      (r = q ∧ b * D₂ = D₁ ∧ Pat β M Y₀ q' C A₂ C₂ D₁ D₂) ∨
        (r' = q ∧ Pat β M Y₀ q' C A₂ C₂ D₁ (D₂ / b))

/-- `Pred_q(C; A₂, C₂, D₁, D₂)`: the disjunction of the rows with target `q`, over the states
`q' < R - 1`. -/
def Pred (q : Fin M.R) (C A₂ C₂ D₁ D₂ : ℚ) : Prop :=
  ∃ q' : Fin M.R, q' ≠ M.halt ∧ Row β M Y₀ q' q C A₂ C₂ D₁ D₂

/-- `Init_q(D₁, D₂)`, by the instruction at state `0`. -/
def Init (q : Fin M.R) (D₁ D₂ : ℚ) : Prop :=
  let b : ℚ := β
  match M.instr M.start with
  | .inc 0 r => r = q ∧ b ^ (5 + M.R) * D₁ = Y₀ ∧ b * D₂ = D₁
  | .inc 1 r => r = q ∧ b ^ (4 + M.R) * D₁ = Y₀ ∧ b ^ 2 * D₂ = D₁
  | .dec _ r _ => r = q ∧ b ^ (4 + M.R) * D₁ = Y₀ ∧ b * D₂ = D₁

end Formulas

/-- The sentence `Φ_M` of the paper, read in `⟨ℤ; 0, 1, <, +, α^ℕ, β^ℕ⟩`: two existential
powers of `β`, then five universal powers of `β` and two universal powers of `α`. -/
def Phi (α β : ℕ) (M : Machine) : Prop :=
  let b : ℚ := β
  let last := M.halt
  ∃ Y₀ Yₛ : ℚ, IsPow β Y₀ ∧ IsPow β Yₛ ∧
    ∀ Y' C D₁ D₂ C₂ : ℚ, IsPow β Y' → IsPow β C → IsPow β D₁ → IsPow β D₂ → IsPow β C₂ →
    ∀ A A₂ : ℚ, IsPow α A → IsPow α A₂ →
      (b ^ (2 + M.R) ≤ Y₀ ∧ Y₀ < Yₛ) ∧
      (Y' = Yₛ ∧ Det α β Y' A C → State β M Y₀ last Y' A C) ∧
      (Y' = Yₛ ∧ Det α β Y' A C ∧ State β M Y₀ last Y' A C ∧ DetQ β M Y₀ last Y' A C D₁ D₂ →
        Pat β M Y₀ last Y' A C (D₁ / b) (D₂ / b ^ 2)) ∧
      ∀ q : Fin M.R,
        (Y₀ < Y' ∧ Y' ≤ Yₛ ∧ Det α β Y' A C ∧ Det α β C A₂ C₂ ∧ Pat β M Y₀ q Y' A C D₁ D₂ →
          (C = Y₀ → Init β M Y₀ q D₁ D₂) ∧ (C > Y₀ → Pred β M Y₀ q C A₂ C₂ D₁ D₂))

/-! ## The hypothesis -/

/-- The height `max(|u|, v)` of a rational `u / v` in lowest terms. -/
def height (r : ℚ) : ℕ := max r.num.natAbs r.den

/-- The bound the paper takes from Matveev's theorem (its Lemma 2.2): a constant `c_B ≥ 1` such
that for every rational `r > 0` of height at most `N₀ ≥ 2` and all integers `k, n` with
`|k|, |n| ≤ N`, `N ≥ 2`, the form `k ln α - n ln β + ln r` is `0` or at least
`exp(-c_B ln N₀ ln N)` in absolute value. -/
def MatveevBound (α β : ℕ) : Prop :=
  ∃ c_B : ℝ, 1 ≤ c_B ∧
    ∀ (r : ℚ) (N₀ N : ℕ) (k n : ℤ), 0 < r → 2 ≤ N₀ → height r ≤ N₀ → 2 ≤ N →
      |k| ≤ N → |n| ≤ N →
      let L : ℝ := k * Real.log α - n * Real.log β + Real.log r
      L = 0 ∨ Real.exp (-c_B * Real.log N₀ * Real.log N) ≤ |L|

/-- `α` and `β` are multiplicatively independent. -/
def MulIndependent (α β : ℕ) : Prop :=
  ∀ m n : ℕ, α ^ m = β ^ n → m = 0 ∧ n = 0

/-! ## The theorem -/

/-- Theorem A of the paper, as a reduction: for multiplicatively independent `α, β > 1`,
`Φ_M` holds in `⟨ℤ; 0, 1, <, +, α^ℕ, β^ℕ⟩` exactly when `M` halts from `(0, 0, 0)`. -/
theorem phi_iff_halts (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β)
    (hB : MatveevBound α β) (M : Machine) : Phi α β M ↔ M.Halts := by
  sorry

end PresburgerPowers
