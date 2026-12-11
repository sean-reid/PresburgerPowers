import PresburgerPowers.Statement

/-!
# Sentences and the cited results

The sentences of the corollary, their truth in `⟨ℤ; 0, 1, <, +, α^ℕ, β^ℕ⟩`, and the two
results the paper cites for it and does not prove: Minsky's theorem and the decidability of the
existential theory. Sentences and programs are numbered through `Encodable`.

A sentence of the first prefix is `∃ Y₀ Yₛ ∈ β^ℕ ∀ Ȳ ∈ (β^ℕ)^5 ∀ Ā ∈ (α^ℕ)^2 φ` with `φ`
quantifier-free; it is given by `φ` alone, in the variables `x₀, …, x₈` read as
`Y₀, Yₛ, Y₁, …, Y₅, A₁, A₂`. The sentence of the second prefix given by `φ` is
`∀ Y₀ Yₛ ∃ Ȳ ∃ Ā ¬φ` with the same sorts.
-/

namespace PresburgerPowers

/-- Terms over `{0, 1, +}` in the variables `x₀, …, x₈`. -/
inductive Term where
  | var (i : Fin 9)
  | zero
  | one
  | add (s t : Term)
  deriving Encodable

/-- Quantifier-free formulas over `{0, 1, <, +}`, built from `<` and `=` with `¬` and `∧`. -/
inductive Formula where
  | lt (s t : Term)
  | eq (s t : Term)
  | not (φ : Formula)
  | and (φ ψ : Formula)
  deriving Encodable

/-- The value of a term at an assignment of integers to the variables. -/
def Term.eval (v : Fin 9 → ℤ) : Term → ℤ
  | .var i => v i
  | .zero => 0
  | .one => 1
  | .add s t => s.eval v + t.eval v

/-- A formula holds at an assignment. -/
def Formula.Holds (v : Fin 9 → ℤ) : Formula → Prop
  | .lt s t => s.eval v < t.eval v
  | .eq s t => s.eval v = t.eval v
  | .not φ => ¬φ.Holds v
  | .and φ ψ => φ.Holds v ∧ ψ.Holds v

/-- The assignment `Y₀ = β^y₀`, `Yₛ = β^yₛ`, `Yₖ = β^(y k)`, `Aₖ = α^(a k)`. -/
def assign (α β y₀ yₛ : ℕ) (y : Fin 5 → ℕ) (a : Fin 2 → ℕ) : Fin 9 → ℤ :=
  ![(β : ℤ) ^ y₀, (β : ℤ) ^ yₛ, (β : ℤ) ^ y 0, (β : ℤ) ^ y 1, (β : ℤ) ^ y 2, (β : ℤ) ^ y 3,
    (β : ℤ) ^ y 4, (α : ℤ) ^ a 0, (α : ℤ) ^ a 1]

/-- The sentence `∃ Y₀ Yₛ ∈ β^ℕ ∀ Ȳ ∈ (β^ℕ)^5 ∀ Ā ∈ (α^ℕ)^2 φ` is true. -/
def TrueEA (α β : ℕ) (φ : Formula) : Prop :=
  ∃ y₀ yₛ : ℕ, ∀ (y : Fin 5 → ℕ) (a : Fin 2 → ℕ), φ.Holds (assign α β y₀ yₛ y a)

/-- The sentence `∀ Y₀ Yₛ ∈ β^ℕ ∃ Ȳ ∈ (β^ℕ)^5 ∃ Ā ∈ (α^ℕ)^2 ¬φ` is true. -/
def TrueAE (α β : ℕ) (φ : Formula) : Prop :=
  ∀ y₀ yₛ : ℕ, ∃ (y : Fin 5 → ℕ) (a : Fin 2 → ℕ), ¬φ.Holds (assign α β y₀ yₛ y a)

/-- The numbers of the true sentences of the first prefix. -/
def trueEA (α β : ℕ) (n : ℕ) : Prop :=
  ∃ φ : Formula, Encodable.decode n = some φ ∧ TrueEA α β φ

/-- The numbers of the true sentences of the second prefix. -/
def trueAE (α β : ℕ) (n : ℕ) : Prop :=
  ∃ φ : Formula, Encodable.decode n = some φ ∧ TrueAE α β φ

/-! ## Completeness under many-one reductions -/

/-- `p` is `Σ₁`-complete: r.e., and every r.e. set many-one reduces to it. -/
def SigmaOneComplete (p : ℕ → Prop) : Prop :=
  REPred p ∧ ∀ q : ℕ → Prop, REPred q → ManyOneReducible q p

/-- `p` is `Π₁`-complete: its complement is `Σ₁`-complete. -/
def PiOneComplete (p : ℕ → Prop) : Prop :=
  SigmaOneComplete fun n => ¬p n

/-! ## Programs -/

/-- A two-counter program as data: entry `q` is the instruction at state `q`, and `(k, i, r, r')`
is `INC_i r` when `k = 0` and `DEC_i r r'` otherwise, with `i` read mod `2` and states mod `R`. -/
abbrev Program := List (ℕ × ℕ × ℕ × ℕ)

/-- The number of states of a program: its length plus the halting state, at least `2`. -/
def Program.R (p : Program) : ℕ := max 2 (p.length + 1)

/-- The machine of a program. Its halting state is the last, `R - 1`. -/
def Program.toMachine (p : Program) : Machine where
  R := p.R
  two_le := le_max_left _ _
  instr q :=
    have hR : 0 < p.R := lt_of_lt_of_le (by decide) (le_max_left 2 (p.length + 1))
    let x := p.getD q.val (0, 0, 0, 0)
    let i : Fin 2 := ⟨x.2.1 % 2, Nat.mod_lt _ (by decide)⟩
    let r : Fin p.R := ⟨x.2.2.1 % p.R, Nat.mod_lt _ hR⟩
    let r' : Fin p.R := ⟨x.2.2.2 % p.R, Nat.mod_lt _ hR⟩
    if x.1 = 0 then .inc i r else .dec i r r'

/-! ## The cited results -/

/-- Minsky's theorem as the paper uses it ([minsky61, Theorem Ia], Fact 2.3 and the proof of
Corollary 3.1): every r.e. set reduces to halting from `(0, 0, 0)` by a computable map to
programs. -/
def MinskyHard : Prop :=
  ∀ p : ℕ → Prop, REPred p →
    ∃ f : ℕ → Program, Computable f ∧ ∀ n, p n ↔ (Program.toMachine (f n)).Halts

/-- The consequence of [klnow, Theorem 1] the paper uses: with powers of `β` put for `Y₀` and
`Yₛ`, whether `∃ Ȳ ∃ Ā ¬φ` is true is decidable. -/
def ExistentialDecidable (α β : ℕ) : Prop :=
  ComputablePred fun x : ℕ × ℕ × ℕ =>
    ∃ φ : Formula, Encodable.decode x.1 = some φ ∧
      ∃ (y : Fin 5 → ℕ) (a : Fin 2 → ℕ), ¬φ.Holds (assign α β x.2.1 x.2.2 y a)

end PresburgerPowers
