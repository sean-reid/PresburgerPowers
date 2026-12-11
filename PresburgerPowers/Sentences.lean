import PresburgerPowers.Statement

/-!
# Sentences and the cited results

The sentences of the corollary, their truth in `⟨ℤ; 0, 1, <, +, α^ℕ, β^ℕ⟩`, and the two
results the paper cites for it and does not prove: Minsky's theorem and the decidability of the
existential theory.

A sentence of the first prefix is `∃ Y₀ Yₛ ∈ β^ℕ ∀ Ȳ ∈ (β^ℕ)^5 ∀ Ā ∈ (α^ℕ)^2 φ` with `φ`
quantifier-free; it is given by `φ` alone, in the variables `x₀, …, x₈` read as
`Y₀, Yₛ, Y₁, …, Y₅, A₁, A₂`. The sentence of the second prefix given by `φ` is
`∀ Y₀ Yₛ ∃ Ȳ ∃ Ā ¬φ` with the same sorts.

A quantifier-free formula is written in postfix: a list of operations, each an atom, `¬` or `∧`,
read left to right on a stack. A term over `{0, 1, +}` is a sum `c + Σ aᵢ xᵢ` with natural
`c` and `aᵢ`, which is how any such term reads once `1 + ⋯ + 1` and `x + ⋯ + x` are collected.
Every type here is built from `ℕ`, `Bool`, products, sums, `Fin 9 → ℕ` and lists, so Mathlib's
`Primcodable` instances number them.
-/

namespace PresburgerPowers

/-- The term `c + Σ aᵢ xᵢ` as `(a, c)`. -/
abbrev Lin := (Fin 9 → ℕ) × ℕ

/-- An operation of a postfix formula: `inl (true, s, t)` is the atom `s < t`, `inl (false, s, t)`
the atom `s = t`, `inr true` is `¬` and `inr false` is `∧`. -/
abbrev Op := (Bool × Lin × Lin) ⊕ Bool

/-- A quantifier-free formula over `{0, 1, <, +}` in postfix. -/
abbrev Formula := List Op

/-- The value of a term at an assignment of integers to the variables. -/
def Lin.eval (v : Fin 9 → ℤ) (t : Lin) : ℤ :=
  (t.2 : ℤ) + ∑ i, (t.1 i : ℤ) * v i

/-- One operation on the stack of truth values; `none` when the stack runs short. -/
def Op.step (v : Fin 9 → ℤ) : Op → Option (List Prop) → Option (List Prop)
  | _, none => none
  | .inl (true, s, t), some st => some ((Lin.eval v s < Lin.eval v t) :: st)
  | .inl (false, s, t), some st => some ((Lin.eval v s = Lin.eval v t) :: st)
  | .inr true, some (p :: st) => some ((¬p) :: st)
  | .inr false, some (p :: q :: st) => some ((q ∧ p) :: st)
  | .inr _, some _ => none

/-- A formula holds at an assignment: run left to right from the empty stack, it leaves exactly
one truth value, and that value is true. A formula that does not leave one value is false. -/
def Formula.Holds (v : Fin 9 → ℤ) (φ : Formula) : Prop :=
  match φ.foldl (fun st o => Op.step v o st) (some []) with
  | some [p] => p
  | _ => False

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

/-! ## Completeness under many-one reductions -/

/-- `p` is `Σ₁`-complete: r.e., and every r.e. set of naturals many-one reduces to it. -/
def SigmaOneComplete {σ : Type} [Primcodable σ] (p : σ → Prop) : Prop :=
  REPred p ∧ ∀ q : ℕ → Prop, REPred q → ManyOneReducible q p

/-- `p` is `Π₁`-complete: its complement is `Σ₁`-complete. -/
def PiOneComplete {σ : Type} [Primcodable σ] (p : σ → Prop) : Prop :=
  SigmaOneComplete fun x => ¬p x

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
  ComputablePred fun x : Formula × ℕ × ℕ =>
    ∃ (y : Fin 5 → ℕ) (a : Fin 2 → ℕ), ¬x.1.Holds (assign α β x.2.1 x.2.2 y a)

end PresburgerPowers
