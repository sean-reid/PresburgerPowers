import PresburgerPowers.Sentences

/-!
# The formula of a program

The formula `Φ_M` of `Statement.lean` as a `Formula`, built from a program by plain functions on
lists and naturals, and the matrix of `Φ_M` with its variables read off an assignment.

The variables are `x₀, …, x₈` = `Y₀, Yₛ, Y', C, D₁, D₂, C₂, A, A₂`. Every atom of `Φ_M` is
multiplied through by a power of `β` until both sides are sums with natural coefficients, so a
builder below states the atom with its denominators cleared: `S_q ≤ g - C` becomes
`Y₀ + β^(3+q) Y + β^(3+q) C ≤ β^(3+q) A`.

`Pat` takes `X₁ = x_i β^e / β²` and `X₂ = x_j β^f / β²`, which covers every `X` the sentence uses.
-/

namespace PresburgerPowers

/-! ## Truth of a formula on any stack -/

/-- Run from any stack `st`, the formula `φ` pushes one truth value equivalent to `P` on `st`. -/
def Denotes (v : Fin 9 → ℤ) (φ : Formula) (P : Prop) : Prop :=
  ∀ st : List Prop, ∃ P' : Prop,
    φ.foldl (fun s o => Op.step v o s) (some st) = some (P' :: st) ∧ (P' ↔ P)

namespace Build

/-! ## Terms and connectives -/

/-- The term `c + Σ k xᵢ` over the pairs `(i, k)` of `l`; pairs with `i ≥ 9` are dropped and
repeated indices add. -/
def lin (l : List (ℕ × ℕ)) (c : ℕ) : Lin :=
  (fun j => l.foldr (fun p s => if p.1 = j.val then p.2 + s else s) 0, c)

/-- The variable `xᵢ`. -/
def x (i : ℕ) : Lin := lin [(i, 1)] 0

def lt (s t : Lin) : Formula := [.inl (true, s, t)]
def eq (s t : Lin) : Formula := [.inl (false, s, t)]
def neg (φ : Formula) : Formula := φ ++ [.inr true]
def conj (φ ψ : Formula) : Formula := φ ++ ψ ++ [.inr false]
def le (s t : Lin) : Formula := neg (lt t s)
def top : Formula := eq (lin [] 0) (lin [] 0)
def bot : Formula := neg top
def disj (φ ψ : Formula) : Formula := neg (conj (neg φ) (neg ψ))
def imp (φ ψ : Formula) : Formula := neg (conj φ (neg ψ))
def conjs (l : List Formula) : Formula := l.foldr conj top
def disjs (l : List Formula) : Formula := l.foldr disj bot

/-! ## The pieces of `Φ_M` -/

/-- `det(x_y; x_a, x_c)`. -/
def detF (α β y a c : ℕ) : Formula :=
  conjs [lt (x y) (x a), le (x a) (lin [(y, α)] 0), le (lin [(c, 1), (y, 1)] 0) (x a),
    lt (x a) (lin [(c, β), (y, 1)] 0)]

/-- `state_q(x_y; x_a, x_c)`, times `β^(3+q)`. -/
def stateF (β q y a c : ℕ) : Formula :=
  let B := β ^ (3 + q)
  conjs [le (lin [(0, 1), (y, B), (c, B)] 0) (lin [(a, B)] 0),
    lt (lin [(a, B)] 0) (lin [(0, 2), (y, B), (c, B)] 0)]

/-- `det_q(x_y; x_a, x_c, x_d, x_e)`, times `β^(3+q)`. -/
def detQF (β q y a c d e : ℕ) : Formula :=
  let B := β ^ (3 + q)
  conjs [lt (lin [(a, B)] 0) (lin [(d, B), (y, B), (c, B), (0, 1)] 0),
    le (lin [(d, B), (y, β * B), (c, β * B), (0, β)] 0) (lin [(a, β * B)] B),
    lt (lin [(a, β * B)] B) (lin [(e, B), (y, β * B), (c, β * B), (0, β), (d, B)] 0),
    le (lin [(e, B), (y, β * β * B), (c, β * β * B), (0, β * β), (d, β * B)] 0)
      (lin [(a, β * β * B)] (β * B + B))]

/-- `Pat_q(x_y; x_a, x_c, X₁, X₂)` for a machine with `n` states, with `X₁ = x_i β^e / β²` and
`X₂ = x_j β^f / β²`. -/
def patF (β n q y a c i e j f : ℕ) : Formula :=
  let B := β ^ (3 + q)
  let N := β ^ (3 + n)
  conjs [le (x 0) (x c), lt (x c) (x y),
    lt (lin [(a, N * B)] 0) (lin [(0, B), (0, N), (y, N * B), (c, N * B)] 0),
    le (lin [(j, β ^ (f + 1))] 0) (lin [(i, β ^ e)] 0),
    le (lin [(i, B * β ^ e), (j, B * β ^ f), (y, β ^ 2 * B), (c, β ^ 2 * B), (0, β ^ 2)] 0)
      (lin [(a, β ^ 2 * B)] 0),
    lt (lin [(a, β ^ 3 * B)] 0)
      (lin [(j, B * β ^ f), (i, B * β ^ (e + 1)), (j, B * β ^ (f + 1)), (y, β ^ 3 * B),
        (c, β ^ 3 * B), (0, β ^ 3)] 0)]

/-- The rows of `Row` at state `q'` with target `q`, for the instruction `ins` of a program with
`n` states, read as `Program.toMachine` reads it. -/
def rowF (β n q' q : ℕ) (ins : ℕ × ℕ × ℕ × ℕ) : Formula :=
  let i := ins.2.1 % 2
  let r := ins.2.2.1 % n
  let r' := ins.2.2.2 % n
  let pat := fun e f => patF β n q' 3 8 6 4 e 5 f
  if ins.1 = 0 then
    if r = q then (if i = 0 then pat 3 3 else pat 2 3) else bot
  else if i = 0 then
    disj (if r = q then conj (eq (lin [(4, β ^ (4 + n))] 0) (x 0)) (pat 2 2) else bot)
      (if r' = q then pat 1 1 else bot)
  else
    disj (if r = q then conj (eq (lin [(5, β)] 0) (x 4)) (pat 2 2) else bot)
      (if r' = q then pat 2 1 else bot)

/-- `Pred_q` for a program. -/
def predF (β : ℕ) (p : Program) (q : ℕ) : Formula :=
  disjs ((List.range (p.R - 1)).map fun q' => rowF β p.R q' q (p.getD q' (0, 0, 0, 0)))

/-- `Init_q` for a program. -/
def initF (β : ℕ) (p : Program) (q : ℕ) : Formula :=
  let n := p.R
  let ins := p.getD 0 (0, 0, 0, 0)
  if ins.2.2.1 % n = q then
    if ins.1 = 0 then
      if ins.2.1 % 2 = 0 then conj (eq (lin [(4, β ^ (5 + n))] 0) (x 0)) (eq (lin [(5, β)] 0) (x 4))
      else conj (eq (lin [(4, β ^ (4 + n))] 0) (x 0)) (eq (lin [(5, β ^ 2)] 0) (x 4))
    else conj (eq (lin [(4, β ^ (4 + n))] 0) (x 0)) (eq (lin [(5, β)] 0) (x 4))
  else bot

/-- The matrix of `Φ_M` for a program. -/
def matrixF (α β : ℕ) (p : Program) : Formula :=
  let n := p.R
  conjs [le (lin [] (β ^ (2 + n))) (x 0), lt (x 0) (x 1),
    imp (conj (eq (x 2) (x 1)) (detF α β 2 7 3)) (stateF β (n - 1) 2 7 3),
    imp (conjs [eq (x 2) (x 1), detF α β 2 7 3, stateF β (n - 1) 2 7 3, detQF β (n - 1) 2 7 3 4 5])
      (patF β n (n - 1) 2 7 3 4 1 5 0),
    conjs ((List.range n).map fun q =>
      imp (conjs [lt (x 0) (x 2), le (x 2) (x 1), detF α β 2 7 3, detF α β 3 8 6,
          patF β n q 2 7 3 4 2 5 2])
        (conj (imp (eq (x 3) (x 0)) (initF β p q)) (imp (lt (x 0) (x 3)) (predF β p q))))]

end Build

/-! ## The matrix of `Φ_M` -/

/-- The matrix of `Φ_M`, with `Y₀, Yₛ, Y', C, D₁, D₂, C₂, A, A₂` read as `v 0, …, v 8`. -/
def PhiMatrix (α β : ℕ) (M : Machine) (v : Fin 9 → ℚ) : Prop :=
  let b : ℚ := β
  let last := M.halt
  let Y₀ := v 0; let Yₛ := v 1; let Y' := v 2; let C := v 3; let D₁ := v 4; let D₂ := v 5
  let C₂ := v 6; let A := v 7; let A₂ := v 8
  (b ^ (2 + M.R) ≤ Y₀ ∧ Y₀ < Yₛ) ∧
    (Y' = Yₛ ∧ Det α β Y' A C → State β M Y₀ last Y' A C) ∧
    (Y' = Yₛ ∧ Det α β Y' A C ∧ State β M Y₀ last Y' A C ∧ DetQ β M Y₀ last Y' A C D₁ D₂ →
      Pat β M Y₀ last Y' A C (D₁ / b) (D₂ / b ^ 2)) ∧
    ∀ q : Fin M.R,
      (Y₀ < Y' ∧ Y' ≤ Yₛ ∧ Det α β Y' A C ∧ Det α β C A₂ C₂ ∧ Pat β M Y₀ q Y' A C D₁ D₂ →
        (C = Y₀ → Init β M Y₀ q D₁ D₂) ∧ (C > Y₀ → Pred β M Y₀ q C A₂ C₂ D₁ D₂))

end PresburgerPowers
