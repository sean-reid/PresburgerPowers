import PresburgerPowers.Corollary.Syntax.RowsPrimrec

namespace PresburgerPowers.Build

/-- `Program.R` is primitive recursive. -/
private theorem mx_R : Primrec fun p : Program => p.R := by
  have hL : Primrec fun p : Program => p.length + 1 :=
    Primrec.nat_add.comp (Primrec.list_length) (Primrec.const 1)
  have hc : PrimrecPred fun p : Program => 2 ≤ p.length + 1 :=
    Primrec.nat_le.comp (Primrec.const 2) hL
  exact (Primrec.ite hc hL (Primrec.const 2)).of_eq fun p => by
    unfold Program.R
    rw [max_def]

section matrix_helpers

variable {γ : Type} [Primcodable γ]

private theorem mx_neg {φ : γ → Formula} (h : Primrec φ) :
    Primrec fun a => neg (φ a) :=
  Primrec.list_append.comp h (Primrec.const ([Sum.inr true] : Formula))

private theorem mx_conj {φ ψ : γ → Formula} (h1 : Primrec φ) (h2 : Primrec ψ) :
    Primrec fun a => conj (φ a) (ψ a) :=
  Primrec.list_append.comp (Primrec.list_append.comp h1 h2)
    (Primrec.const ([Sum.inr false] : Formula))

private theorem mx_imp {φ ψ : γ → Formula} (h1 : Primrec φ) (h2 : Primrec ψ) :
    Primrec fun a => imp (φ a) (ψ a) :=
  mx_neg (mx_conj h1 (mx_neg h2))

private theorem mx_lt {f g : γ → Lin} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => lt (f a) (g a) :=
  Primrec.list_cons.comp
    (Primrec.sumInl.comp (Primrec.pair (Primrec.const true) (Primrec.pair hf hg)))
    (Primrec.const ([] : Formula))

private theorem mx_le {f g : γ → Lin} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => le (f a) (g a) :=
  mx_neg (mx_lt hg hf)

private theorem mx_cons {φ : γ → Formula} {l : γ → List Formula} (h1 : Primrec φ)
    (h2 : Primrec l) : Primrec fun a => φ a :: l a :=
  Primrec.list_cons.comp h1 h2

private theorem mx_nil : Primrec fun _ : γ => ([] : List Formula) := Primrec.const _

private theorem mx_conjs {φ : γ → List Formula} (h : Primrec φ) :
    Primrec fun a => conjs (φ a) := by
  have hh : Primrec fun q : γ × (Formula × Formula) => conj q.2.1 q.2.2 :=
    Primrec.list_append.comp (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)) (Primrec.const ([Sum.inr false] : Formula))
  exact (Primrec.list_foldr (h := fun _ (x : Formula × Formula) => conj x.1 x.2) h
    (Primrec.const top) hh).of_eq fun a => rfl

end matrix_helpers

/-- The first conjunct `Y₀ ≥ β^(2+R)`. -/
private theorem mx_A0 (β : ℕ) : Primrec fun p : Program => le (lin [] (β ^ (2 + p.R))) (x 0) :=
  mx_le (lin_primrec.comp (Primrec.const ([] : List (ℕ × ℕ)))
      (nat_pow_primrec.comp (Primrec.const β) (Primrec.nat_add.comp (Primrec.const 2) mx_R)))
    (Primrec.const (x 0))

/-- The state conjunct of the second line of `matrixF`. -/
private theorem mx_A2 (α β : ℕ) :
    Primrec fun p : Program =>
      imp (conj (eq (x 2) (x 1)) (detF α β 2 7 3)) (stateF β (p.R - 1) 2 7 3) :=
  mx_imp (Primrec.const (conj (eq (x 2) (x 1)) (detF α β 2 7 3)))
    (Primrec.comp ((pieces_primrec β).1 2 7 3)
      (Primrec.nat_sub.comp mx_R (Primrec.const 1)))

/-- The pattern conjunct of the third line of `matrixF`. -/
private theorem mx_A3 (α β : ℕ) :
    Primrec fun p : Program =>
      imp (conjs [eq (x 2) (x 1), detF α β 2 7 3, stateF β (p.R - 1) 2 7 3,
        detQF β (p.R - 1) 2 7 3 4 5]) (patF β p.R (p.R - 1) 2 7 3 4 1 5 0) := by
  have hR1 : Primrec fun p : Program => p.R - 1 :=
    Primrec.nat_sub.comp mx_R (Primrec.const 1)
  have hS : Primrec fun p : Program => stateF β (p.R - 1) 2 7 3 :=
    Primrec.comp ((pieces_primrec β).1 2 7 3) hR1
  have hD : Primrec fun p : Program => detQF β (p.R - 1) 2 7 3 4 5 :=
    Primrec.comp ((pieces_primrec β).2.1 2 7 3 4 5) hR1
  have hP : Primrec fun p : Program => patF β p.R (p.R - 1) 2 7 3 4 1 5 0 :=
    ((pieces_primrec β).2.2 2 7 3 4 1 5 0).comp mx_R hR1
  have hL : Primrec fun p : Program => [eq (x 2) (x 1), detF α β 2 7 3,
      stateF β (p.R - 1) 2 7 3, detQF β (p.R - 1) 2 7 3 4 5] :=
    mx_cons (Primrec.const (eq (x 2) (x 1)))
      (mx_cons (Primrec.const (detF α β 2 7 3)) (mx_cons hS (mx_cons hD mx_nil)))
  exact mx_imp (mx_conjs hL) hP

/-- The body of the fourth line of `matrixF`, at a state `q`. -/
private theorem mx_A4_body (α β : ℕ) : Primrec₂ fun (p : Program) (q : ℕ) =>
    imp (conjs [lt (x 0) (x 2), le (x 2) (x 1), detF α β 2 7 3, detF α β 3 8 6,
        patF β p.R q 2 7 3 4 2 5 2])
      (conj (imp (eq (x 3) (x 0)) (initF β p q)) (imp (lt (x 0) (x 3)) (predF β p q))) := by
  have hR : Primrec fun z : Program × ℕ => z.1.R := mx_R.comp Primrec.fst
  have hq : Primrec fun z : Program × ℕ => z.2 := Primrec.snd
  have hPat : Primrec fun z : Program × ℕ => patF β z.1.R z.2 2 7 3 4 2 5 2 :=
    ((pieces_primrec β).2.2 2 7 3 4 2 5 2).comp hR hq
  have hL : Primrec fun z : Program × ℕ => [lt (x 0) (x 2), le (x 2) (x 1),
      detF α β 2 7 3, detF α β 3 8 6, patF β z.1.R z.2 2 7 3 4 2 5 2] :=
    mx_cons (Primrec.const (lt (x 0) (x 2)))
      (mx_cons (Primrec.const (le (x 2) (x 1)))
      (mx_cons (Primrec.const (detF α β 2 7 3))
      (mx_cons (Primrec.const (detF α β 3 8 6)) (mx_cons hPat mx_nil))))
  have hI : Primrec fun z : Program × ℕ => initF β z.1 z.2 :=
    (rows_primrec β).2.2.comp Primrec.fst Primrec.snd
  have hP : Primrec fun z : Program × ℕ => predF β z.1 z.2 :=
    (rows_primrec β).2.1.comp Primrec.fst Primrec.snd
  exact mx_imp (mx_conjs hL)
    (mx_conj (mx_imp (Primrec.const (eq (x 3) (x 0))) hI)
      (mx_imp (Primrec.const (lt (x 0) (x 3))) hP))

/-- The fourth line of `matrixF`: the conjunction over the states `q < R`. -/
private theorem mx_A4 (α β : ℕ) :
    Primrec fun p : Program =>
      conjs ((List.range p.R).map fun q =>
        imp (conjs [lt (x 0) (x 2), le (x 2) (x 1), detF α β 2 7 3, detF α β 3 8 6,
            patF β p.R q 2 7 3 4 2 5 2])
          (conj (imp (eq (x 3) (x 0)) (initF β p q)) (imp (lt (x 0) (x 3)) (predF β p q)))) :=
  mx_conjs (Primrec.list_map (Primrec.list_range.comp mx_R) (mx_A4_body α β))

/-- The formula of a program is primitive recursive in the program. -/
theorem matrix_primrec (α β : ℕ) : Primrec (matrixF α β) := by
  have hL : Primrec fun p : Program =>
      [le (lin [] (β ^ (2 + p.R))) (x 0), lt (x 0) (x 1),
        imp (conj (eq (x 2) (x 1)) (detF α β 2 7 3)) (stateF β (p.R - 1) 2 7 3),
        imp (conjs [eq (x 2) (x 1), detF α β 2 7 3, stateF β (p.R - 1) 2 7 3,
          detQF β (p.R - 1) 2 7 3 4 5]) (patF β p.R (p.R - 1) 2 7 3 4 1 5 0),
        conjs ((List.range p.R).map fun q =>
          imp (conjs [lt (x 0) (x 2), le (x 2) (x 1), detF α β 2 7 3, detF α β 3 8 6,
              patF β p.R q 2 7 3 4 2 5 2])
            (conj (imp (eq (x 3) (x 0)) (initF β p q)) (imp (lt (x 0) (x 3)) (predF β p q))))] :=
    mx_cons (mx_A0 β)
      (mx_cons (Primrec.const (lt (x 0) (x 1)))
      (mx_cons (mx_A2 α β)
      (mx_cons (mx_A3 α β)
      (mx_cons (mx_A4 α β) mx_nil))))
  exact (mx_conjs hL).of_eq fun p => rfl

end PresburgerPowers.Build
