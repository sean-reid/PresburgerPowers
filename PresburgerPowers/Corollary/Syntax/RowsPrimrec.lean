import PresburgerPowers.Corollary.Syntax.PiecesPrimrec

namespace PresburgerPowers.Build

section rows_helpers

variable {α : Type} [Primcodable α]

private theorem rp_neg {φ : α → Formula} (h : Primrec φ) :
    Primrec fun a => neg (φ a) :=
  Primrec.list_append.comp h (Primrec.const ([Sum.inr true] : Formula))

private theorem rp_conj {φ ψ : α → Formula} (h1 : Primrec φ) (h2 : Primrec ψ) :
    Primrec fun a => conj (φ a) (ψ a) :=
  Primrec.list_append.comp (Primrec.list_append.comp h1 h2)
    (Primrec.const ([Sum.inr false] : Formula))

private theorem rp_disj {φ ψ : α → Formula} (h1 : Primrec φ) (h2 : Primrec ψ) :
    Primrec fun a => disj (φ a) (ψ a) :=
  rp_neg (rp_conj (rp_neg h1) (rp_neg h2))

/-- `eq (lin [(4, β^(k+n))] 0) (x 0)` is primitive recursive in `n`. -/
private theorem rp_eq_n (β k : ℕ) : Primrec fun n : ℕ =>
    eq (lin [(4, β ^ (k + n))] 0) (x 0) := by
  have hp : Primrec fun n : ℕ => β ^ (k + n) :=
    nat_pow_primrec.comp (Primrec.const β)
      (Primrec.nat_add.comp (Primrec.const k) Primrec.id)
  have hL : Primrec fun n : ℕ => lin [(4, β ^ (k + n))] 0 :=
    lin_primrec.comp (Primrec.list_cons.comp (Primrec.pair (Primrec.const 4) hp)
      (Primrec.const ([] : List (ℕ × ℕ)))) (Primrec.const 0)
  exact (Primrec.list_cons.comp
    (Primrec.sumInl.comp (Primrec.pair (Primrec.const false)
      (Primrec.pair hL (Primrec.const (x 0)))))
    (Primrec.const ([] : Formula))).of_eq fun n => rfl

/-- The `pat` builder at fixed parameters, as a function of `(n, q')`. -/
private theorem rp_pat (β e f : ℕ) : Primrec₂ fun n q => patF β n q 3 8 6 4 e 5 f :=
  (pieces_primrec β).2.2 3 8 6 4 e 5 f

end rows_helpers

/-- `Program.R` is primitive recursive. -/
private theorem rp_R : Primrec fun p : Program => p.R := by
  have hL : Primrec fun p : Program => p.length + 1 :=
    Primrec.nat_add.comp (Primrec.list_length) (Primrec.const 1)
  have hc : PrimrecPred fun p : Program => 2 ≤ p.length + 1 :=
    Primrec.nat_le.comp (Primrec.const 2) hL
  exact (Primrec.ite hc hL (Primrec.const 2)).of_eq fun p => by
    unfold Program.R
    rw [max_def]

/-- `rowF` is primitive recursive in its four arguments. -/
private theorem rp_rowF (β : ℕ) :
    Primrec (fun x : ℕ × ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) => rowF β x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  -- projections of the argument `(n, q', q, (k, i, r, r'))`
  have hn : Primrec fun x : ℕ × ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) => x.1 := Primrec.fst
  have hq' : Primrec fun x : ℕ × ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) => x.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hq : Primrec fun x : ℕ × ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) => x.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hk : Primrec fun x : ℕ × ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) => x.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hi : Primrec fun x : ℕ × ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) => x.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hr : Primrec fun x : ℕ × ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) => x.2.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.snd))))
  have hr' : Primrec fun x : ℕ × ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) => x.2.2.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.snd))))
  -- the atoms of the instruction tests
  have c0 : PrimrecPred fun x : ℕ × ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) => x.2.2.2.1 = 0 :=
    (Primrec.eq (α := ℕ)).comp hk (Primrec.const 0)
  have ci : PrimrecPred fun x : ℕ × ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) => x.2.2.2.2.1 % 2 = 0 :=
    (Primrec.eq (α := ℕ)).comp (Primrec.nat_mod.comp hi (Primrec.const 2)) (Primrec.const 0)
  have cr : PrimrecPred fun x : ℕ × ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) =>
      x.2.2.2.2.2.1 % x.1 = x.2.2.1 :=
    (Primrec.eq (α := ℕ)).comp (Primrec.nat_mod.comp hr hn) hq
  have cr' : PrimrecPred fun x : ℕ × ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) =>
      x.2.2.2.2.2.2 % x.1 = x.2.2.1 :=
    (Primrec.eq (α := ℕ)).comp (Primrec.nat_mod.comp hr' hn) hq
  -- the pattern builders at the arguments `(n, q')`
  have hpat : ∀ e f : ℕ, Primrec fun x : ℕ × ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) =>
      patF β x.1 x.2.1 3 8 6 4 e 5 f := fun e f => (rp_pat β e f).comp hn hq'
  have hbot : Primrec fun _ : ℕ × ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) => bot := Primrec.const _
  have hneq4 : Primrec fun x : ℕ × ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) =>
      eq (lin [(4, β ^ (4 + x.1))] 0) (PresburgerPowers.Build.x 0) :=
    (rp_eq_n β (4)).comp hn
  have heq5 : Primrec fun _ : ℕ × ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) =>
      eq (lin [(5, β)] 0) (PresburgerPowers.Build.x 4) := Primrec.const _
  have zeroBr := Primrec.ite cr (Primrec.ite ci (hpat 3 3) (hpat 2 3)) hbot
  have i0Br := rp_disj (Primrec.ite cr (rp_conj hneq4 (hpat 2 2)) hbot)
    (Primrec.ite cr' (hpat 1 1) hbot)
  have i1Br := rp_disj (Primrec.ite cr (rp_conj heq5 (hpat 2 2)) hbot)
    (Primrec.ite cr' (hpat 2 1) hbot)
  exact (Primrec.ite c0 zeroBr (Primrec.ite ci i0Br i1Br)).of_eq fun x => rfl

/-- `predF` is primitive recursive. -/
private theorem rp_predF (β : ℕ) : Primrec₂ (predF β) := by
  have hf : Primrec fun a : Program × ℕ => List.range (a.1.R - 1) :=
    Primrec.list_range.comp (Primrec.nat_sub.comp (rp_R.comp Primrec.fst) (Primrec.const 1))
  have hrow : Primrec fun p : (Program × ℕ) × (ℕ × Formula) =>
      rowF β p.1.1.R p.2.1 p.1.2 (p.1.1.getD p.2.1 (0, 0, 0, 0)) :=
    (rp_rowF β).comp ((rp_R.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.fst.comp Primrec.snd).pair ((Primrec.snd.comp Primrec.fst).pair
      ((Primrec.list_getD ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ))).comp
        (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp Primrec.snd)))))
  have hh : Primrec₂ fun (a : Program × ℕ) (bs : ℕ × Formula) =>
      disj (rowF β a.1.R bs.1 a.2 (a.1.getD bs.1 (0, 0, 0, 0))) bs.2 :=
    rp_disj hrow (Primrec.snd.comp Primrec.snd)
  have key := Primrec.list_foldr hf (Primrec.const bot) hh
  exact key.of_eq fun a => by
    simp only [predF, disjs, List.foldr_map]

/-- `initF` is primitive recursive. -/
private theorem rp_initF (β : ℕ) : Primrec₂ (initF β) := by
  have insP : Primrec fun a : Program × ℕ => a.1.getD 0 (0, 0, 0, 0) :=
    (Primrec.list_getD ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ))).comp Primrec.fst (Primrec.const 0)
  have hk : Primrec fun a : Program × ℕ => (a.1.getD 0 (0, 0, 0, 0)).1 :=
    Primrec.fst.comp insP
  have hi : Primrec fun a : Program × ℕ => (a.1.getD 0 (0, 0, 0, 0)).2.1 :=
    Primrec.fst.comp (Primrec.snd.comp insP)
  have hr : Primrec fun a : Program × ℕ => (a.1.getD 0 (0, 0, 0, 0)).2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp insP))
  have hR : Primrec fun a : Program × ℕ => a.1.R := rp_R.comp Primrec.fst
  have hq : Primrec fun a : Program × ℕ => a.2 := Primrec.snd
  have cr : PrimrecPred fun a : Program × ℕ =>
      (a.1.getD 0 (0, 0, 0, 0)).2.2.1 % a.1.R = a.2 :=
    (Primrec.eq (α := ℕ)).comp (Primrec.nat_mod.comp hr hR) hq
  have c0 : PrimrecPred fun a : Program × ℕ => (a.1.getD 0 (0, 0, 0, 0)).1 = 0 :=
    (Primrec.eq (α := ℕ)).comp hk (Primrec.const 0)
  have ce : PrimrecPred fun a : Program × ℕ => (a.1.getD 0 (0, 0, 0, 0)).2.1 % 2 = 0 :=
    (Primrec.eq (α := ℕ)).comp (Primrec.nat_mod.comp hi (Primrec.const 2)) (Primrec.const 0)
  have hE5 : Primrec fun a : Program × ℕ => eq (lin [(4, β ^ (5 + a.1.R))] 0)
      (PresburgerPowers.Build.x 0) := (rp_eq_n β 5).comp hR
  have hE4 : Primrec fun a : Program × ℕ => eq (lin [(4, β ^ (4 + a.1.R))] 0)
      (PresburgerPowers.Build.x 0) := (rp_eq_n β 4).comp hR
  have hF1 : Primrec fun _ : Program × ℕ => eq (lin [(5, β)] 0) (PresburgerPowers.Build.x 4) :=
    Primrec.const _
  have hF2 : Primrec fun _ : Program × ℕ => eq (lin [(5, β ^ 2)] 0) (PresburgerPowers.Build.x 4) :=
    Primrec.const _
  have zeroEven := rp_conj hE5 hF1
  have zeroOdd := rp_conj hE4 hF2
  have nonzero := rp_conj hE4 hF1
  exact (Primrec.ite cr (Primrec.ite c0 (Primrec.ite ce zeroEven zeroOdd) nonzero)
    (Primrec.const bot)).of_eq fun a => rfl

/-- `rowF`, `predF` and `initF` are primitive recursive. -/
theorem rows_primrec (β : ℕ) :
    Primrec (fun x : ℕ × ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) => rowF β x.1 x.2.1 x.2.2.1 x.2.2.2) ∧
    Primrec₂ (predF β) ∧ Primrec₂ (initF β) :=
  ⟨rp_rowF β, rp_predF β, rp_initF β⟩

end PresburgerPowers.Build
