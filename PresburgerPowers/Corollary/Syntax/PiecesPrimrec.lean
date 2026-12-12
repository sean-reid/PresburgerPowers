import PresburgerPowers.Corollary.Syntax.Prim

namespace PresburgerPowers.Build

section pieces

variable {α : Type} [Primcodable α]

private theorem pr_pow_const (β : ℕ) {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a => β ^ f a :=
  nat_pow_primrec.comp (Primrec.const β) hf

private theorem pr_mul_const (k : ℕ) {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a => k * f a :=
  Primrec.nat_mul.comp (Primrec.const k) hf

private theorem pr_mul_by (k : ℕ) {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a => f a * k :=
  Primrec.nat_mul.comp hf (Primrec.const k)

private theorem pr_add_const (k : ℕ) {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a => k + f a :=
  Primrec.nat_add.comp (Primrec.const k) hf

private theorem pr_mul {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a * g a :=
  Primrec.nat_mul.comp hf hg

private theorem pr_add {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a + g a :=
  Primrec.nat_add.comp hf hg

private theorem pr_pair_nat (k : ℕ) {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a => (k, f a) :=
  Primrec.pair (Primrec.const k) hf

private theorem pr_cons {p : α → ℕ × ℕ} {l : α → List (ℕ × ℕ)} (hp : Primrec p)
    (hl : Primrec l) : Primrec fun a => p a :: l a :=
  Primrec.list_cons.comp hp hl

private theorem pr_nil : Primrec fun _ : α => ([] : List (ℕ × ℕ)) :=
  Primrec.const _

private theorem pr_lin {L : α → List (ℕ × ℕ)} {c : α → ℕ} (hL : Primrec L) (hc : Primrec c) :
    Primrec fun a => lin (L a) (c a) :=
  lin_primrec.comp hL hc

private theorem pr_lt {f g : α → Lin} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => lt (f a) (g a) :=
  Primrec.list_cons.comp
    (Primrec.sumInl.comp (Primrec.pair (Primrec.const true) (Primrec.pair hf hg)))
    (Primrec.const ([] : Formula))

private theorem pr_neg {φ : α → Formula} (h : Primrec φ) :
    Primrec fun a => neg (φ a) :=
  Primrec.list_append.comp h (Primrec.const ([Sum.inr true] : Formula))

private theorem pr_conj {φ ψ : α → Formula} (h1 : Primrec φ) (h2 : Primrec ψ) :
    Primrec fun a => conj (φ a) (ψ a) :=
  Primrec.list_append.comp (Primrec.list_append.comp h1 h2)
    (Primrec.const ([Sum.inr false] : Formula))

private theorem pr_le {f g : α → Lin} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => le (f a) (g a) :=
  pr_neg (pr_lt hg hf)

/-- `state_q` is primitive recursive in `q`. -/
private theorem pr_stateF (β y a c : ℕ) : Primrec fun q : ℕ => stateF β q y a c := by
  have hB : Primrec fun q : ℕ => β ^ (3 + q) :=
    pr_pow_const β (pr_add_const 3 (Primrec.id : Primrec fun q : ℕ => q))
  have hL1 : Primrec fun q : ℕ =>
      lin [((0 : ℕ), (1 : ℕ)), (y, β ^ (3 + q)), (c, β ^ (3 + q))] 0 :=
    pr_lin (pr_cons (Primrec.const ((0 : ℕ), (1 : ℕ)))
      (pr_cons (pr_pair_nat y hB) (pr_cons (pr_pair_nat c hB) pr_nil))) (Primrec.const 0)
  have hA : Primrec fun q : ℕ => lin [(a, β ^ (3 + q))] 0 :=
    pr_lin (pr_cons (pr_pair_nat a hB) pr_nil) (Primrec.const 0)
  have hC : Primrec fun q : ℕ =>
      lin [((0 : ℕ), (2 : ℕ)), (y, β ^ (3 + q)), (c, β ^ (3 + q))] 0 :=
    pr_lin (pr_cons (Primrec.const ((0 : ℕ), (2 : ℕ)))
      (pr_cons (pr_pair_nat y hB) (pr_cons (pr_pair_nat c hB) pr_nil))) (Primrec.const 0)
  exact (pr_conj (pr_le hL1 hA) (pr_conj (pr_lt hA hC) (Primrec.const top))).of_eq
    fun q => rfl

/-- `det_q` is primitive recursive in `q`. -/
private theorem pr_detQF (β y a c d e : ℕ) : Primrec fun q : ℕ => detQF β q y a c d e := by
  have hB : Primrec fun q : ℕ => β ^ (3 + q) :=
    pr_pow_const β (pr_add_const 3 (Primrec.id : Primrec fun q : ℕ => q))
  have h1 : Primrec fun q : ℕ => lin [(a, β ^ (3 + q))] 0 :=
    pr_lin (pr_cons (pr_pair_nat a hB) pr_nil) (Primrec.const 0)
  have h2 : Primrec fun q : ℕ =>
      lin [(d, β ^ (3 + q)), (y, β ^ (3 + q)), (c, β ^ (3 + q)), ((0 : ℕ), (1 : ℕ))] 0 :=
    pr_lin (pr_cons (pr_pair_nat d hB) (pr_cons (pr_pair_nat y hB)
      (pr_cons (pr_pair_nat c hB) (pr_cons (Primrec.const ((0 : ℕ), (1 : ℕ))) pr_nil))))
      (Primrec.const 0)
  have h3 : Primrec fun q : ℕ => lin [(a, β * β ^ (3 + q))] (β ^ (3 + q)) :=
    pr_lin (pr_cons (pr_pair_nat a (pr_mul_const β hB) ) pr_nil) hB
  have h4 : Primrec fun q : ℕ =>
      lin [(d, β ^ (3 + q)), (y, β * β ^ (3 + q)), (c, β * β ^ (3 + q)), ((0 : ℕ), β)] 0 :=
    pr_lin (pr_cons (pr_pair_nat d hB) (pr_cons (pr_pair_nat y (pr_mul_const β hB))
      (pr_cons (pr_pair_nat c (pr_mul_const β hB)) (pr_cons (Primrec.const ((0 : ℕ), β)) pr_nil))))
      (Primrec.const 0)
  have h5 : Primrec fun q : ℕ => lin [(e, β ^ (3 + q)), (y, β * β ^ (3 + q)),
      (c, β * β ^ (3 + q)), ((0 : ℕ), β), (d, β ^ (3 + q))] 0 :=
    pr_lin (pr_cons (pr_pair_nat e hB) (pr_cons (pr_pair_nat y (pr_mul_const β hB))
      (pr_cons (pr_pair_nat c (pr_mul_const β hB)) (pr_cons (Primrec.const ((0 : ℕ), β))
      (pr_cons (pr_pair_nat d hB) pr_nil)))))
      (Primrec.const 0)
  have h6 : Primrec fun q : ℕ => lin [(a, β * β ^ (3 + q))] (β ^ (3 + q)) :=
    pr_lin (pr_cons (pr_pair_nat a (pr_mul_const β hB)) pr_nil) hB
  have h7 : Primrec fun q : ℕ => lin [(e, β ^ (3 + q)), (y, β * β * β ^ (3 + q)),
      (c, β * β * β ^ (3 + q)), ((0 : ℕ), β * β), (d, β * β ^ (3 + q))] 0 :=
    pr_lin (pr_cons (pr_pair_nat e hB) (pr_cons (pr_pair_nat y (pr_mul_const (β * β) hB))
      (pr_cons (pr_pair_nat c (pr_mul_const (β * β) hB))
      (pr_cons (Primrec.const ((0 : ℕ), β * β))
      (pr_cons (pr_pair_nat d (pr_mul_const β hB)) pr_nil)))))
      (Primrec.const 0)
  have h8 : Primrec fun q : ℕ => lin [(a, β * β * β ^ (3 + q))] (β * β ^ (3 + q) + β ^ (3 + q)) :=
    pr_lin (pr_cons (pr_pair_nat a (pr_mul_const (β * β) hB)) pr_nil)
      (pr_add (pr_mul_const β hB) hB)
  exact (pr_conj (pr_lt h1 h2) (pr_conj (pr_le h4 h3) (pr_conj (pr_lt h6 h5)
    (pr_conj (pr_le h7 h8) (Primrec.const top))))).of_eq fun q => rfl

/-- `Pat_q` is primitive recursive in `(n, q)`. -/
private theorem pr_patF (β y a c i e j f : ℕ) :
    Primrec fun p : ℕ × ℕ => patF β p.1 p.2 y a c i e j f := by
  have hN : Primrec fun p : ℕ × ℕ => β ^ (3 + p.1) :=
    pr_pow_const β (pr_add_const 3 (Primrec.fst : Primrec fun p : ℕ × ℕ => p.1))
  have hB : Primrec fun p : ℕ × ℕ => β ^ (3 + p.2) :=
    pr_pow_const β (pr_add_const 3 (Primrec.snd : Primrec fun p : ℕ × ℕ => p.2))
  have hNB : Primrec fun p : ℕ × ℕ => β ^ (3 + p.1) * β ^ (3 + p.2) := pr_mul hN hB
  have hA : Primrec fun p : ℕ × ℕ => lin [(a, β ^ (3 + p.1) * β ^ (3 + p.2))] 0 :=
    pr_lin (pr_cons (pr_pair_nat a hNB) pr_nil) (Primrec.const 0)
  have hC : Primrec fun p : ℕ × ℕ => lin [((0 : ℕ), β ^ (3 + p.2)), ((0 : ℕ), β ^ (3 + p.1)),
      (y, β ^ (3 + p.1) * β ^ (3 + p.2)), (c, β ^ (3 + p.1) * β ^ (3 + p.2))] 0 :=
    pr_lin (pr_cons (pr_pair_nat 0 hB) (pr_cons (pr_pair_nat 0 hN)
      (pr_cons (pr_pair_nat y hNB) (pr_cons (pr_pair_nat c hNB) pr_nil))))
      (Primrec.const 0)
  have hX : Primrec fun p : ℕ × ℕ => lin [(i, β ^ (3 + p.2) * β ^ e),
      (j, β ^ (3 + p.2) * β ^ f), (y, β ^ 2 * β ^ (3 + p.2)), (c, β ^ 2 * β ^ (3 + p.2)),
      ((0 : ℕ), β ^ 2)] 0 :=
    pr_lin (pr_cons (pr_pair_nat i (pr_mul_by (β ^ e) hB))
      (pr_cons (pr_pair_nat j (pr_mul_by (β ^ f) hB))
      (pr_cons (pr_pair_nat y (pr_mul_const (β ^ 2) hB))
      (pr_cons (pr_pair_nat c (pr_mul_const (β ^ 2) hB))
      (pr_cons (Primrec.const ((0 : ℕ), β ^ 2)) pr_nil)))))
      (Primrec.const 0)
  have hY : Primrec fun p : ℕ × ℕ => lin [(a, β ^ 2 * β ^ (3 + p.2))] 0 :=
    pr_lin (pr_cons (pr_pair_nat a (pr_mul_const (β ^ 2) hB)) pr_nil) (Primrec.const 0)
  have hZ : Primrec fun p : ℕ × ℕ => lin [(a, β ^ 3 * β ^ (3 + p.2))] 0 :=
    pr_lin (pr_cons (pr_pair_nat a (pr_mul_const (β ^ 3) hB)) pr_nil) (Primrec.const 0)
  have hW : Primrec fun p : ℕ × ℕ => lin [(j, β ^ (3 + p.2) * β ^ f),
      (i, β ^ (3 + p.2) * β ^ (e + 1)), (j, β ^ (3 + p.2) * β ^ (f + 1)),
      (y, β ^ 3 * β ^ (3 + p.2)), (c, β ^ 3 * β ^ (3 + p.2)), ((0 : ℕ), β ^ 3)] 0 :=
    pr_lin (pr_cons (pr_pair_nat j (pr_mul_by (β ^ f) hB))
      (pr_cons (pr_pair_nat i (pr_mul_by (β ^ (e + 1)) hB))
      (pr_cons (pr_pair_nat j (pr_mul_by (β ^ (f + 1)) hB))
      (pr_cons (pr_pair_nat y (pr_mul_const (β ^ 3) hB))
      (pr_cons (pr_pair_nat c (pr_mul_const (β ^ 3) hB))
      (pr_cons (Primrec.const ((0 : ℕ), β ^ 3)) pr_nil))))))
      (Primrec.const 0)
  exact (pr_conj (Primrec.const (le (x 0) (x c)))
    (pr_conj (Primrec.const (lt (x c) (x y)))
    (pr_conj (pr_lt hA hC)
    (pr_conj (Primrec.const (le (lin [(j, β ^ (f + 1))] 0) (lin [(i, β ^ e)] 0)))
    (pr_conj (pr_le hX hY)
    (pr_conj (pr_lt hZ hW) (Primrec.const top))))))).of_eq fun p => rfl

end pieces

/-- The pieces that depend on a state, or on the number of states, are primitive recursive in
them. -/
theorem pieces_primrec (β : ℕ) :
    (∀ y a c, Primrec fun q => stateF β q y a c) ∧
    (∀ y a c d e, Primrec fun q => detQF β q y a c d e) ∧
    (∀ y a c i e j f, Primrec₂ fun n q => patF β n q y a c i e j f) :=
  ⟨fun y a c => pr_stateF β y a c, fun y a c d e => pr_detQF β y a c d e,
    fun y a c i e j f => pr_patF β y a c i e j f⟩

end PresburgerPowers.Build
