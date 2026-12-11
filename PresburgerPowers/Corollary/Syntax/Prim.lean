import PresburgerPowers.Builders

/-! Primitive recursion of powers and of `lin`. -/

namespace PresburgerPowers.Build

theorem nat_pow_primrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  have := Primrec.nat_iterate (f := fun x : ℕ × ℕ => x.2) (g := fun _ => 1)
    (h := fun x (k : ℕ) => k * x.1) Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).to₂
  refine this.of_eq fun ⟨a, b⟩ => ?_
  simp only
  induction b with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ]

theorem lin_primrec : Primrec₂ lin := by
  have hc : Primrec (fun x : List (ℕ × ℕ) × ℕ => ((fun j : Fin 9 =>
      x.1.foldr (fun p s => if p.1 = j.val then p.2 + s else s) 0) : Fin 9 → ℕ)) := by
    refine Primrec.fin_curry.2 ?_
    show Primrec fun a : (List (ℕ × ℕ) × ℕ) × Fin 9 =>
      a.1.1.foldr (fun p s => if p.1 = a.2.val then p.2 + s else s) 0
    refine Primrec.list_foldr (f := fun a : (List (ℕ × ℕ) × ℕ) × Fin 9 => a.1.1) (g := fun _ => 0)
      (h := fun a (b : (ℕ × ℕ) × ℕ) => if b.1.1 = a.2.val then b.1.2 + b.2 else b.2)
      (Primrec.fst.comp Primrec.fst) (Primrec.const 0) ?_
    refine Primrec.ite (c := fun x : ((List (ℕ × ℕ) × ℕ) × Fin 9) × (ℕ × ℕ) × ℕ => x.2.1.1 = x.1.2.val) ?_ ?_ ?_
    · exact (Primrec.eq (α := ℕ)).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fin_val.comp (Primrec.snd.comp Primrec.fst))
    · exact Primrec.nat_add.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)
    · exact Primrec.snd.comp Primrec.snd
  exact (Primrec.pair hc Primrec.snd).of_eq fun x => rfl

end PresburgerPowers.Build
