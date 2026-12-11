import PresburgerPowers.Corollary.Syntax.Atoms
import PresburgerPowers.Corollary.Syntax.Connectives

namespace PresburgerPowers.Build

private theorem denotes_congr' {v : Fin 9 → ℤ} {φ : Formula} {P Q : Prop}
    (h : Denotes v φ P) (hPQ : P ↔ Q) : Denotes v φ Q := by
  unfold Denotes at *
  intro st
  obtain ⟨P', h1, h2⟩ := h st
  exact ⟨P', h1, h2.trans hPQ⟩

private theorem den_conj' {v : Fin 9 → ℤ} {φ ψ : Formula} {P Q : Prop}
    (hφ : Denotes v φ P) (hψ : Denotes v ψ Q) : Denotes v (conj φ ψ) (P ∧ Q) :=
  ((connectives v).2.1 φ ψ P Q hφ hψ).1

private theorem den_conj_top {v : Fin 9 → ℤ} {φ : Formula} {P : Prop}
    (hφ : Denotes v φ P) : Denotes v (conj φ top) P :=
  denotes_congr' (den_conj' hφ (atoms v).2.2.2.2.1) (by simp)

private theorem den_le' (v : Fin 9 → ℤ) (s t : Lin) {Q : Prop}
    (h : ((Lin.eval v s : ℤ) : ℚ) ≤ ((Lin.eval v t : ℤ) : ℚ) ↔ Q) : Denotes v (le s t) Q :=
  denotes_congr' ((atoms v).2.2.2.1 s t) (by rw [← h, Int.cast_le])

private theorem den_lt' (v : Fin 9 → ℤ) (s t : Lin) {Q : Prop}
    (h : ((Lin.eval v s : ℤ) : ℚ) < ((Lin.eval v t : ℤ) : ℚ) ↔ Q) : Denotes v (lt s t) Q :=
  denotes_congr' ((atoms v).2.1 s t) (by rw [← h, Int.cast_lt])

private theorem cast_list_sum (v : Fin 9 → ℤ) (l : List (ℕ × ℕ)) :
    (((l.map fun p => (p.2 : ℤ) * if h : p.1 < 9 then v ⟨p.1, h⟩ else 0).sum : ℤ) : ℚ) =
      (l.map fun p => (p.2 : ℚ) * if h : p.1 < 9 then ((v ⟨p.1, h⟩ : ℤ) : ℚ) else 0).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]
    congr 1
    by_cases h : p.1 < 9 <;> simp [h]

private theorem lt_scale {sL sR oL oR D : ℚ} (hD : 0 < D) (h : sR - sL = D * (oR - oL)) :
    sL < sR ↔ oL < oR := by
  constructor
  · intro h1
    by_contra hc
    have hc' := not_lt.1 hc
    nlinarith
  · intro h1
    have := mul_pos hD (sub_pos.2 h1)
    linarith

private theorem le_scale {sL sR oL oR D : ℚ} (hD : 0 < D) (h : sR - sL = D * (oR - oL)) :
    sL ≤ sR ↔ oL ≤ oR := by
  constructor
  · intro h1
    by_contra hc
    have := mul_pos hD (sub_pos.2 (not_le.1 hc))
    nlinarith
  · intro h1
    have := mul_nonneg hD.le (sub_nonneg.2 h1)
    linarith

/-- The value of `lin` in `ℚ`. -/
private theorem lin_cast (v : Fin 9 → ℤ) (l : List (ℕ × ℕ)) (c : ℕ) :
    ((Lin.eval v (lin l c) : ℤ) : ℚ) = (c : ℚ) +
      (l.map fun p => (p.2 : ℚ) * if h : p.1 < 9 then ((v ⟨p.1, h⟩ : ℤ) : ℚ) else 0).sum := by
  rw [(atoms v).1 l c, Int.cast_add, Int.cast_natCast, cast_list_sum]

/-- `Pat_q` with denominators cleared, for `X₁ = x_i β^e / β²` and `X₂ = x_j β^f / β²`. -/
theorem pat_denotes (β : ℕ) (hβ : 0 < β) (M : Machine) (q : Fin M.R) (v : Fin 9 → ℤ)
    (y a c i j : Fin 9) (e f : ℕ) :
    let w : Fin 9 → ℚ := fun k => (v k : ℚ)
    Denotes v (patF β M.R q.val y.val a.val c.val i.val e j.val f)
      (Pat β M (w 0) q (w y) (w a) (w c) (w i * (β : ℚ) ^ e / (β : ℚ) ^ 2)
        (w j * (β : ℚ) ^ f / (β : ℚ) ^ 2)) := by
  have hb : (0 : ℚ) < β := by exact_mod_cast hβ
  have hb0 : (β : ℚ) ≠ 0 := hb.ne'
  dsimp only
  unfold patF Pat rq S
  dsimp only
  unfold conjs
  simp only [List.foldr_cons, List.foldr_nil]
  refine den_conj' (den_le' v _ _ ?_) (den_conj' (den_lt' v _ _ ?_)
    (den_conj' (den_lt' v _ _ ?_) (den_conj' (den_le' v _ _ ?_)
      (den_conj' (den_le' v _ _ ?_) (den_conj_top (den_lt' v _ _ ?_))))))
  all_goals simp only [x, lin_cast]
  all_goals simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.cast_zero, zero_add, add_zero, Fin.is_lt, dite_true, Nat.ofNat_pos, Fin.eta, Fin.zero_eta,
    one_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_one]
  · refine lt_scale (D := (β : ℚ) ^ (3 + (q : ℕ))) (pow_pos hb _) ?_
    field_simp
    ring
  · refine le_scale (D := (β : ℚ) ^ 2) (pow_pos hb _) ?_
    field_simp
    ring
  · refine le_scale (D := (β : ℚ) ^ 2 * (β : ℚ) ^ (3 + (q : ℕ)))
      (mul_pos (pow_pos hb _) (pow_pos hb _)) ?_
    field_simp
    ring
  · refine lt_scale (D := (β : ℚ) ^ 2 * (β : ℚ) ^ (3 + (q : ℕ)))
      (mul_pos (pow_pos hb _) (pow_pos hb _)) ?_
    field_simp
    ring

end PresburgerPowers.Build
