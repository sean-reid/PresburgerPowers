import PresburgerPowers.Corollary.Syntax.Atoms
import PresburgerPowers.Corollary.Syntax.Connectives

namespace PresburgerPowers.Build

private theorem denotes_congr' {v : Fin 9 → ℤ} {φ : Formula} {P Q : Prop}
    (h : Denotes v φ P) (hPQ : P ↔ Q) : Denotes v φ Q := by
  unfold Denotes at *
  intro st
  obtain ⟨P', h1, h2⟩ := h st
  exact ⟨P', h1, h2.trans hPQ⟩

private theorem den_lt {v : Fin 9 → ℤ} {s t : Lin} {P : Prop}
    (h : ((Lin.eval v s : ℤ) : ℚ) < ((Lin.eval v t : ℤ) : ℚ) ↔ P) : Denotes v (lt s t) P :=
  denotes_congr' ((atoms v).2.1 s t) ((Int.cast_lt (R := ℚ)).symm.trans h)

private theorem den_le {v : Fin 9 → ℤ} {s t : Lin} {P : Prop}
    (h : ((Lin.eval v s : ℤ) : ℚ) ≤ ((Lin.eval v t : ℤ) : ℚ) ↔ P) : Denotes v (le s t) P :=
  denotes_congr' ((atoms v).2.2.2.1 s t) ((Int.cast_le (R := ℚ)).symm.trans h)

private theorem den_conj' {v : Fin 9 → ℤ} {φ ψ : Formula} {P Q : Prop}
    (h1 : Denotes v φ P) (h2 : Denotes v ψ Q) : Denotes v (conj φ ψ) (P ∧ Q) :=
  ((connectives v).2.1 φ ψ P Q h1 h2).1

private theorem den_top' (v : Fin 9 → ℤ) : Denotes v top True := (atoms v).2.2.2.2.1

private theorem s_le (v : Fin 9 → ℤ) (B : ℕ) (hB : 0 < B) (y a c : Fin 9) :
    Denotes v (le (lin [(0, 1), (y.val, B), (c.val, B)] 0) (lin [(a.val, B)] 0))
      (((v 0 : ℤ) : ℚ) / (B : ℚ) ≤ ((v a : ℤ) : ℚ) - ((v y : ℤ) : ℚ) - ((v c : ℤ) : ℚ)) := by
  apply den_le
  have hB' : (0 : ℚ) < B := by exact_mod_cast hB
  have hZ : (B : ℚ) * (((v 0 : ℤ) : ℚ) / B) = ((v 0 : ℤ) : ℚ) := by field_simp
  simp [(atoms v).1, Fin.is_lt]
  constructor
  · intro h; apply (mul_le_mul_iff_of_pos_left hB').mp; linarith
  · intro h; have := (mul_le_mul_iff_of_pos_left hB').mpr h; linarith

private theorem s_lt (v : Fin 9 → ℤ) (B : ℕ) (hB : 0 < B) (y a c : Fin 9) :
    Denotes v (lt (lin [(a.val, B)] 0) (lin [(0, 2), (y.val, B), (c.val, B)] 0))
      (((v a : ℤ) : ℚ) - ((v y : ℤ) : ℚ) - ((v c : ℤ) : ℚ) < 2 * (((v 0 : ℤ) : ℚ) / (B : ℚ))) := by
  apply den_lt
  have hB' : (0 : ℚ) < B := by exact_mod_cast hB
  have hZ : (B : ℚ) * (((v 0 : ℤ) : ℚ) / B) = ((v 0 : ℤ) : ℚ) := by field_simp
  simp [(atoms v).1, Fin.is_lt]
  constructor
  · intro h; apply (mul_lt_mul_iff_of_pos_left hB').mp; linarith
  · intro h; have := (mul_lt_mul_iff_of_pos_left hB').mpr h; linarith

private theorem det_denote (α β : ℕ) (v : Fin 9 → ℤ) (y a c : Fin 9) :
    Denotes v (detF α β y.val a.val c.val)
      (Det α β ((v y : ℤ) : ℚ) ((v a : ℤ) : ℚ) ((v c : ℤ) : ℚ)) := by
  have h1 : Denotes v (lt (x y.val) (x a.val)) (((v y : ℤ) : ℚ) < ((v a : ℤ) : ℚ)) := by
    apply den_lt; simp [x, (atoms v).1, Fin.is_lt]
  have h2 : Denotes v (le (x a.val) (lin [(y.val, α)] 0))
      (((v a : ℤ) : ℚ) ≤ (α : ℚ) * ((v y : ℤ) : ℚ)) := by
    apply den_le; simp [x, (atoms v).1, Fin.is_lt]
  have h3 : Denotes v (le (lin [(c.val, 1), (y.val, 1)] 0) (x a.val))
      (((v c : ℤ) : ℚ) ≤ ((v a : ℤ) : ℚ) - ((v y : ℤ) : ℚ)) := by
    apply den_le; simp [x, (atoms v).1, Fin.is_lt, le_sub_iff_add_le]
  have h4 : Denotes v (lt (x a.val) (lin [(c.val, β), (y.val, 1)] 0))
      (((v a : ℤ) : ℚ) - ((v y : ℤ) : ℚ) < (β : ℚ) * ((v c : ℤ) : ℚ)) := by
    apply den_lt; simp [x, (atoms v).1, Fin.is_lt, sub_lt_iff_lt_add]
  have H := den_conj' h1 (den_conj' h2 (den_conj' h3 (den_conj' h4 (den_top' v))))
  exact denotes_congr' H (by simp only [Det, and_true])

private theorem state_denote (β : ℕ) (hβ : 0 < β) (q : ℕ) (v : Fin 9 → ℤ) (y a c : Fin 9) :
    Denotes v (stateF β q y.val a.val c.val)
      (((v 0 : ℤ) : ℚ) / (β : ℚ) ^ (3 + q) ≤ ((v a : ℤ) : ℚ) - ((v y : ℤ) : ℚ) - ((v c : ℤ) : ℚ) ∧
        ((v a : ℤ) : ℚ) - ((v y : ℤ) : ℚ) - ((v c : ℤ) : ℚ) < 2 * (((v 0 : ℤ) : ℚ) / (β : ℚ) ^ (3 + q))) := by
  have H := den_conj' (s_le v (β ^ (3 + q)) (pow_pos hβ _) y a c)
    (den_conj' (s_lt v (β ^ (3 + q)) (pow_pos hβ _) y a c) (den_top' v))
  exact denotes_congr' H (by push_cast; simp only [and_true])

private theorem q_lt1 (v : Fin 9 → ℤ) (B : ℕ) (hB : 0 < B) (y a c d : Fin 9) :
    Denotes v (lt (lin [(a.val, B)] 0) (lin [(d.val, B), (y.val, B), (c.val, B), (0, 1)] 0))
      (((v a : ℤ) : ℚ) - ((v y : ℤ) : ℚ) - ((v c : ℤ) : ℚ) - ((v 0 : ℤ) : ℚ) / (B : ℚ) < ((v d : ℤ) : ℚ)) := by
  apply den_lt
  have hB' : (0 : ℚ) < B := by exact_mod_cast hB
  have hZ : (B : ℚ) * (((v 0 : ℤ) : ℚ) / B) = ((v 0 : ℤ) : ℚ) := by field_simp
  simp [(atoms v).1, Fin.is_lt]
  constructor
  · intro h; apply (mul_lt_mul_iff_of_pos_left hB').mp; linarith
  · intro h; have := (mul_lt_mul_iff_of_pos_left hB').mpr h; linarith

private theorem q_le2 (v : Fin 9 → ℤ) (B β : ℕ) (hB : 0 < B) (y a c d : Fin 9) :
    Denotes v (le (lin [(d.val, B), (y.val, β * B), (c.val, β * B), (0, β)] 0) (lin [(a.val, β * B)] B))
      (((v d : ℤ) : ℚ) ≤ (β : ℚ) * (((v a : ℤ) : ℚ) - ((v y : ℤ) : ℚ) - ((v c : ℤ) : ℚ) - ((v 0 : ℤ) : ℚ) / (B : ℚ)) + 1) := by
  apply den_le
  have hB' : (0 : ℚ) < B := by exact_mod_cast hB
  have hZ : (B : ℚ) * (((v 0 : ℤ) : ℚ) / B) = ((v 0 : ℤ) : ℚ) := by field_simp
  have hZβ : (β : ℚ) * ((B : ℚ) * (((v 0 : ℤ) : ℚ) / B)) = (β : ℚ) * ((v 0 : ℤ) : ℚ) := by rw [hZ]
  simp [(atoms v).1, Fin.is_lt]
  constructor
  · intro h; apply (mul_le_mul_iff_of_pos_left hB').mp; linarith
  · intro h; have := (mul_le_mul_iff_of_pos_left hB').mpr h; linarith

private theorem q_lt3 (v : Fin 9 → ℤ) (B β : ℕ) (hB : 0 < B) (y a c d e : Fin 9) :
    Denotes v (lt (lin [(a.val, β * B)] B) (lin [(e.val, B), (y.val, β * B), (c.val, β * B), (0, β), (d.val, B)] 0))
      ((β : ℚ) * (((v a : ℤ) : ℚ) - ((v y : ℤ) : ℚ) - ((v c : ℤ) : ℚ) - ((v 0 : ℤ) : ℚ) / (B : ℚ)) + 1 - ((v d : ℤ) : ℚ)
        < ((v e : ℤ) : ℚ)) := by
  apply den_lt
  have hB' : (0 : ℚ) < B := by exact_mod_cast hB
  have hZ : (B : ℚ) * (((v 0 : ℤ) : ℚ) / B) = ((v 0 : ℤ) : ℚ) := by field_simp
  have hZβ : (β : ℚ) * ((B : ℚ) * (((v 0 : ℤ) : ℚ) / B)) = (β : ℚ) * ((v 0 : ℤ) : ℚ) := by rw [hZ]
  simp [(atoms v).1, Fin.is_lt]
  constructor
  · intro h; apply (mul_lt_mul_iff_of_pos_left hB').mp; linarith
  · intro h; have := (mul_lt_mul_iff_of_pos_left hB').mpr h; linarith

private theorem q_le4 (v : Fin 9 → ℤ) (B β : ℕ) (hB : 0 < B) (y a c d e : Fin 9) :
    Denotes v (le (lin [(e.val, B), (y.val, β * β * B), (c.val, β * β * B), (0, β * β), (d.val, β * B)] 0)
        (lin [(a.val, β * β * B)] (β * B + B)))
      (((v e : ℤ) : ℚ) ≤ (β : ℚ) * ((β : ℚ) * (((v a : ℤ) : ℚ) - ((v y : ℤ) : ℚ) - ((v c : ℤ) : ℚ)
        - ((v 0 : ℤ) : ℚ) / (B : ℚ)) + 1 - ((v d : ℤ) : ℚ)) + 1) := by
  apply den_le
  have hB' : (0 : ℚ) < B := by exact_mod_cast hB
  have hZ : (B : ℚ) * (((v 0 : ℤ) : ℚ) / B) = ((v 0 : ℤ) : ℚ) := by field_simp
  have hZβ : (β : ℚ) * ((B : ℚ) * (((v 0 : ℤ) : ℚ) / B)) = (β : ℚ) * ((v 0 : ℤ) : ℚ) := by rw [hZ]
  have hZββ : (β : ℚ) * (β : ℚ) * ((B : ℚ) * (((v 0 : ℤ) : ℚ) / B)) = (β : ℚ) * (β : ℚ) * ((v 0 : ℤ) : ℚ) := by rw [hZ]
  simp [(atoms v).1, Fin.is_lt]
  constructor
  · intro h; apply (mul_le_mul_iff_of_pos_left hB').mp; linarith
  · intro h; have := (mul_le_mul_iff_of_pos_left hB').mpr h; linarith

private theorem q_denote (β : ℕ) (hβ : 0 < β) (q : ℕ) (v : Fin 9 → ℤ) (y a c d e : Fin 9) :
    Denotes v (detQF β q y.val a.val c.val d.val e.val)
      (((v a : ℤ) : ℚ) - ((v y : ℤ) : ℚ) - ((v c : ℤ) : ℚ) - ((v 0 : ℤ) : ℚ) / (β : ℚ) ^ (3 + q) < ((v d : ℤ) : ℚ) ∧
        ((v d : ℤ) : ℚ) ≤ (β : ℚ) * (((v a : ℤ) : ℚ) - ((v y : ℤ) : ℚ) - ((v c : ℤ) : ℚ) - ((v 0 : ℤ) : ℚ) / (β : ℚ) ^ (3 + q)) + 1 ∧
        (β : ℚ) * (((v a : ℤ) : ℚ) - ((v y : ℤ) : ℚ) - ((v c : ℤ) : ℚ) - ((v 0 : ℤ) : ℚ) / (β : ℚ) ^ (3 + q)) + 1 - ((v d : ℤ) : ℚ) < ((v e : ℤ) : ℚ) ∧
        ((v e : ℤ) : ℚ) ≤ (β : ℚ) * ((β : ℚ) * (((v a : ℤ) : ℚ) - ((v y : ℤ) : ℚ) - ((v c : ℤ) : ℚ)
          - ((v 0 : ℤ) : ℚ) / (β : ℚ) ^ (3 + q)) + 1 - ((v d : ℤ) : ℚ)) + 1) := by
  have hB := pow_pos hβ (3 + q)
  have H := den_conj' (q_lt1 v (β ^ (3 + q)) hB y a c d)
    (den_conj' (q_le2 v (β ^ (3 + q)) β hB y a c d)
      (den_conj' (q_lt3 v (β ^ (3 + q)) β hB y a c d e)
        (den_conj' (q_le4 v (β ^ (3 + q)) β hB y a c d e) (den_top' v))))
  exact denotes_congr' H (by push_cast; simp only [and_true])


/-- `det`, `state_q` and `det_q` with denominators cleared. -/
theorem basic_denote (α β : ℕ) (hβ : 0 < β) (M : Machine) (q : Fin M.R) (v : Fin 9 → ℤ)
    (y a c d e : Fin 9) :
    let w : Fin 9 → ℚ := fun i => (v i : ℚ)
    Denotes v (detF α β y.val a.val c.val) (Det α β (w y) (w a) (w c)) ∧
    Denotes v (stateF β q.val y.val a.val c.val) (State β M (w 0) q (w y) (w a) (w c)) ∧
    Denotes v (detQF β q.val y.val a.val c.val d.val e.val)
      (DetQ β M (w 0) q (w y) (w a) (w c) (w d) (w e)) := by
  intro w
  exact ⟨det_denote α β v y a c, denotes_congr' (state_denote β hβ q.val v y a c) Iff.rfl,
    denotes_congr' (q_denote β hβ q.val v y a c d e) Iff.rfl⟩

end PresburgerPowers.Build
