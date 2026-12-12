import PresburgerPowers.Corollary.Syntax.Basic
import PresburgerPowers.Corollary.Syntax.Rows
import PresburgerPowers.Corollary.Syntax.Init

namespace PresburgerPowers.Build

private theorem mx_congr {v : Fin 9 → ℤ} {φ : Formula} {P Q : Prop}
    (h : Denotes v φ P) (hPQ : P ↔ Q) : Denotes v φ Q := by
  unfold Denotes at *
  intro st
  obtain ⟨P', h1, h2⟩ := h st
  exact ⟨P', h1, h2.trans hPQ⟩

private theorem mx_conj {v : Fin 9 → ℤ} {φ ψ : Formula} {P Q : Prop}
    (hφ : Denotes v φ P) (hψ : Denotes v ψ Q) : Denotes v (conj φ ψ) (P ∧ Q) :=
  ((connectives v).2.1 φ ψ P Q hφ hψ).1

private theorem mx_imp {v : Fin 9 → ℤ} {φ ψ : Formula} {P Q : Prop}
    (hφ : Denotes v φ P) (hψ : Denotes v ψ Q) : Denotes v (imp φ ψ) (P → Q) :=
  ((connectives v).2.1 φ ψ P Q hφ hψ).2.2

private theorem mx_top (v : Fin 9 → ℤ) : Denotes v top True := (atoms v).2.2.2.2.1

private theorem mx_eval_x (v : Fin 9 → ℤ) (i : ℕ) (hi : i < 9) :
    ((Lin.eval v (x i) : ℤ) : ℚ) = ((v ⟨i, hi⟩ : ℤ) : ℚ) := by
  rw [x, (atoms v).1]
  simp [hi]

private theorem mx_eval_c (v : Fin 9 → ℤ) (c : ℕ) :
    ((Lin.eval v (lin [] c) : ℤ) : ℚ) = (c : ℚ) := by
  rw [(atoms v).1]
  simp

private theorem mx_A1 (β : ℕ) (p : Program) (v : Fin 9 → ℤ) :
    Denotes v (le (lin [] (β ^ (2 + p.R))) (x 0))
      ((β : ℚ) ^ (2 + p.R) ≤ ((v 0 : ℤ) : ℚ)) := by
  have hl : ((Lin.eval v (lin [] (β ^ (2 + p.R))) : ℤ) : ℚ) = (β : ℚ) ^ (2 + p.R) := by
    rw [mx_eval_c]; push_cast; rfl
  have hr : ((Lin.eval v (x 0) : ℤ) : ℚ) = ((v 0 : ℤ) : ℚ) := mx_eval_x v 0 (by decide)
  refine mx_congr ((atoms v).2.2.2.1 _ _) ?_
  rw [← hl, ← hr, Int.cast_le]

private theorem mx_A2 (v : Fin 9 → ℤ) :
    Denotes v (lt (x 0) (x 1)) (((v 0 : ℤ) : ℚ) < ((v 1 : ℤ) : ℚ)) := by
  have hl : ((Lin.eval v (x 0) : ℤ) : ℚ) = ((v 0 : ℤ) : ℚ) := mx_eval_x v 0 (by decide)
  have hr : ((Lin.eval v (x 1) : ℤ) : ℚ) = ((v 1 : ℤ) : ℚ) := mx_eval_x v 1 (by decide)
  refine mx_congr ((atoms v).2.1 _ _) ?_
  rw [← hl, ← hr, Int.cast_lt]

private theorem mx_eq_x (v : Fin 9 → ℤ) (i j : ℕ) (hi : i < 9) (hj : j < 9) :
    Denotes v (eq (x i) (x j))
      (((v ⟨i, hi⟩ : ℤ) : ℚ) = ((v ⟨j, hj⟩ : ℤ) : ℚ)) := by
  have hl : ((Lin.eval v (x i) : ℤ) : ℚ) = ((v ⟨i, hi⟩ : ℤ) : ℚ) := mx_eval_x v i hi
  have hr : ((Lin.eval v (x j) : ℤ) : ℚ) = ((v ⟨j, hj⟩ : ℤ) : ℚ) := mx_eval_x v j hj
  refine mx_congr ((atoms v).2.2.1 _ _) ?_
  rw [← hl, ← hr, Int.cast_inj]

private theorem mx_A3 (α β : ℕ) (hβ : 0 < β) (p : Program) (v : Fin 9 → ℤ) :
    Denotes v (imp (conj (eq (x 2) (x 1)) (detF α β 2 7 3)) (stateF β (p.R - 1) 2 7 3))
      ((((v 2 : ℤ) : ℚ) = ((v 1 : ℤ) : ℚ) ∧
          Det α β ((v 2 : ℤ) : ℚ) ((v 7 : ℤ) : ℚ) ((v 3 : ℤ) : ℚ)) →
        State β (Program.toMachine p) ((v 0 : ℤ) : ℚ) (Program.toMachine p).halt
          ((v 2 : ℤ) : ℚ) ((v 7 : ℤ) : ℚ) ((v 3 : ℤ) : ℚ)) := by
  obtain ⟨hd, hs, -⟩ := basic_denote α β hβ (Program.toMachine p) (Program.toMachine p).halt v
    2 7 3 4 5
  exact mx_imp (mx_conj (mx_eq_x v 2 1 (by decide) (by decide)) hd) hs

private theorem mx_A4 (α β : ℕ) (hβ : 0 < β) (p : Program) (v : Fin 9 → ℤ) :
    Denotes v (imp (conjs [eq (x 2) (x 1), detF α β 2 7 3, stateF β (p.R - 1) 2 7 3,
        detQF β (p.R - 1) 2 7 3 4 5]) (patF β p.R (p.R - 1) 2 7 3 4 1 5 0))
      ((((v 2 : ℤ) : ℚ) = ((v 1 : ℤ) : ℚ) ∧
          Det α β ((v 2 : ℤ) : ℚ) ((v 7 : ℤ) : ℚ) ((v 3 : ℤ) : ℚ) ∧
          State β (Program.toMachine p) ((v 0 : ℤ) : ℚ) (Program.toMachine p).halt
            ((v 2 : ℤ) : ℚ) ((v 7 : ℤ) : ℚ) ((v 3 : ℤ) : ℚ) ∧
          DetQ β (Program.toMachine p) ((v 0 : ℤ) : ℚ) (Program.toMachine p).halt
            ((v 2 : ℤ) : ℚ) ((v 7 : ℤ) : ℚ) ((v 3 : ℤ) : ℚ) ((v 4 : ℤ) : ℚ) ((v 5 : ℤ) : ℚ)) →
        Pat β (Program.toMachine p) ((v 0 : ℤ) : ℚ) (Program.toMachine p).halt
          ((v 2 : ℤ) : ℚ) ((v 7 : ℤ) : ℚ) ((v 3 : ℤ) : ℚ)
          (((v 4 : ℤ) : ℚ) / (β : ℚ)) (((v 5 : ℤ) : ℚ) / (β : ℚ) ^ 2)) := by
  obtain ⟨hd, hs, hq⟩ := basic_denote α β hβ (Program.toMachine p) (Program.toMachine p).halt v
    2 7 3 4 5
  have hb0 : (β : ℚ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hp : Denotes v (patF β p.R (p.R - 1) 2 7 3 4 1 5 0)
      (Pat β (Program.toMachine p) ((v 0 : ℤ) : ℚ) (Program.toMachine p).halt
        ((v 2 : ℤ) : ℚ) ((v 7 : ℤ) : ℚ) ((v 3 : ℤ) : ℚ)
        (((v 4 : ℤ) : ℚ) * (β : ℚ) ^ 1 / (β : ℚ) ^ 2)
        (((v 5 : ℤ) : ℚ) * (β : ℚ) ^ 0 / (β : ℚ) ^ 2)) :=
    pat_denotes β hβ (Program.toMachine p) (Program.toMachine p).halt v 2 7 3 4 5 1 0
  have e1 : ((v 4 : ℤ) : ℚ) * (β : ℚ) ^ 1 / (β : ℚ) ^ 2 = ((v 4 : ℤ) : ℚ) / (β : ℚ) := by
    rw [div_eq_div_iff (pow_ne_zero 2 hb0) hb0]
    ring
  have e2 : ((v 5 : ℤ) : ℚ) * (β : ℚ) ^ 0 / (β : ℚ) ^ 2 = ((v 5 : ℤ) : ℚ) / (β : ℚ) ^ 2 := by
    rw [pow_zero, mul_one]
  have hc : Denotes v (conjs [eq (x 2) (x 1), detF α β 2 7 3, stateF β (p.R - 1) 2 7 3,
        detQF β (p.R - 1) 2 7 3 4 5])
      (((v 2 : ℤ) : ℚ) = ((v 1 : ℤ) : ℚ) ∧
          Det α β ((v 2 : ℤ) : ℚ) ((v 7 : ℤ) : ℚ) ((v 3 : ℤ) : ℚ) ∧
          State β (Program.toMachine p) ((v 0 : ℤ) : ℚ) (Program.toMachine p).halt
            ((v 2 : ℤ) : ℚ) ((v 7 : ℤ) : ℚ) ((v 3 : ℤ) : ℚ) ∧
          DetQ β (Program.toMachine p) ((v 0 : ℤ) : ℚ) (Program.toMachine p).halt
            ((v 2 : ℤ) : ℚ) ((v 7 : ℤ) : ℚ) ((v 3 : ℤ) : ℚ) ((v 4 : ℤ) : ℚ) ((v 5 : ℤ) : ℚ) ∧
          True) :=
    mx_conj (mx_eq_x v 2 1 (by decide) (by decide)) (mx_conj hd
      (mx_conj hs (mx_conj hq (mx_top v))))
  refine mx_congr (mx_imp hc hp) ?_
  simp only [e1, e2, and_true]

private theorem mx_lt_x (v : Fin 9 → ℤ) (i j : ℕ) (hi : i < 9) (hj : j < 9) :
    Denotes v (lt (x i) (x j))
      (((v ⟨i, hi⟩ : ℤ) : ℚ) < ((v ⟨j, hj⟩ : ℤ) : ℚ)) := by
  have hl : ((Lin.eval v (x i) : ℤ) : ℚ) = ((v ⟨i, hi⟩ : ℤ) : ℚ) := mx_eval_x v i hi
  have hr : ((Lin.eval v (x j) : ℤ) : ℚ) = ((v ⟨j, hj⟩ : ℤ) : ℚ) := mx_eval_x v j hj
  refine mx_congr ((atoms v).2.1 _ _) ?_
  rw [← hl, ← hr, Int.cast_lt]

private theorem mx_le_x (v : Fin 9 → ℤ) (i j : ℕ) (hi : i < 9) (hj : j < 9) :
    Denotes v (le (x i) (x j))
      (((v ⟨i, hi⟩ : ℤ) : ℚ) ≤ ((v ⟨j, hj⟩ : ℤ) : ℚ)) := by
  have hl : ((Lin.eval v (x i) : ℤ) : ℚ) = ((v ⟨i, hi⟩ : ℤ) : ℚ) := mx_eval_x v i hi
  have hr : ((Lin.eval v (x j) : ℤ) : ℚ) = ((v ⟨j, hj⟩ : ℤ) : ℚ) := mx_eval_x v j hj
  refine mx_congr ((atoms v).2.2.2.1 _ _) ?_
  rw [← hl, ← hr, Int.cast_le]

private theorem mx_A5 (β : ℕ) (hβ : 0 < β) (α : ℕ) (p : Program) (v : Fin 9 → ℤ)
    (q : Fin (Program.toMachine p).R) :
    Denotes v (imp (conjs [lt (x 0) (x 2), le (x 2) (x 1), detF α β 2 7 3, detF α β 3 8 6,
        patF β p.R q.val 2 7 3 4 2 5 2])
      (conj (imp (eq (x 3) (x 0)) (initF β p q.val)) (imp (lt (x 0) (x 3)) (predF β p q.val))))
      ((((v 0 : ℤ) : ℚ) < ((v 2 : ℤ) : ℚ) ∧ ((v 2 : ℤ) : ℚ) ≤ ((v 1 : ℤ) : ℚ) ∧
          Det α β ((v 2 : ℤ) : ℚ) ((v 7 : ℤ) : ℚ) ((v 3 : ℤ) : ℚ) ∧
          Det α β ((v 3 : ℤ) : ℚ) ((v 8 : ℤ) : ℚ) ((v 6 : ℤ) : ℚ) ∧
          Pat β (Program.toMachine p) ((v 0 : ℤ) : ℚ) q ((v 2 : ℤ) : ℚ) ((v 7 : ℤ) : ℚ)
            ((v 3 : ℤ) : ℚ) ((v 4 : ℤ) : ℚ) ((v 5 : ℤ) : ℚ)) →
        (((v 3 : ℤ) : ℚ) = ((v 0 : ℤ) : ℚ) →
            Init β (Program.toMachine p) ((v 0 : ℤ) : ℚ) q ((v 4 : ℤ) : ℚ) ((v 5 : ℤ) : ℚ)) ∧
        (((v 0 : ℤ) : ℚ) < ((v 3 : ℤ) : ℚ) →
            Pred β (Program.toMachine p) ((v 0 : ℤ) : ℚ) q ((v 3 : ℤ) : ℚ) ((v 8 : ℤ) : ℚ)
              ((v 6 : ℤ) : ℚ) ((v 4 : ℤ) : ℚ) ((v 5 : ℤ) : ℚ))) := by
  have hb0 : (β : ℚ) ≠ 0 := by exact_mod_cast hβ.ne'
  obtain ⟨hd1, -, -⟩ := basic_denote α β hβ (Program.toMachine p) q v 2 7 3 4 5
  obtain ⟨hd2, -, -⟩ := basic_denote α β hβ (Program.toMachine p) q v 3 8 6 4 5
  have hp : Denotes v (patF β p.R q.val 2 7 3 4 2 5 2)
      (Pat β (Program.toMachine p) ((v 0 : ℤ) : ℚ) q ((v 2 : ℤ) : ℚ) ((v 7 : ℤ) : ℚ)
        ((v 3 : ℤ) : ℚ) (((v 4 : ℤ) : ℚ) * (β : ℚ) ^ 2 / (β : ℚ) ^ 2)
        (((v 5 : ℤ) : ℚ) * (β : ℚ) ^ 2 / (β : ℚ) ^ 2)) :=
    pat_denotes β hβ (Program.toMachine p) q v 2 7 3 4 5 2 2
  have e3 : ((v 4 : ℤ) : ℚ) * (β : ℚ) ^ 2 / (β : ℚ) ^ 2 = ((v 4 : ℤ) : ℚ) := by
    rw [mul_div_assoc, div_self (pow_ne_zero 2 hb0), mul_one]
  have e4 : ((v 5 : ℤ) : ℚ) * (β : ℚ) ^ 2 / (β : ℚ) ^ 2 = ((v 5 : ℤ) : ℚ) := by
    rw [mul_div_assoc, div_self (pow_ne_zero 2 hb0), mul_one]
  have hl : Denotes v (lt (x 0) (x 2)) (((v 0 : ℤ) : ℚ) < ((v 2 : ℤ) : ℚ)) :=
    mx_lt_x v 0 2 (by decide) (by decide)
  have hle : Denotes v (le (x 2) (x 1)) (((v 2 : ℤ) : ℚ) ≤ ((v 1 : ℤ) : ℚ)) :=
    mx_le_x v 2 1 (by decide) (by decide)
  have hc : Denotes v (conjs [lt (x 0) (x 2), le (x 2) (x 1), detF α β 2 7 3, detF α β 3 8 6,
        patF β p.R q.val 2 7 3 4 2 5 2])
      (((v 0 : ℤ) : ℚ) < ((v 2 : ℤ) : ℚ) ∧ ((v 2 : ℤ) : ℚ) ≤ ((v 1 : ℤ) : ℚ) ∧
          Det α β ((v 2 : ℤ) : ℚ) ((v 7 : ℤ) : ℚ) ((v 3 : ℤ) : ℚ) ∧
          Det α β ((v 3 : ℤ) : ℚ) ((v 8 : ℤ) : ℚ) ((v 6 : ℤ) : ℚ) ∧
          Pat β (Program.toMachine p) ((v 0 : ℤ) : ℚ) q ((v 2 : ℤ) : ℚ) ((v 7 : ℤ) : ℚ)
            ((v 3 : ℤ) : ℚ) (((v 4 : ℤ) : ℚ) * (β : ℚ) ^ 2 / (β : ℚ) ^ 2)
            (((v 5 : ℤ) : ℚ) * (β : ℚ) ^ 2 / (β : ℚ) ^ 2) ∧ True) :=
    mx_conj hl (mx_conj hle (mx_conj hd1 (mx_conj hd2 (mx_conj hp (mx_top v)))))
  have hI : Denotes v (imp (eq (x 3) (x 0)) (initF β p q.val))
      ((((v 3 : ℤ) : ℚ) = ((v 0 : ℤ) : ℚ)) →
        Init β (Program.toMachine p) ((v 0 : ℤ) : ℚ) q ((v 4 : ℤ) : ℚ) ((v 5 : ℤ) : ℚ)) :=
    mx_imp (mx_eq_x v 3 0 (by decide) (by decide)) (init_denotes β hβ p v q)
  have hpr : Denotes v (predF β p q.val)
      (Pred β (Program.toMachine p) ((v 0 : ℤ) : ℚ) q ((v 3 : ℤ) : ℚ) ((v 8 : ℤ) : ℚ)
        ((v 6 : ℤ) : ℚ) ((v 4 : ℤ) : ℚ) ((v 5 : ℤ) : ℚ)) :=
    (rows_denote β hβ p v q q).2
  have hlt3 : Denotes v (lt (x 0) (x 3)) (((v 0 : ℤ) : ℚ) < ((v 3 : ℤ) : ℚ)) :=
    mx_lt_x v 0 3 (by decide) (by decide)
  have hP := mx_imp hc (mx_conj hI (mx_imp hlt3 hpr))
  refine mx_congr hP ?_
  simp only [e3, e4, and_true]

private theorem mx_forall_range (v : Fin 9 → ℤ) (n : ℕ) (F : ℕ → Formula) (Q : Fin n → Prop)
    (h : ∀ (i : ℕ) (hi : i < n), Denotes v (F i) (Q ⟨i, hi⟩)) :
    Denotes v (conjs ((List.range n).map F)) (∀ q : Fin n, Q q) := by
  have hf : ∀ i ∈ List.range n, Denotes v (F i) (∀ hi : i < n, Q ⟨i, hi⟩) := by
    intro i hi
    have hi' := List.mem_range.1 hi
    exact mx_congr (h i hi') ⟨fun x _ => x, fun x => x hi'⟩
  exact mx_congr ((connectives v).2.2.1 (List.range n) F (fun i => ∀ hi : i < n, Q ⟨i, hi⟩) hf).1
    ⟨fun x q => x q.val (List.mem_range.2 q.isLt) q.isLt, fun x i _ hi => x ⟨i, hi⟩⟩

private theorem mx_A5all (α β : ℕ) (hβ : 0 < β) (p : Program) (v : Fin 9 → ℤ) :
    Denotes v (conjs ((List.range p.R).map fun q => imp (conjs [lt (x 0) (x 2), le (x 2) (x 1),
        detF α β 2 7 3, detF α β 3 8 6, patF β p.R q 2 7 3 4 2 5 2])
      (conj (imp (eq (x 3) (x 0)) (initF β p q)) (imp (lt (x 0) (x 3)) (predF β p q)))))
      (∀ q : Fin (Program.toMachine p).R,
        (((v 0 : ℤ) : ℚ) < ((v 2 : ℤ) : ℚ) ∧ ((v 2 : ℤ) : ℚ) ≤ ((v 1 : ℤ) : ℚ) ∧
            Det α β ((v 2 : ℤ) : ℚ) ((v 7 : ℤ) : ℚ) ((v 3 : ℤ) : ℚ) ∧
            Det α β ((v 3 : ℤ) : ℚ) ((v 8 : ℤ) : ℚ) ((v 6 : ℤ) : ℚ) ∧
            Pat β (Program.toMachine p) ((v 0 : ℤ) : ℚ) q ((v 2 : ℤ) : ℚ) ((v 7 : ℤ) : ℚ)
              ((v 3 : ℤ) : ℚ) ((v 4 : ℤ) : ℚ) ((v 5 : ℤ) : ℚ)) →
          (((v 3 : ℤ) : ℚ) = ((v 0 : ℤ) : ℚ) →
              Init β (Program.toMachine p) ((v 0 : ℤ) : ℚ) q ((v 4 : ℤ) : ℚ) ((v 5 : ℤ) : ℚ)) ∧
          (((v 0 : ℤ) : ℚ) < ((v 3 : ℤ) : ℚ) →
              Pred β (Program.toMachine p) ((v 0 : ℤ) : ℚ) q ((v 3 : ℤ) : ℚ) ((v 8 : ℤ) : ℚ)
                ((v 6 : ℤ) : ℚ) ((v 4 : ℤ) : ℚ) ((v 5 : ℤ) : ℚ))) :=
  mx_forall_range v p.R _ _ fun i hi => mx_A5 β hβ α p v ⟨i, hi⟩

/-- The matrix of `Φ_M` for a program. -/
theorem matrix_denotes (α β : ℕ) (hβ : 0 < β) (p : Program) (v : Fin 9 → ℤ) :
    Denotes v (matrixF α β p) (PhiMatrix α β (Program.toMachine p) fun i => (v i : ℚ)) := by
  have h1 := mx_A1 β p v
  have h2 := mx_A2 v
  have h3 := mx_A3 α β hβ p v
  have h4 := mx_A4 α β hβ p v
  have h5 := mx_A5all α β hβ p v
  have hall := mx_conj h1 (mx_conj h2 (mx_conj h3 (mx_conj h4 (mx_conj h5 (mx_top v)))))
  refine mx_congr hall ?_
  unfold PhiMatrix
  simp only [and_true, and_assoc, gt_iff_lt]
  exact Iff.rfl

end PresburgerPowers.Build
