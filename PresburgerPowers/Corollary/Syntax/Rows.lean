import PresburgerPowers.Corollary.Syntax.Pat

namespace PresburgerPowers.Build

private theorem rd_congr {v : Fin 9 → ℤ} {φ : Formula} {P Q : Prop}
    (h : Denotes v φ P) (hPQ : P ↔ Q) : Denotes v φ Q := by
  unfold Denotes at *
  intro st
  obtain ⟨P', h1, h2⟩ := h st
  exact ⟨P', h1, h2.trans hPQ⟩

private theorem rd_bot (v : Fin 9 → ℤ) : Denotes v bot False :=
  (atoms v).2.2.2.2.2

private theorem rd_eq (v : Fin 9 → ℤ) (s t : Lin) (a b : ℚ)
    (hs : ((Lin.eval v s : ℤ) : ℚ) = a) (ht : ((Lin.eval v t : ℤ) : ℚ) = b) :
    Denotes v (eq s t) (a = b) :=
  rd_congr ((atoms v).2.2.1 s t) (by rw [← hs, ← ht, Int.cast_inj])

private theorem rd_ite_bot {v : Fin 9 → ℤ} {c R : Prop} [Decidable c] {φ : Formula} {P : Prop}
    (hφ : Denotes v φ P) (hiff : R ↔ c) : Denotes v (if c then φ else bot) (R ∧ P) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]
    exact rd_congr hφ ⟨fun h => ⟨hiff.2 hc, h⟩, fun h => h.2⟩
  · simp only [hc, ↓reduceIte]
    exact rd_congr (rd_bot v) ⟨fun h => h.elim, fun h => (hc (hiff.1 h.1)).elim⟩

private theorem eval_lin_one (v : Fin 9 → ℤ) (i : ℕ) (hi : i < 9) (m : ℕ) :
    ((Lin.eval v (lin [(i, m)] 0) : ℤ) : ℚ) = (m : ℚ) * ((v ⟨i, hi⟩ : ℤ) : ℚ) := by
  rw [(atoms v).1]
  simp [hi]

private theorem rd_pat (β : ℕ) (hβ : 0 < β) (M : Machine) (q : Fin M.R) (v : Fin 9 → ℤ)
    (e f : ℕ) (X₁ X₂ : ℚ)
    (h1 : X₁ = ((v 4 : ℤ) : ℚ) * (β : ℚ) ^ e / (β : ℚ) ^ 2)
    (h2 : X₂ = ((v 5 : ℤ) : ℚ) * (β : ℚ) ^ f / (β : ℚ) ^ 2) :
    Denotes v (patF β M.R q.val 3 8 6 4 e 5 f)
      (Pat β M ((v 0 : ℤ) : ℚ) q ((v 3 : ℤ) : ℚ) ((v 8 : ℤ) : ℚ) ((v 6 : ℤ) : ℚ) X₁ X₂) := by
  subst h1 h2
  exact pat_denotes β hβ M q v 3 8 6 4 5 e f

private theorem row_inc0 (β : ℕ) (M : Machine) (q' q r : Fin M.R) (hI : M.instr q' = .inc 0 r)
    (Y₀ C A₂ C₂ D₁ D₂ : ℚ) :
    Row β M Y₀ q' q C A₂ C₂ D₁ D₂ ↔
      (r = q ∧ Pat β M Y₀ q' C A₂ C₂ ((β : ℚ) * D₁) ((β : ℚ) * D₂)) := by
  unfold Row
  rw [hI]

private theorem row_inc1 (β : ℕ) (M : Machine) (q' q r : Fin M.R) (hI : M.instr q' = .inc 1 r)
    (Y₀ C A₂ C₂ D₁ D₂ : ℚ) :
    Row β M Y₀ q' q C A₂ C₂ D₁ D₂ ↔
      (r = q ∧ Pat β M Y₀ q' C A₂ C₂ D₁ ((β : ℚ) * D₂)) := by
  unfold Row
  rw [hI]

private theorem row_dec0 (β : ℕ) (M : Machine) (q' q r r' : Fin M.R)
    (hI : M.instr q' = .dec 0 r r') (Y₀ C A₂ C₂ D₁ D₂ : ℚ) :
    Row β M Y₀ q' q C A₂ C₂ D₁ D₂ ↔
      ((r = q ∧ (β : ℚ) ^ (4 + M.R) * D₁ = Y₀ ∧ Pat β M Y₀ q' C A₂ C₂ D₁ D₂) ∨
        (r' = q ∧ Pat β M Y₀ q' C A₂ C₂ (D₁ / (β : ℚ)) (D₂ / (β : ℚ)))) := by
  unfold Row
  rw [hI]

private theorem row_dec1 (β : ℕ) (M : Machine) (q' q r r' : Fin M.R)
    (hI : M.instr q' = .dec 1 r r') (Y₀ C A₂ C₂ D₁ D₂ : ℚ) :
    Row β M Y₀ q' q C A₂ C₂ D₁ D₂ ↔
      ((r = q ∧ (β : ℚ) * D₂ = D₁ ∧ Pat β M Y₀ q' C A₂ C₂ D₁ D₂) ∨
        (r' = q ∧ Pat β M Y₀ q' C A₂ C₂ D₁ (D₂ / (β : ℚ)))) := by
  unfold Row
  rw [hI]

private theorem instr_inc0 (p : Program) (q' : Fin (Program.toMachine p).R)
    (h : (p.getD q'.val (0, 0, 0, 0)).1 = 0) (h2 : (p.getD q'.val (0, 0, 0, 0)).2.1 % 2 = 0) :
    ∃ r : Fin (Program.toMachine p).R, (Program.toMachine p).instr q' = .inc 0 r ∧
      r.val = (p.getD q'.val (0, 0, 0, 0)).2.2.1 % p.R := by
  refine ⟨⟨(p.getD q'.val (0, 0, 0, 0)).2.2.1 % p.R, Nat.mod_lt _ ?_⟩, ?_, rfl⟩
  · exact lt_of_lt_of_le (by decide) (le_max_left 2 (p.length + 1))
  · dsimp only [Program.toMachine]
    simp only [h, ↓reduceIte]
    congr 1
    exact Fin.ext h2

private theorem instr_inc1 (p : Program) (q' : Fin (Program.toMachine p).R)
    (h : (p.getD q'.val (0, 0, 0, 0)).1 = 0) (h2 : (p.getD q'.val (0, 0, 0, 0)).2.1 % 2 = 1) :
    ∃ r : Fin (Program.toMachine p).R, (Program.toMachine p).instr q' = .inc 1 r ∧
      r.val = (p.getD q'.val (0, 0, 0, 0)).2.2.1 % p.R := by
  refine ⟨⟨(p.getD q'.val (0, 0, 0, 0)).2.2.1 % p.R, Nat.mod_lt _ ?_⟩, ?_, rfl⟩
  · exact lt_of_lt_of_le (by decide) (le_max_left 2 (p.length + 1))
  · dsimp only [Program.toMachine]
    simp only [h, ↓reduceIte]
    congr 1
    exact Fin.ext h2

private theorem instr_dec0 (p : Program) (q' : Fin (Program.toMachine p).R)
    (h : (p.getD q'.val (0, 0, 0, 0)).1 ≠ 0) (h2 : (p.getD q'.val (0, 0, 0, 0)).2.1 % 2 = 0) :
    ∃ r r' : Fin (Program.toMachine p).R, (Program.toMachine p).instr q' = .dec 0 r r' ∧
      r.val = (p.getD q'.val (0, 0, 0, 0)).2.2.1 % p.R ∧
      r'.val = (p.getD q'.val (0, 0, 0, 0)).2.2.2 % p.R := by
  refine ⟨⟨(p.getD q'.val (0, 0, 0, 0)).2.2.1 % p.R, Nat.mod_lt _ ?_⟩,
    ⟨(p.getD q'.val (0, 0, 0, 0)).2.2.2 % p.R, Nat.mod_lt _ ?_⟩, ?_, rfl, rfl⟩
  · exact lt_of_lt_of_le (by decide) (le_max_left 2 (p.length + 1))
  · exact lt_of_lt_of_le (by decide) (le_max_left 2 (p.length + 1))
  · dsimp only [Program.toMachine]
    simp only [h, ↓reduceIte]
    congr 1
    exact Fin.ext h2

private theorem instr_dec1 (p : Program) (q' : Fin (Program.toMachine p).R)
    (h : (p.getD q'.val (0, 0, 0, 0)).1 ≠ 0) (h2 : (p.getD q'.val (0, 0, 0, 0)).2.1 % 2 = 1) :
    ∃ r r' : Fin (Program.toMachine p).R, (Program.toMachine p).instr q' = .dec 1 r r' ∧
      r.val = (p.getD q'.val (0, 0, 0, 0)).2.2.1 % p.R ∧
      r'.val = (p.getD q'.val (0, 0, 0, 0)).2.2.2 % p.R := by
  refine ⟨⟨(p.getD q'.val (0, 0, 0, 0)).2.2.1 % p.R, Nat.mod_lt _ ?_⟩,
    ⟨(p.getD q'.val (0, 0, 0, 0)).2.2.2 % p.R, Nat.mod_lt _ ?_⟩, ?_, rfl, rfl⟩
  · exact lt_of_lt_of_le (by decide) (le_max_left 2 (p.length + 1))
  · exact lt_of_lt_of_le (by decide) (le_max_left 2 (p.length + 1))
  · dsimp only [Program.toMachine]
    simp only [h, ↓reduceIte]
    congr 1
    exact Fin.ext h2

private theorem pat_eq_inc0 (β : ℕ) (hb0 : (β : ℚ) ≠ 0) (x : ℚ) :
    (β : ℚ) * x = x * (β : ℚ) ^ 3 / (β : ℚ) ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hb0)]
  ring

private theorem pat_eq_two (β : ℕ) (hb0 : (β : ℚ) ≠ 0) (x : ℚ) :
    x = x * (β : ℚ) ^ 2 / (β : ℚ) ^ 2 := by
  rw [mul_div_assoc, div_self (pow_ne_zero 2 hb0), mul_one]

private theorem pat_eq_one (β : ℕ) (hb0 : (β : ℚ) ≠ 0) (x : ℚ) :
    x / (β : ℚ) = x * (β : ℚ) ^ 1 / (β : ℚ) ^ 2 := by
  rw [div_eq_div_iff hb0 (pow_ne_zero 2 hb0)]
  ring

private theorem eval_x (v : Fin 9 → ℤ) (i : ℕ) (hi : i < 9) :
    ((Lin.eval v (x i) : ℤ) : ℚ) = ((v ⟨i, hi⟩ : ℤ) : ℚ) := by
  have := eval_lin_one v i hi 1
  rw [Nat.cast_one, one_mul] at this
  exact this

/-- The rows with target `q` at state `q'`, for the instruction at `q'`. -/
private theorem row_den (β : ℕ) (hβ : 0 < β) (p : Program) (v : Fin 9 → ℤ)
    (q' q : Fin (Program.toMachine p).R) :
    Denotes v (rowF β p.R q'.val q.val (p.getD q'.val (0, 0, 0, 0)))
      (Row β (Program.toMachine p) ((v 0 : ℤ) : ℚ) q' q ((v 3 : ℤ) : ℚ) ((v 8 : ℤ) : ℚ)
        ((v 6 : ℤ) : ℚ) ((v 4 : ℤ) : ℚ) ((v 5 : ℤ) : ℚ)) := by
  have hb0 : (β : ℚ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hs1 : ((Lin.eval v (lin [(4, β ^ (4 + p.R))] 0) : ℤ) : ℚ) =
      (β : ℚ) ^ (4 + p.R) * ((v 4 : ℤ) : ℚ) := by
    have := eval_lin_one v 4 (by decide) (β ^ (4 + p.R))
    push_cast at this
    exact this
  have hs2 : ((Lin.eval v (x 0) : ℤ) : ℚ) = ((v 0 : ℤ) : ℚ) := eval_x v 0 (by decide)
  have hs3 : ((Lin.eval v (lin [(5, β)] 0) : ℤ) : ℚ) = (β : ℚ) * ((v 5 : ℤ) : ℚ) := by
    have := eval_lin_one v 5 (by decide) β
    push_cast at this
    exact this
  have hs4 : ((Lin.eval v (x 4) : ℤ) : ℚ) = ((v 4 : ℤ) : ℚ) := eval_x v 4 (by decide)
  by_cases hk : (p.getD q'.val (0, 0, 0, 0)).1 = 0
  · rcases Nat.mod_two_eq_zero_or_one (p.getD q'.val (0, 0, 0, 0)).2.1 with hi | hi
    · obtain ⟨r, hI, hr⟩ := instr_inc0 p q' hk hi
      rw [row_inc0 β _ q' q r hI]
      simp only [rowF, hk, hi, ↓reduceIte]
      exact rd_ite_bot (rd_pat β hβ (Program.toMachine p) q' v 3 3 _ _
        (pat_eq_inc0 β hb0 _) (pat_eq_inc0 β hb0 _)) (by rw [Fin.ext_iff, hr])
    · obtain ⟨r, hI, hr⟩ := instr_inc1 p q' hk hi
      rw [row_inc1 β _ q' q r hI]
      simp only [rowF, hk, hi, ↓reduceIte]
      exact rd_ite_bot (rd_pat β hβ (Program.toMachine p) q' v 2 3 _ _
        (pat_eq_two β hb0 _) (pat_eq_inc0 β hb0 _)) (by rw [Fin.ext_iff, hr])
  · rcases Nat.mod_two_eq_zero_or_one (p.getD q'.val (0, 0, 0, 0)).2.1 with hi | hi
    · obtain ⟨r, r', hI, hr, hr'⟩ := instr_dec0 p q' hk hi
      rw [row_dec0 β _ q' q r r' hI]
      simp only [rowF, hk, hi, ↓reduceIte]
      have hpa := rd_pat β hβ (Program.toMachine p) q' v 2 2 _ _
        (pat_eq_two β hb0 ((v 4 : ℤ) : ℚ)) (pat_eq_two β hb0 ((v 5 : ℤ) : ℚ))
      have hpb := rd_pat β hβ (Program.toMachine p) q' v 1 1 _ _
        (pat_eq_one β hb0 ((v 4 : ℤ) : ℚ)) (pat_eq_one β hb0 ((v 5 : ℤ) : ℚ))
      have hea := rd_eq v _ _ _ _ hs1 hs2
      exact ((connectives v).2.1 _ _ _ _
        (rd_ite_bot ((connectives v).2.1 _ _ _ _ hea hpa).1 (by rw [Fin.ext_iff, hr]))
        (rd_ite_bot hpb (by rw [Fin.ext_iff, hr']))).2.1
    · obtain ⟨r, r', hI, hr, hr'⟩ := instr_dec1 p q' hk hi
      rw [row_dec1 β _ q' q r r' hI]
      simp only [rowF, hk, hi, ↓reduceIte]
      have hpa := rd_pat β hβ (Program.toMachine p) q' v 2 2 _ _
        (pat_eq_two β hb0 ((v 4 : ℤ) : ℚ)) (pat_eq_two β hb0 ((v 5 : ℤ) : ℚ))
      have hpb := rd_pat β hβ (Program.toMachine p) q' v 2 1 _ _
        (pat_eq_two β hb0 ((v 4 : ℤ) : ℚ)) (pat_eq_one β hb0 ((v 5 : ℤ) : ℚ))
      have hea := rd_eq v _ _ _ _ hs3 hs4
      exact ((connectives v).2.1 _ _ _ _
        (rd_ite_bot ((connectives v).2.1 _ _ _ _ hea hpa).1 (by rw [Fin.ext_iff, hr]))
        (rd_ite_bot hpb (by rw [Fin.ext_iff, hr']))).2.1

/-- `Pred_q` for the machine of a program. -/
private theorem pred_den (β : ℕ) (hβ : 0 < β) (p : Program) (v : Fin 9 → ℤ)
    (q : Fin (Program.toMachine p).R) :
    Denotes v (predF β p q.val)
      (Pred β (Program.toMachine p) ((v 0 : ℤ) : ℚ) q ((v 3 : ℤ) : ℚ) ((v 8 : ℤ) : ℚ)
        ((v 6 : ℤ) : ℚ) ((v 4 : ℤ) : ℚ) ((v 5 : ℤ) : ℚ)) := by
  have hP : ∀ i ∈ List.range (p.R - 1),
      Denotes v (rowF β p.R i q.val (p.getD i (0, 0, 0, 0)))
        (∃ q' : Fin (Program.toMachine p).R, q'.val = i ∧
          Row β (Program.toMachine p) ((v 0 : ℤ) : ℚ) q' q ((v 3 : ℤ) : ℚ) ((v 8 : ℤ) : ℚ)
            ((v 6 : ℤ) : ℚ) ((v 4 : ℤ) : ℚ) ((v 5 : ℤ) : ℚ)) := by
    intro i hi
    have hi' : i < p.R - 1 := List.mem_range.1 hi
    have hR : i < (Program.toMachine p).R := by
      show i < p.R
      omega
    refine rd_congr (row_den β hβ p v ⟨i, hR⟩ q) ?_
    constructor
    · intro h
      exact ⟨⟨i, hR⟩, rfl, h⟩
    · rintro ⟨q', hq', h⟩
      have he : q' = ⟨i, hR⟩ := Fin.ext hq'
      rw [he] at h
      exact h
  refine rd_congr ((connectives v).2.2.1 (List.range (p.R - 1))
    (fun i => rowF β p.R i q.val (p.getD i (0, 0, 0, 0)))
    (fun i => ∃ q' : Fin (Program.toMachine p).R, q'.val = i ∧
      Row β (Program.toMachine p) ((v 0 : ℤ) : ℚ) q' q ((v 3 : ℤ) : ℚ) ((v 8 : ℤ) : ℚ)
        ((v 6 : ℤ) : ℚ) ((v 4 : ℤ) : ℚ) ((v 5 : ℤ) : ℚ)) hP).2 ?_
  unfold Pred
  constructor
  · rintro ⟨i, hi, q', hq', h⟩
    refine ⟨q', fun hh => ?_, h⟩
    have hi' : i < p.R - 1 := List.mem_range.1 hi
    have hval : (Program.toMachine p).halt.val = p.R - 1 := rfl
    rw [hh] at hq'
    omega
  · rintro ⟨q', hq', h⟩
    refine ⟨q'.val, List.mem_range.2 ?_, q', rfl, h⟩
    have hval : (Program.toMachine p).halt.val = p.R - 1 := rfl
    have hne : q'.val ≠ p.R - 1 := fun e => hq' (Fin.ext (e.trans hval.symm))
    have hlt : q'.val < (Program.toMachine p).R := q'.isLt
    have hR : (Program.toMachine p).R = p.R := rfl
    omega

/-- `Row` and `Pred` for the machine of a program. -/
theorem rows_denote (β : ℕ) (hβ : 0 < β) (p : Program) (v : Fin 9 → ℤ)
    (q' q : Fin (Program.toMachine p).R) :
    let M := Program.toMachine p
    let w : Fin 9 → ℚ := fun k => (v k : ℚ)
    Denotes v (rowF β p.R q'.val q.val (p.getD q'.val (0, 0, 0, 0)))
      (Row β M (w 0) q' q (w 3) (w 8) (w 6) (w 4) (w 5)) ∧
    Denotes v (predF β p q.val) (Pred β M (w 0) q (w 3) (w 8) (w 6) (w 4) (w 5)) := by
  intro M w
  exact ⟨row_den β hβ p v q' q, pred_den β hβ p v q⟩

end PresburgerPowers.Build
