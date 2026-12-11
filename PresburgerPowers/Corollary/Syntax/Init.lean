import PresburgerPowers.Corollary.Syntax.Atoms
import PresburgerPowers.Corollary.Syntax.Connectives

namespace PresburgerPowers.Build

private theorem denotes_iff' {v : Fin 9 → ℤ} {φ : Formula} {P Q : Prop}
    (h : Denotes v φ P) (hPQ : P ↔ Q) : Denotes v φ Q := by
  unfold Denotes at *
  intro st
  obtain ⟨P', h1, h2⟩ := h st
  exact ⟨P', h1, h2.trans hPQ⟩

private theorem denotes_lin_eq (v : Fin 9 → ℤ) (c j w : ℕ) (hj : j < 9) (hw : w < 9) :
    Denotes v (eq (lin [(j, c)] 0) (x w)) ((c : ℤ) * v ⟨j, hj⟩ = v ⟨w, hw⟩) := by
  have hl : Lin.eval v (lin [(j, c)] 0) = (c : ℤ) * v ⟨j, hj⟩ := by
    rw [(atoms v).1]; simp [hj]
  have hr : Lin.eval v (x w) = v ⟨w, hw⟩ := by
    rw [x, (atoms v).1]; simp [hw]
  have h := (atoms v).2.2.1 (lin [(j, c)] 0) (x w)
  rw [hl, hr] at h
  exact h

private theorem denotes_conj_eq (v : Fin 9 → ℤ) (c1 c2 : ℕ) :
    Denotes v (conj (eq (lin [(4, c1)] 0) (x 0)) (eq (lin [(5, c2)] 0) (x 4)))
      (((c1 : ℤ) * v 4 = v 0) ∧ ((c2 : ℤ) * v 5 = v 4)) :=
  ((connectives v).2.1 _ _ _ _ (denotes_lin_eq v c1 4 0 (by norm_num) (by norm_num))
    (denotes_lin_eq v c2 5 4 (by norm_num) (by norm_num))).1

theorem init_denotes (β : ℕ) (hβ : 0 < β) (p : Program) (v : Fin 9 → ℤ)
    (q : Fin (Program.toMachine p).R) :
    Denotes v (initF β p q.val)
      (Init β (Program.toMachine p) (v 0 : ℚ) q (v 4 : ℚ) (v 5 : ℚ)) := by
  clear hβ
  unfold initF Init
  simp only [Program.toMachine, Machine.start]
  obtain ⟨⟨k, i, r, r'⟩, hx⟩ : ∃ x : ℕ × ℕ × ℕ × ℕ, p.getD 0 (0, 0, 0, 0) = x := ⟨_, rfl⟩
  simp only [hx]
  by_cases hk : k = 0
  · subst hk
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · simp only [hi, ↓reduceIte]
      by_cases hc : r % p.R = q.val
      · simp only [hc, ↓reduceIte]
        refine denotes_iff' (denotes_conj_eq v _ _) ⟨fun h => ⟨Fin.ext rfl, ?_⟩, fun h => ?_⟩
        · exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
        · exact ⟨by exact_mod_cast h.2.1, by exact_mod_cast h.2.2⟩
      · simp only [hc, ↓reduceIte]
        exact denotes_iff' (atoms v).2.2.2.2.2 ⟨False.elim, fun h => hc (congrArg Fin.val h.1)⟩
    · simp only [hi, ↓reduceIte, one_ne_zero]
      by_cases hc : r % p.R = q.val
      · simp only [hc, ↓reduceIte]
        refine denotes_iff' (denotes_conj_eq v _ _) ⟨fun h => ⟨Fin.ext rfl, ?_⟩, fun h => ?_⟩
        · exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
        · exact ⟨by exact_mod_cast h.2.1, by exact_mod_cast h.2.2⟩
      · simp only [hc, ↓reduceIte]
        exact denotes_iff' (atoms v).2.2.2.2.2 ⟨False.elim, fun h => hc (congrArg Fin.val h.1)⟩
  · simp only [hk, ↓reduceIte]
    by_cases hc : r % p.R = q.val
    · simp only [hc, ↓reduceIte]
      refine denotes_iff' (denotes_conj_eq v _ _) ⟨fun h => ⟨Fin.ext rfl, ?_⟩, fun h => ?_⟩
      · exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
      · exact ⟨by exact_mod_cast h.2.1, by exact_mod_cast h.2.2⟩
    · simp only [hc, ↓reduceIte]
      exact denotes_iff' (atoms v).2.2.2.2.2 ⟨False.elim, fun h => hc (congrArg Fin.val h.1)⟩

end PresburgerPowers.Build
