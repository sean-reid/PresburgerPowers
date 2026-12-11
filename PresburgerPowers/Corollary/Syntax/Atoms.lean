import PresburgerPowers.Builders

namespace PresburgerPowers.Build

private theorem sum_coef (v : Fin 9 → ℤ) (l : List (ℕ × ℕ)) :
    ∑ j : Fin 9, ((l.foldr (fun p s => if p.1 = j.val then p.2 + s else s) 0 : ℕ) : ℤ) * v j =
      (l.map fun p => (p.2 : ℤ) * if h : p.1 < 9 then v ⟨p.1, h⟩ else 0).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have key : ∀ j : Fin 9,
        ((List.foldr (fun p s => if p.1 = j.val then p.2 + s else s) 0 (p :: l) : ℕ) : ℤ) * v j =
          (if p.1 = j.val then (p.2 : ℤ) * v j else 0) +
            ((l.foldr (fun p s => if p.1 = j.val then p.2 + s else s) 0 : ℕ) : ℤ) * v j := by
      intro j
      simp only [List.foldr_cons]
      split_ifs <;> push_cast <;> ring
    simp only [key, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    congr 1
    by_cases h : p.1 < 9
    · simp only [h, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨p.1, h⟩]
      · simp
      · intro b _ hb
        have hne : p.1 ≠ b.val := fun e => hb (Fin.ext e.symm)
        simp [hne]
      · simp
    · simp only [h, ↓reduceDIte]
      apply Finset.sum_eq_zero
      intro j _
      have hne : p.1 ≠ j.val := by have := j.isLt; omega
      simp [hne]

/-- The value of `lin`, and the truth of atoms and of `⊤`, `⊥`. -/
theorem atoms (v : Fin 9 → ℤ) :
    (∀ (l : List (ℕ × ℕ)) (c : ℕ), Lin.eval v (lin l c) =
      (c : ℤ) + (l.map fun p => (p.2 : ℤ) * if h : p.1 < 9 then v ⟨p.1, h⟩ else 0).sum) ∧
    (∀ s t : Lin, Denotes v (lt s t) (Lin.eval v s < Lin.eval v t)) ∧
    (∀ s t : Lin, Denotes v (eq s t) (Lin.eval v s = Lin.eval v t)) ∧
    (∀ s t : Lin, Denotes v (le s t) (Lin.eval v s ≤ Lin.eval v t)) ∧
    Denotes v top True ∧ Denotes v bot False := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l c
    rw [← sum_coef v l]
    simp only [Lin.eval, lin]
  · unfold Denotes
    intro s t st
    exact ⟨_, rfl, Iff.rfl⟩
  · unfold Denotes
    intro s t st
    exact ⟨_, rfl, Iff.rfl⟩
  · unfold Denotes
    intro s t st
    refine ⟨¬ (Lin.eval v t < Lin.eval v s), ?_, ?_⟩
    · rfl
    · exact not_lt
  · unfold Denotes
    intro st
    exact ⟨_, rfl, by simp⟩
  · unfold Denotes
    intro st
    exact ⟨¬ (Lin.eval v (lin [] 0) = Lin.eval v (lin [] 0)), rfl, by simp⟩

end PresburgerPowers.Build
