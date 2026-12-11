import PresburgerPowers.Builders

namespace PresburgerPowers.Build

private theorem denotes_congr {v : Fin 9 → ℤ} {φ : Formula} {P Q : Prop}
    (h : Denotes v φ P) (hPQ : P ↔ Q) : Denotes v φ Q := by
  unfold Denotes at *
  intro st
  obtain ⟨P', h1, h2⟩ := h st
  exact ⟨P', h1, h2.trans hPQ⟩

private theorem denotes_top (v : Fin 9 → ℤ) : Denotes v top True := by
  unfold Denotes
  intro st
  exact ⟨Lin.eval v (lin [] 0) = Lin.eval v (lin [] 0), rfl, iff_true_intro rfl⟩

private theorem denotes_neg {v : Fin 9 → ℤ} {φ : Formula} {P : Prop} (h : Denotes v φ P) :
    Denotes v (neg φ) ¬P := by
  unfold Denotes at *
  intro st
  obtain ⟨P', h1, h2⟩ := h st
  refine ⟨¬P', ?_, not_congr h2⟩
  unfold neg
  rw [List.foldl_append, h1]
  rfl

private theorem denotes_conj {v : Fin 9 → ℤ} {φ ψ : Formula} {P Q : Prop}
    (hφ : Denotes v φ P) (hψ : Denotes v ψ Q) : Denotes v (conj φ ψ) (P ∧ Q) := by
  unfold Denotes at *
  intro st
  obtain ⟨P', h1, h2⟩ := hφ st
  obtain ⟨Q', h3, h4⟩ := hψ (P' :: st)
  refine ⟨P' ∧ Q', ?_, and_congr h2 h4⟩
  unfold conj
  rw [List.foldl_append, List.foldl_append, h1, h3]
  rfl

private theorem denotes_disj {v : Fin 9 → ℤ} {φ ψ : Formula} {P Q : Prop}
    (hφ : Denotes v φ P) (hψ : Denotes v ψ Q) : Denotes v (disj φ ψ) (P ∨ Q) :=
  denotes_congr (denotes_neg (denotes_conj (denotes_neg hφ) (denotes_neg hψ))) (by tauto)

private theorem denotes_imp {v : Fin 9 → ℤ} {φ ψ : Formula} {P Q : Prop}
    (hφ : Denotes v φ P) (hψ : Denotes v ψ Q) : Denotes v (imp φ ψ) (P → Q) :=
  denotes_congr (denotes_neg (denotes_conj hφ (denotes_neg hψ))) (by tauto)

private theorem denotes_bot (v : Fin 9 → ℤ) : Denotes v bot False :=
  denotes_congr (denotes_neg (denotes_top v)) (by simp)

private theorem denotes_conjs {v : Fin 9 → ℤ} {ι : Type} (l : List ι) (f : ι → Formula)
    (P : ι → Prop) (h : ∀ i ∈ l, Denotes v (f i) (P i)) :
    Denotes v (conjs (l.map f)) (∀ i ∈ l, P i) ∧ Denotes v (disjs (l.map f)) (∃ i ∈ l, P i) := by
  induction l with
  | nil =>
    exact ⟨denotes_congr (denotes_top v) (by simp), denotes_congr (denotes_bot v) (by simp)⟩
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    exact ⟨denotes_congr (denotes_conj ha hl.1) (by simp),
      denotes_congr (denotes_disj ha hl.2) (by simp)⟩

private theorem holds_iff {v : Fin 9 → ℤ} {φ : Formula} {P : Prop} (h : Denotes v φ P) :
    (φ.Holds v ↔ P) := by
  unfold Denotes at h
  obtain ⟨P', h1, h2⟩ := h []
  unfold Formula.Holds
  rw [h1]
  exact h2

/-- The connectives denote what they say, and a formula that denotes `P` holds exactly when `P`
does. -/
theorem connectives (v : Fin 9 → ℤ) :
    (∀ φ P, Denotes v φ P → Denotes v (neg φ) ¬P) ∧
    (∀ φ ψ P Q, Denotes v φ P → Denotes v ψ Q →
      Denotes v (conj φ ψ) (P ∧ Q) ∧ Denotes v (disj φ ψ) (P ∨ Q) ∧
        Denotes v (imp φ ψ) (P → Q)) ∧
    (∀ {ι : Type} (l : List ι) (f : ι → Formula) (P : ι → Prop),
      (∀ i ∈ l, Denotes v (f i) (P i)) →
        Denotes v (conjs (l.map f)) (∀ i ∈ l, P i) ∧ Denotes v (disjs (l.map f)) (∃ i ∈ l, P i)) ∧
    (∀ φ P, Denotes v φ P → (φ.Holds v ↔ P)) :=
  ⟨fun _ _ h => denotes_neg h,
    fun _ _ _ _ hφ hψ => ⟨denotes_conj hφ hψ, denotes_disj hφ hψ, denotes_imp hφ hψ⟩,
    fun l f P h => denotes_conjs l f P h,
    fun _ _ h => holds_iff h⟩

end PresburgerPowers.Build
