import PresburgerPowers.Builders

namespace PresburgerPowers.Build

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
    (∀ φ P, Denotes v φ P → (φ.Holds v ↔ P)) := by
  sorry

end PresburgerPowers.Build
