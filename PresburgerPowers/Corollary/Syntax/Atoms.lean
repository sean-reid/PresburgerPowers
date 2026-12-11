import PresburgerPowers.Builders

namespace PresburgerPowers.Build

/-- The value of `lin`, and the truth of atoms and of `⊤`, `⊥`. -/
theorem atoms (v : Fin 9 → ℤ) :
    (∀ (l : List (ℕ × ℕ)) (c : ℕ), Lin.eval v (lin l c) =
      (c : ℤ) + (l.map fun p => (p.2 : ℤ) * if h : p.1 < 9 then v ⟨p.1, h⟩ else 0).sum) ∧
    (∀ s t : Lin, Denotes v (lt s t) (Lin.eval v s < Lin.eval v t)) ∧
    (∀ s t : Lin, Denotes v (eq s t) (Lin.eval v s = Lin.eval v t)) ∧
    (∀ s t : Lin, Denotes v (le s t) (Lin.eval v s ≤ Lin.eval v t)) ∧
    Denotes v top True ∧ Denotes v bot False := by
  sorry

end PresburgerPowers.Build
