import PresburgerPowers.Corollary.Syntax.Prim

namespace PresburgerPowers.Build

/-- The pieces that depend on a state, or on the number of states, are primitive recursive in
them. -/
theorem pieces_primrec (β : ℕ) :
    (∀ y a c, Primrec fun q => stateF β q y a c) ∧
    (∀ y a c d e, Primrec fun q => detQF β q y a c d e) ∧
    (∀ y a c i e j f, Primrec₂ fun n q => patF β n q y a c i e j f) := by
  sorry

end PresburgerPowers.Build
