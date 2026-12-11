import PresburgerPowers.Sentences

namespace PresburgerPowers

/-- `Φ_M` as a sentence of the first prefix, computably from the program: Section 3 of the paper,
with every atom multiplied through by the power of `β` that clears its denominators. -/
theorem syntax_reduction (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) :
    ∃ φ : Program → Formula, Computable (fun p => Encodable.encode (φ p)) ∧
      ∀ p, TrueEA α β (φ p) ↔ Phi α β (Program.toMachine p) := by
  sorry

end PresburgerPowers
