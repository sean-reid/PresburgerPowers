import PresburgerPowers.Sentences

namespace PresburgerPowers

/-- The true sentences of the first prefix form an r.e. set, given the decidability of the
existential theory. -/
theorem trueEA_re (α β : ℕ) (hK : ExistentialDecidable α β) : REPred (TrueEA α β) := by
  sorry

end PresburgerPowers
