import PresburgerPowers.Main
import PresburgerPowers.Sentences

namespace PresburgerPowers

/-- Corollary 3.1 of the paper: for multiplicatively independent `α, β > 1`, the true sentences of
the first prefix form a `Σ₁`-complete set and those of the second a `Π₁`-complete set. -/
theorem sigma_one_complete (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β)
    (hB : MatveevBound α β) (hM : MinskyHard) (hK : ExistentialDecidable α β) :
    SigmaOneComplete (trueEA α β) ∧ PiOneComplete (trueAE α β) := by
  sorry

/-- Both sets of Corollary 3.1 are undecidable. This half does not use [klnow]. -/
theorem undecidable (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β)
    (hB : MatveevBound α β) (hM : MinskyHard) :
    ¬ComputablePred (trueEA α β) ∧ ¬ComputablePred (trueAE α β) := by
  sorry

end PresburgerPowers
