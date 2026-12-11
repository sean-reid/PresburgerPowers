import PresburgerPowers.Corollary.Hard

namespace PresburgerPowers

/-- Both sets of Corollary 3.1 are undecidable. This half does not use [klnow]. -/
theorem undecidable (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β)
    (hB : MatveevBound α β) (hM : MinskyHard) :
    ¬ComputablePred (trueEA α β) ∧ ¬ComputablePred (trueAE α β) := by
  sorry

end PresburgerPowers
