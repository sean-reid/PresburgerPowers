import PresburgerPowers.Corollary.Hard

namespace PresburgerPowers

/-- Both sets of Corollary 3.1 are undecidable. This half does not use [klnow]. -/
theorem undecidable (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β)
    (hB : MatveevBound α β) (hM : MinskyHard) :
    ¬ComputablePred (TrueEA α β) ∧ ¬ComputablePred (TrueAE α β) := by
  sorry

end PresburgerPowers
