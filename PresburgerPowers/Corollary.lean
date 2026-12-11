import PresburgerPowers.Corollary.Hard
import PresburgerPowers.Corollary.Upper

namespace PresburgerPowers

/-- Corollary 3.1 of the paper: for multiplicatively independent `α, β > 1`, the true sentences of
the first prefix form a `Σ₁`-complete set and those of the second a `Π₁`-complete set. -/
theorem sigma_one_complete (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β)
    (hB : MatveevBound α β) (hM : MinskyHard) (hK : ExistentialDecidable α β) :
    SigmaOneComplete (TrueEA α β) ∧ PiOneComplete (TrueAE α β) := by
  sorry

end PresburgerPowers
