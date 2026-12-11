import PresburgerPowers.Main
import PresburgerPowers.Corollary.Syntax

namespace PresburgerPowers

/-- Every r.e. set reduces to the true sentences of the first prefix: `M ↦ Φ_M` after Minsky's
reduction. -/
theorem trueEA_hard (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β)
    (hB : MatveevBound α β) (hM : MinskyHard) (q : ℕ → Prop) (hq : REPred q) :
    ManyOneReducible q (TrueEA α β) := by
  sorry

end PresburgerPowers
