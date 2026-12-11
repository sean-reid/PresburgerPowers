import PresburgerPowers.Main
import PresburgerPowers.Corollary.Syntax

namespace PresburgerPowers

/-- Every r.e. set reduces to the true sentences of the first prefix by a map onto numbers of
formulas: `M ↦ Φ_M` after Minsky's reduction. -/
theorem trueEA_hard (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β)
    (hB : MatveevBound α β) (hM : MinskyHard) (q : ℕ → Prop) (hq : REPred q) :
    ∃ g : ℕ → Formula, Computable (fun n => Encodable.encode (g n)) ∧
      ∀ n, q n ↔ TrueEA α β (g n) := by
  sorry

end PresburgerPowers
