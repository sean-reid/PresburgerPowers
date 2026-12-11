import PresburgerPowers.Main
import PresburgerPowers.Corollary.Syntax

namespace PresburgerPowers

/-- Every r.e. set reduces to the true sentences of the first prefix: `M ↦ Φ_M` after Minsky's
reduction. -/
theorem trueEA_hard (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β)
    (hB : MatveevBound α β) (hM : MinskyHard) (q : ℕ → Prop) (hq : REPred q) :
    ManyOneReducible q (TrueEA α β) := by
  obtain ⟨f, hf, hfiff⟩ := hM q hq
  obtain ⟨φ, hφ, hφiff⟩ := syntax_reduction α β hα hβ
  unfold ManyOneReducible
  refine ⟨fun n => φ (f n), hφ.comp hf, fun n => ?_⟩
  exact (hfiff n).trans ((phi_iff_halts α β hα hβ hind hB _).symm.trans (hφiff (f n)).symm)

end PresburgerPowers
