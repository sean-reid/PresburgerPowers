import PresburgerPowers.Corollary.Hard

namespace PresburgerPowers

/-- The halting set of the codes of partial recursive functions at `0`, indexed by `ℕ`. -/
private def haltSet : ℕ → Prop := fun n => ((Denumerable.ofNat Nat.Partrec.Code n).eval 0).Dom

private theorem haltSet_re : REPred haltSet := by
  have hev : Partrec (fun p : Nat.Partrec.Code × ℕ => p.1.eval p.2) :=
    Nat.Partrec.Code.eval_part
  have hf : Partrec (fun n : ℕ => (Denumerable.ofNat Nat.Partrec.Code n).eval 0) :=
    hev.comp (Computable.pair (Computable.ofNat Nat.Partrec.Code) (Computable.const 0))
  exact Partrec.dom_re hf

private theorem haltSet_not_computable : ¬ComputablePred haltSet := by
  intro hc
  obtain ⟨g, hg, hpg⟩ := ComputablePred.computable_iff.mp hc
  apply ComputablePred.halting_problem 0
  rw [ComputablePred.computable_iff]
  refine ⟨fun c => g (Encodable.encode c), hg.comp Computable.encode, ?_⟩
  funext c
  have h := congrFun hpg (Encodable.encode c)
  change haltSet (Encodable.encode c) = (g (Encodable.encode c) = true) at h
  unfold haltSet at h
  rw [Denumerable.ofNat_encode] at h
  exact h

/-- Both sets of Corollary 3.1 are undecidable. This half does not use [klnow]. -/
theorem undecidable (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β)
    (hB : MatveevBound α β) (hM : MinskyHard) :
    ¬ComputablePred (TrueEA α β) ∧ ¬ComputablePred (TrueAE α β) := by
  have hEA : ¬ComputablePred (TrueEA α β) := by
    intro hc
    obtain ⟨f, hf, hfiff⟩ := trueEA_hard α β hα hβ hind hB hM haltSet haltSet_re
    obtain ⟨g, hg, hgiff⟩ := ComputablePred.computable_iff.mp hc
    apply haltSet_not_computable
    refine ComputablePred.computable_iff.mpr ⟨fun n => g (f n), hg.comp hf, ?_⟩
    funext n
    apply propext
    have h2 := congrFun hgiff (f n)
    change haltSet n ↔ g (f n) = true
    rw [← h2]
    exact hfiff n
  refine ⟨hEA, fun hAE => hEA ?_⟩
  convert hAE.not using 1
  funext φ
  apply propext
  simp only [TrueAE, TrueEA, not_forall, not_exists, not_not]

end PresburgerPowers
