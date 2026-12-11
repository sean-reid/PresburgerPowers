import PresburgerPowers.Corollary.Hard
import PresburgerPowers.Corollary.Upper

namespace PresburgerPowers

/-- Corollary 3.1 of the paper: for multiplicatively independent `α, β > 1`, the true sentences of
the first prefix form a `Σ₁`-complete set and those of the second a `Π₁`-complete set. -/
theorem sigma_one_complete (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β)
    (hB : MatveevBound α β) (hM : MinskyHard) (hK : ExistentialDecidable α β) :
    SigmaOneComplete (TrueEA α β) ∧ PiOneComplete (TrueAE α β) := by
  have hre : REPred (TrueEA α β) := trueEA_re α β hK
  have hhard : ∀ q : ℕ → Prop, REPred q → ManyOneReducible q (TrueEA α β) :=
    fun q hq => trueEA_hard α β hα hβ hind hB hM q hq
  have hneg : ∀ φ : Formula, ¬TrueAE α β φ ↔ TrueEA α β φ := by
    intro φ
    unfold TrueAE TrueEA
    simp only [not_forall, not_exists, not_not]
  have hre' : REPred (fun φ : Formula => ¬TrueAE α β φ) :=
    REPred.of_eq hre (fun φ => (hneg φ).symm)
  have hhard' : ∀ q : ℕ → Prop, REPred q → ManyOneReducible q (fun φ : Formula => ¬TrueAE α β φ) := by
    intro q hq
    obtain ⟨f, hf, hiff⟩ := hhard q hq
    exact ⟨f, hf, fun n => (hiff n).trans (hneg (f n)).symm⟩
  exact ⟨⟨hre, hhard⟩, ⟨hre', hhard'⟩⟩

end PresburgerPowers
