import PresburgerPowers.Sentences

namespace PresburgerPowers

open Computability

private theorem upper_F_primrec :
    Primrec (fun x : Formula × ℕ => ((x.1, (Nat.unpair x.2).1, (Nat.unpair x.2).2) :
      Formula × ℕ × ℕ)) :=
  Primrec.pair Primrec.fst
    (Primrec.pair (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))

private theorem upper_key (α β : ℕ) (g : Formula × ℕ × ℕ → Bool)
    (hgeq : (fun x : Formula × ℕ × ℕ =>
      ∃ (y : Fin 5 → ℕ) (a : Fin 2 → ℕ), ¬x.1.Holds (assign α β x.2.1 x.2.2 y a)) =
        fun a => g a = true) (φ : Formula) (n : ℕ) :
    ((!g (φ, (Nat.unpair n).1, (Nat.unpair n).2)) = true) ↔
      ¬ ∃ (y : Fin 5 → ℕ) (a : Fin 2 → ℕ),
        ¬φ.Holds (assign α β (Nat.unpair n).1 (Nat.unpair n).2 y a) := by
  have h := congrFun hgeq (φ, (Nat.unpair n).1, (Nat.unpair n).2)
  simp only at h
  rw [h]
  generalize g (φ, (Nat.unpair n).1, (Nat.unpair n).2) = b
  cases b <;> simp

private def upperPF (g : Formula × ℕ × ℕ → Bool) (φ : Formula) : ℕ →. Bool :=
  fun n => Part.some (!g (φ, (Nat.unpair n).1, (Nat.unpair n).2))

/-- The true sentences of the first prefix form an r.e. set, given the decidability of the
existential theory. -/
theorem trueEA_re (α β : ℕ) (hK : ExistentialDecidable α β) : REPred (TrueEA α β) := by
  obtain ⟨g, hg, hgeq⟩ := ComputablePred.computable_iff.mp hK
  have hG : Computable (fun x : Formula × ℕ =>
      (!g (x.1, (Nat.unpair x.2).1, (Nat.unpair x.2).2))) :=
    Primrec.not.to_comp.comp (hg.comp upper_F_primrec.to_comp)
  have hR : REPred (fun φ : Formula => (Nat.rfind (upperPF g φ)).Dom) :=
    Partrec.dom_re (Partrec.rfind (Computable.partrec hG))
  refine REPred.of_eq hR ?_
  intro φ
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨n, hn, -⟩
    have h1 := (upper_key α β g hgeq φ n).mp (Part.mem_some_iff.mp hn).symm
    refine ⟨(Nat.unpair n).1, (Nat.unpair n).2, fun y a => ?_⟩
    by_contra hc
    exact h1 ⟨y, a, hc⟩
  · rintro ⟨y₀, yₛ, h⟩
    refine ⟨Nat.pair y₀ yₛ, ?_, fun _ => ?_⟩
    · dsimp only [upperPF]
      rw [Part.mem_some_iff]
      symm
      refine (upper_key α β g hgeq φ (Nat.pair y₀ yₛ)).mpr ?_
      rw [Nat.unpair_pair]
      rintro ⟨y, a, hc⟩
      exact hc (h y a)
    · simp [upperPF]

end PresburgerPowers
