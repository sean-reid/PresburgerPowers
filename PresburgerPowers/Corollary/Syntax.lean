import PresburgerPowers.Corollary.Syntax.Matrix
import PresburgerPowers.Corollary.Syntax.Reindex
import PresburgerPowers.Corollary.Syntax.MatrixPrimrec

namespace PresburgerPowers

private theorem holds_of_denotes {v : Fin 9 → ℤ} {φ : Formula} {P : Prop}
    (h : Denotes v φ P) : (φ.Holds v ↔ P) := by
  unfold Denotes at h
  obtain ⟨P', h1, h2⟩ := h []
  unfold Formula.Holds
  rw [h1]
  exact h2

/-- `Φ_M` as a sentence of the first prefix, computably from the program: Section 4 of the paper,
with every atom multiplied through by the power of `β` that clears its denominators. -/
theorem syntax_reduction (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) :
    ∃ φ : Program → Formula, Computable φ ∧
      ∀ p, TrueEA α β (φ p) ↔ Phi α β (Program.toMachine p) := by
  have key : ∀ (p : Program) (y₀ yₛ : ℕ) (y : Fin 5 → ℕ) (a : Fin 2 → ℕ),
      Formula.Holds (assign α β y₀ yₛ y a) (Build.matrixF α β p) ↔
        PhiMatrix α β (Program.toMachine p) fun i => (assign α β y₀ yₛ y a i : ℚ) := by
    intro p y₀ yₛ y a
    exact holds_of_denotes (Build.matrix_denotes α β (by omega) p _)
  refine ⟨Build.matrixF α β, (Build.matrix_primrec α β).to_comp, fun p => ?_⟩
  rw [phi_iff_matrix]
  unfold TrueEA
  simp only [key]

end PresburgerPowers
