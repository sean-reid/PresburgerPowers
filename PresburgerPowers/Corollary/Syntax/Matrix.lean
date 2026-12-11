import PresburgerPowers.Corollary.Syntax.Basic
import PresburgerPowers.Corollary.Syntax.Rows
import PresburgerPowers.Corollary.Syntax.Init

namespace PresburgerPowers.Build

/-- The formula of a program denotes the matrix of `Φ_M`. -/
theorem matrix_denotes (α β : ℕ) (hβ : 0 < β) (p : Program) (v : Fin 9 → ℤ) :
    Denotes v (matrixF α β p) (PhiMatrix α β (Program.toMachine p) fun i => (v i : ℚ)) := by
  sorry

end PresburgerPowers.Build
