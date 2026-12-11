import PresburgerPowers.Corollary.Syntax.Atoms
import PresburgerPowers.Corollary.Syntax.Connectives

namespace PresburgerPowers.Build

/-- `Init` for the machine of a program. -/
theorem init_denotes (β : ℕ) (hβ : 0 < β) (p : Program) (v : Fin 9 → ℤ)
    (q : Fin (Program.toMachine p).R) :
    Denotes v (initF β p q.val)
      (Init β (Program.toMachine p) (v 0 : ℚ) q (v 4 : ℚ) (v 5 : ℚ)) := by
  sorry

end PresburgerPowers.Build
