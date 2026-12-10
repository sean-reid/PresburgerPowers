import PresburgerPowers.Soundness.Clause

namespace PresburgerPowers

/-- Proposition 4.4: if `Φ_M` holds, `M` halts from `(0, 0, 0)`. -/
theorem halts_of_phi (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) (M : Machine) (h : Phi α β M) :
    M.Halts := by
  sorry

end PresburgerPowers
