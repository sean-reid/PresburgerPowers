import PresburgerPowers.Corollary.Syntax.PiecesPrimrec

namespace PresburgerPowers.Build

/-- `rowF`, `predF` and `initF` are primitive recursive. -/
theorem rows_primrec (β : ℕ) :
    Primrec (fun x : ℕ × ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) => rowF β x.1 x.2.1 x.2.2.1 x.2.2.2) ∧
    Primrec₂ (predF β) ∧ Primrec₂ (initF β) := by
  sorry

end PresburgerPowers.Build
