import PresburgerPowers.Soundness.Defs

namespace PresburgerPowers

variable {α β : ℕ} {M : Machine} {n₀ : ℕ} {Y₀ Y A C : ℚ}

/-- Lemma 4.1(d). -/
theorem read_d (hβ : 1 < β) (hY₀ : Y₀ = (β : ℚ) ^ n₀) (hn₀ : 2 + M.R ≤ n₀) (hY : IsPow β Y)
    (hA : IsPow α A) (hC : IsPow β C) (q : Fin M.R) (h : State β M Y₀ q Y A C) :
    ∃! p : ℚ × ℚ, IsPow β p.1 ∧ IsPow β p.2 ∧ DetQ β M Y₀ q Y A C p.1 p.2 := by
  sorry

end PresburgerPowers
