import PresburgerPowers.Soundness.Defs

namespace PresburgerPowers

variable {α β : ℕ} {M : Machine} {n₀ : ℕ} {Y₀ Y A C : ℚ}

/-- Lemma 4.1(a): `det(Y; A, C)` holds for exactly one pair, `A` the power of `α` in `(Y, αY]`
and `C` the leading power of `β` in `A - Y`. -/
theorem read_a (hα : 1 < α) (hβ : 1 < β) (hY : IsPow β Y) :
    ∃! p : ℚ × ℚ, IsPow α p.1 ∧ IsPow β p.2 ∧ Det α β Y p.1 p.2 := by
  sorry

end PresburgerPowers
