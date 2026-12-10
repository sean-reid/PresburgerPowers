import PresburgerPowers.Soundness.Defs

namespace PresburgerPowers

variable {α β : ℕ} {M : Machine} {n₀ : ℕ} {Y₀ Y A C : ℚ}

/-- An integer strictly between `0` and `1` does not exist. -/
private lemma no_int_between {x : ℚ} (hx : ∃ z : ℤ, x = z) (h0 : 0 < x) (h1 : x < 1) :
    False := by
  obtain ⟨z, rfl⟩ := hx
  have h0' : (0:ℤ) < z := by exact_mod_cast h0
  have h1' : z < 1 := by exact_mod_cast h1
  omega

/-- A power of `b ≥ 1` with exponent at most `-1` times `b` is at most `1`. -/
private lemma mul_zpow_le_one {b : ℚ} (hb : 1 ≤ b) {e : ℤ} (he : e ≤ -1) :
    b * b ^ e ≤ 1 := by
  have hb0 : b ≠ 0 := (by linarith : (0:ℚ) < b).ne'
  calc b * b ^ e = b ^ (e + 1) := by rw [zpow_add_one₀ hb0]; ring
    _ ≤ b ^ (0:ℤ) := zpow_le_zpow_right₀ hb (by omega)
    _ = 1 := zpow_zero b

theorem read_b_pow (hβ : 1 < β) (hY₀ : Y₀ = (β : ℚ) ^ n₀) (hn₀ : 2 + M.R ≤ n₀)
    (hY : IsPow β Y) (hA : IsPow α A) (hC : IsPow β C) (q : Fin M.R) {X₁ X₂ : ℚ} {c₁ c₂ : ℕ}
    (hX₁ : X₁ = Y₀ / (β : ℚ) ^ (4 + M.R + c₁)) (hX₂ : X₂ = X₁ / (β : ℚ) ^ (1 + c₂))
    (h : Pat β M Y₀ q Y A C X₁ X₂) :
    5 + M.R + c₁ + c₂ ≤ n₀ ∧ IsPow β X₁ ∧ IsPow β X₂ := by
  have hβ2 : 2 ≤ β := hβ
  have hb2 : (2:ℚ) ≤ β := by exact_mod_cast hβ2
  have hb0 : (0:ℚ) < β := by linarith
  have hbne : (β:ℚ) ≠ 0 := hb0.ne'
  have hqR : (q:ℕ) < M.R := q.isLt
  -- `r_q` is an integer, since `Y₀ β^{-3-q}` is a natural power of `β`.
  have hr : ∃ z : ℤ, rq β M Y₀ q Y A C = z := by
    obtain ⟨a, rfl⟩ := hA
    obtain ⟨n, rfl⟩ := hY
    obtain ⟨c, rfl⟩ := hC
    obtain ⟨m, hm⟩ : ∃ m, n₀ = 3 + (q:ℕ) + m := ⟨n₀ - (3 + (q:ℕ)), by omega⟩
    have hS : Y₀ / (β:ℚ) ^ (3 + (q:ℕ)) = (β:ℚ) ^ m := by
      rw [hY₀, hm, pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ hbne)]
    refine ⟨(α:ℤ) ^ a - (β:ℤ) ^ n - (β:ℤ) ^ c - (β:ℤ) ^ m, ?_⟩
    unfold rq S
    rw [hS]
    push_cast
    ring
  obtain ⟨e₁, he₁⟩ : ∃ e : ℤ, e = (n₀:ℤ) - ((4 + M.R + c₁ : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e : ℤ, e = e₁ - ((1 + c₂ : ℕ) : ℤ) := ⟨_, rfl⟩
  have hX₁e : X₁ = (β:ℚ) ^ e₁ := by
    rw [he₁, hX₁, hY₀, zpow_sub₀ hbne, zpow_natCast, zpow_natCast]
  have hX₂e : X₂ = (β:ℚ) ^ e₂ := by
    rw [he₂, hX₂, hX₁e, zpow_sub₀ hbne, zpow_natCast]
  have hX₁pos : 0 < X₁ := by rw [hX₁e]; positivity
  have hX₂pos : 0 < X₂ := by rw [hX₂e]; positivity
  unfold Pat at h
  obtain ⟨-, -, -, h1, h2, h3⟩ := h
  obtain ⟨z, hz⟩ := hr
  rw [hz] at h2 h3
  have hnn : 0 ≤ e₂ := by
    by_contra hneg
    have hle₂ : e₂ ≤ -1 := by omega
    have hbX₂ : (β:ℚ) * X₂ ≤ 1 := by
      rw [hX₂e]; exact mul_zpow_le_one (by linarith) hle₂
    have hX₂half : 2 * X₂ ≤ 1 := by nlinarith
    rcases le_or_gt 0 e₁ with hE | hE
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hE
      have hint : ∃ w : ℤ, (z:ℚ) - X₁ = w :=
        ⟨z - (β:ℤ) ^ k, by rw [hX₁e, hk, zpow_natCast]; push_cast; ring⟩
      refine no_int_between hint (by linarith) ?_
      by_contra hcon
      have hcon := not_lt.mp hcon
      nlinarith [mul_le_mul_of_nonneg_left hcon hb0.le]
    · have hle₁ : e₁ ≤ -1 := by omega
      have hbX₁ : (β:ℚ) * X₁ ≤ 1 := by
        rw [hX₁e]; exact mul_zpow_le_one (by linarith) hle₁
      have hX₁half : 2 * X₁ ≤ 1 := by nlinarith
      have hX₂q : 2 * X₂ ≤ 1 / 2 := by nlinarith
      refine no_int_between ⟨z, rfl⟩ (by linarith) ?_
      by_contra hcon
      have hcon := not_lt.mp hcon
      nlinarith [mul_le_mul_of_nonneg_left hcon hb0.le]
  refine ⟨by omega, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ e₁)
    exact ⟨k, by rw [hX₁e, hk, zpow_natCast]⟩
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hnn
    exact ⟨k, by rw [hX₂e, hk, zpow_natCast]⟩

end PresburgerPowers
