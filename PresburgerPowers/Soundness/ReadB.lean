import PresburgerPowers.Soundness.Defs

namespace PresburgerPowers

variable {α β : ℕ} {M : Machine} {n₀ : ℕ} {Y₀ Y A C : ℚ}

/-- An integer power of `γ > 1` is either at least `1` and a natural power of `γ`, or below `1`
with `x * γ ≤ 1`. -/
lemma readB_zpow_dich {γ : ℕ} (hγ : 1 < γ) {x : ℚ} (h : IsZPow γ x) :
    (1 ≤ x ∧ ∃ n : ℕ, x = (γ : ℚ) ^ n) ∨ (x < 1 ∧ x * γ ≤ 1) := by
  obtain ⟨k, rfl⟩ := h
  have hb : (1 : ℚ) < γ := by exact_mod_cast hγ
  have hne : (γ : ℚ) ≠ 0 := by
    have : (0 : ℚ) < γ := by linarith
    exact this.ne'
  rcases le_or_gt 0 k with hk | hk
  · left
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    exact ⟨one_le_zpow₀ hb.le hk, n, by rw [zpow_natCast]⟩
  · right
    refine ⟨zpow_lt_one_of_neg₀ hb hk, ?_⟩
    rw [← zpow_add_one₀ hne]
    exact zpow_le_one_of_nonpos₀ hb.le (by omega)

/-- An integer strictly between `0` and `1` does not exist. -/
lemma readB_int_gap (w : ℤ) (h0 : (0 : ℚ) < w) (h1 : (w : ℚ) < 1) : False := by
  have a : (0 : ℤ) < w := by exact_mod_cast h0
  have b : w < 1 := by exact_mod_cast h1
  omega

/-- Lemma 5.1(b). -/
theorem read_b (hβ : 1 < β) (hY₀ : Y₀ = (β : ℚ) ^ n₀) (hn₀ : 2 + M.R ≤ n₀) (hY : IsPow β Y)
    (hA : IsPow α A) (hC : IsPow β C) (q : Fin M.R) {X₁ X₂ : ℚ} (h₁ : IsZPow β X₁)
    (h₂ : IsZPow β X₂) :
    Pat β M Y₀ q Y A C X₁ X₂ ↔
      Y₀ ≤ C ∧ C < Y ∧ ∃ c₁ c₂ : ℕ,
        X₁ = Y₀ / (β : ℚ) ^ (4 + M.R + c₁) ∧ X₂ = X₁ / (β : ℚ) ^ (1 + c₂) ∧
        0 ≤ rq β M Y₀ q Y A C - X₁ - X₂ ∧ rq β M Y₀ q Y A C - X₁ - X₂ < X₂ / β := by
  have hb1 : (1 : ℚ) < β := by exact_mod_cast hβ
  have hb2 : (2 : ℚ) ≤ β := by exact_mod_cast (show 2 ≤ β by omega)
  have hβ0 : (0 : ℚ) < β := by linarith
  have hβne : (β : ℚ) ≠ 0 := hβ0.ne'
  have hY₀pos : 0 < Y₀ := by rw [hY₀]; exact pow_pos hβ0 _
  have hX1pos : 0 < X₁ := by
    obtain ⟨k, hk⟩ := h₁
    rw [hk]
    exact zpow_pos hβ0 k
  have hX2pos : 0 < X₂ := by
    obtain ⟨k, hk⟩ := h₂
    rw [hk]
    exact zpow_pos hβ0 k
  -- `rq` is an integer
  have hr : ∃ z : ℤ, rq β M Y₀ q Y A C = z := by
    obtain ⟨ka, hka⟩ := hA
    obtain ⟨m, hm⟩ := hY
    obtain ⟨j, hj⟩ := hC
    have hq : 3 + q.val ≤ n₀ := by have := q.isLt; omega
    have hS : Y₀ / (β : ℚ) ^ (3 + q.val) = (β : ℚ) ^ (n₀ - (3 + q.val)) := by
      have h1 : (β : ℚ) ^ n₀ = (β : ℚ) ^ (3 + q.val) * (β : ℚ) ^ (n₀ - (3 + q.val)) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hY₀, h1, mul_div_cancel_left₀ _ (pow_ne_zero _ hβne)]
    refine ⟨(α : ℤ) ^ ka - (β : ℤ) ^ m - (β : ℤ) ^ j - (β : ℤ) ^ (n₀ - (3 + q.val)), ?_⟩
    unfold rq S
    rw [hS, hka, hm, hj]
    push_cast
    ring
  unfold Pat
  obtain ⟨z, hz⟩ := hr
  generalize rq β M Y₀ q Y A C = r at hz ⊢
  constructor
  · rintro ⟨hC1, hC2, hP3, hX2X1, hX12, hl⟩
    have hl0 : 0 ≤ r - X₁ - X₂ := by linarith
    have hlβ : (r - X₁ - X₂) * β < X₂ := by linarith [mul_comm (β : ℚ) (r - X₁ - X₂)]
    have e1 : X₂ * 2 ≤ X₂ * β := mul_le_mul_of_nonneg_left hb2 hX2pos.le
    have e2 : (r - X₁ - X₂) * 2 ≤ (r - X₁ - X₂) * β := mul_le_mul_of_nonneg_left hb2 hl0
    have e3 : X₁ * 2 ≤ X₁ * β := mul_le_mul_of_nonneg_left hb2 hX1pos.le
    refine ⟨hC1, hC2, ?_⟩
    rcases readB_zpow_dich hβ h₂ with ⟨hX2one, b, hXb⟩ | ⟨hX2lt, hX2b⟩
    swap
    · exfalso
      rcases readB_zpow_dich hβ h₁ with ⟨hX1one, a, hXa⟩ | ⟨hX1lt, hX1b⟩
      · have hw : ((z - (β : ℤ) ^ a : ℤ) : ℚ) = r - X₁ := by
          push_cast
          rw [← hz, hXa]
        apply readB_int_gap (z - (β : ℤ) ^ a)
        · rw [hw]; linarith
        · rw [hw]; linarith
      · apply readB_int_gap z
        · rw [← hz]; linarith
        · rw [← hz]; linarith
    · have hX1ge : β * 1 ≤ β * X₂ := mul_le_mul_of_nonneg_left hX2one hβ0.le
      rcases readB_zpow_dich hβ h₁ with ⟨hX1one, a, hXa⟩ | ⟨hX1lt, hX1b⟩
      swap
      · exfalso
        linarith
      subst hXa
      subst hXb
      have hab : b + 1 ≤ a := by
        have : (β : ℚ) ^ (b + 1) ≤ (β : ℚ) ^ a := by
          rw [pow_succ, mul_comm]
          exact hX2X1
        exact (pow_le_pow_iff_right₀ hb1).1 this
      have hna : 3 + M.R + a < n₀ := by
        have h5 : (β : ℚ) ^ (3 + M.R) * (β : ℚ) ^ a ≤ (β : ℚ) ^ (3 + M.R) * r :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_pos hβ0 _).le
        have h6 : (β : ℚ) ^ (3 + M.R + a) < Y₀ := by
          rw [pow_add]
          linarith [mul_comm ((β : ℚ) ^ a) ((β : ℚ) ^ (3 + M.R))]
        rw [hY₀] at h6
        exact (pow_lt_pow_iff_right₀ hb1).1 h6
      refine ⟨n₀ - (4 + M.R + a), a - 1 - b, ?_, ?_, ?_, ?_⟩
      · have e : (β : ℚ) ^ n₀ = (β : ℚ) ^ (4 + M.R + (n₀ - (4 + M.R + a))) * (β : ℚ) ^ a := by
          rw [← pow_add]
          congr 1
          omega
        rw [hY₀, e, mul_div_cancel_left₀ _ (pow_ne_zero _ hβne)]
      · have e2 : (β : ℚ) ^ a = (β : ℚ) ^ (1 + (a - 1 - b)) * (β : ℚ) ^ b := by
          rw [← pow_add]
          congr 1
          omega
        rw [e2, mul_div_cancel_left₀ _ (pow_ne_zero _ hβne)]
      · linarith
      · rw [lt_div_iff₀ hβ0]
        linarith
  · rintro ⟨hC1, hC2, c₁, c₂, hX1e, hX2e, hl0, hlt⟩
    have hX1m : X₁ * (β : ℚ) ^ (4 + M.R + c₁) = Y₀ := by
      rw [hX1e]
      exact div_mul_cancel₀ _ (pow_ne_zero _ hβne)
    have hX2m : X₂ * (β : ℚ) ^ (1 + c₂) = X₁ := by
      rw [hX2e]
      exact div_mul_cancel₀ _ (pow_ne_zero _ hβne)
    have hQ1 : (1 : ℚ) ≤ (β : ℚ) ^ c₁ := one_le_pow₀ hb1.le
    have hQ2 : (1 : ℚ) ≤ (β : ℚ) ^ c₂ := one_le_pow₀ hb1.le
    have hP : (β : ℚ) ^ (4 + M.R + c₁) = (β : ℚ) ^ (3 + M.R) * β * (β : ℚ) ^ c₁ := by ring
    have hP' : (β : ℚ) ^ (1 + c₂) = β * (β : ℚ) ^ c₂ := by ring
    have hX1eq : X₁ = X₂ * ((β : ℚ) * (β : ℚ) ^ c₂) := by
      rw [← hP', hX2m]
    have hX2X1 : (β : ℚ) * X₂ ≤ X₁ := by
      rw [hX1eq]
      nlinarith [mul_nonneg (mul_nonneg hX2pos.le hβ0.le) (sub_nonneg.2 hQ2)]
    have hl1 : (r - X₁ - X₂) * β < X₂ := (lt_div_iff₀ hβ0).1 hlt
    have hX12 : X₁ + X₂ ≤ r := by linarith
    have e1 : X₂ * 2 ≤ X₂ * β := mul_le_mul_of_nonneg_left hb2 hX2pos.le
    have e2 : (r - X₁ - X₂) * 2 ≤ (r - X₁ - X₂) * β := mul_le_mul_of_nonneg_left hb2 hl0
    have hr2 : r < 2 * X₁ := by linarith
    have hβe : (2 : ℚ) ≤ β * (β : ℚ) ^ c₁ := by
      nlinarith [mul_le_mul_of_nonneg_left hQ1 hβ0.le]
    have hQpos : (0 : ℚ) < (β : ℚ) ^ (3 + M.R) := pow_pos hβ0 _
    have hY₀eq : Y₀ = X₁ * ((β : ℚ) ^ (3 + M.R) * β * (β : ℚ) ^ c₁) := by
      rw [← hX1m, hP]
    have hP3 : (β : ℚ) ^ (3 + M.R) * r < Y₀ := by
      have h7 : (β : ℚ) ^ (3 + M.R) * r < (β : ℚ) ^ (3 + M.R) * (2 * X₁) :=
        mul_lt_mul_of_pos_left hr2 hQpos
      have h8 : (β : ℚ) ^ (3 + M.R) * (2 * X₁) ≤
          X₁ * ((β : ℚ) ^ (3 + M.R) * β * (β : ℚ) ^ c₁) := by
        nlinarith [mul_nonneg (mul_nonneg hX1pos.le hQpos.le) (sub_nonneg.2 hβe)]
      linarith
    refine ⟨hC1, hC2, hP3, hX2X1, hX12, ?_⟩
    linarith [mul_comm (β : ℚ) (r - X₁ - X₂)]

end PresburgerPowers
