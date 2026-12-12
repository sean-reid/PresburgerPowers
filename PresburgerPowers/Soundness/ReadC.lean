import PresburgerPowers.Soundness.ReadB
import PresburgerPowers.Soundness.ReadBPow

namespace PresburgerPowers

variable {α β : ℕ} {M : Machine} {n₀ : ℕ} {Y₀ Y A C : ℚ}

/-- `r_q` is an integer when `Y`, `A`, `C` are powers. -/
private lemma readC_rq_int (hβ : 1 < β) (hY₀ : Y₀ = (β : ℚ) ^ n₀) (hn₀ : 2 + M.R ≤ n₀)
    (hY : IsPow β Y) (hA : IsPow α A) (hC : IsPow β C) (q : Fin M.R) :
    ∃ z : ℤ, rq β M Y₀ q Y A C = z := by
  have hbne : (β : ℚ) ≠ 0 := by
    have : (1 : ℚ) < β := by exact_mod_cast hβ
    intro h; rw [h] at this; norm_num at this
  have hqR : (q : ℕ) < M.R := q.isLt
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨n, rfl⟩ := hY
  obtain ⟨c, rfl⟩ := hC
  obtain ⟨m, hm⟩ : ∃ m, n₀ = 3 + (q : ℕ) + m := ⟨n₀ - (3 + (q : ℕ)), by omega⟩
  have hS : Y₀ / (β : ℚ) ^ (3 + (q : ℕ)) = (β : ℚ) ^ m := by
    rw [hY₀, hm, pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ hbne)]
  refine ⟨(α : ℤ) ^ a - (β : ℤ) ^ n - (β : ℤ) ^ c - (β : ℤ) ^ m, ?_⟩
  unfold rq S
  rw [hS]
  push_cast
  ring

/-- Pure real contradiction: a power `a` of `β` and a gap `T < a / β`. -/
private lemma readC_core {b a T s c : ℚ} (hb : 2 ≤ b) (ha : 0 < a) (hT : T * b ≤ a)
    (hs2 : s < a + T) (hc : b ≤ c) (hs3 : c * a ≤ s) : False := by
  have h1 : b * a ≤ s := le_trans (mul_le_mul_of_nonneg_right hc ha.le) hs3
  have h2 : (b - 1) * a < T := by linarith
  have h3 : b * ((b - 1) * a) < b * T := mul_lt_mul_of_pos_left h2 (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hb) ha.le,
    mul_nonneg (mul_nonneg (sub_nonneg.2 hb) (by linarith : (0 : ℚ) ≤ b)) ha.le]

/-- Two distinct states cannot both have a nonnegative `r` below the level of the larger one. -/
private lemma readC_contra (hβ2 : 2 ≤ β) (hY0 : 0 < Y₀) {p p' : Fin M.R} (hpp : p < p')
    (h0 : 0 ≤ rq β M Y₀ p Y A C) (_h0' : 0 ≤ rq β M Y₀ p' Y A C)
    (hup : (β : ℚ) ^ (3 + M.R) * rq β M Y₀ p' Y A C < Y₀) : False := by
  have hb2 : (2 : ℚ) ≤ β := by exact_mod_cast hβ2
  have hb0 : (0 : ℚ) < β := by linarith
  have hpR : p'.val < M.R := p'.isLt
  have hpp' : p.val < p'.val := hpp
  have ha : 0 < S β M Y₀ p' := by unfold S; positivity
  obtain ⟨k, hk⟩ : ∃ k, p'.val = p.val + k := ⟨p'.val - p.val, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hS : S β M Y₀ p = (β : ℚ) ^ k * S β M Y₀ p' := by
    unfold S
    rw [hk]
    field_simp
    ring
  have hc : (β : ℚ) ≤ (β : ℚ) ^ k := le_self_pow₀ (by linarith) (by omega)
  have hT : Y₀ / (β : ℚ) ^ (3 + M.R) * β ≤ S β M Y₀ p' := by
    unfold S
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : (β : ℚ) ^ (4 + p'.val) ≤ (β : ℚ) ^ (3 + M.R) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have e : Y₀ * β * (β : ℚ) ^ (3 + p'.val) = Y₀ * (β : ℚ) ^ (4 + p'.val) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h5 hY0.le
  have hdef : ∀ r : Fin M.R, rq β M Y₀ r Y A C = (A - Y) - C - S β M Y₀ r := fun r => rfl
  rw [hdef] at h0 hup
  rw [hS] at h0
  have hT' : (A - Y) - C - S β M Y₀ p' < Y₀ / (β : ℚ) ^ (3 + M.R) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  exact readC_core (a := S β M Y₀ p') (T := Y₀ / (β : ℚ) ^ (3 + M.R)) (s := (A - Y) - C)
    (c := (β : ℚ) ^ k) hb2 ha hT (by linarith) hc (by linarith)

/-- Lemma 5.1(c). -/
theorem read_c (hβ : 1 < β) (hY₀ : Y₀ = (β : ℚ) ^ n₀) (hn₀ : 2 + M.R ≤ n₀) (hY : IsPow β Y)
    (hA : IsPow α A) (hC : IsPow β C) (q : Fin M.R) {X₁ X₂ : ℚ} (h₁ : IsZPow β X₁)
    (h₂ : IsZPow β X₂) (h : Pat β M Y₀ q Y A C X₁ X₂) :
    Leading β X₁ (rq β M Y₀ q Y A C) ∧ Leading β X₂ (rq β M Y₀ q Y A C - X₁) ∧
      (∀ q' : Fin M.R, q' ≠ q → ∀ X₁' X₂' : ℚ, IsZPow β X₁' → IsZPow β X₂' →
        ¬ Pat β M Y₀ q' Y A C X₁' X₂') ∧
      State β M Y₀ q Y A C ∧ DetQ β M Y₀ q Y A C ((β : ℚ) * X₁) ((β : ℚ) ^ 2 * X₂) := by
  have hβ2 : 2 ≤ β := by omega
  have hb2 : (2 : ℚ) ≤ β := by exact_mod_cast hβ2
  have hb0 : (0 : ℚ) < β := by linarith
  have hY0 : 0 < Y₀ := by rw [hY₀]; positivity
  obtain ⟨-, -, c₁, c₂, hX1e, hX2e, -, -⟩ := (read_b hβ hY₀ hn₀ hY hA hC q h₁ h₂).mp h
  obtain ⟨-, hP1, hP2⟩ := read_b_pow hβ hY₀ hn₀ hY hA hC q hX1e hX2e h
  have hX1pos : 0 < X₁ := by obtain ⟨n, hn⟩ := hP1; rw [hn]; positivity
  have hX2pos : 0 < X₂ := by obtain ⟨n, hn⟩ := hP2; rw [hn]; positivity
  have hdef : rq β M Y₀ q Y A C = (A - Y) - C - S β M Y₀ q := rfl
  obtain ⟨zr, hzr⟩ := readC_rq_int hβ hY₀ hn₀ hY hA hC q
  obtain ⟨z1, hz1⟩ : ∃ z : ℤ, X₁ = z := by
    obtain ⟨n, hn⟩ := hP1; exact ⟨(β : ℤ) ^ n, by rw [hn]; push_cast; ring⟩
  obtain ⟨z2, hz2⟩ : ∃ z : ℤ, X₂ = z := by
    obtain ⟨n, hn⟩ := hP2; exact ⟨(β : ℤ) ^ n, by rw [hn]; push_cast; ring⟩
  unfold Pat at h
  obtain ⟨-, -, hP3, hX2X1, hX12, hl⟩ := h
  have hl0 : 0 ≤ rq β M Y₀ q Y A C - X₁ - X₂ := by linarith
  have hint : (β : ℚ) * (rq β M Y₀ q Y A C - X₁ - X₂) + 1 ≤ X₂ := by
    have e1 : (β : ℤ) * (zr - z1 - z2) < z2 := by
      have : (((β : ℤ) * (zr - z1 - z2) : ℤ) : ℚ) < (z2 : ℚ) := by
        push_cast
        rw [hzr, hz1, hz2] at hl
        linarith
      exact_mod_cast this
    have e2 : (β : ℤ) * (zr - z1 - z2) + 1 ≤ z2 := by omega
    have e3 : (((β : ℤ) * (zr - z1 - z2) + 1 : ℤ) : ℚ) ≤ (z2 : ℚ) := by exact_mod_cast e2
    push_cast at e3
    rw [hzr, hz1, hz2]
    linarith
  have hr0 : 0 ≤ rq β M Y₀ q Y A C := by linarith
  have e1 : 2 * (rq β M Y₀ q Y A C - X₁ - X₂) ≤ (β : ℚ) * (rq β M Y₀ q Y A C - X₁ - X₂) :=
    mul_le_mul_of_nonneg_right hb2 hl0
  have e2 : 2 * X₂ ≤ (β : ℚ) * X₂ := mul_le_mul_of_nonneg_right hb2 hX2pos.le
  have hrlt2 : rq β M Y₀ q Y A C < 2 * X₁ := by linarith
  have hrX1 : X₁ ≤ rq β M Y₀ q Y A C := by linarith
  have hβX1 : 2 * X₁ ≤ (β : ℚ) * X₁ := mul_le_mul_of_nonneg_right hb2 hX1pos.le
  have hLeading1 : Leading β X₁ (rq β M Y₀ q Y A C) := by
    unfold Leading
    exact ⟨hP1, hrX1, by linarith⟩
  have hLeading2 : Leading β X₂ (rq β M Y₀ q Y A C - X₁) := by
    unfold Leading
    exact ⟨hP2, by linarith, by linarith⟩
  have huniq : ∀ q' : Fin M.R, q' ≠ q → ∀ X₁' X₂' : ℚ, IsZPow β X₁' → IsZPow β X₂' →
      ¬ Pat β M Y₀ q' Y A C X₁' X₂' := by
    intro q' hq' X₁' X₂' _ h₂' hP'
    have hX2'pos : 0 < X₂' := by
      obtain ⟨k, hk⟩ := h₂'
      rw [hk]
      exact zpow_pos hb0 k
    unfold Pat at hP'
    obtain ⟨-, -, hP3', hX2X1', hX12', -⟩ := hP'
    have hm := mul_pos hb0 hX2'pos
    have h0' : 0 ≤ rq β M Y₀ q' Y A C := by linarith
    rcases lt_or_gt_of_ne hq' with hlt | hgt
    · exact readC_contra hβ2 hY0 hlt h0' hr0 hP3
    · exact readC_contra hβ2 hY0 hgt hr0 h0' hP3'
  have hTS : Y₀ / (β : ℚ) ^ (3 + M.R) ≤ S β M Y₀ q := by
    unfold S
    apply div_le_div_of_nonneg_left hY0.le (by positivity)
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have hrT : rq β M Y₀ q Y A C < Y₀ / (β : ℚ) ^ (3 + M.R) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hState : State β M Y₀ q Y A C := by
    unfold State
    constructor <;> linarith
  have hDetQ : DetQ β M Y₀ q Y A C ((β : ℚ) * X₁) ((β : ℚ) ^ 2 * X₂) := by
    unfold DetQ ρq
    have e3 : 2 * ((β : ℚ) * X₂) ≤ (β : ℚ) ^ 2 * X₂ := by nlinarith [mul_pos hb0 hX2pos]
    have e4 : 0 ≤ (β : ℚ) ^ 2 * (rq β M Y₀ q Y A C - X₁ - X₂) :=
      mul_nonneg (by positivity) hl0
    have e5 : (β : ℚ) * (rq β M Y₀ q Y A C) ≤ (β : ℚ) * (rq β M Y₀ q Y A C) := le_refl _
    have e6 : (β : ℚ) * X₁ ≤ (β : ℚ) * rq β M Y₀ q Y A C :=
      mul_le_mul_of_nonneg_left hrX1 hb0.le
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  exact ⟨hLeading1, hLeading2, huniq, hState, hDetQ⟩

end PresburgerPowers
