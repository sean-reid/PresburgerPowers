import PresburgerPowers.Completeness.Defs
import PresburgerPowers.Soundness.BlockUnique

namespace PresburgerPowers

/-- `β^N = α^{Nθ}` in `ℝ`. -/
lemma corr_pow_theta {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (N : ℕ) :
    (β : ℝ) ^ N = (α : ℝ) ^ ((N : ℝ) * θ α β) := by
  have hα' : (1 : ℝ) < α := by exact_mod_cast hα
  have h1 : (α : ℝ) ^ (θ α β) = β :=
    Real.rpow_logb (by linarith) (ne_of_gt hα') (by exact_mod_cast (by omega : 0 < β))
  rw [mul_comm, Real.rpow_mul (by linarith), h1, Real.rpow_natCast]

/-- `Nθ` is not an integer for `N ≥ 1`. -/
lemma corr_not_int {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β) {N : ℕ}
    (hN : 1 ≤ N) (j : ℤ) : (N : ℝ) * θ α β ≠ j := by
  intro h
  have hp := corr_pow_theta hα hβ N
  rw [h, Real.rpow_intCast] at hp
  have hα' : (1 : ℝ) < α := by exact_mod_cast hα
  have hβ1 : (1 : ℝ) ≤ (β : ℝ) ^ N := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ β))
  have hj : 0 ≤ j := by
    by_contra hneg
    have hneg' : j < 0 := not_le.mp hneg
    have : (α : ℝ) ^ j < 1 := zpow_lt_one_of_neg₀ hα' hneg'
    linarith
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  rw [zpow_natCast] at hp
  have hnat : α ^ m = β ^ N := by exact_mod_cast hp.symm
  have := (hind m N hnat).2
  omega

/-- The fractional part of `Nθ` lies in `(0, 1)` for `N ≥ 1`. -/
lemma corr_fract_mem {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β) {N : ℕ}
    (hN : 1 ≤ N) : 0 < Int.fract ((N : ℝ) * θ α β) ∧ Int.fract ((N : ℝ) * θ α β) < 1 := by
  refine ⟨?_, Int.fract_lt_one _⟩
  have hf : Int.fract ((N : ℝ) * θ α β) = (N : ℝ) * θ α β - ⌊(N : ℝ) * θ α β⌋ := rfl
  have hne := corr_not_int hα hβ hind hN ⌊(N : ℝ) * θ α β⌋
  have hnn := Int.fract_nonneg ((N : ℝ) * θ α β)
  rcases lt_or_eq_of_le hnn with h | h
  · exact h
  · exact absurd (by linarith [hf]) hne

/-- The power of `α` in `(β^N, αβ^N]` is `α^{⌊Nθ⌋+1}`. -/
lemma corr_alpha_pow {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (N k : ℕ) :
    ((β : ℝ) ^ N < (α : ℝ) ^ k ∧ (α : ℝ) ^ k ≤ (α : ℝ) * (β : ℝ) ^ N) ↔
      (k : ℤ) = ⌊(N : ℝ) * θ α β⌋ + 1 := by
  have hα' : (1 : ℝ) < α := by exact_mod_cast hα
  set z : ℝ := (N : ℝ) * θ α β with hz
  rw [corr_pow_theta hα hβ N, ← hz]
  have e1 : (α : ℝ) ^ z < (α : ℝ) ^ k ↔ z < k := by
    rw [← Real.rpow_natCast]; exact Real.rpow_lt_rpow_left_iff hα'
  have e2 : (α : ℝ) ^ k ≤ (α : ℝ) ^ (z + 1) ↔ (k : ℝ) ≤ z + 1 := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_left_iff hα'
  have e3 : (α : ℝ) * (α : ℝ) ^ z = (α : ℝ) ^ (z + 1) := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]; ring
  rw [e3]
  have hfl := Int.floor_le z
  have hfl2 := Int.lt_floor_add_one z
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := e1.mp h1
    have h2' := e2.mp h2
    have a1 : ⌊z⌋ < (k : ℤ) := by
      have : (⌊z⌋ : ℝ) < (k : ℝ) := lt_of_le_of_lt hfl h1'
      exact_mod_cast this
    have a2 : (k : ℤ) < ⌊z⌋ + 2 := by
      have : (k : ℝ) < (⌊z⌋ : ℝ) + 2 := by linarith
      exact_mod_cast this
    omega
  · intro hk
    have hk' : (k : ℝ) = (⌊z⌋ : ℝ) + 1 := by exact_mod_cast hk
    exact ⟨e1.mpr (by linarith), e2.mpr (by linarith)⟩

/-- The ratio `α^k / β^N` for `k = ⌊Nθ⌋ + 1` is `α^{1 - {Nθ}}`. -/
lemma corr_ratio {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (N k : ℕ)
    (hk : (k : ℤ) = ⌊(N : ℝ) * θ α β⌋ + 1) :
    (α : ℝ) ^ k / (β : ℝ) ^ N = (α : ℝ) ^ (1 - Int.fract ((N : ℝ) * θ α β)) := by
  have hα' : (1 : ℝ) < α := by exact_mod_cast hα
  have hα0 : (0 : ℝ) < α := by linarith
  set z : ℝ := (N : ℝ) * θ α β with hz
  rw [corr_pow_theta hα hβ N, ← hz, ← Real.rpow_natCast, ← Real.rpow_sub hα0]
  congr 1
  have hf : Int.fract z = z - ⌊z⌋ := rfl
  have hk' : (k : ℝ) = (⌊z⌋ : ℝ) + 1 := by exact_mod_cast hk
  rw [hf, hk']
  ring

/-- The six atoms of `Pat`, scaled by `Y` and written with `λ = β⁻¹`, are the two window
inequalities on `x`. -/
lemma corr_pat_abs {b lam Y x : ℚ} (hb : b * lam = 1) (hb0 : 0 < b) (hlam0 : 0 < lam)
    (hlam : lam ≤ 1 / 2) (hY : 0 < Y) (d e q R c1 c2 : ℕ) (he1 : 1 ≤ e) (hed : e ≤ d) :
    (Y * lam ^ d ≤ Y * lam ^ e ∧ Y * lam ^ e < Y ∧
      b ^ (3 + R) * (Y * x - Y * lam ^ e - Y * lam ^ (d + 3 + q)) < Y * lam ^ d ∧
      b * (Y * lam ^ (d + 5 + R + c1 + c2)) ≤ Y * lam ^ (d + 4 + R + c1) ∧
      Y * lam ^ (d + 4 + R + c1) + Y * lam ^ (d + 5 + R + c1 + c2) ≤
        Y * x - Y * lam ^ e - Y * lam ^ (d + 3 + q) ∧
      b * (Y * x - Y * lam ^ e - Y * lam ^ (d + 3 + q) - Y * lam ^ (d + 4 + R + c1) -
        Y * lam ^ (d + 5 + R + c1 + c2)) < Y * lam ^ (d + 5 + R + c1 + c2)) ↔
    (lam ^ e + lam ^ (d + 3 + q) + lam ^ (d + 4 + R + c1) + lam ^ (d + 5 + R + c1 + c2) ≤ x ∧
      x < lam ^ e + lam ^ (d + 3 + q) + lam ^ (d + 4 + R + c1) + lam ^ (d + 5 + R + c1 + c2) +
        lam ^ (d + 6 + R + c1 + c2)) := by
  have hlam1 : lam ≤ 1 := by linarith
  have hYa : ∀ a c : ℚ, Y * a ≤ Y * c ↔ a ≤ c := fun a c => mul_le_mul_iff_of_pos_left hY
  have hYl : ∀ a c : ℚ, Y * a < Y * c ↔ a < c := fun a c => mul_lt_mul_iff_of_pos_left hY
  have hP1 : lam ^ d ≤ lam ^ e := pow_le_pow_of_le_one hlam0.le hlam1 hed
  have hP2 : lam ^ e < 1 := pow_lt_one₀ hlam0.le (by linarith) (by omega)
  have hP4 : b * (Y * lam ^ (d + 5 + R + c1 + c2)) ≤ Y * lam ^ (d + 4 + R + c1) := by
    have e4 : b * (Y * lam ^ (d + 5 + R + c1 + c2)) =
        Y * lam ^ (d + 4 + R + c1) * lam ^ c2 := by
      linear_combination (Y * lam ^ (d + 4 + R + c1) * lam ^ c2) * hb
    rw [e4]
    exact mul_le_of_le_one_right (mul_nonneg hY.le (pow_nonneg hlam0.le _))
      (pow_le_one₀ hlam0.le (by linarith))
  -- the scaled powers: a1 = λ^{d+4+R+c1}, a2 = λ^{d+5+R+c1+c2}, a3 = λ^{d+6+R+c1+c2}
  have ha2 : lam ^ (d + 5 + R + c1 + c2) = b * lam ^ (d + 6 + R + c1 + c2) := by
    linear_combination (-(lam ^ (d + 5 + R + c1 + c2))) * hb
  have hIII : lam ^ (d + 4 + R + c1) + lam ^ (d + 5 + R + c1 + c2) +
      lam ^ (d + 6 + R + c1 + c2) ≤ lam ^ (d + 3 + R) := by
    have f1 : lam ^ (d + 4 + R + c1) = lam ^ (d + 3 + R) * lam ^ (1 + c1) := by ring
    have f2 : lam ^ (d + 5 + R + c1 + c2) = lam ^ (d + 3 + R) * lam ^ (2 + c1 + c2) := by ring
    have f3 : lam ^ (d + 6 + R + c1 + c2) = lam ^ (d + 3 + R) * lam ^ (3 + c1 + c2) := by ring
    have g1 : lam ^ (1 + c1) ≤ 1 / 2 := le_trans (pow_le_pow_of_le_one hlam0.le hlam1
      (show 1 ≤ 1 + c1 by omega)) (by simpa using hlam)
    have g2 : lam ^ (2 + c1 + c2) ≤ 1 / 4 := by
      have := pow_le_pow_of_le_one hlam0.le hlam1 (show 2 ≤ 2 + c1 + c2 by omega)
      nlinarith
    have g3 : lam ^ (3 + c1 + c2) ≤ 1 / 8 := by
      have h1 := pow_le_pow_of_le_one hlam0.le hlam1 (show 3 ≤ 3 + c1 + c2 by omega)
      have h2 : lam ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ hlam0.le hlam 3
      norm_num at h2
      linarith
    have hpos : 0 ≤ lam ^ (d + 3 + R) := pow_nonneg hlam0.le _
    rw [f1, f2, f3]
    nlinarith
  have hs : Y * x - Y * lam ^ e - Y * lam ^ (d + 3 + q) =
      Y * (x - lam ^ e - lam ^ (d + 3 + q)) := by ring
  constructor
  · rintro ⟨_, _, _, _, h5, h6⟩
    rw [hs] at h5 h6
    have h5' : lam ^ (d + 4 + R + c1) + lam ^ (d + 5 + R + c1 + c2) ≤
        x - lam ^ e - lam ^ (d + 3 + q) := (hYa _ _).mp (by linarith)
    have h6' : x - lam ^ e - lam ^ (d + 3 + q) - lam ^ (d + 4 + R + c1) -
        lam ^ (d + 5 + R + c1 + c2) < lam ^ (d + 6 + R + c1 + c2) := by
      have h6'' : b * (Y * (x - lam ^ e - lam ^ (d + 3 + q) - lam ^ (d + 4 + R + c1) -
          lam ^ (d + 5 + R + c1 + c2))) < b * (Y * lam ^ (d + 6 + R + c1 + c2)) := by
        have : Y * lam ^ (d + 5 + R + c1 + c2) = b * (Y * lam ^ (d + 6 + R + c1 + c2)) := by
          rw [ha2]; ring
        linarith [this]
      exact (hYl _ _).mp ((mul_lt_mul_iff_of_pos_left hb0).mp h6'')
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have hu1 : lam ^ (d + 4 + R + c1) + lam ^ (d + 5 + R + c1 + c2) ≤
        x - lam ^ e - lam ^ (d + 3 + q) := by linarith
    have hu2 : x - lam ^ e - lam ^ (d + 3 + q) - lam ^ (d + 4 + R + c1) -
        lam ^ (d + 5 + R + c1 + c2) < lam ^ (d + 6 + R + c1 + c2) := by linarith
    have hP5 : Y * lam ^ (d + 4 + R + c1) + Y * lam ^ (d + 5 + R + c1 + c2) ≤
        Y * x - Y * lam ^ e - Y * lam ^ (d + 3 + q) := by
      rw [hs, ← mul_add]
      exact (hYa _ _).mpr hu1
    have hP6 : b * (Y * x - Y * lam ^ e - Y * lam ^ (d + 3 + q) - Y * lam ^ (d + 4 + R + c1) -
        Y * lam ^ (d + 5 + R + c1 + c2)) < Y * lam ^ (d + 5 + R + c1 + c2) := by
      have e6 : Y * x - Y * lam ^ e - Y * lam ^ (d + 3 + q) - Y * lam ^ (d + 4 + R + c1) -
          Y * lam ^ (d + 5 + R + c1 + c2) = Y * (x - lam ^ e - lam ^ (d + 3 + q) -
          lam ^ (d + 4 + R + c1) - lam ^ (d + 5 + R + c1 + c2)) := by ring
      have e7 : Y * lam ^ (d + 5 + R + c1 + c2) = b * (Y * lam ^ (d + 6 + R + c1 + c2)) := by
        rw [ha2]; ring
      rw [e6, e7]
      exact (mul_lt_mul_iff_of_pos_left hb0).mpr ((hYl _ _).mpr hu2)
    have hP3 : b ^ (3 + R) * (Y * x - Y * lam ^ e - Y * lam ^ (d + 3 + q)) < Y * lam ^ d := by
      have hK : b ^ (3 + R) * lam ^ (d + 3 + R) = lam ^ d := by
        calc b ^ (3 + R) * lam ^ (d + 3 + R) = lam ^ d * (b * lam) ^ (3 + R) := by ring
          _ = lam ^ d := by rw [hb, one_pow, mul_one]
      have hu3 : x - lam ^ e - lam ^ (d + 3 + q) < lam ^ (d + 3 + R) := by
        linarith [hIII, hu2]
      have hK' : 0 < b ^ (3 + R) * Y := mul_pos (pow_pos hb0 _) hY
      have := mul_lt_mul_of_pos_left hu3 hK'
      rw [hs]
      have e8 : b ^ (3 + R) * (Y * (lam ^ (d + 3 + R))) = Y * lam ^ d := by
        linear_combination Y * hK
      nlinarith
    have hP2' : Y * lam ^ e < Y := by
      have := (hYl (lam ^ e) 1).mpr hP2
      rwa [mul_one] at this
    exact ⟨(hYa _ _).mpr hP1, hP2', hP3, hP4, hP5, hP6⟩

lemma corr_mul_lam_pow {β : ℕ} {lam : ℚ} (hb : (β : ℚ) * lam = 1) (n d k j : ℕ)
    (hn : n = k + j) : (β : ℚ) ^ (n + d) * lam ^ (d + k) = (β : ℚ) ^ j := by
  subst hn
  calc (β : ℚ) ^ (k + j + d) * lam ^ (d + k) = (β : ℚ) ^ j * ((β : ℚ) * lam) ^ (d + k) := by ring
    _ = (β : ℚ) ^ j := by rw [hb, one_pow, mul_one]

lemma corr_mul_lam_pow' {β : ℕ} {lam : ℚ} (hb : (β : ℚ) * lam = 1) (n d k j : ℕ)
    (hk : k = n + j) : (β : ℚ) ^ (n + d) * lam ^ (d + k) = lam ^ j := by
  subst hk
  calc (β : ℚ) ^ (n + d) * lam ^ (d + (n + j)) = lam ^ j * ((β : ℚ) * lam) ^ (n + d) := by ring
    _ = lam ^ j := by rw [hb, one_pow, mul_one]

/-- Integrality: an integer value of `Y(x - λ^e - λ^{d+3+q})` between the bounds of the window
forces `5 + R + c₁ + c₂ ≤ n₀`. -/
lemma corr_X2_ge_one {β : ℕ} {lam Y x : ℚ} (hβ : 1 < β) (hb : (β : ℚ) * lam = 1)
    (hlam0 : 0 < lam) (hlam : lam ≤ 1 / 2) (n0 d e q R c1 c2 : ℕ) (hY : Y = (β : ℚ) ^ (n0 + d))
    (hY0 : 0 < Y) (hr : ∃ m : ℤ, Y * (x - lam ^ e - lam ^ (d + 3 + q)) = m)
    (hW1 : lam ^ (d + 4 + R + c1) + lam ^ (d + 5 + R + c1 + c2) ≤ x - lam ^ e - lam ^ (d + 3 + q))
    (hW2 : x - lam ^ e - lam ^ (d + 3 + q) <
      lam ^ (d + 4 + R + c1) + lam ^ (d + 5 + R + c1 + c2) + lam ^ (d + 6 + R + c1 + c2)) :
    5 + R + c1 + c2 ≤ n0 := by
  by_contra hcon
  obtain ⟨m, hm⟩ := hr
  have hβ0 : (0 : ℚ) < β := by exact_mod_cast (by omega : 0 < β)
  have hlam1 : lam ≤ 1 := by linarith
  have hpos1 : 0 < lam ^ (d + 4 + R + c1) := pow_pos hlam0 _
  have hpos2 : 0 < lam ^ (d + 5 + R + c1 + c2) := pow_pos hlam0 _
  have e3 : lam ^ (d + 6 + R + c1 + c2) = lam * lam ^ (d + 5 + R + c1 + c2) := by ring
  have e2 : lam ^ (d + 5 + R + c1 + c2) = lam ^ (1 + c2) * lam ^ (d + 4 + R + c1) := by ring
  have hlam1c : lam ^ (1 + c2) ≤ lam := pow_le_of_le_one hlam0.le hlam1 (by omega)
  rcases le_or_gt (4 + R + c1) n0 with hc | hc
  · obtain ⟨j1, hj1⟩ : ∃ j1, n0 = (4 + R + c1) + j1 := ⟨n0 - (4 + R + c1), by omega⟩
    have hX1 : Y * lam ^ (d + 4 + R + c1) = (β : ℚ) ^ j1 := by
      rw [hY, show d + 4 + R + c1 = d + (4 + R + c1) by ring]
      exact corr_mul_lam_pow hb n0 d (4 + R + c1) j1 hj1
    obtain ⟨j2, hj2⟩ : ∃ j2, 5 + R + c1 + c2 = n0 + j2 := ⟨5 + R + c1 + c2 - n0, by omega⟩
    have hX2 : Y * lam ^ (d + 5 + R + c1 + c2) = lam ^ j2 := by
      rw [hY, show d + 5 + R + c1 + c2 = d + (5 + R + c1 + c2) by ring, hj2]
      exact corr_mul_lam_pow' hb n0 d _ j2 rfl
    have hj2pos : j2 ≠ 0 := by omega
    have hX2le : lam ^ j2 ≤ lam := pow_le_of_le_one hlam0.le hlam1 hj2pos
    have hu : Y * (x - lam ^ e - lam ^ (d + 3 + q) - lam ^ (d + 4 + R + c1)) =
        ((m - ((β : ℤ) ^ j1 : ℤ) : ℤ) : ℚ) := by
      push_cast
      rw [mul_sub, hm, hX1]
    have hlow : 0 < Y * (x - lam ^ e - lam ^ (d + 3 + q) - lam ^ (d + 4 + R + c1)) := by
      have : Y * lam ^ (d + 5 + R + c1 + c2) ≤
          Y * (x - lam ^ e - lam ^ (d + 3 + q) - lam ^ (d + 4 + R + c1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hY0.le
      nlinarith
    have hupp : Y * (x - lam ^ e - lam ^ (d + 3 + q) - lam ^ (d + 4 + R + c1)) <
        Y * lam ^ (d + 5 + R + c1 + c2) + Y * lam ^ (d + 6 + R + c1 + c2) := by
      rw [← mul_add]
      exact mul_lt_mul_of_pos_left (by linarith) hY0
    have e3' : Y * lam ^ (d + 6 + R + c1 + c2) = lam * (Y * lam ^ (d + 5 + R + c1 + c2)) := by
      rw [e3]; ring
    have hN1 : (0 : ℚ) < ((m - ((β : ℤ) ^ j1 : ℤ) : ℤ) : ℚ) := by rw [← hu]; exact hlow
    have hN2 : ((m - ((β : ℤ) ^ j1 : ℤ) : ℤ) : ℚ) < 1 := by
      rw [← hu]
      have hlt : (0 : ℚ) ≤ lam ^ j2 := pow_nonneg hlam0.le _
      nlinarith
    have hN1' : (0 : ℤ) < m - ((β : ℤ) ^ j1 : ℤ) := by exact_mod_cast hN1
    have hN2' : m - ((β : ℤ) ^ j1 : ℤ) < 1 := by exact_mod_cast hN2
    omega
  · obtain ⟨j, hj⟩ : ∃ j, 4 + R + c1 = n0 + j := ⟨4 + R + c1 - n0, by omega⟩
    have hX1 : Y * lam ^ (d + 4 + R + c1) = lam ^ j := by
      rw [hY, show d + 4 + R + c1 = d + (4 + R + c1) by ring, hj]
      exact corr_mul_lam_pow' hb n0 d _ j rfl
    have hjne : j ≠ 0 := by omega
    have hX1le : Y * lam ^ (d + 4 + R + c1) ≤ lam := by
      rw [hX1]; exact pow_le_of_le_one hlam0.le hlam1 hjne
    have hX1pos : 0 < Y * lam ^ (d + 4 + R + c1) := mul_pos hY0 hpos1
    have hX2 : Y * lam ^ (d + 5 + R + c1 + c2) ≤ lam * (Y * lam ^ (d + 4 + R + c1)) := by
      rw [e2]
      have : Y * (lam ^ (1 + c2) * lam ^ (d + 4 + R + c1)) =
          lam ^ (1 + c2) * (Y * lam ^ (d + 4 + R + c1)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hlam1c hX1pos.le
    have hX2pos : 0 < Y * lam ^ (d + 5 + R + c1 + c2) := mul_pos hY0 hpos2
    have hX3 : Y * lam ^ (d + 6 + R + c1 + c2) = lam * (Y * lam ^ (d + 5 + R + c1 + c2)) := by
      rw [e3]; ring
    have hmlow : 0 < Y * x - Y * lam ^ e - Y * lam ^ (d + 3 + q) := by
      have : Y * (lam ^ (d + 4 + R + c1) + lam ^ (d + 5 + R + c1 + c2)) ≤
          Y * (x - lam ^ e - lam ^ (d + 3 + q)) :=
        mul_le_mul_of_nonneg_left hW1 hY0.le
      have h2 : 0 < Y * (lam ^ (d + 4 + R + c1) + lam ^ (d + 5 + R + c1 + c2)) :=
        mul_pos hY0 (add_pos hpos1 hpos2)
      rw [mul_sub, mul_sub] at *
      nlinarith
    have hmup : Y * (x - lam ^ e - lam ^ (d + 3 + q)) <
        Y * (lam ^ (d + 4 + R + c1) + lam ^ (d + 5 + R + c1 + c2) + lam ^ (d + 6 + R + c1 + c2)) :=
      mul_lt_mul_of_pos_left hW2 hY0
    have hm0 : (0 : ℚ) < m := by
      rw [← hm]
      have : Y * (lam ^ (d + 4 + R + c1) + lam ^ (d + 5 + R + c1 + c2)) ≤
          Y * (x - lam ^ e - lam ^ (d + 3 + q)) :=
        mul_le_mul_of_nonneg_left hW1 hY0.le
      have h2 : 0 < Y * (lam ^ (d + 4 + R + c1) + lam ^ (d + 5 + R + c1 + c2)) :=
        mul_pos hY0 (add_pos hpos1 hpos2)
      linarith
    have hm1 : (m : ℚ) < 1 := by
      rw [← hm]
      have hsum : Y * (lam ^ (d + 4 + R + c1) + lam ^ (d + 5 + R + c1 + c2) +
          lam ^ (d + 6 + R + c1 + c2)) = Y * lam ^ (d + 4 + R + c1) +
          Y * lam ^ (d + 5 + R + c1 + c2) + Y * lam ^ (d + 6 + R + c1 + c2) := by ring
      have hX2b : Y * lam ^ (d + 5 + R + c1 + c2) ≤ lam * lam := by
        nlinarith
      have hX3b : Y * lam ^ (d + 6 + R + c1 + c2) ≤ lam * lam * lam := by
        rw [hX3]; nlinarith
      nlinarith
    have hm0' : (0 : ℤ) < m := by exact_mod_cast hm0
    have hm1' : m < 1 := by exact_mod_cast hm1
    omega

lemma corr_div_lam {β : ℕ} {lam : ℚ} (hβ0 : (β : ℚ) ≠ 0) (hb : (β : ℚ) * lam = 1) (Y0 Y : ℚ)
    (d' k : ℕ) (h : Y0 = Y * lam ^ d') : Y0 / (β : ℚ) ^ k = Y * lam ^ (d' + k) := by
  rw [div_eq_iff (pow_ne_zero _ hβ0), h]
  have e : Y * lam ^ (d' + k) * (β : ℚ) ^ k = Y * lam ^ d' * ((β : ℚ) * lam) ^ k := by ring
  rw [e, hb, one_pow, mul_one]

lemma corr_zneg {β : ℕ} (n : ℕ) : (β : ℝ) ^ (-(n : ℤ)) = ((β : ℝ)⁻¹) ^ n := by
  rw [zpow_neg, zpow_natCast, inv_pow]

/-- The window of `G_d(e, P)` in terms of `x = ω(t)`, in `ℚ`. -/
def CorrWin (β : ℕ) (M : Machine) (d e : ℕ) (P : M.Config) (x : ℚ) : Prop :=
  let lam : ℚ := (β : ℚ)⁻¹
  lam ^ e + lam ^ (d + 3 + P.q.val) + lam ^ (d + 4 + M.R + P.c 0) +
      lam ^ (d + 5 + M.R + P.c 0 + P.c 1) ≤ x ∧
    x < lam ^ e + lam ^ (d + 3 + P.q.val) + lam ^ (d + 4 + M.R + P.c 0) +
      lam ^ (d + 5 + M.R + P.c 0 + P.c 1) + lam ^ (d + 6 + M.R + P.c 0 + P.c 1)

lemma corr_G_iff {β α : ℕ} (M : Machine) (d e : ℕ) (P : M.Config) (t : ℝ)
    (xQ : ℚ) (hxt : ω α t = (xQ : ℝ)) :
    t ∈ G α β d e P ↔ (0 < t ∧ t < 1) ∧ CorrWin β M d e P xQ := by
  have e1 : ((β : ℝ)⁻¹) ^ (d + 3 + P.q.val) = ((β : ℝ)⁻¹) ^ d * ((β : ℝ)⁻¹) ^ (3 + P.q.val) := by
    rw [← pow_add]; ring_nf
  have e2 : ((β : ℝ)⁻¹) ^ (d + 4 + M.R + P.c 0) =
      ((β : ℝ)⁻¹) ^ d * ((β : ℝ)⁻¹) ^ (4 + M.R + P.c 0) := by rw [← pow_add]; ring_nf
  have e3 : ((β : ℝ)⁻¹) ^ (d + 5 + M.R + P.c 0 + P.c 1) =
      ((β : ℝ)⁻¹) ^ d * ((β : ℝ)⁻¹) ^ (5 + M.R + P.c 0 + P.c 1) := by rw [← pow_add]; ring_nf
  have e4 : ((β : ℝ)⁻¹) ^ (d + 6 + M.R + P.c 0 + P.c 1) =
      ((β : ℝ)⁻¹) ^ d * ((β : ℝ)⁻¹) ^ (6 + M.R + P.c 0 + P.c 1) := by rw [← pow_add]; ring_nf
  unfold G CorrWin
  simp only [Set.mem_ofPred_eq, Machine.Config.size, piLo, corr_zneg, hxt, and_assoc]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have : (((β : ℚ)⁻¹) ^ e + ((β : ℚ)⁻¹) ^ (d + 3 + P.q.val) +
          ((β : ℚ)⁻¹) ^ (d + 4 + M.R + P.c 0) + ((β : ℚ)⁻¹) ^ (d + 5 + M.R + P.c 0 + P.c 1) : ℚ)
          ≤ xQ := by
        have h : ((((β : ℚ)⁻¹) ^ e + ((β : ℚ)⁻¹) ^ (d + 3 + P.q.val) +
            ((β : ℚ)⁻¹) ^ (d + 4 + M.R + P.c 0) + ((β : ℚ)⁻¹) ^ (d + 5 + M.R + P.c 0 + P.c 1) : ℚ) : ℝ)
            ≤ (xQ : ℝ) := by
          push_cast
          rw [e1, e2, e3]
          linarith
        exact_mod_cast h
      exact this
    · have : xQ < (((β : ℚ)⁻¹) ^ e + ((β : ℚ)⁻¹) ^ (d + 3 + P.q.val) +
          ((β : ℚ)⁻¹) ^ (d + 4 + M.R + P.c 0) + ((β : ℚ)⁻¹) ^ (d + 5 + M.R + P.c 0 + P.c 1) +
          ((β : ℚ)⁻¹) ^ (d + 6 + M.R + P.c 0 + P.c 1) : ℚ) := by
        have h : (xQ : ℝ) < ((((β : ℚ)⁻¹) ^ e + ((β : ℚ)⁻¹) ^ (d + 3 + P.q.val) +
            ((β : ℚ)⁻¹) ^ (d + 4 + M.R + P.c 0) + ((β : ℚ)⁻¹) ^ (d + 5 + M.R + P.c 0 + P.c 1) +
            ((β : ℚ)⁻¹) ^ (d + 6 + M.R + P.c 0 + P.c 1) : ℚ) : ℝ) := by
          push_cast
          rw [e1, e2, e3, e4]
          linarith
        exact_mod_cast h
      exact this
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have h : ((((β : ℚ)⁻¹) ^ e + ((β : ℚ)⁻¹) ^ (d + 3 + P.q.val) +
          ((β : ℚ)⁻¹) ^ (d + 4 + M.R + P.c 0) + ((β : ℚ)⁻¹) ^ (d + 5 + M.R + P.c 0 + P.c 1) : ℚ) : ℝ)
          ≤ (xQ : ℝ) := by exact_mod_cast h1
      push_cast at h
      rw [e1, e2, e3] at h
      linarith
    · have h : (xQ : ℝ) < ((((β : ℚ)⁻¹) ^ e + ((β : ℚ)⁻¹) ^ (d + 3 + P.q.val) +
          ((β : ℚ)⁻¹) ^ (d + 4 + M.R + P.c 0) + ((β : ℚ)⁻¹) ^ (d + 5 + M.R + P.c 0 + P.c 1) +
          ((β : ℚ)⁻¹) ^ (d + 6 + M.R + P.c 0 + P.c 1) : ℚ) : ℝ) := by exact_mod_cast h2
      push_cast at h
      rw [e1, e2, e3, e4] at h
      linarith

/-- The `Pat` atoms of the block with pointer `β^{n₀+d-e}` and encoding `P`, in terms of
`x` where `A = β^{n₀+d}(1 + x)`. -/
lemma corr_pat_window {β : ℕ} (hβ : 1 < β) {M : Machine} (P : M.Config) (n0 d e : ℕ)
    (he1 : 1 ≤ e) (hed : e ≤ d) (A x : ℚ) (hAx : A = (β : ℚ) ^ (n0 + d) * (1 + x)) :
    Pat β M ((β : ℚ) ^ n0) P.q ((β : ℚ) ^ (n0 + d)) A ((β : ℚ) ^ (n0 + d - e))
        ((β : ℚ) ^ n0 / (β : ℚ) ^ (4 + M.R + P.c 0))
        (((β : ℚ) ^ n0 / (β : ℚ) ^ (4 + M.R + P.c 0)) / (β : ℚ) ^ (1 + P.c 1)) ↔
      CorrWin β M d e P x := by
  have hβq : (2 : ℚ) ≤ β := by exact_mod_cast hβ
  have hβpos : (0 : ℚ) < β := by linarith
  have hβ0 : (β : ℚ) ≠ 0 := ne_of_gt hβpos
  have hb : (β : ℚ) * (β : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hβ0
  have hlam0 : (0 : ℚ) < (β : ℚ)⁻¹ := inv_pos.mpr hβpos
  have hlam : (β : ℚ)⁻¹ ≤ 1 / 2 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) hβq
    simpa [one_div] using h
  have hY0 : (0 : ℚ) < (β : ℚ) ^ (n0 + d) := pow_pos hβpos _
  have hY0eq : (β : ℚ) ^ n0 = (β : ℚ) ^ (n0 + d) * ((β : ℚ)⁻¹) ^ d := by
    have := corr_mul_lam_pow hb n0 d 0 n0 (by omega)
    rw [add_zero] at this
    exact this.symm
  have hC : (β : ℚ) ^ (n0 + d - e) = (β : ℚ) ^ (n0 + d) * ((β : ℚ)⁻¹) ^ e := by
    have := corr_mul_lam_pow hb (n0 + d) 0 e (n0 + d - e) (by omega)
    rw [add_zero, zero_add] at this
    exact this.symm
  have hS : (β : ℚ) ^ n0 / (β : ℚ) ^ (3 + P.q.val) =
      (β : ℚ) ^ (n0 + d) * ((β : ℚ)⁻¹) ^ (d + 3 + P.q.val) := by
    rw [corr_div_lam hβ0 hb _ _ d _ hY0eq]; ring
  have hX1 : (β : ℚ) ^ n0 / (β : ℚ) ^ (4 + M.R + P.c 0) =
      (β : ℚ) ^ (n0 + d) * ((β : ℚ)⁻¹) ^ (d + 4 + M.R + P.c 0) := by
    rw [corr_div_lam hβ0 hb _ _ d _ hY0eq]; ring
  have hX2 : ((β : ℚ) ^ n0 / (β : ℚ) ^ (4 + M.R + P.c 0)) / (β : ℚ) ^ (1 + P.c 1) =
      (β : ℚ) ^ (n0 + d) * ((β : ℚ)⁻¹) ^ (d + 5 + M.R + P.c 0 + P.c 1) := by
    rw [corr_div_lam hβ0 hb _ _ _ _ hX1]; ring
  have hAY : A - (β : ℚ) ^ (n0 + d) = (β : ℚ) ^ (n0 + d) * x := by
    rw [hAx]; ring
  unfold Pat rq S
  rw [hX2, hX1, hS, hC, hAY, hY0eq]
  unfold CorrWin
  simp only []
  exact corr_pat_abs hb hβpos hlam0 hlam hY0 d e P.q.val M.R (P.c 0) (P.c 1) he1 hed

lemma corr_k_of_det {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (N k : ℕ)
    (h1 : (β : ℚ) ^ N < (α : ℚ) ^ k) (h2 : (α : ℚ) ^ k ≤ (α : ℚ) * (β : ℚ) ^ N) :
    (k : ℤ) = ⌊(N : ℝ) * θ α β⌋ + 1 := by
  apply (corr_alpha_pow hα hβ N k).mp
  constructor
  · exact_mod_cast h1
  · have : (α : ℝ) ^ k ≤ (α : ℝ) * (β : ℝ) ^ N := by exact_mod_cast h2
    exact this

lemma corr_omega_link {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (N k : ℕ)
    (hk : (k : ℤ) = ⌊(N : ℝ) * θ α β⌋ + 1) :
    ω α (Int.fract ((N : ℝ) * θ α β)) =
      (((((α : ℚ) ^ k - (β : ℚ) ^ N) / (β : ℚ) ^ N : ℚ)) : ℝ) := by
  have hβN : (β : ℝ) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : β ≠ 0))
  have hr := corr_ratio hα hβ N k hk
  show (α : ℝ) ^ (1 - Int.fract ((N : ℝ) * θ α β)) - 1 = _
  push_cast
  rw [sub_div, div_self hβN, hr]

lemma corr_det_of_win {α β : ℕ} (hα : 2 ≤ α) (hβ : 2 ≤ β) (d e q R c1 c2 : ℕ)
    (he1 : 1 ≤ e) (hed : e ≤ d) (Y A x : ℚ) (hY : 0 < Y) (hAx : A = Y * (1 + x))
    (hw1 : ((β : ℚ)⁻¹) ^ e + ((β : ℚ)⁻¹) ^ (d + 3 + q) + ((β : ℚ)⁻¹) ^ (d + 4 + R + c1) +
        ((β : ℚ)⁻¹) ^ (d + 5 + R + c1 + c2) ≤ x)
    (hw2 : x < ((β : ℚ)⁻¹) ^ e + ((β : ℚ)⁻¹) ^ (d + 3 + q) + ((β : ℚ)⁻¹) ^ (d + 4 + R + c1) +
        ((β : ℚ)⁻¹) ^ (d + 5 + R + c1 + c2) + ((β : ℚ)⁻¹) ^ (d + 6 + R + c1 + c2)) :
    Det α β Y A (Y * ((β : ℚ)⁻¹) ^ e) := by
  have hβq : (2 : ℚ) ≤ β := by exact_mod_cast hβ
  have hαq : (2 : ℚ) ≤ α := by exact_mod_cast hα
  have hβpos : (0 : ℚ) < β := by linarith
  obtain ⟨lam, hlam_eq⟩ : ∃ lam : ℚ, lam = (β : ℚ)⁻¹ := ⟨_, rfl⟩
  rw [← hlam_eq] at hw1 hw2 ⊢
  have hb : (β : ℚ) * lam = 1 := by rw [hlam_eq]; exact mul_inv_cancel₀ (ne_of_gt hβpos)
  have hlam0 : 0 < lam := by rw [hlam_eq]; exact inv_pos.mpr hβpos
  have hlam1 : lam ≤ 1 / 2 := by
    rw [hlam_eq]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) hβq
    simpa [one_div] using h
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  obtain ⟨p, hp_eq⟩ : ∃ p : ℚ, p = lam ^ e' := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp_eq]; exact pow_pos hlam0 _
  have hpow : ∀ k m : ℕ, m ≤ k → lam ^ k ≤ lam ^ m := fun k m h =>
    pow_le_pow_of_le_one hlam0.le (le_trans hlam1 (by norm_num)) h
  have hl4 : lam ^ 4 ≤ 1 / 16 := by
    have h := pow_le_pow_left₀ hlam0.le hlam1 4
    norm_num at h
    linarith
  have ha1 : 0 ≤ lam ^ (d + 3 + q) := pow_nonneg hlam0.le _
  have ha2 : 0 ≤ lam ^ (d + 4 + R + c1) := pow_nonneg hlam0.le _
  have ha3 : 0 ≤ lam ^ (d + 5 + R + c1 + c2) := pow_nonneg hlam0.le _
  have ha4 : 0 ≤ lam ^ (d + 6 + R + c1 + c2) := pow_nonneg hlam0.le _
  have hE : 0 ≤ lam ^ (e' + 1) := pow_nonneg hlam0.le _
  -- the four smaller terms are at most `p λ⁴`
  have hs1 : lam ^ (d + 3 + q) ≤ p * lam ^ 4 := by
    have := hpow (d + 3 + q) (e' + 4) (by omega)
    calc lam ^ (d + 3 + q) ≤ lam ^ (e' + 4) := this
      _ = p * lam ^ 4 := by rw [hp_eq]; ring
  have hs2 : lam ^ (d + 4 + R + c1) ≤ p * lam ^ 4 := by
    have := hpow (d + 4 + R + c1) (e' + 4) (by omega)
    calc lam ^ (d + 4 + R + c1) ≤ lam ^ (e' + 4) := this
      _ = p * lam ^ 4 := by rw [hp_eq]; ring
  have hs3 : lam ^ (d + 5 + R + c1 + c2) ≤ p * lam ^ 4 := by
    have := hpow (d + 5 + R + c1 + c2) (e' + 4) (by omega)
    calc lam ^ (d + 5 + R + c1 + c2) ≤ lam ^ (e' + 4) := this
      _ = p * lam ^ 4 := by rw [hp_eq]; ring
  have hs4 : lam ^ (d + 6 + R + c1 + c2) ≤ p * lam ^ 4 := by
    have := hpow (d + 6 + R + c1 + c2) (e' + 4) (by omega)
    calc lam ^ (d + 6 + R + c1 + c2) ≤ lam ^ (e' + 4) := this
      _ = p * lam ^ 4 := by rw [hp_eq]; ring
  have hplam : lam ^ (e' + 1) = p * lam := by rw [hp_eq]; ring
  have hβlam : (β : ℚ) * lam ^ (e' + 1) = p := by
    rw [hplam, hp_eq]
    calc (β : ℚ) * (lam ^ e' * lam) = lam ^ e' * ((β : ℚ) * lam) := by ring
      _ = lam ^ e' := by rw [hb, mul_one]
  -- small bound on x, and the bound x < p
  have hsmall_x : x < 3 / 4 := by
    have hE1 : lam ^ (e' + 1) ≤ 1 / 2 := le_trans (pow_le_of_le_one hlam0.le
      (le_trans hlam1 (by norm_num)) (by omega)) hlam1
    have t1 := hpow (d + 3 + q) 4 (by omega)
    have t2 := hpow (d + 4 + R + c1) 4 (by omega)
    have t3 := hpow (d + 5 + R + c1 + c2) 4 (by omega)
    have t4 := hpow (d + 6 + R + c1 + c2) 4 (by omega)
    linarith
  have hEpos : 0 < lam ^ (e' + 1) := pow_pos hlam0 _
  have hx_pos : 0 < x := by linarith
  have hxp : x < p := by
    have hpl : p * lam ≤ p / 2 := by nlinarith
    have hpl4 : p * lam ^ 4 ≤ p / 16 := by nlinarith
    have hsum : x < p * lam + 4 * (p * lam ^ 4) := by
      rw [← hplam]
      linarith
    nlinarith
  have hA : A - Y = Y * x := by rw [hAx]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_pos hY hx_pos]
  · rw [hAx]
    nlinarith [mul_le_mul_of_nonneg_left (show x ≤ (α : ℚ) - 1 by linarith) hY.le]
  · rw [hA, hplam]
    have : Y * (p * lam) ≤ Y * x := by
      apply mul_le_mul_of_nonneg_left _ hY.le
      linarith
    linarith
  · rw [hA]
    have h2 : (β : ℚ) * (Y * lam ^ (e' + 1)) = Y * p := by
      rw [← hβlam]; ring
    rw [h2]
    exact mul_lt_mul_of_pos_left hxp hY

/-- Lemma 5.1, first claim: `Y = β^{n₀+d}` is tagged with pointer `β^{n₀+d-e}` and
`dec(Y) = P` iff `1 ≤ e ≤ d` and `{(n₀+d)θ} ∈ G_d(e, P)`. -/
theorem corr {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β) {M : Machine}
    {n₀ : ℕ} (hn₀ : 2 + M.R ≤ n₀) {d : ℕ} (hd : 1 ≤ d) (e : ℕ) (P : M.Config) :
    (∃ A X₁ X₂ : ℚ, Block α β M ((β : ℚ) ^ n₀) ((β : ℚ) ^ (n₀ + d)) A ((β : ℚ) ^ (n₀ + d - e))
        X₁ X₂ P) ↔
      1 ≤ e ∧ e ≤ d ∧ Int.fract (((n₀ + d : ℕ) : ℝ) * θ α β) ∈ G α β d e P := by
  have hα2 : 2 ≤ α := hα
  have hβ2 : 2 ≤ β := hβ
  have hβq : (1 : ℚ) < β := by exact_mod_cast hβ
  have hβ0 : (β : ℚ) ≠ 0 := by positivity
  have hqlt := P.q.isLt
  constructor
  · rintro ⟨A, X1, X2, hB⟩
    unfold Block at hB
    obtain ⟨hA, hCp, hX1p, hX2p, hdet, hpat, hX1e, hX2e⟩ := hB
    subst hX1e
    subst hX2e
    obtain ⟨k, rfl⟩ := hA
    unfold Det at hdet
    obtain ⟨hdet1, hdet2, -, -⟩ := hdet
    have hpat' := hpat
    unfold Pat at hpat'
    obtain ⟨hC1, hC2, -⟩ := hpat'
    have hed : e ≤ d := by
      have h' : n₀ ≤ n₀ + d - e := (pow_le_pow_iff_right₀ hβq).mp hC1
      omega
    have he1 : 1 ≤ e := by
      have h' : n₀ + d - e < n₀ + d := (pow_lt_pow_iff_right₀ hβq).mp hC2
      omega
    obtain ⟨x, hxdef⟩ : ∃ x : ℚ, x = (((α : ℚ) ^ k - (β : ℚ) ^ (n₀ + d)) / (β : ℚ) ^ (n₀ + d)) :=
      ⟨_, rfl⟩
    have hYne : (β : ℚ) ^ (n₀ + d) ≠ 0 := pow_ne_zero _ hβ0
    have hAx : (α : ℚ) ^ k = (β : ℚ) ^ (n₀ + d) * (1 + x) := by
      rw [hxdef, mul_add, mul_one, mul_div_cancel₀ _ hYne]
      ring
    have hwin := (corr_pat_window hβ P n₀ d e he1 hed _ x hAx).mp hpat
    have hk := corr_k_of_det hα hβ (n₀ + d) k hdet1 hdet2
    have hxt := corr_omega_link hα hβ (n₀ + d) k hk
    rw [← hxdef] at hxt
    have hpos := (corr_fract_mem hα hβ hind (by omega : 1 ≤ n₀ + d)).1
    have hlt := (corr_fract_mem hα hβ hind (by omega : 1 ≤ n₀ + d)).2
    exact ⟨he1, hed, (corr_G_iff M d e P _ x hxt).mpr ⟨⟨hpos, hlt⟩, hwin⟩⟩
  · rintro ⟨he1, hed, hmem⟩
    have hθ : 0 < θ α β := by
      unfold θ
      exact Real.logb_pos (by exact_mod_cast hα) (by exact_mod_cast hβ)
    have hz : 0 < ((n₀ + d : ℕ) : ℝ) * θ α β :=
      mul_pos (by exact_mod_cast (by omega : 0 < n₀ + d)) hθ
    have hfl : 0 ≤ ⌊((n₀ + d : ℕ) : ℝ) * θ α β⌋ := Int.floor_nonneg.mpr hz.le
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = ⌊((n₀ + d : ℕ) : ℝ) * θ α β⌋ + 1 :=
      ⟨⌊((n₀ + d : ℕ) : ℝ) * θ α β⌋.toNat + 1, by omega⟩
    obtain ⟨x, hxdef⟩ : ∃ x : ℚ, x = (((α : ℚ) ^ k - (β : ℚ) ^ (n₀ + d)) / (β : ℚ) ^ (n₀ + d)) :=
      ⟨_, rfl⟩
    have hxt := corr_omega_link hα hβ (n₀ + d) k hk
    rw [← hxdef] at hxt
    have hwin : CorrWin β M d e P x := ((corr_G_iff M d e P _ x hxt).mp hmem).2
    have hYne : (β : ℚ) ^ (n₀ + d) ≠ 0 := pow_ne_zero _ hβ0
    have hAx : (α : ℚ) ^ k = (β : ℚ) ^ (n₀ + d) * (1 + x) := by
      rw [hxdef, mul_add, mul_one, mul_div_cancel₀ _ hYne]
      ring
    have hY0 : (0 : ℚ) < (β : ℚ) ^ (n₀ + d) := pow_pos (by linarith) _
    have hb : (β : ℚ) * (β : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hβ0
    have hlam0 : (0 : ℚ) < (β : ℚ)⁻¹ := inv_pos.mpr (by linarith)
    have hβ2q : (2 : ℚ) ≤ β := by exact_mod_cast hβ2
    have hlam : (β : ℚ)⁻¹ ≤ 1 / 2 := by
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) hβ2q
      simpa [one_div] using h
    have hCe : (β : ℚ) ^ (n₀ + d) * ((β : ℚ)⁻¹) ^ e = (β : ℚ) ^ (n₀ + d - e) := by
      have := corr_mul_lam_pow hb (n₀ + d) 0 e (n₀ + d - e) (by omega)
      rw [add_zero, zero_add] at this
      exact this
    have hSe : (β : ℚ) ^ (n₀ + d) * ((β : ℚ)⁻¹) ^ (d + 3 + P.q.val) =
        (β : ℚ) ^ (n₀ - 3 - P.q.val) := by
      have := corr_mul_lam_pow hb n₀ d (3 + P.q.val) (n₀ - 3 - P.q.val) (by omega)
      rw [show d + (3 + P.q.val) = d + 3 + P.q.val by ring] at this
      exact this
    have hYx : (β : ℚ) ^ (n₀ + d) * x = (α : ℚ) ^ k - (β : ℚ) ^ (n₀ + d) := by
      rw [hAx]; ring
    have hwc := hwin
    simp only [CorrWin] at hwc
    obtain ⟨hw1, hw2⟩ := hwc
    have hint : 5 + M.R + P.c 0 + P.c 1 ≤ n₀ :=
      corr_X2_ge_one hβ hb hlam0 hlam n₀ d e P.q.val M.R (P.c 0) (P.c 1) rfl hY0
        ⟨(α : ℤ) ^ k - (β : ℤ) ^ (n₀ + d) - (β : ℤ) ^ (n₀ + d - e) - (β : ℤ) ^ (n₀ - 3 - P.q.val),
          by
            push_cast
            rw [show (β : ℚ) ^ (n₀ + d) * (x - ((β : ℚ)⁻¹) ^ e - ((β : ℚ)⁻¹) ^ (d + 3 + P.q.val)) =
              (β : ℚ) ^ (n₀ + d) * x - (β : ℚ) ^ (n₀ + d) * ((β : ℚ)⁻¹) ^ e -
                (β : ℚ) ^ (n₀ + d) * ((β : ℚ)⁻¹) ^ (d + 3 + P.q.val) by ring, hYx, hCe, hSe]⟩
        (by linarith [hw1]) (by linarith [hw2])
    have hβ0' : (β : ℚ) ≠ 0 := hβ0
    have hX1pow : (β : ℚ) ^ n₀ / (β : ℚ) ^ (4 + M.R + P.c 0) =
        (β : ℚ) ^ (n₀ - (4 + M.R + P.c 0)) := (pow_sub₀ _ hβ0' (by omega)).symm
    have hX2eq : (β : ℚ) ^ n₀ / (β : ℚ) ^ (4 + M.R + P.c 0) / (β : ℚ) ^ (1 + P.c 1) =
        (β : ℚ) ^ (n₀ - (5 + M.R + P.c 0 + P.c 1)) := by
      rw [div_div, ← pow_add, show 4 + M.R + P.c 0 + (1 + P.c 1) = 5 + M.R + P.c 0 + P.c 1 by ring,
        pow_sub₀ _ hβ0' (by omega : 5 + M.R + P.c 0 + P.c 1 ≤ n₀), div_eq_mul_inv]
    refine ⟨(α : ℚ) ^ k, (β : ℚ) ^ n₀ / (β : ℚ) ^ (4 + M.R + P.c 0),
      (β : ℚ) ^ n₀ / (β : ℚ) ^ (4 + M.R + P.c 0) / (β : ℚ) ^ (1 + P.c 1), ?_⟩
    unfold Block
    refine ⟨⟨k, rfl⟩, ⟨n₀ + d - e, rfl⟩, ⟨n₀ - (4 + M.R + P.c 0), hX1pow⟩,
      ⟨n₀ - (5 + M.R + P.c 0 + P.c 1), hX2eq⟩, ?_, ?_, rfl, rfl⟩
    · unfold Det
      rw [← hCe]
      exact corr_det_of_win hα2 hβ2 d e P.q.val M.R (P.c 0) (P.c 1) he1 hed _ _ x hY0 hAx
        (by linarith [hw1]) (by linarith [hw2])
    · unfold Pat
      exact (corr_pat_window hβ P n₀ d e he1 hed _ x hAx).mpr hwin

end PresburgerPowers
