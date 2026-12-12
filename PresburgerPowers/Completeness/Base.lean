import PresburgerPowers.Completeness.Defs

namespace PresburgerPowers

open Set

open MeasureTheory

/-- Volume of the periodic copies of `Ioo lo hi` meeting `[0, 1)`. -/
lemma base_vol_mod_le (lo hi : ℝ) :
    volume (Ico (0:ℝ) 1 ∩ {a : ℝ | ∃ m : ℤ, a - m ∈ Ioo lo hi}) ≤ volume (Ioo lo hi) := by
  let T : ℤ → Set ℝ := fun m => Ioo lo hi ∩ Ico (-(m:ℝ)) (1 - m)
  have hsub : Ico (0:ℝ) 1 ∩ {a : ℝ | ∃ m : ℤ, a - m ∈ Ioo lo hi} ⊆
      ⋃ m : ℤ, (fun h => h + (-(m:ℝ))) ⁻¹' T m := by
    rintro a ⟨⟨h0, h1⟩, m, hm⟩
    refine Set.mem_iUnion.2 ⟨m, ?_⟩
    show a + -(m:ℝ) ∈ Ioo lo hi ∩ Ico (-(m:ℝ)) (1 - m)
    refine ⟨?_, ?_, ?_⟩
    · simpa [sub_eq_add_neg] using hm
    · linarith
    · linarith
  have hcov : (⋃ m : ℤ, T m) = Ioo lo hi := by
    ext x
    constructor
    · intro h
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 h
      exact hm.1
    · intro hx
      refine Set.mem_iUnion.2 ⟨-⌊x⌋, hx, ?_, ?_⟩
      · push_cast
        linarith [Int.floor_le x]
      · push_cast
        linarith [Int.lt_floor_add_one x]
  have hdisj : Pairwise (Function.onFun Disjoint T) := by
    intro m m' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨_, h1, h2⟩ ⟨_, h3, h4⟩
    rcases lt_or_gt_of_ne hne with h | h
    · have : (m:ℝ) + 1 ≤ (m':ℝ) := by exact_mod_cast h
      linarith
    · have : (m':ℝ) + 1 ≤ (m:ℝ) := by exact_mod_cast h
      linarith
  have hmeas : ∀ m : ℤ, MeasurableSet (T m) := fun m =>
    measurableSet_Ioo.inter measurableSet_Ico
  calc volume (Ico (0:ℝ) 1 ∩ {a : ℝ | ∃ m : ℤ, a - m ∈ Ioo lo hi})
      ≤ volume (⋃ m : ℤ, (fun h => h + (-(m:ℝ))) ⁻¹' T m) := measure_mono hsub
    _ ≤ ∑' m : ℤ, volume ((fun h => h + (-(m:ℝ))) ⁻¹' T m) := measure_iUnion_le _
    _ = ∑' m : ℤ, volume (T m) := by
        congr 1
        ext m
        exact measure_preimage_add_right _ _ _
    _ = volume (⋃ m : ℤ, T m) := (measure_iUnion hdisj hmeas).symm
    _ = volume (Ioo lo hi) := by rw [hcov]

/-- Length of the logarithm window: `logb α (1 + q) - logb α (1 + p) ≤ (q - p) / ln α`. -/
lemma base_logb_diff {α : ℕ} (hα : 1 < α) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    Real.logb α (1 + q) - Real.logb α (1 + p) ≤ (q - p) / Real.log α := by
  have hla : 0 < Real.log α := Real.log_pos (by exact_mod_cast hα)
  have hlog : Real.log (1 + q) - Real.log (1 + p) ≤ q - p := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 + q) / (1 + p) from
      div_pos (by linarith) (by linarith))
    have h2 : (1 + q) / (1 + p) - 1 = (q - p) / (1 + p) := by
      field_simp
      ring
    have h3 : (q - p) / (1 + p) ≤ q - p := div_le_self (by linarith) (by linarith)
    linarith
  rw [Real.logb, Real.logb, ← sub_div]
  exact div_le_div_of_nonneg_right hlog hla.le

/-- Inverting `ω`: if `p ≤ ω x ≤ q` then `x` lies in `[1 - logb α (1+q), 1 - logb α (1+p)]`. -/
lemma base_omega_bounds {α : ℕ} (hα : 1 < α) {x p q : ℝ} (hp : 0 ≤ p)
    (h1 : p ≤ ω α x) (h2 : ω α x ≤ q) :
    1 - Real.logb α (1 + q) ≤ x ∧ x ≤ 1 - Real.logb α (1 + p) := by
  have ha : (0:ℝ) < α := by exact_mod_cast (show 0 < α by omega)
  have hb1 : (1:ℝ) < α := by exact_mod_cast hα
  have hne : (α:ℝ) ≠ 1 := ne_of_gt hb1
  have hpow : (α:ℝ) ^ (1 - x) = ω α x + 1 := by
    unfold ω
    ring
  have hlog : Real.logb α ((α:ℝ) ^ (1 - x)) = 1 - x := Real.logb_rpow ha hne
  rw [hpow] at hlog
  have hpos : (0:ℝ) < 1 + p := by linarith
  have hle1 : Real.logb α (1 + p) ≤ Real.logb α (ω α x + 1) :=
    (Real.logb_le_logb hb1 hpos (by linarith)).2 (by linarith)
  have hle2 : Real.logb α (ω α x + 1) ≤ Real.logb α (1 + q) :=
    (Real.logb_le_logb hb1 (by linarith) (by linarith)).2 (by linarith)
  constructor <;> linarith

/-- Powers of `β` at least `2` with exponent `n ≥ 3 + j` have inverses at most `(β³)⁻¹ (1/2)^j`. -/
lemma base_inv_le {β : ℝ} (hβ : 2 ≤ β) {n j : ℕ} (h : 3 + j ≤ n) :
    (β ^ n)⁻¹ ≤ (β ^ 3)⁻¹ * (1 / 2) ^ j := by
  have h1 : β ^ 3 * 2 ^ j ≤ β ^ n := by
    calc β ^ 3 * 2 ^ j ≤ β ^ 3 * β ^ j := by gcongr
      _ = β ^ (3 + j) := by rw [pow_add]
      _ ≤ β ^ n := pow_le_pow_right₀ (by linarith) h
  have hpos : 0 < β ^ 3 * 2 ^ j := by positivity
  calc (β ^ n)⁻¹ ≤ (β ^ 3 * 2 ^ j)⁻¹ := inv_anti₀ hpos h1
    _ = (β ^ 3)⁻¹ * (1 / 2) ^ j := by rw [mul_inv, one_div, inv_pow]

lemma base_zpow_neg (β : ℝ) (n : ℕ) : β ^ (-(n:ℤ)) = (β ^ n)⁻¹ := by
  rw [zpow_neg, zpow_natCast]

/-- Bounds on `piLo` and on the length of `Π_P`, for `β ≥ 2`. -/
lemma base_piLo_bounds {β : ℕ} (hβ : 2 ≤ β) {M : Machine} (P : M.Config) :
    0 ≤ piLo β P ∧ piLo β P + (β : ℝ) ^ (-(P.size : ℤ)) ≤ 2 * ((β : ℝ) ^ 3)⁻¹ := by
  have hb2 : (2:ℝ) ≤ β := by exact_mod_cast hβ
  unfold piLo Machine.Config.size
  rw [base_zpow_neg, base_zpow_neg, base_zpow_neg, base_zpow_neg]
  have A1 := base_inv_le (β := (β:ℝ)) hb2 (n := 3 + P.q.val) (j := 0) (by omega)
  have A2 := base_inv_le (β := (β:ℝ)) hb2 (n := 4 + M.R + P.c 0) (j := 1) (by omega)
  have A3 := base_inv_le (β := (β:ℝ)) hb2 (n := 5 + M.R + P.c 0 + P.c 1) (j := 2) (by omega)
  have A4 := base_inv_le (β := (β:ℝ)) hb2 (n := 6 + M.R + P.c 0 + P.c 1) (j := 3) (by omega)
  norm_num at A1 A2 A3 A4
  have hX : 0 ≤ ((β:ℝ) ^ 3)⁻¹ := by positivity
  have hp : 0 ≤ ((β:ℝ) ^ (3 + P.q.val))⁻¹ := by positivity
  have hp2 : 0 ≤ ((β:ℝ) ^ (4 + M.R + P.c 0))⁻¹ := by positivity
  have hp3 : 0 ≤ ((β:ℝ) ^ (5 + M.R + P.c 0 + P.c 1))⁻¹ := by positivity
  have hp4 : 0 ≤ ((β:ℝ) ^ (6 + M.R + P.c 0 + P.c 1))⁻¹ := by positivity
  constructor
  · linarith
  · linarith

/-- A point of `G_d(e, P)` has `ω t` in `[β^{-e}, β^{-e} + 2 (β^{d+3})⁻¹]`. -/
lemma base_G_window {α β : ℕ} (hβ : 1 < β) {M : Machine} {d e : ℕ} {P : M.Config} {t : ℝ}
    (ht : t ∈ G α β d e P) :
    (β : ℝ) ^ (-(e : ℤ)) ≤ ω α t ∧ ω α t ≤ (β : ℝ) ^ (-(e : ℤ)) + 2 * ((β : ℝ) ^ (d + 3))⁻¹ := by
  have hb2 : 2 ≤ β := by omega
  simp only [G, Set.mem_ofPred_eq] at ht
  obtain ⟨-, -, h2, h3⟩ := ht
  obtain ⟨hpl, hpl2⟩ := base_piLo_bounds hb2 (M := M) P
  have hd : (0:ℝ) < ((β:ℝ) ^ d)⁻¹ := by
    have : (0:ℝ) < β := by exact_mod_cast (show 0 < β by omega)
    positivity
  have hprod : ((β:ℝ) ^ d)⁻¹ * ((β:ℝ) ^ 3)⁻¹ = ((β:ℝ) ^ (d + 3))⁻¹ := by
    rw [pow_add, mul_inv]
  simp only [base_zpow_neg] at h2 h3 hpl2 ⊢
  have m1 := mul_le_mul_of_nonneg_left hpl2 hd.le
  have e2 : ((β:ℝ) ^ d)⁻¹ * (2 * ((β:ℝ) ^ 3)⁻¹) = 2 * ((β : ℝ) ^ (d + 3))⁻¹ := by
    rw [← hprod]; ring
  have m0 := mul_nonneg hd.le hpl
  constructor
  · nlinarith
  · nlinarith

/-- `log α ≥ 0.69` for `α ≥ 2`. -/
lemma base_log_alpha {α : ℕ} (hα : 1 < α) : (0.69 : ℝ) ≤ Real.log α := by
  have h2 : (2:ℝ) ≤ α := by exact_mod_cast hα
  have := Real.log_two_gt_d9
  have := Real.log_le_log (by norm_num) h2
  linarith

/-- The geometric-type sum `∑_{d ∈ [1, l]} d / 2^d ≤ 2`. -/
lemma base_geom_sum (l : ℕ) : ∑ d ∈ Finset.Icc 1 l, (d:ℝ) / 2 ^ d ≤ 2 := by
  have key : ∀ n : ℕ, ∑ d ∈ Finset.Icc 1 n, (d:ℝ) / 2 ^ d = 2 - (n + 2) / 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      field_simp
      ring
  rw [key l]
  have : (0:ℝ) ≤ (l + 2) / 2 ^ l := by positivity
  linarith



/-- Each term `2 (β^{d+3})⁻¹ / ln α` is at most `(37/100) (1/2)^d`. -/
lemma base_A_le {α β : ℕ} (hα : 1 < α) (hβ : 2 ≤ β) (d : ℕ) :
    2 * ((β : ℝ) ^ (d + 3))⁻¹ / Real.log α ≤ (37 / 100) * (1 / 2) ^ d := by
  have hb2 : (2:ℝ) ≤ β := by exact_mod_cast hβ
  have h1 := base_inv_le hb2 (n := d + 3) (j := d) (by omega)
  have h8 : ((β : ℝ) ^ 3)⁻¹ ≤ 1 / 8 := by
    have : (8:ℝ) ≤ (β:ℝ) ^ 3 := by
      calc (8:ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (β:ℝ) ^ 3 := by gcongr
    rw [one_div]
    exact inv_anti₀ (by norm_num) this
  have hl := base_log_alpha hα
  have hp : (0:ℝ) ≤ (1 / 2) ^ d := by positivity
  rw [div_le_iff₀ (by linarith)]
  have hX : 0 ≤ ((β : ℝ) ^ (d + 3))⁻¹ := by positivity
  have hm := mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ (37 / 100) * (1 / 2) ^ d by positivity)
  have hm2 := mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ 2 by norm_num)
  have hm3 := mul_le_mul_of_nonneg_right h8 hp
  nlinarith

/-- The sum of the lengths of all pairs `(d, e)` with `1 ≤ e ≤ d ≤ l` is below `1`. -/
lemma base_sum_bound {α β R l : ℕ} (hα : 1 < α) (hβ : 2 ≤ β) (hR : 2 ≤ R) (hl : 1 ≤ l) :
    ∑ d ∈ Finset.Icc 1 l, ∑ _e ∈ Finset.Icc 1 d,
      (2 * ((β : ℝ) ^ (d + 3))⁻¹ / Real.log α + 1 / (2 * (R : ℝ) * (l : ℝ) ^ 2)) < 1 := by
  set ε : ℝ := 1 / (2 * (R : ℝ) * (l : ℝ) ^ 2) with hε
  have hinner : ∀ d ∈ Finset.Icc 1 l, ∑ e ∈ Finset.Icc 1 d,
      (2 * ((β : ℝ) ^ (d + 3))⁻¹ / Real.log α + ε)
      = (d : ℝ) * (2 * ((β : ℝ) ^ (d + 3))⁻¹ / Real.log α) + (d : ℝ) * ε := by
    intro d _
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_add_distrib]
  have hb1 : ∑ d ∈ Finset.Icc 1 l, (d : ℝ) * (2 * ((β : ℝ) ^ (d + 3))⁻¹ / Real.log α)
      ≤ (37 / 100) * 2 := by
    have hterm : ∀ d ∈ Finset.Icc 1 l, (d : ℝ) * (2 * ((β : ℝ) ^ (d + 3))⁻¹ / Real.log α)
        ≤ (37 / 100) * ((d : ℝ) / 2 ^ d) := by
      intro d _
      have h := base_A_le (α := α) (β := β) hα hβ d
      have hd : (0:ℝ) ≤ d := by positivity
      have e1 : ((1:ℝ) / 2) ^ d = 1 / 2 ^ d := by rw [one_div_pow]
      rw [e1] at h
      calc (d : ℝ) * (2 * ((β : ℝ) ^ (d + 3))⁻¹ / Real.log α)
          ≤ (d : ℝ) * ((37 / 100) * (1 / 2 ^ d)) := mul_le_mul_of_nonneg_left h hd
        _ = (37 / 100) * ((d : ℝ) / 2 ^ d) := by ring
    calc _ ≤ ∑ d ∈ Finset.Icc 1 l, (37 / 100) * ((d : ℝ) / 2 ^ d) := Finset.sum_le_sum hterm
      _ = (37 / 100) * ∑ d ∈ Finset.Icc 1 l, (d : ℝ) / 2 ^ d := by rw [Finset.mul_sum]
      _ ≤ (37 / 100) * 2 := by
        have := base_geom_sum l
        nlinarith
  have hb2 : ∑ d ∈ Finset.Icc 1 l, (d : ℝ) * ε ≤ 1 / 4 := by
    have hle : ∑ d ∈ Finset.Icc 1 l, (d : ℝ) * ε ≤ ∑ d ∈ Finset.Icc 1 l, (l : ℝ) * ε := by
      apply Finset.sum_le_sum
      intro d hd
      rw [Finset.mem_Icc] at hd
      have : (d : ℝ) ≤ l := by exact_mod_cast hd.2
      have hε0 : 0 ≤ ε := by positivity
      exact mul_le_mul_of_nonneg_right this hε0
    have heq : ∑ d ∈ Finset.Icc 1 l, (l : ℝ) * ε = 1 / (2 * (R : ℝ)) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, hε]
      have hl0 : (l : ℝ) ≠ 0 := by
        have : (1:ℝ) ≤ l := by exact_mod_cast hl
        linarith
      have : ((l + 1 - 1 : ℕ) : ℝ) = (l : ℝ) := by simp
      rw [this]
      field_simp
    have hR2 : (2:ℝ) ≤ R := by exact_mod_cast hR
    have : 1 / (2 * (R : ℝ)) ≤ 1 / 4 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  linarith

/-- A point `t` with `t ∈ T_d` has, for some `1 ≤ e ≤ d`, a translate in the window `[lo, hi]`. -/
lemma base_bad_set {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) {M : Machine} {d : ℕ} {t : ℝ}
    (hT : InT α β M d t) :
    ∃ e : ℕ, 1 ≤ e ∧ e ≤ d ∧ ∃ k : ℤ,
      1 - Real.logb α (1 + ((β : ℝ) ^ (-(e : ℤ)) + 2 * ((β : ℝ) ^ (d + 3))⁻¹)) ≤
          t + d * θ α β + k ∧
      t + d * θ α β + k ≤ 1 - Real.logb α (1 + (β : ℝ) ^ (-(e : ℤ))) := by
  unfold InT ModIn at hT
  obtain ⟨k2, hk2⟩ := hT
  simp only [Tag, Set.mem_ofPred_eq] at hk2
  obtain ⟨e, he1, hed, P, hP⟩ := hk2
  obtain ⟨hw1, hw2⟩ := base_G_window (M := M) hβ hP
  have hp : (0:ℝ) ≤ (β : ℝ) ^ (-(e : ℤ)) := zpow_nonneg (by positivity) _
  obtain ⟨h1, h2⟩ := base_omega_bounds hα hp hw1 hw2
  exact ⟨e, he1, hed, k2, h1, h2⟩

/-- The volume of the modular copies of the window for one pair `(d, e)`. -/
lemma base_pair_vol {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (d e : ℕ) (ε : ℝ) :
    volume (Ico (0:ℝ) 1 ∩ {a : ℝ | ∃ m : ℤ, a - m ∈ Ioo
      (1 - Real.logb α (1 + ((β : ℝ) ^ (-(e : ℤ)) + 2 * ((β : ℝ) ^ (d + 3))⁻¹)) - d * θ α β - ε)
      (1 - Real.logb α (1 + (β : ℝ) ^ (-(e : ℤ))) - d * θ α β)})
      ≤ ENNReal.ofReal (2 * ((β : ℝ) ^ (d + 3))⁻¹ / Real.log α + ε) := by
  refine (base_vol_mod_le _ _).trans ?_
  rw [Real.volume_Ioo]
  apply ENNReal.ofReal_le_ofReal
  have hp : (0:ℝ) ≤ (β : ℝ) ^ (-(e : ℤ)) := zpow_nonneg (by positivity) _
  have hc : (0:ℝ) ≤ 2 * ((β : ℝ) ^ (d + 3))⁻¹ := by positivity
  have h := base_logb_diff hα hp (le_add_of_nonneg_right hc)
  rw [add_sub_cancel_left] at h
  linarith

/-- Some `a ∈ [0, 1)` avoids every periodic copy of every pair window of length `ε`. -/
lemma base_gap {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) {R l : ℕ} (hR : 2 ≤ R) (hl : 1 ≤ l) :
    ∃ a ∈ Ico (0:ℝ) 1, ∀ d ∈ Finset.Icc 1 l, ∀ e ∈ Finset.Icc 1 d, ∀ m : ℤ,
      a - m ∉ Ioo
        (1 - Real.logb α (1 + ((β : ℝ) ^ (-(e : ℤ)) + 2 * ((β : ℝ) ^ (d + 3))⁻¹)) - d * θ α β
          - 1 / (2 * (R : ℝ) * (l : ℝ) ^ 2))
        (1 - Real.logb α (1 + (β : ℝ) ^ (-(e : ℤ))) - d * θ α β) := by
  by_contra hcon
  push Not at hcon
  have hsub : Ico (0:ℝ) 1 ⊆ ⋃ d ∈ Finset.Icc 1 l, ⋃ e ∈ Finset.Icc 1 d,
      (Ico (0:ℝ) 1 ∩ {a : ℝ | ∃ m : ℤ, a - m ∈ Ioo
        (1 - Real.logb α (1 + ((β : ℝ) ^ (-(e : ℤ)) + 2 * ((β : ℝ) ^ (d + 3))⁻¹)) - d * θ α β
          - 1 / (2 * (R : ℝ) * (l : ℝ) ^ 2))
        (1 - Real.logb α (1 + (β : ℝ) ^ (-(e : ℤ))) - d * θ α β)}) := by
    intro a ha
    obtain ⟨d, hd, e, he, m, hm⟩ := hcon a ha
    simp only [Set.mem_iUnion]
    exact ⟨d, hd, e, he, ha, m, hm⟩
  have hvol1 : volume (Ico (0:ℝ) 1) = 1 := by simp [Real.volume_Ico]
  have hle := (measure_mono hsub).trans
    ((measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun d _ => (measure_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun e _ => base_pair_vol hα hβ d e _)))
  rw [hvol1] at hle
  have hnn : ∀ d ∈ Finset.Icc 1 l, ∀ e ∈ Finset.Icc 1 d, 0 ≤
      2 * ((β : ℝ) ^ (d + 3))⁻¹ / Real.log α + 1 / (2 * (R : ℝ) * (l : ℝ) ^ 2) := by
    intro d _ e _
    have : 0 < Real.log α := Real.log_pos (by exact_mod_cast hα)
    have hR0 : (0:ℝ) < 2 * (R : ℝ) * (l : ℝ) ^ 2 := by
      have : (2:ℝ) ≤ R := by exact_mod_cast hR
      have : (1:ℝ) ≤ l := by exact_mod_cast hl
      positivity
    positivity
  have hsum := base_sum_bound (α := α) (β := β) (R := R) (l := l) hα (by omega) hR hl
  have hfin : ∑ d ∈ Finset.Icc 1 l, ∑ _e ∈ Finset.Icc 1 d,
      ENNReal.ofReal (2 * ((β : ℝ) ^ (d + 3))⁻¹ / Real.log α + 1 / (2 * (R : ℝ) * (l : ℝ) ^ 2))
      = ENNReal.ofReal (∑ d ∈ Finset.Icc 1 l, ∑ _e ∈ Finset.Icc 1 d,
      (2 * ((β : ℝ) ^ (d + 3))⁻¹ / Real.log α + 1 / (2 * (R : ℝ) * (l : ℝ) ^ 2))) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro d hd
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro e he
      exact hnn d hd e he
    · intro d hd
      exact Finset.sum_nonneg fun e he => hnn d hd e he
  have hlt : ENNReal.ofReal (∑ d ∈ Finset.Icc 1 l, ∑ _e ∈ Finset.Icc 1 d,
      (2 * ((β : ℝ) ^ (d + 3))⁻¹ / Real.log α + 1 / (2 * (R : ℝ) * (l : ℝ) ^ 2))) < 1 :=
    ENNReal.ofReal_lt_one.2 hsum
  rw [← hfin] at hlt
  exact absurd (hle.trans_lt hlt) (lt_irrefl _)

/-- Lemma 6.5: some open interval of length `1 / (2 R ℓ²)` meets no `T_d` with `1 ≤ d ≤ ℓ`. -/
theorem base {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (M : Machine) {l : ℕ} (hl : 1 ≤ l) :
    ∃ a : ℝ, ∀ t : ℝ, ModIn t (Ioo a (a + 1 / (2 * M.R * (l : ℝ) ^ 2))) →
      ∀ d : ℕ, 1 ≤ d → d ≤ l → ¬ InT α β M d t := by
  obtain ⟨a, ha, hgap⟩ := base_gap hα hβ (R := M.R) (l := l) (by have := M.two_le; omega) hl
  refine ⟨a, fun t ht d hd1 hdl hT => ?_⟩
  obtain ⟨k, hk⟩ := ht
  obtain ⟨e, he1, hed, k2, hlo, hhi⟩ := base_bad_set hα hβ hT
  refine hgap d (Finset.mem_Icc.2 ⟨hd1, hdl⟩) e (Finset.mem_Icc.2 ⟨he1, hed⟩) (k - k2) ?_
  have hk' := hk
  simp only [Set.mem_Ioo] at hk' ⊢
  push_cast
  constructor <;> linarith [hk'.1, hk'.2, hlo, hhi]

end PresburgerPowers
