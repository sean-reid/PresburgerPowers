import PresburgerPowers.Completeness.Defs

namespace PresburgerPowers

open Real Set

private lemma near_zpow_neg_nat (B : ℝ) (e : ℕ) : B ^ (-(e : ℤ)) = 1 / B ^ e := by
  rw [zpow_neg, zpow_natCast, one_div]

private lemma near_zpow_neg_le (B : ℝ) (hB : 1 ≤ B) (n : ℕ) (h : 3 ≤ n) :
    B ^ (-(n : ℤ)) ≤ 1 / B ^ 3 := by
  rw [near_zpow_neg_nat]
  exact one_div_le_one_div_of_le (pow_pos (by linarith) 3) (pow_le_pow_right₀ hB h)

private lemma near_u_upper {α β e : ℕ} (hα : 1 < α) (hβ : 1 < β) :
    u α β e ≤ 1 / ((β : ℝ) ^ e * Real.log α) := by
  have hB : (1 : ℝ) < β := by exact_mod_cast hβ
  have hB0 : (0 : ℝ) < β := by linarith
  have hL : 0 < Real.log α := Real.log_pos (by exact_mod_cast hα)
  have hpe : (0 : ℝ) < (β : ℝ) ^ e := pow_pos hB0 e
  have hy : (0 : ℝ) < 1 / (β : ℝ) ^ e := by positivity
  have h1 := Real.log_le_sub_one_of_pos (x := 1 + 1 / (β : ℝ) ^ e) (by linarith)
  have h2 : Real.log (1 + 1 / (β : ℝ) ^ e) ≤ 1 / (β : ℝ) ^ e := by linarith
  have e2 : 1 / ((β : ℝ) ^ e * Real.log α) = (1 / (β : ℝ) ^ e) / Real.log α := by ring
  unfold u
  rw [Real.logb, near_zpow_neg_nat, e2]
  exact div_le_div_of_nonneg_right h2 hL.le

private lemma near_u_lower {α β e : ℕ} (hα : 1 < α) (hβ : 1 < β) :
    1 / (2 * ((β : ℝ) ^ e * Real.log α)) ≤ u α β e := by
  have hB : (1 : ℝ) < β := by exact_mod_cast hβ
  have hB0 : (0 : ℝ) < β := by linarith
  have hL : 0 < Real.log α := Real.log_pos (by exact_mod_cast hα)
  have hy0 : (0 : ℝ) < 1 / (β : ℝ) ^ e := by positivity
  have hy1 : 1 / (β : ℝ) ^ e ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hB.le
  have hpos : (0 : ℝ) < 1 + 1 / (β : ℝ) ^ e := by linarith
  have hinv : (1 + 1 / (β : ℝ) ^ e)⁻¹ ≤ 1 - (1 / (β : ℝ) ^ e) / 2 := by
    have hm : (1 + 1 / (β : ℝ) ^ e)⁻¹ * (1 + 1 / (β : ℝ) ^ e) = 1 := inv_mul_cancel₀ hpos.ne'
    have hw : 0 < (1 + 1 / (β : ℝ) ^ e)⁻¹ := inv_pos.2 hpos
    nlinarith [mul_nonneg hy0.le (sub_nonneg.2 hy1)]
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have e1 : 1 / (2 * ((β : ℝ) ^ e * Real.log α)) = (1 / (β : ℝ) ^ e / 2) / Real.log α := by ring
  unfold u
  rw [Real.logb, near_zpow_neg_nat, e1]
  exact div_le_div_of_nonneg_right (by linarith) hL.le

private lemma near_kappa_eq {α β e : ℕ} (hβ : 1 < β) :
    κ α β e = (β : ℝ) / ((β : ℝ) ^ e * Real.log α) := by
  have hB1 : (1 : ℝ) < β := by exact_mod_cast hβ
  have hB0 : (0 : ℝ) < β := by linarith
  unfold κ
  rw [zpow_sub₀ hB0.ne', zpow_one, zpow_natCast, div_div]

private lemma near_piLo_bound {M : Machine} {β : ℕ} (hβ : 1 < β) (P : M.Config) :
    0 ≤ piLo β P ∧ piLo β P + (β : ℝ) ^ (-(P.size : ℤ)) ≤ 4 * (1 / (β : ℝ) ^ 3) := by
  have hB1 : (1 : ℝ) < β := by exact_mod_cast hβ
  have hB : (1 : ℝ) ≤ β := by linarith
  have hB0 : (0 : ℝ) < β := by linarith
  have h1 := near_zpow_neg_le (β : ℝ) hB (3 + P.q.val) (by omega)
  have h2 := near_zpow_neg_le (β : ℝ) hB (4 + M.R + P.c 0) (by omega)
  have h3 := near_zpow_neg_le (β : ℝ) hB (5 + M.R + P.c 0 + P.c 1) (by omega)
  have h4 := near_zpow_neg_le (β : ℝ) hB (6 + M.R + P.c 0 + P.c 1) (by omega)
  unfold piLo
  simp only [Machine.Config.size]
  constructor
  · positivity
  · linarith

private lemma near_G_bounds {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) {M : Machine} {d e : ℕ}
    {P : M.Config} {t : ℝ} (ht : t ∈ G α β d e P) :
    0 < t ∧ t < 1 ∧ u α β e ≤ 1 - t ∧
      1 - t ≤ u α β e + 4 * (1 / (β : ℝ) ^ d) * (1 / (β : ℝ) ^ 3) / Real.log α := by
  have hA1 : (1 : ℝ) < α := by exact_mod_cast hα
  have hB1 : (1 : ℝ) < β := by exact_mod_cast hβ
  have hA0 : (0 : ℝ) < α := by linarith
  have hB0 : (0 : ℝ) < β := by linarith
  have hL : 0 < Real.log α := Real.log_pos hA1
  unfold G at ht
  obtain ⟨h0, h1, hlo, hhi⟩ := ht
  obtain ⟨hp0, hpb⟩ := near_piLo_bound (M := M) hβ P
  have hy0 : (0 : ℝ) < (β : ℝ) ^ (-(e : ℤ)) := zpow_pos hB0 _
  have hd0 : (0 : ℝ) ≤ (β : ℝ) ^ (-(d : ℤ)) := (zpow_pos hB0 _).le
  have hw : 1 + ω α t = (α : ℝ) ^ (1 - t) := by unfold ω; ring
  have hT : 1 - t = Real.logb α (1 + ω α t) := by
    rw [hw, Real.logb_rpow hA0 hA1.ne']
  have hU' : u α β e = Real.logb α (1 + (β : ℝ) ^ (-(e : ℤ))) := rfl
  have hwy : (β : ℝ) ^ (-(e : ℤ)) ≤ ω α t := by
    have : 0 ≤ (β : ℝ) ^ (-(d : ℤ)) * piLo β P := mul_nonneg hd0 hp0
    linarith
  have hmono : Real.log (1 + (β : ℝ) ^ (-(e : ℤ))) ≤ Real.log (1 + ω α t) :=
    Real.log_le_log (by linarith) (by linarith)
  refine ⟨h0, h1, ?_, ?_⟩
  · rw [hT, hU']
    simp only [Real.logb]
    exact div_le_div_of_nonneg_right hmono hL.le
  · have hpos : (0 : ℝ) < 1 + ω α t := by linarith
    have hpos' : (0 : ℝ) < 1 + (β : ℝ) ^ (-(e : ℤ)) := by linarith
    have hq : Real.log (1 + ω α t) - Real.log (1 + (β : ℝ) ^ (-(e : ℤ))) =
        Real.log ((1 + ω α t) / (1 + (β : ℝ) ^ (-(e : ℤ)))) :=
      (Real.log_div hpos.ne' hpos'.ne').symm
    have h2 := Real.log_le_sub_one_of_pos (div_pos hpos hpos')
    have h3 : (1 + ω α t) / (1 + (β : ℝ) ^ (-(e : ℤ))) - 1 ≤
        ω α t - (β : ℝ) ^ (-(e : ℤ)) := by
      rw [div_sub_one hpos'.ne']
      have e3 : 1 + ω α t - (1 + (β : ℝ) ^ (-(e : ℤ))) = ω α t - (β : ℝ) ^ (-(e : ℤ)) := by ring
      rw [e3]
      exact div_le_self (by linarith) (by linarith)
    have h4 : ω α t - (β : ℝ) ^ (-(e : ℤ)) ≤ 4 * (1 / (β : ℝ) ^ d) * (1 / (β : ℝ) ^ 3) := by
      have hsz : (β : ℝ) ^ (-(d : ℤ)) * (piLo β P + (β : ℝ) ^ (-(P.size : ℤ))) ≤
          (β : ℝ) ^ (-(d : ℤ)) * (4 * (1 / (β : ℝ) ^ 3)) :=
        mul_le_mul_of_nonneg_left hpb hd0
      simp only [near_zpow_neg_nat] at hsz hhi
      have e4 : 1 / (β : ℝ) ^ d * (4 * (1 / (β : ℝ) ^ 3)) =
          4 * (1 / (β : ℝ) ^ d) * (1 / (β : ℝ) ^ 3) := by ring
      have hye : (β : ℝ) ^ (-(e : ℤ)) = 1 / (β : ℝ) ^ e := near_zpow_neg_nat _ _
      linarith
    have hdiff : Real.log (1 + ω α t) ≤
        Real.log (1 + (β : ℝ) ^ (-(e : ℤ))) + 4 * (1 / (β : ℝ) ^ d) * (1 / (β : ℝ) ^ 3) := by
      linarith
    rw [hT, hU']
    simp only [Real.logb]
    rw [← add_div]
    exact div_le_div_of_nonneg_right hdiff hL.le

private lemma near_delta_le_one {C_U : ℝ} (hC : 0 ≤ C_U) (x : ℝ) : δ C_U x ≤ 1 := by
  unfold δ
  apply Real.exp_le_one_iff.2
  have := mul_nonneg hC (sq_nonneg (Real.log (x + 2)))
  linarith

private lemma near_delta_anti {C_U : ℝ} (hC : 0 ≤ C_U) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    δ C_U y ≤ δ C_U x := by
  unfold δ
  apply Real.exp_le_exp.2
  have h1 : Real.log (x + 2) ≤ Real.log (y + 2) := Real.log_le_log (by linarith) (by linarith)
  have h2 : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith)
  have h3 : Real.log (x + 2) ^ 2 ≤ Real.log (y + 2) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hC]

private lemma near_C_nonneg {α β : ℕ} {C_U : ℝ}
    (hU : FormBound α β C_U) : 0 ≤ C_U := by
  by_contra hneg
  have hneg' : C_U < 0 := not_le.1 hneg
  have hc : 0 < -C_U := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hX1 : 1 ≤ 1 + Real.log 2 / (-C_U) := by
    have := div_pos hlog2 hc
    linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp (1 + Real.log 2 / (-C_U)))
  have hexp1 : (1 : ℝ) < Real.exp (1 + Real.log 2 / (-C_U)) := by
    have := Real.add_one_le_exp (1 + Real.log 2 / (-C_U))
    have h0 : (0 : ℝ) < Real.log 2 / (-C_U) := div_pos hlog2 hc
    linarith
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) < m := by linarith
    have : 1 < m := by exact_mod_cast this
    omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hlogm : 1 + Real.log 2 / (-C_U) < Real.log ((m : ℝ) + 2) := by
    have h1 : Real.log (Real.exp (1 + Real.log 2 / (-C_U))) < Real.log m :=
      Real.log_lt_log (Real.exp_pos _) hm
    rw [Real.log_exp] at h1
    have h2 : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith
  have hL2 : 1 + Real.log 2 / (-C_U) ≤ Real.log ((m : ℝ) + 2) ^ 2 := by
    have : 1 ≤ Real.log ((m : ℝ) + 2) := by linarith
    nlinarith
  have hne : -C_U ≠ 0 := hc.ne'
  have hne' : C_U ≠ 0 := hneg'.ne
  have hdiv : (-C_U) * (Real.log 2 / (-C_U)) = Real.log 2 := by
    field_simp
  have hcX : (-C_U) * (1 + Real.log 2 / (-C_U)) = -C_U + Real.log 2 := by
    rw [mul_add, mul_one, hdiv]
  have hδ : Real.log 2 ≤ (-C_U) * Real.log ((m : ℝ) + 2) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hL2 hc.le]
  have hδ2 : 2 ≤ δ C_U m := by
    unfold δ
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.2 hδ
  have hcd := (hU m 1 hm1 le_rfl).1
  have hhalf := abs_sub_round ((m : ℝ) * θ α β + y α β 1)
  unfold cdist at hcd
  linarith

private lemma near_num_A (B L p : ℝ) (hB : 2 ≤ B) (hL : 0 < L) (hp : 0 < p) :
    1 / (p * L) + 4 * (1 / p) * (1 / B ^ 3) / L < 2 * (B / (p * L)) := by
  have hB0 : 0 < B := by linarith
  have hpL : 0 < p * L := mul_pos hp hL
  have hB3 : (8 : ℝ) ≤ B ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB 3
    norm_num at this
    linarith
  have h4 : 4 / B ^ 3 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have e1 : 1 / (p * L) + 4 * (1 / p) * (1 / B ^ 3) / L = (1 + 4 / B ^ 3) / (p * L) := by
    field_simp
  have e2 : 2 * (B / (p * L)) = (2 * B) / (p * L) := by ring
  rw [e1, e2]
  apply div_lt_div_of_pos_right _ hpL
  linarith

private lemma near_num_B (B L p : ℝ) (hB : 2 ≤ B) (hL : 0 < L) (hp : 0 < p) :
    4 * (1 / (p * B)) * (1 / B ^ 3) / L < 1 / (2 * (p * L)) := by
  have hB0 : 0 < B := by linarith
  have hpL : 0 < p * L := mul_pos hp hL
  have e1 : 4 * (1 / (p * B)) * (1 / B ^ 3) / L = (4 / B ^ 4) / (p * L) := by
    field_simp
  have e2 : 1 / (2 * (p * L)) = (1 / 2) / (p * L) := by ring
  rw [e1, e2]
  apply div_lt_div_of_pos_right _ hpL
  have hB4 : (16 : ℝ) ≤ B ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB 4
    norm_num at this
    linarith
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- Lemma 5.6: `G_{d₀}(e₀, P') - d₀θ` meets no `T_d` with `d₀ < d ≤ ℓ`. -/
theorem near {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) {M : Machine} {C_U : ℝ}
    (hU : FormBound α β C_U) {e₀ d₀ l : ℕ} (P' : M.Config) (he₀ : 1 ≤ e₀) (hd₀ : e₀ ≤ d₀)
    (hl : 1 ≤ l) (hκ : 2 * κ α β e₀ < δ C_U l) (t : ℝ)
    (ht : ModIn (t + d₀ * θ α β) (G α β d₀ e₀ P')) :
    ∀ d : ℕ, d₀ < d → d ≤ l → ¬ InT α β M d t := by
  intro d hd hdl hIT
  have hC0 : 0 ≤ C_U := near_C_nonneg hU
  obtain ⟨k, hk⟩ := hIT
  obtain ⟨j, hj⟩ := ht
  unfold Tag at hk
  obtain ⟨e₁, he₁, he₁d, P'', hb⟩ := hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd.le
  have hm : 1 ≤ m := by omega
  have hmle : (m : ℝ) ≤ l := by exact_mod_cast (by omega : m ≤ l)
  obtain ⟨ha0, ha1, hau_lo, hau_hi⟩ := near_G_bounds hα hβ hj
  obtain ⟨hb0, hb1, hbu_lo, hbu_hi⟩ := near_G_bounds hα hβ hb
  have hB1 : (1 : ℝ) < β := by exact_mod_cast hβ
  have hA1 : (1 : ℝ) < α := by exact_mod_cast hα
  have hL : 0 < Real.log α := Real.log_pos hA1
  have hB2 : (2 : ℝ) ≤ β := by
    have h2 : 2 ≤ β := hβ
    exact_mod_cast h2
  have hpe : (0 : ℝ) < (β : ℝ) ^ e₀ := by positivity
  have hpow : 1 / (β : ℝ) ^ d₀ ≤ 1 / (β : ℝ) ^ e₀ :=
    one_div_le_one_div_of_le hpe (pow_le_pow_right₀ hB1.le hd₀)
  have hΛ₀ : 4 * (1 / (β : ℝ) ^ d₀) * (1 / (β : ℝ) ^ 3) / Real.log α ≤
      4 * (1 / (β : ℝ) ^ e₀) * (1 / (β : ℝ) ^ 3) / Real.log α := by
    apply div_le_div_of_nonneg_right _ hL.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num))
      (by positivity)
  have hΛd : 4 * (1 / (β : ℝ) ^ (d₀ + m)) * (1 / (β : ℝ) ^ 3) / Real.log α ≤
      4 * (1 / ((β : ℝ) ^ e₀ * β)) * (1 / (β : ℝ) ^ 3) / Real.log α := by
    apply div_le_div_of_nonneg_right _ hL.le
    have hpow2 : 1 / (β : ℝ) ^ (d₀ + m) ≤ 1 / ((β : ℝ) ^ e₀ * β) := by
      rw [← pow_succ]
      exact one_div_le_one_div_of_le (pow_pos (by linarith) _)
        (pow_le_pow_right₀ hB1.le (by omega))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 (by norm_num))
      (by positivity)
  have hu₀up := near_u_upper (α := α) (e := e₀) hα hβ
  have hu₀lo := near_u_lower (e := e₀) hα hβ
  have hκ₀ := near_kappa_eq (α := α) (e := e₀) hβ
  have hnumA := near_num_A (β : ℝ) (Real.log α) ((β : ℝ) ^ e₀) hB2 hL hpe
  have hnumB := near_num_B (β : ℝ) (Real.log α) ((β : ℝ) ^ e₀) hB2 hL hpe
  have hδ1 := near_delta_le_one hC0 (l : ℝ)
  have hδ := near_delta_anti hC0 (x := (m : ℝ)) (y := (l : ℝ)) (by positivity) hmle
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (1 - (t + (d₀ : ℝ) * θ α β + (j : ℝ))) -
      (1 - (t + ((d₀ + m : ℕ) : ℝ) * θ α β + (k : ℝ))) + u α β e₁ := ⟨_, rfl⟩
  have hvlo : u α β e₀ - 4 * (1 / (β : ℝ) ^ (d₀ + m)) * (1 / (β : ℝ) ^ 3) / Real.log α ≤ v := by
    rw [hv]
    linarith
  have hvhi : v ≤ u α β e₀ + 4 * (1 / (β : ℝ) ^ d₀) * (1 / (β : ℝ) ^ 3) / Real.log α := by
    rw [hv]
    linarith
  have hvpos : 0 < v := by linarith
  have hvlt : v < 2 * κ α β e₀ := by
    rw [hκ₀]
    linarith
  have hx : v = (m : ℝ) * θ α β - y α β e₁ + ((k : ℝ) - (j : ℝ) + 1) := by
    rw [hv]
    push_cast
    unfold y
    ring
  have hFB := (hU m e₁ hm he₁).2
  rcases hFB with h1 | ⟨j', hj'⟩
  · unfold cdist at h1
    have hr := round_le ((m : ℝ) * θ α β - y α β e₁) (-(k - j + 1))
    have hxv : (m : ℝ) * θ α β - y α β e₁ - ((-(k - j + 1) : ℤ) : ℝ) = v := by
      rw [hx]
      push_cast
      ring
    rw [hxv, abs_of_pos hvpos] at hr
    linarith
  · have hz : ((j' + (k - j + 1) : ℤ) : ℝ) = v := by
      rw [hx]
      push_cast
      linarith [hj']
    have hz0 : (0 : ℝ) < ((j' + (k - j + 1) : ℤ) : ℝ) := by
      rw [hz]
      exact hvpos
    have hz1 : ((j' + (k - j + 1) : ℤ) : ℝ) < 1 := by
      rw [hz]
      linarith
    have hz0' : (0 : ℤ) < j' + (k - j + 1) := by exact_mod_cast hz0
    have hz1' : j' + (k - j + 1) < (1 : ℤ) := by exact_mod_cast hz1
    omega

end PresburgerPowers
