import PresburgerPowers.Completeness.Defs

namespace PresburgerPowers

lemma zpow_eq_exp_log {x : ℝ} (hx : 0 < x) (k : ℤ) : x ^ k = Real.exp (k * Real.log x) := by
  rw [mul_comm, Real.exp_mul, Real.rpow_intCast, Real.exp_log hx]

lemma natpow_eq_exp_log {x : ℝ} (hx : 0 < x) (k : ℕ) : x ^ k = Real.exp (k * Real.log x) := by
  rw [← zpow_natCast, zpow_eq_exp_log hx]
  norm_cast

lemma eventually_poly_le_exp (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (K : ℝ) :
    ∀ᶠ x in Filter.atTop, K * x ^ k ≤ Real.exp (ρ * x) := by
  have hε : (0:ℝ) < 1 / (|K| + 1) := by positivity
  have h := (isLittleO_pow_exp_pos_mul_atTop k hρ).def hε
  filter_upwards [h, Filter.eventually_ge_atTop 0] with x hx hx0
  simp only [Real.norm_eq_abs] at hx
  rw [abs_of_nonneg (pow_nonneg hx0 k), abs_of_pos (Real.exp_pos _)] at hx
  have hK : 0 ≤ x ^ k := pow_nonneg hx0 k
  have hpos := Real.exp_pos (ρ * x)
  have h1 : K * x ^ k ≤ |K| * x ^ k := by
    have := le_abs_self K
    nlinarith
  have h2 : |K| * x ^ k ≤ |K| * (1 / (|K| + 1) * Real.exp (ρ * x)) :=
    mul_le_mul_of_nonneg_left hx (abs_nonneg K)
  have h3 : |K| * (1 / (|K| + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  nlinarith

lemma delta_anti {C_U : ℝ} (hC : 0 ≤ C_U) {m m' : ℝ} (hm : 0 ≤ m) (hmm : m ≤ m') :
    δ C_U m' ≤ δ C_U m := by
  unfold δ
  apply Real.exp_le_exp.2
  have h1 : Real.log (m + 2) ≤ Real.log (m' + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have h2 : 0 ≤ Real.log (m + 2) := Real.log_nonneg (by linarith)
  have h3 : Real.log (m + 2) ^ 2 ≤ Real.log (m' + 2) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hC]

lemma kappa_eq (α β : ℕ) (hβ : 1 < β) (N : ℕ) :
    κ α β N = (β : ℝ) * Real.exp (-((N : ℝ) * Real.log β)) / Real.log α := by
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast (by omega : 0 < β)
  unfold κ
  rw [zpow_eq_exp_log hβ0, show ((1 - (N : ℤ) : ℤ) : ℝ) * Real.log β
    = Real.log β + -((N : ℝ) * Real.log β) by push_cast; ring, Real.exp_add, Real.exp_log hβ0]

/-- Upper constant for `ℓ(N)` in terms of `log N`. -/
noncomputable def EE (α β : ℕ) (C_U : ℝ) : ℝ :=
  (9 * C_U + |Real.log (4 / Real.log α)|) / Real.log β + 2

lemma ell_spec (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) {C_U : ℝ} (hC : 0 ≤ C_U) (N : ℕ)
    (hN : 1 ≤ N) :
    1 ≤ ell α β C_U N ∧ (ell α β C_U N : ℝ) ≤ EE α β C_U * (1 + Real.log N) ^ 2 := by
  have ha : 0 < Real.log α := Real.log_pos (by exact_mod_cast hα)
  have hb : 0 < Real.log β := Real.log_pos (by exact_mod_cast hβ)
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set b := Real.log β with hbdef
  set c0 := |Real.log (4 / Real.log α)| with hc0
  have hc0nn : 0 ≤ c0 := abs_nonneg _
  set L := Real.log (2 * (N : ℝ) + 2) with hLdef
  set ℓ := Real.log (N : ℝ) with hℓdef
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hN'
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hLup : L ≤ 3 + ℓ := by
    have h1 : 2 * (N : ℝ) + 2 ≤ 4 * N := by linarith
    have h2 : L ≤ Real.log (4 * (N : ℝ)) :=
      Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by norm_num) (by linarith)] at h2
    have h4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (x := 4) (by norm_num)
      linarith
    linarith
  set T := C_U * L ^ 2 + c0 with hT
  have hT0 : 0 ≤ T := by positivity
  set l0 : ℕ := ⌈T / b⌉₊ + 1 with hl0
  have hl0R : (l0 : ℝ) * b ≥ T := by
    have h1 := Nat.le_ceil (T / b)
    have h2 : (l0 : ℝ) = (⌈T / b⌉₊ : ℝ) + 1 := by rw [hl0]; push_cast; ring
    rw [h2]
    have : T / b * b = T := div_mul_cancel₀ T hb.ne'
    nlinarith
  have hmem : l0 ∈ {l : ℕ | 1 ≤ l ∧ 4 * (β : ℝ) ^ (-(l : ℤ)) / Real.log α ≤ δ C_U (2 * N)} := by
    refine ⟨by omega, ?_⟩
    have hβ0 : (0 : ℝ) < β := by exact_mod_cast (by omega : 0 < β)
    rw [zpow_eq_exp_log hβ0, ← hbdef]
    unfold δ
    have e1 : 4 * Real.exp (↑(-(l0 : ℤ)) * Real.log β) / Real.log α
        = Real.exp (Real.log (4 / Real.log α) + -((l0 : ℝ) * b)) := by
      rw [Real.exp_add, Real.exp_log (by positivity)]
      push_cast
      rw [← hbdef]
      field_simp
    rw [e1]
    apply Real.exp_le_exp.2
    have hkey : C_U * L ^ 2 + Real.log (4 / Real.log α) ≤ (l0 : ℝ) * b := by
      have h5 : c0 = |Real.log (4 / Real.log α)| := hc0
      have := le_abs_self (Real.log (4 / Real.log α))
      rw [hT] at hl0R
      linarith
    push_cast
    have : 2 * (N : ℝ) + 2 = 2 * (N : ℝ) + 2 := rfl
    rw [show -C_U * Real.log (2 * (N : ℝ) + 2) ^ 2 = -(C_U * L ^ 2) by rw [hLdef]; ring]
    linarith
  have hsInf : ell α β C_U N ≤ l0 := Nat.sInf_le hmem
  have hge : 1 ≤ ell α β C_U N := (Nat.sInf_mem ⟨l0, hmem⟩).1
  refine ⟨hge, ?_⟩
  have hup : (ell α β C_U N : ℝ) ≤ T / b + 2 := by
    have h1 : (ell α β C_U N : ℝ) ≤ (l0 : ℝ) := by exact_mod_cast hsInf
    have h2 : (l0 : ℝ) < T / b + 2 := by
      have := Nat.ceil_lt_add_one (show 0 ≤ T / b by positivity)
      rw [hl0]; push_cast; linarith
    linarith
  have hTb : T ≤ (9 * C_U + c0) * (1 + ℓ) ^ 2 := by
    have hL2 : L ^ 2 ≤ 9 * (1 + ℓ) ^ 2 := by
      have := pow_le_pow_left₀ hL0 hLup 2
      nlinarith
    have hsq : (1:ℝ) ≤ (1 + ℓ) ^ 2 := by nlinarith
    rw [hT]
    nlinarith [mul_le_mul_of_nonneg_left hL2 hC, mul_le_mul_of_nonneg_left hsq hc0nn]
  have hE : T / b + 2 ≤ EE α β C_U * (1 + ℓ) ^ 2 := by
    unfold EE
    rw [← hc0]
    have hsq : (1:ℝ) ≤ (1 + ℓ) ^ 2 := by nlinarith
    have : T / b ≤ (9 * C_U + c0) * (1 + ℓ) ^ 2 / b := div_le_div_of_nonneg_right hTb hb.le
    have e2 : (9 * C_U + c0) * (1 + ℓ) ^ 2 / b + 2 * (1 + ℓ) ^ 2 =
        ((9 * C_U + c0) / b + 2) * (1 + ℓ) ^ 2 := by ring
    nlinarith
  have : (ell α β C_U N : ℝ) ≤ EE α β C_U * (1 + Real.log N) ^ 2 := by
    linarith
  exact this

lemma kappa_delta_lt (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) {C_U : ℝ} (hC : 0 ≤ C_U) (N : ℕ)
    {m s : ℝ} (hm : 0 ≤ m) (hs : Real.log (m + 2) ≤ s)
    (hTT : C_U * s ^ 2 + |Real.log (2 * (β : ℝ) / Real.log α)| < Real.log β * (N : ℝ)) :
    2 * κ α β N < δ C_U m := by
  have ha : 0 < Real.log α := Real.log_pos (by exact_mod_cast hα)
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast (by omega : 0 < β)
  have hb : 0 < Real.log β := Real.log_pos (by exact_mod_cast hβ)
  rw [kappa_eq α β hβ N]
  unfold δ
  have hL0 : 0 ≤ Real.log (m + 2) := Real.log_nonneg (by linarith)
  have hsq : Real.log (m + 2) ^ 2 ≤ s ^ 2 := by nlinarith
  have e2 : 2 * ((β : ℝ) * Real.exp (-((N : ℝ) * Real.log β)) / Real.log α)
      = Real.exp (Real.log (2 * (β : ℝ) / Real.log α) + -((N : ℝ) * Real.log β)) := by
    rw [Real.exp_add, Real.exp_log (by positivity)]
    ring
  rw [e2]
  have h1 : Real.exp (Real.log (2 * (β : ℝ) / Real.log α) + -((N : ℝ) * Real.log β))
      < Real.exp (-(C_U * s ^ 2)) := by
    apply Real.exp_lt_exp.2
    have := le_abs_self (Real.log (2 * (β : ℝ) / Real.log α))
    linarith
  refine lt_of_lt_of_le h1 (Real.exp_le_exp.2 ?_)
  nlinarith [mul_le_mul_of_nonneg_left hsq hC]

lemma ell_log_bound (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) {C_U : ℝ} (hC : 0 ≤ C_U) (N : ℕ)
    (hN : 1 ≤ N) :
    Real.log (ell α β C_U N + 2) ≤ Real.log (EE α β C_U + 2) + 2 * Real.log (1 + Real.log N) := by
  obtain ⟨h1, h2⟩ := ell_spec α β hα hβ hC N hN
  have hℓ0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hE : 0 ≤ EE α β C_U := by
    unfold EE
    have := abs_nonneg (Real.log (4 / Real.log α))
    have hb : 0 < Real.log β := Real.log_pos (by exact_mod_cast hβ)
    have : 0 ≤ (9 * C_U + |Real.log (4 / Real.log α)|) / Real.log β := by positivity
    linarith
  have hq : 1 ≤ (1 + Real.log N) ^ 2 := by nlinarith
  have hpos : (0 : ℝ) < (ell α β C_U N : ℝ) + 2 := by
    have : (1 : ℝ) ≤ (ell α β C_U N : ℝ) := by exact_mod_cast h1
    linarith
  have hle : (ell α β C_U N : ℝ) + 2 ≤ (EE α β C_U + 2) * (1 + Real.log N) ^ 2 := by
    nlinarith
  have hlog := Real.log_le_log hpos hle
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at hlog
  push_cast at hlog
  linarith

lemma evA1 {b C_U c1 D : ℝ} (hb : 0 < b) (hC : 0 ≤ C_U) (hc1 : 0 ≤ c1) (hD : 0 ≤ D) :
    ∀ᶠ x in Filter.atTop, C_U * (D + 4 * (x * b)) ^ 2 + c1 < b * Real.exp (x * b) := by
  set Q := C_U * (D + 4 * b) ^ 2 + c1 with hQ
  have hQ0 : 0 ≤ Q := by
    have : 0 ≤ (D + 4 * b) ^ 2 := sq_nonneg _
    rw [hQ]; nlinarith [mul_nonneg hC this]
  have h := eventually_poly_le_exp 2 hb (2 * (Q + 1) / b)
  filter_upwards [h, Filter.eventually_ge_atTop 1] with x hx hx1
  have hx' : 2 * (Q + 1) / b * x ^ 2 ≤ Real.exp (x * b) := by
    rw [mul_comm x b]; exact hx
  have hxb : 0 ≤ x * b := mul_nonneg (by linarith) hb.le
  have h0 : 0 ≤ D + 4 * (x * b) := by linarith
  have hle : D + 4 * (x * b) ≤ (D + 4 * b) * x := by nlinarith
  have h1 : (D + 4 * (x * b)) ^ 2 ≤ (D + 4 * b) ^ 2 * x ^ 2 := by
    have := pow_le_pow_left₀ h0 hle 2
    nlinarith
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  have hbK : b * (2 * (Q + 1) / b * x ^ 2) = 2 * (Q + 1) * x ^ 2 := by
    field_simp
  have hg1 : C_U * (D + 4 * (x * b)) ^ 2 ≤ C_U * (D + 4 * b) ^ 2 * x ^ 2 :=
    by nlinarith [mul_le_mul_of_nonneg_left h1 hC]
  have hg2 : c1 ≤ c1 * x ^ 2 := by nlinarith
  have hg3 := mul_le_mul_of_nonneg_left hx' hb.le
  have hQe : Q * x ^ 2 = C_U * (D + 4 * b) ^ 2 * x ^ 2 + c1 * x ^ 2 := by
    rw [hQ]; ring
  have hQx : Q * x ^ 2 < 2 * (Q + 1) * x ^ 2 := by nlinarith
  linarith

lemma evA2 {b K0 : ℝ} (hb : 0 < b) (hK0 : 0 ≤ K0) :
    ∀ᶠ x in Filter.atTop, (x + 1) * b + K0 ≤ b * Real.exp (x * b) := by
  have h := eventually_poly_le_exp 1 hb ((2 * b + K0) / b)
  filter_upwards [h, Filter.eventually_ge_atTop 1] with x hx hx1
  have hx' : (2 * b + K0) / b * x ^ 1 ≤ Real.exp (x * b) := by
    rw [mul_comm x b]; exact hx
  have hbK : b * ((2 * b + K0) / b * x ^ 1) = (2 * b + K0) * x := by
    field_simp
  have := mul_le_mul_of_nonneg_left hx' hb.le
  nlinarith [mul_nonneg (add_nonneg hb.le hK0) (sub_nonneg.2 hx1)]

lemma evA3 {a b K : ℝ} (ha : 0 < a) (hb : 0 < b) (hK : 0 ≤ K) :
    ∀ᶠ x in Filter.atTop, K * (1 + x * b) ^ 4 ≤ a * Real.exp (b * Real.exp (x * b)) := by
  have h := eventually_poly_le_exp 4 (ρ := b ^ 2) (by positivity) (K * (1 + b) ^ 4 / a)
  filter_upwards [h, Filter.eventually_ge_atTop 1] with x hx hx1
  have e1 : 1 + x * b ≤ (1 + b) * x := by nlinarith
  have e2 : (1 + x * b) ^ 4 ≤ (1 + b) ^ 4 * x ^ 4 := by
    have := pow_le_pow_left₀ (by nlinarith : (0:ℝ) ≤ 1 + x * b) e1 4
    rw [mul_pow] at this
    exact this
  have e3 : b + b ^ 2 * x ≤ b * Real.exp (x * b) := by
    have := Real.add_one_le_exp (x * b)
    nlinarith
  have e4 : Real.exp (b + b ^ 2 * x) ≤ Real.exp (b * Real.exp (x * b)) :=
    Real.exp_le_exp.2 e3
  rw [Real.exp_add] at e4
  have e5 : 1 ≤ Real.exp b := Real.one_le_exp hb.le
  have hpow : Real.exp (b ^ 2 * x) ≤ Real.exp b * Real.exp (b ^ 2 * x) :=
    le_mul_of_one_le_left (Real.exp_pos _).le e5
  have c1 : K * (1 + x * b) ^ 4 ≤ K * ((1 + b) ^ 4 * x ^ 4) := mul_le_mul_of_nonneg_left e2 hK
  have c2 : a * (K * (1 + b) ^ 4 / a * x ^ 4) = K * ((1 + b) ^ 4 * x ^ 4) := by
    field_simp
  have c3 : a * (K * (1 + b) ^ 4 / a * x ^ 4) ≤ a * Real.exp (b ^ 2 * x) :=
    mul_le_mul_of_nonneg_left hx ha.le
  have c4 : a * Real.exp (b ^ 2 * x) ≤ a * Real.exp (b * Real.exp (x * b)) :=
    mul_le_mul_of_nonneg_left (hpow.trans e4) ha.le
  linarith

lemma evA4 {b μ c G0 : ℝ} (hb : 0 < b) (hμ : 1 ≤ μ) (hc : 0 < c) (hG : 0 < G0) :
    ∀ᶠ x in Filter.atTop,
      Real.log (1 / c + 1) + μ * Real.log G0 + 4 * μ * Real.log (1 + x * b) + μ * b
        ≤ 3 / 4 * (x * b) := by
  set K4 := Real.log (1 / c + 1) + μ * Real.log G0 + μ * b with hK4
  have hε : (0 : ℝ) < 1 / (32 * μ) := by
    have : (0:ℝ) < μ := by linarith
    positivity
  have hlog := (Real.isLittleO_log_id_atTop).def hε
  have ht : Filter.Tendsto (fun x : ℝ => 1 + x * b) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_add_const_left
    exact Filter.tendsto_id.atTop_mul_const hb
  have h2 := ht.eventually hlog
  filter_upwards [h2, Filter.eventually_ge_atTop (2 * (|K4| + 1) / b)] with x hx hx1
  simp only [id, Real.norm_eq_abs] at hx
  have hpos : 0 < 1 + x * b := by
    have : 0 ≤ x := by
      have : 0 < b := hb
      nlinarith [div_nonneg (by positivity : (0:ℝ) ≤ 2 * (|K4| + 1)) hb.le]
    nlinarith
  rw [abs_of_pos hpos] at hx
  have hlx : Real.log (1 + x * b) ≤ 1 / (32 * μ) * (1 + x * b) := by
    have := le_abs_self (Real.log (1 + x * b))
    linarith
  have hxb : 2 * (|K4| + 1) ≤ x * b := by
    have := (div_le_iff₀ hb).1 hx1
    linarith
  have e1 : 4 * μ * Real.log (1 + x * b) ≤ 4 * μ * (1 / (32 * μ) * (1 + x * b)) :=
    mul_le_mul_of_nonneg_left hlx (by linarith)
  have e2 : 4 * μ * (1 / (32 * μ) * (1 + x * b)) = (1 + x * b) / 8 := by
    field_simp
    ring
  have hK : K4 ≤ |K4| := le_abs_self K4
  rw [hK4] at hK
  nlinarith [abs_nonneg K4]

/-- Exponent of the bound on `log (ℓ(N) + 2)`. -/
noncomputable def DD (α β : ℕ) (C_U : ℝ) : ℝ :=
  Real.log (EE α β C_U + 2) + 2 * Real.log (1 / Real.log β + 4)

lemma EE_nonneg (α β : ℕ) (hβ : 1 < β) (hα : 1 < α) (C_U : ℝ) (hC : 0 ≤ C_U) :
    2 ≤ EE α β C_U := by
  unfold EE
  have hb : 0 < Real.log β := Real.log_pos (by exact_mod_cast hβ)
  have : 0 ≤ (9 * C_U + |Real.log (4 / Real.log α)|) / Real.log β := by
    have := abs_nonneg (Real.log (4 / Real.log α))
    positivity
  linarith

lemma DD_nonneg (α β : ℕ) (hβ : 1 < β) (hα : 1 < α) (C_U : ℝ) (hC : 0 ≤ C_U) :
    0 ≤ DD α β C_U := by
  unfold DD
  have hb : 0 < Real.log β := Real.log_pos (by exact_mod_cast hβ)
  have h1 := EE_nonneg α β hβ hα C_U hC
  have h2 : 0 ≤ Real.log (EE α β C_U + 2) := Real.log_nonneg (by linarith)
  have h3 : 0 ≤ Real.log (1 / Real.log β + 4) := Real.log_nonneg (by
    have : 0 < 1 / Real.log β := by positivity
    linarith)
  linarith

lemma threshold_exists (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) (R : ℝ) (hR : 2 ≤ R)
    {μ c C_U : ℝ} (hμ : 1 ≤ μ) (hc : 0 < c) (hC : 1 ≤ C_U) :
    ∃ T : ℝ, ∀ x : ℝ, T ≤ x →
      C_U * (DD α β C_U + 4 * (x * Real.log β)) ^ 2 + |Real.log (2 * (β : ℝ) / Real.log α)|
        < Real.log β * Real.exp (x * Real.log β) ∧
      (x + 1) * Real.log β + Real.log (8 * (β : ℝ)) ≤ Real.log β * Real.exp (x * Real.log β) ∧
      8 * R * β * EE α β C_U ^ 2 * (1 + x * Real.log β) ^ 4
        ≤ Real.log α * Real.exp (Real.log β * Real.exp (x * Real.log β)) ∧
      Real.log (1 / c + 1) + μ * Real.log (12 * (R + Real.log α) * EE α β C_U ^ 2)
        + 4 * μ * Real.log (1 + x * Real.log β) + μ * Real.log β
        ≤ 3 / 4 * (x * Real.log β) := by
  have hb : 0 < Real.log β := Real.log_pos (by exact_mod_cast hβ)
  have ha : 0 < Real.log α := Real.log_pos (by exact_mod_cast hα)
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast (by omega : 0 < β)
  have hC0 : 0 ≤ C_U := by linarith
  have hE := EE_nonneg α β hβ hα C_U hC0
  have hD := DD_nonneg α β hβ hα C_U hC0
  have hc1 : 0 ≤ |Real.log (2 * (β : ℝ) / Real.log α)| := abs_nonneg _
  have hK0 : 0 ≤ Real.log (8 * (β : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ β := by exact_mod_cast hβ.le
    linarith)
  have hR0 : 0 ≤ R := by linarith
  have hG0 : 0 < 12 * (R + Real.log α) * EE α β C_U ^ 2 := by
    have : 0 < EE α β C_U := by linarith
    positivity
  have hK : 0 ≤ 8 * R * β * EE α β C_U ^ 2 := by positivity
  have h1 := evA1 (C_U := C_U) (c1 := |Real.log (2 * (β : ℝ) / Real.log α)|)
    (D := DD α β C_U) hb hC0 hc1 hD
  have h2 := evA2 (b := Real.log β) (K0 := Real.log (8 * (β : ℝ))) hb hK0
  have h3 := evA3 (a := Real.log α) (b := Real.log β) (K := 8 * R * β * EE α β C_U ^ 2) ha hb hK
  have h4 := evA4 (b := Real.log β) (μ := μ) (c := c)
    (G0 := 12 * (R + Real.log α) * EE α β C_U ^ 2) hb hμ hc hG0
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (h1.and (h2.and (h3.and h4)))
  exact ⟨T, fun x hx => hT x hx⟩

lemma G3i {a b β R e1 x E : ℝ} (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β) (hR : 2 ≤ R)
    (he1 : 1 ≤ e1) (he1E : e1 ≤ E * (1 + x * b) ^ 2) (hE : 0 ≤ E) (hx : 0 ≤ x)
    (hA3 : 8 * R * β * E ^ 2 * (1 + x * b) ^ 4 ≤ a * Real.exp (b * Real.exp (x * b))) :
    4 * (β * Real.exp (-(Real.exp (x * b) * b)) / a) ≤ 1 / (2 * R * e1 ^ 2) := by
  have hn : Real.exp (b * Real.exp (x * b)) * Real.exp (-(Real.exp (x * b) * b)) = 1 := by
    rw [← Real.exp_add, show b * Real.exp (x * b) + -(Real.exp (x * b) * b) = 0 by ring,
      Real.exp_zero]
  have hsq : e1 ^ 2 ≤ E ^ 2 * (1 + x * b) ^ 4 := by
    have := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ e1) he1E 2
    nlinarith
  have hE' : 0 ≤ Real.exp (-(Real.exp (x * b) * b)) := (Real.exp_pos _).le
  have key : 8 * R * β * e1 ^ 2 * Real.exp (-(Real.exp (x * b) * b)) ≤ a := by
    have h1 : 8 * R * β * e1 ^ 2 * Real.exp (-(Real.exp (x * b) * b))
        ≤ 8 * R * β * E ^ 2 * (1 + x * b) ^ 4 * Real.exp (-(Real.exp (x * b) * b)) := by
      apply mul_le_mul_of_nonneg_right _ hE'
      have : 0 ≤ 8 * R * β := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hsq this]
    have h2 : 8 * R * β * E ^ 2 * (1 + x * b) ^ 4 * Real.exp (-(Real.exp (x * b) * b))
        ≤ a * Real.exp (b * Real.exp (x * b)) * Real.exp (-(Real.exp (x * b) * b)) :=
      mul_le_mul_of_nonneg_right hA3 hE'
    have h3 : a * Real.exp (b * Real.exp (x * b)) * Real.exp (-(Real.exp (x * b) * b)) = a := by
      rw [mul_assoc, hn, mul_one]
    linarith
  have e : 4 * (β * Real.exp (-(Real.exp (x * b) * b)) / a)
      = (4 * (β * Real.exp (-(Real.exp (x * b) * b)))) / a := by ring
  rw [e, div_le_div_iff₀ ha (by positivity)]
  nlinarith [key]

lemma G3ii {a b β w x : ℝ} (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β) (hwx : w ≤ x)
    (hA2 : (x + 1) * b + Real.log (8 * β) ≤ b * Real.exp (x * b)) :
    4 * (β * Real.exp (-(Real.exp (x * b) * b)) / a)
      ≤ Real.exp (-((w + 1) * b)) / (2 * a) := by
  have h8 : 8 * β * Real.exp (-(Real.exp (x * b) * b)) ≤ Real.exp (-((w + 1) * b)) := by
    have hp : (0:ℝ) < 8 * β := by positivity
    have e8 : 8 * β = Real.exp (Real.log (8 * β)) := (Real.exp_log hp).symm
    rw [e8, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (w + 1) * b ≤ (x + 1) * b := by nlinarith
    nlinarith
  have e : 4 * (β * Real.exp (-(Real.exp (x * b) * b)) / a)
      = (8 * β * Real.exp (-(Real.exp (x * b) * b))) / (2 * a) := by
    field_simp
    ring
  rw [e]
  exact div_le_div_of_nonneg_right h8 (by positivity)

lemma log4_le_DD (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) (C_U : ℝ) (hC : 0 ≤ C_U) :
    Real.log 4 ≤ DD α β C_U := by
  unfold DD
  have hb : 0 < Real.log β := Real.log_pos (by exact_mod_cast hβ)
  have hE := EE_nonneg α β hβ hα C_U hC
  have h1 : Real.log 4 ≤ Real.log (1 / Real.log β + 4) := Real.log_le_log (by norm_num) (by
    have : 0 < 1 / Real.log β := by positivity
    linarith)
  have h2 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h3 : 0 ≤ Real.log (EE α β C_U + 2) := Real.log_nonneg (by linarith)
  linarith

lemma kbound (x b CA w : ℝ) (hb : 0 < b) (hx0 : 0 ≤ x) (hw0 : 0 ≤ w) (hCAx : CA ≤ x)
    (hwx : w ≤ x) (hCA1 : 0 ≤ CA) :
    1 + CA * (w + 1 + 2 * Real.exp (x * b)) * b ≤ (1 / b + 4) * Real.exp (x * b) ^ 2 := by
  have hn1 : 1 ≤ Real.exp (x * b) := Real.one_le_exp (mul_nonneg hx0 hb.le)
  have hnxb : x * b + 1 ≤ Real.exp (x * b) := Real.add_one_le_exp (x * b)
  have hxb_n : x * b ≤ Real.exp (x * b) := by linarith
  have hinv : 0 < 1 / b := one_div_pos.2 hb
  have hxle : x ≤ 1 / b * Real.exp (x * b) := by
    have h1 := mul_le_mul_of_nonneg_right hxb_n hinv.le
    have e : x * b * (1 / b) = x := by field_simp
    nlinarith
  have hk1 : CA * (w + 1 + 2 * Real.exp (x * b)) ≤ x * (x + 1 + 2 * Real.exp (x * b)) :=
    mul_le_mul hCAx (by linarith) (by positivity) hx0
  have hk2 := mul_le_mul_of_nonneg_left hk1 hb.le
  have hk4 := mul_le_mul_of_nonneg_right hxb_n (by positivity : (0:ℝ) ≤ x + 1 + 2 * Real.exp (x * b))
  have hk5 : x + 1 + 2 * Real.exp (x * b) ≤ (1 / b + 3) * Real.exp (x * b) := by nlinarith
  have hk6 := mul_le_mul_of_nonneg_left hk5 (Real.exp_pos (x * b)).le
  have hn2 : 1 ≤ Real.exp (x * b) ^ 2 := by nlinarith
  nlinarith

lemma log_ell_main (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) {C_U : ℝ} (hC : 0 ≤ C_U) (x : ℝ)
    (CA w : ℕ) (hCA : 1 ≤ CA) (hw : 1 ≤ w) (hxdef : x = ((CA * w : ℕ) : ℝ)) :
    Real.log ((ell α β C_U (β ^ (CA * (w + 1 + 2 * β ^ (CA * w))) : ℕ) : ℝ) + 2)
      ≤ DD α β C_U + 4 * (x * Real.log β) := by
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast (by omega : 0 < β)
  have hb : 0 < Real.log β := Real.log_pos (by exact_mod_cast hβ)
  have hCAR : (1 : ℝ) ≤ CA := by exact_mod_cast hCA
  have hwR : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hCAx : (CA : ℝ) ≤ x := by rw [hxdef]; push_cast; nlinarith
  have hwx : (w : ℝ) ≤ x := by rw [hxdef]; push_cast; nlinarith
  have hx0 : 0 ≤ x := by linarith
  have hpowR : (β : ℝ) ^ (CA * w) = Real.exp (x * Real.log β) := by
    rw [natpow_eq_exp_log hβ0, hxdef]
  have hN1 : 1 ≤ β ^ (CA * (w + 1 + 2 * β ^ (CA * w))) := Nat.one_le_pow _ _ (by omega)
  have h := ell_log_bound α β hα hβ hC _ hN1
  have hlogN' : Real.log ((β ^ (CA * (w + 1 + 2 * β ^ (CA * w))) : ℕ) : ℝ)
      = (CA : ℝ) * ((w : ℝ) + 1 + 2 * Real.exp (x * Real.log β)) * Real.log β := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    rw [hpowR]
  rw [hlogN'] at h
  have hk := kbound x (Real.log β) CA w hb hx0 (by linarith) hCAx hwx (by linarith)
  have hpos : 0 < 1 + (CA : ℝ) * ((w : ℝ) + 1 + 2 * Real.exp (x * Real.log β)) * Real.log β := by
    have : 0 ≤ (CA : ℝ) * ((w : ℝ) + 1 + 2 * Real.exp (x * Real.log β)) * Real.log β :=
      mul_nonneg (mul_nonneg (by linarith) (by positivity)) hb.le
    linarith
  have hlk := Real.log_le_log hpos hk
  have hinv : 0 < 1 / Real.log β + 4 := by have := one_div_pos.2 hb; linarith
  rw [Real.log_mul hinv.ne' (pow_pos (Real.exp_pos _) 2).ne', Real.log_pow, Real.log_exp] at hlk
  unfold DD
  push_cast at h hlk ⊢
  linarith

lemma G4core {a b β R μ c E x ηv e1 : ℝ} {w CA : ℕ} (ha : 0 < a) (hb : 0 < b) (hβ : 1 < β)
    (hlogβ : Real.log β = b)
    (hR : 2 ≤ R) (hμ : 1 ≤ μ) (hc : 0 < c) (hCA4 : 4 * μ ≤ (CA : ℝ))
    (hxw : x = ((CA * w : ℕ) : ℝ)) (he1 : 1 ≤ e1) (he1E : e1 ≤ E * (1 + x * b) ^ 2)
    (hE : 1 ≤ E)
    (hA4 : Real.log (1 / c + 1) + μ * Real.log (12 * (R + a) * E ^ 2)
        + 4 * μ * Real.log (1 + x * b) + μ * b ≤ 3 / 4 * (x * b))
    (hηv : ηv = min (1 / (2 * R * e1 ^ 2)) (β ^ (-((w + 1 : ℕ) : ℤ)) / (2 * a))) :
    L μ c (ηv / 2) ≤ Real.exp (x * b) := by
  have hβpos : 0 < β := by linarith
  have hwR : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have hxw' : x = (CA : ℝ) * w := by rw [hxw]; push_cast; ring
  have hx0 : 0 ≤ x := by rw [hxw']; positivity
  have hx1 : 0 < 1 + x * b := by nlinarith
  have hB1 : 1 ≤ β ^ (w + 1) := one_le_pow₀ (by linarith)
  have hRpos : 0 < R := by linarith
  have hRne : R ≠ 0 := hRpos.ne'
  have he1ne : e1 ≠ 0 := by linarith
  have hβne : β ^ (w + 1) ≠ 0 := (pow_pos hβpos _).ne'
  have he1sq : 1 ≤ e1 ^ 2 := by nlinarith
  have hηpos : 0 < ηv := by
    rw [hηv]
    apply lt_min
    · exact div_pos one_pos (by nlinarith)
    · exact div_pos (zpow_pos hβpos _) (by linarith)
  have hA1le : 1 / (2 * R * e1 ^ 2) ≤ 1 := by
    rw [div_le_one (by nlinarith)]
    nlinarith
  have hηle1 : ηv ≤ 1 := by
    rw [hηv]
    exact le_trans (min_le_left _ _) hA1le
  have hsq : e1 ^ 2 ≤ E ^ 2 * (1 + x * b) ^ 4 := by
    have := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ e1) he1E 2
    nlinarith
  have hYb : 6 / ηv ≤ 12 * R * e1 ^ 2 + 12 * a * β ^ (w + 1) := by
    rcases min_choice (1 / (2 * R * e1 ^ 2)) (β ^ (-((w + 1 : ℕ) : ℤ)) / (2 * a)) with h | h
    · rw [← hηv] at h
      rw [h]
      have e6 : 6 / (1 / (2 * R * e1 ^ 2)) = 12 * R * e1 ^ 2 := by
        field_simp
        ring
      rw [e6]
      have : 0 ≤ 12 * a * β ^ (w + 1) := by positivity
      linarith
    · rw [← hηv] at h
      rw [h, zpow_neg, zpow_natCast]
      have e6 : 6 / ((β ^ (w + 1))⁻¹ / (2 * a)) = 12 * a * β ^ (w + 1) := by
        field_simp
        ring
      rw [e6]
      have : 0 ≤ 12 * R * e1 ^ 2 := by positivity
      linarith
  have hYle : 6 / ηv ≤ 12 * (R + a) * E ^ 2 * (1 + x * b) ^ 4 * β ^ (w + 1) := by
    have t1 : 12 * R * e1 ^ 2 ≤ 12 * R * e1 ^ 2 * β ^ (w + 1) :=
      le_mul_of_one_le_right (by positivity) hB1
    have t2 : 12 * a * β ^ (w + 1) ≤ 12 * a * β ^ (w + 1) * e1 ^ 2 :=
      le_mul_of_one_le_right (by positivity) he1sq
    have t3 : (12 * (R + a) * β ^ (w + 1)) * e1 ^ 2
        ≤ (12 * (R + a) * β ^ (w + 1)) * (E ^ 2 * (1 + x * b) ^ 4) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  have hY1 : 1 ≤ 6 / ηv := by
    rw [le_div_iff₀ hηpos]
    linarith
  have hYpos : 0 < 6 / ηv := by linarith
  have hG0 : 0 < 12 * (R + a) * E ^ 2 := by
    have : 0 < 12 * (R + a) := by linarith
    have : 0 < E ^ 2 := by nlinarith
    positivity
  have hgpos : 0 < 12 * (R + a) * E ^ 2 * (1 + x * b) ^ 4 * β ^ (w + 1) :=
    mul_pos (mul_pos hG0 (pow_pos hx1 4)) (pow_pos hβpos _)
  have hl : Real.log (12 * (R + a) * E ^ 2 * (1 + x * b) ^ 4 * β ^ (w + 1))
      = Real.log (12 * (R + a) * E ^ 2) + 4 * Real.log (1 + x * b) + ((w : ℝ) + 1) * b := by
    rw [Real.log_mul (ne_of_gt (mul_pos hG0 (pow_pos hx1 4))) (ne_of_gt (pow_pos hβpos _)),
      Real.log_mul (ne_of_gt hG0) (ne_of_gt (pow_pos hx1 4)), Real.log_pow, Real.log_pow]
    push_cast
    rw [hlogβ]
  have hYpow : 6 / ηv ≤ (6 / ηv) ^ μ := Real.self_le_rpow_of_one_le hY1 hμ
  have hYpow2 : (6 / ηv) ^ μ ≤ (12 * (R + a) * E ^ 2 * (1 + x * b) ^ 4 * β ^ (w + 1)) ^ μ :=
    Real.rpow_le_rpow hYpos.le hYle (by linarith)
  have hpowexp : (12 * (R + a) * E ^ 2 * (1 + x * b) ^ 4 * β ^ (w + 1)) ^ μ
      = Real.exp (μ * (Real.log (12 * (R + a) * E ^ 2) + 4 * Real.log (1 + x * b)
          + ((w : ℝ) + 1) * b)) := by
    rw [Real.rpow_def_of_pos hgpos, hl]
    congr 1
    ring
  have h4 : 4 * μ * (w : ℝ) ≤ x := by
    rw [hxw']
    have := mul_le_mul_of_nonneg_right hCA4 hwR
    linarith
  have hZ : Real.log (1 / c + 1) + μ * (Real.log (12 * (R + a) * E ^ 2) + 4 * Real.log (1 + x * b)
      + ((w : ℝ) + 1) * b) ≤ x * b := by
    have h5 := mul_le_mul_of_nonneg_right h4 hb.le
    linarith
  have hinvc : 0 < 1 / c + 1 := by have := one_div_pos.2 hc; linarith
  have hA : (6 / ηv) ^ μ ≤ Real.exp (μ * (Real.log (12 * (R + a) * E ^ 2) + 4 * Real.log (1 + x * b)
          + ((w : ℝ) + 1) * b)) := hYpow2.trans (le_of_eq hpowexp)
  have hexp1 : Real.exp (μ * (Real.log (12 * (R + a) * E ^ 2) + 4 * Real.log (1 + x * b)
          + ((w : ℝ) + 1) * b)) * (1 / c + 1)
      = Real.exp (Real.log (1 / c + 1) + μ * (Real.log (12 * (R + a) * E ^ 2)
          + 4 * Real.log (1 + x * b) + ((w : ℝ) + 1) * b)) := by
    rw [Real.exp_add, Real.exp_log hinvc]
    ring
  have hLform : L μ c (ηv / 2) = (6 / ηv) ^ μ / c + 6 / ηv := by
    unfold L
    rw [show 3 / (ηv / 2) = 6 / ηv by field_simp; ring]
  rw [hLform]
  have hc1 : 0 ≤ 1 / c := (one_div_pos.2 hc).le
  calc (6 / ηv) ^ μ / c + 6 / ηv ≤ (6 / ηv) ^ μ / c + (6 / ηv) ^ μ := by linarith
    _ = (6 / ηv) ^ μ * (1 / c + 1) := by ring
    _ ≤ Real.exp (μ * (Real.log (12 * (R + a) * E ^ 2) + 4 * Real.log (1 + x * b)
          + ((w : ℝ) + 1) * b)) * (1 / c + 1) := mul_le_mul_of_nonneg_right hA hinvc.le
    _ = Real.exp (Real.log (1 / c + 1) + μ * (Real.log (12 * (R + a) * E ^ 2)
          + 4 * Real.log (1 + x * b) + ((w : ℝ) + 1) * b)) := hexp1
    _ ≤ Real.exp (x * b) := Real.exp_le_exp.2 hZ

/-- Lemma 5.4. -/
theorem constants {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (M : Machine) {μ c C_U : ℝ}
    (hμ : 1 ≤ μ) (hc : 0 < c) (hU : 1 ≤ C_U) : ∃ C_A : ℕ, ConstantsHold α β M μ c C_U C_A := by
  have hb : 0 < Real.log β := Real.log_pos (by exact_mod_cast hβ)
  have ha : 0 < Real.log α := Real.log_pos (by exact_mod_cast hα)
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast (by omega : 0 < β)
  have hβ1 : (1 : ℝ) < β := by exact_mod_cast hβ
  have hC0 : 0 ≤ C_U := by linarith
  have hR : (2 : ℝ) ≤ M.R := by exact_mod_cast M.two_le
  obtain ⟨T, hT⟩ := threshold_exists α β hα hβ (M.R : ℝ) hR hμ hc hU
  obtain ⟨CA, hCAT, hCAμ, hCA2⟩ : ∃ CA : ℕ, T ≤ CA ∧ 4 * μ ≤ CA ∧ 2 ≤ CA := by
    refine ⟨⌈T⌉₊ + ⌈4 * μ⌉₊ + 2, ?_, ?_, ?_⟩
    · have h1 := Nat.le_ceil T
      have h2 : (0 : ℝ) ≤ ⌈4 * μ⌉₊ := Nat.cast_nonneg _
      push_cast
      linarith
    · have h1 := Nat.le_ceil (4 * μ)
      have h2 : (0 : ℝ) ≤ ⌈T⌉₊ := Nat.cast_nonneg _
      push_cast
      linarith
    · omega
  refine ⟨CA, hCA2, fun w hw => ?_⟩
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = ((CA * w : ℕ) : ℝ) := ⟨_, rfl⟩
  have hw1 : 1 ≤ w := by omega
  have hwR : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have hCAR : (1 : ℝ) ≤ CA := by exact_mod_cast (by omega : 1 ≤ CA)
  have hwx : (w : ℝ) ≤ x := by rw [hxdef]; push_cast; nlinarith
  have hCAx : (CA : ℝ) ≤ x := by rw [hxdef]; push_cast; nlinarith
  have hx0 : 0 ≤ x := by linarith
  have hxT : T ≤ x := le_trans hCAT hCAx
  obtain ⟨A1, A2, A3, A4⟩ := hT x hxT
  have hpowR : (β : ℝ) ^ (CA * w) = Real.exp (x * Real.log β) := by
    rw [natpow_eq_exp_log hβ0, hxdef]
  have hNcast : ((β ^ (CA * w) : ℕ) : ℝ) = Real.exp (x * Real.log β) := by
    rw [Nat.cast_pow, hpowR]
  have hlogN : Real.log ((β ^ (CA * w) : ℕ) : ℝ) = x * Real.log β := by
    rw [hNcast, Real.log_exp]
  have hE1 := EE_nonneg α β hβ hα C_U hC0
  have hxb0 : 0 ≤ x * Real.log β := mul_nonneg hx0 hb.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- first inequality
    have hNr1 : (1 : ℝ) ≤ ((β ^ (CA * w) : ℕ) : ℝ) := by
      rw [hNcast]; exact Real.one_le_exp hxb0
    have hs : Real.log (2 * ((β ^ (CA * w) : ℕ) : ℝ) + 2)
        ≤ DD α β C_U + 4 * (x * Real.log β) := by
      have h1 : 2 * ((β ^ (CA * w) : ℕ) : ℝ) + 2 ≤ 4 * ((β ^ (CA * w) : ℕ) : ℝ) := by linarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by norm_num) (by positivity), hlogN] at h2
      have h4 := log4_le_DD α β hα hβ C_U hC0
      linarith
    have hTT : C_U * (DD α β C_U + 4 * (x * Real.log β)) ^ 2
        + |Real.log (2 * (β : ℝ) / Real.log α)| < Real.log β * ((β ^ (CA * w) : ℕ) : ℝ) := by
      rw [hNcast]; exact A1
    exact kappa_delta_lt α β hα hβ hC0 (β ^ (CA * w)) (by positivity) hs hTT
  · -- second inequality
    have hN1 : 1 ≤ β ^ (CA * (w + 1 + 2 * β ^ (CA * w))) := Nat.one_le_pow _ _ (by omega)
    have hs := log_ell_main α β hα hβ hC0 x CA w (by omega) hw1 hxdef
    have hTT : C_U * (DD α β C_U + 4 * (x * Real.log β)) ^ 2
        + |Real.log (2 * (β : ℝ) / Real.log α)| < Real.log β * ((β ^ (CA * w) : ℕ) : ℝ) := by
      rw [hNcast]; exact A1
    exact kappa_delta_lt α β hα hβ hC0 (β ^ (CA * w))
      (Nat.cast_nonneg _) hs hTT
  · -- third inequality
    rw [kappa_eq α β (by omega), hNcast]
    unfold η
    apply le_min
    · have he := ell_spec α β hα hβ hC0 (β ^ (CA * w)) (Nat.one_le_pow _ _ (by omega))
      rw [hlogN] at he
      exact G3i ha hb hβ0 (by linarith) (by exact_mod_cast he.1) he.2 (by linarith) hx0 A3
    · rw [zpow_eq_exp_log hβ0]
      have hz : (((-((w + 1 : ℕ) : ℤ)) : ℤ) : ℝ) * Real.log β
          = -(((w : ℝ) + 1) * Real.log β) := by
        push_cast
        ring
      rw [hz]
      exact G3ii ha hb hβ0 hwx A2
  · -- fourth inequality
    rw [hNcast]
    have he := ell_spec α β hα hβ hC0 (β ^ (CA * w)) (Nat.one_le_pow _ _ (by omega))
    rw [hlogN] at he
    exact G4core (a := Real.log α) (b := Real.log β) (β := (β : ℝ)) (R := (M.R : ℝ))
      (E := EE α β C_U) ha hb hβ1 rfl (by linarith) hμ hc hCAμ hxdef
      (by exact_mod_cast he.1) he.2 (by linarith) A4 (by unfold η; rfl)

end PresburgerPowers
