import PresburgerPowers.Completeness.Hit

namespace PresburgerPowers

open Set

private lemma log_pos_of_one_lt {α : ℕ} (hα : 1 < α) : 0 < Real.log α :=
  Real.log_pos (by exact_mod_cast hα)

private lemma CU_pos {α β : ℕ} {C_U : ℝ} (h : FormBound α β C_U) : 0 < C_U := by
  have h1 := (h 1 1 le_rfl le_rfl).1
  have hc : cdist (((1:ℕ):ℝ) * θ α β + y α β 1) ≤ 1 / 2 := by
    unfold cdist; exact abs_sub_round _
  have hd : δ C_U ((1:ℕ):ℝ) ≤ 1 / 2 := le_trans h1 hc
  unfold δ at hd
  have hlt : Real.exp (-C_U * Real.log (((1:ℕ):ℝ) + 2) ^ 2) < 1 := by
    exact lt_of_le_of_lt hd (by norm_num)
  have hneg := Real.exp_lt_one_iff.mp hlt
  have hl : 0 < Real.log (((1:ℕ):ℝ) + 2) := by
    apply Real.log_pos; norm_num
  have hsq : 0 < Real.log (((1:ℕ):ℝ) + 2) ^ 2 := by positivity
  by_contra hcon
  push Not at hcon
  nlinarith [mul_nonneg (neg_nonneg.mpr hcon) hsq.le]

private lemma δ_anti {C_U : ℝ} (hC : 0 ≤ C_U) {m M : ℝ} (hm : 0 ≤ m) (hmM : m ≤ M) :
    δ C_U M ≤ δ C_U m := by
  unfold δ
  apply Real.exp_le_exp.mpr
  have h1 : Real.log (m + 2) ≤ Real.log (M + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have h0 : 0 ≤ Real.log (m + 2) := Real.log_nonneg (by linarith)
  have h2 : Real.log (m + 2) ^ 2 ≤ Real.log (M + 2) ^ 2 := by nlinarith
  nlinarith

private lemma ell_spec {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) {C_U : ℝ} (hC : 0 < C_U)
    (N : ℕ) :
    1 ≤ ell α β C_U N ∧ 4 * (β : ℝ) ^ (-(ell α β C_U N : ℤ)) / Real.log α ≤ δ C_U (2 * N) := by
  have hLα := log_pos_of_one_lt hα
  have hδ : 0 < δ C_U (2 * N) := Real.exp_pos _
  have hβR : (1 : ℝ) < β := by exact_mod_cast hβ
  have hne : {l : ℕ | 1 ≤ l ∧ 4 * (β : ℝ) ^ (-(l : ℤ)) / Real.log α ≤ δ C_U (2 * N)}.Nonempty := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (4 / (Real.log α * δ C_U (2 * N))) hβR
    refine ⟨n + 1, by omega, ?_⟩
    have hX : (0 : ℝ) < (β : ℝ) ^ (n + 1) := by positivity
    have hXn : (β : ℝ) ^ n ≤ (β : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ hβR.le (Nat.le_succ n)
    have hgt : 4 / (Real.log α * δ C_U (2 * N)) < (β : ℝ) ^ (n + 1) := lt_of_lt_of_le hn hXn
    rw [div_lt_iff₀ (by positivity)] at hgt
    rw [zpow_neg, zpow_natCast, inv_eq_one_div, mul_one_div, div_div,
      div_le_iff₀ (by positivity)]
    nlinarith [hgt]
  have hmem := Nat.sInf_mem hne
  exact ⟨hmem.1, hmem.2⟩


private lemma zp_nat (β : ℕ) (n : ℕ) : (β : ℝ) ^ (-(n : ℤ)) = ((β : ℝ)⁻¹) ^ n := by
  rw [zpow_neg, zpow_natCast, inv_pow]

private lemma sum_bound (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) (q a b c : ℕ)
    (ha : 1 ≤ a) (hb : 2 ≤ b) (hc : 3 ≤ c) : x ^ q + x ^ a + x ^ b + x ^ c ≤ 2 := by
  have e1 : x ^ q ≤ 1 := pow_le_one₀ h0 (by linarith)
  have e2 : x ^ a ≤ x ^ 1 := pow_le_pow_of_le_one h0 (by linarith) ha
  have e3 : x ^ b ≤ x ^ 2 := pow_le_pow_of_le_one h0 (by linarith) hb
  have e4 : x ^ c ≤ x ^ 3 := pow_le_pow_of_le_one h0 (by linarith) hc
  rw [pow_one] at e2
  have f2 : x ^ 2 ≤ 1 / 4 := by nlinarith
  have f3 : x ^ 3 ≤ 1 / 8 := by nlinarith
  linarith

private lemma piLo_bounds {β : ℕ} (hβ : 1 < β) {M : Machine} (P : M.Config) :
    0 ≤ piLo β P ∧ piLo β P + (β : ℝ) ^ (-(P.size : ℤ)) ≤ 2 * (β : ℝ) ^ (-(3 : ℤ)) := by
  have hβ2 : (2 : ℝ) ≤ β := by exact_mod_cast hβ
  have hx0 : 0 < (β : ℝ)⁻¹ := by
    apply inv_pos.mpr; linarith
  have hx1 : (β : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hβ2
  set x := (β : ℝ)⁻¹ with hx
  have h3 : (β : ℝ) ^ (-(3 : ℤ)) = x ^ 3 := by
    rw [show (-(3 : ℤ)) = -((3 : ℕ) : ℤ) by norm_num, zp_nat]
  have hsize : (β : ℝ) ^ (-(P.size : ℤ)) = x ^ (6 + M.R + P.c 0 + P.c 1) := by
    unfold Machine.Config.size; rw [zp_nat]
  unfold piLo
  rw [zp_nat, zp_nat, zp_nat, hsize, h3]
  have key := sum_bound x hx0.le hx1 P.q.val (1 + M.R + P.c 0) (2 + M.R + P.c 0 + P.c 1)
    (3 + M.R + P.c 0 + P.c 1) (by omega) (by omega) (by omega)
  have f1 : x ^ (3 + P.q.val) = x ^ 3 * x ^ P.q.val := pow_add x 3 _
  have f2 : x ^ (4 + M.R + P.c 0) = x ^ 3 * x ^ (1 + M.R + P.c 0) := by
    rw [← pow_add]; congr 1; omega
  have f3 : x ^ (5 + M.R + P.c 0 + P.c 1) = x ^ 3 * x ^ (2 + M.R + P.c 0 + P.c 1) := by
    rw [← pow_add]; congr 1; omega
  have f4 : x ^ (6 + M.R + P.c 0 + P.c 1) = x ^ 3 * x ^ (3 + M.R + P.c 0 + P.c 1) := by
    rw [← pow_add]; congr 1; omega
  rw [f1, f2, f3, f4]
  have hm := mul_le_mul_of_nonneg_left key (pow_pos hx0 3).le
  constructor
  · positivity
  · nlinarith [hm]

private lemma G_mem_bounds {α β : ℕ} (hβ : 1 < β) {M : Machine} {D e : ℕ} {P : M.Config}
    {s : ℝ} (hs : s ∈ G α β D e P) :
    0 < s ∧ s < 1 ∧ (β : ℝ) ^ (-(e : ℤ)) ≤ ω α s ∧
      ω α s < (β : ℝ) ^ (-(e : ℤ)) + 2 * (β : ℝ) ^ (-(D : ℤ)) * (β : ℝ) ^ (-(3 : ℤ)) := by
  obtain ⟨h0, h1, hlo, hhi⟩ := hs
  obtain ⟨hp0, hp1⟩ := piLo_bounds hβ P
  have hβpos : (0 : ℝ) < β := by have : (1 : ℝ) < β := by exact_mod_cast hβ
                                 linarith
  have hD : 0 ≤ (β : ℝ) ^ (-(D : ℤ)) := (zpow_pos hβpos _).le
  have hm := mul_le_mul_of_nonneg_left hp1 hD
  refine ⟨h0, h1, ?_, ?_⟩
  · have := mul_nonneg hD hp0
    linarith
  · nlinarith [hm, hhi]


private lemma log_one_add_omega {α : ℕ} (hα : 1 < α) (s : ℝ) :
    Real.log (1 + ω α s) = (1 - s) * Real.log α := by
  have hα0 : (0 : ℝ) < α := by have : (1 : ℝ) < α := by exact_mod_cast hα
                               linarith
  unfold ω
  rw [show 1 + ((α : ℝ) ^ (1 - s) - 1) = (α : ℝ) ^ (1 - s) by ring, Real.log_rpow hα0]

private lemma u_eq {α β : ℕ} (e : ℕ) :
    u α β e = Real.log (1 + (β : ℝ) ^ (-(e : ℤ))) / Real.log α := rfl

private lemma pos_one_add {β : ℕ} (hβ : 1 < β) (e : ℕ) : 0 < 1 + (β : ℝ) ^ (-(e : ℤ)) := by
  have : (0 : ℝ) < β := by have : (1 : ℝ) < β := by exact_mod_cast hβ
                           linarith
  have := zpow_pos this (-(e : ℤ))
  linarith

/-- The lower bound: `ω(s) ≥ β^{-e}` gives `u_e ≤ 1 - s`. -/
private lemma u_le_one_sub {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (e : ℕ) {s : ℝ}
    (h : (β : ℝ) ^ (-(e : ℤ)) ≤ ω α s) : u α β e ≤ 1 - s := by
  have hL := log_pos_of_one_lt hα
  rw [u_eq, div_le_iff₀ hL]
  rw [← log_one_add_omega hα s]
  apply Real.log_le_log (pos_one_add hβ e)
  linarith

/-- The upper bound: `ω(s) < β^{-e} + x` gives `1 - s ≤ u_e + x / ln α`. -/
private lemma one_sub_le_u {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (e : ℕ) {s x : ℝ}
    (hx : 0 ≤ x) (h : ω α s < (β : ℝ) ^ (-(e : ℤ)) + x) : 1 - s ≤ u α β e + x / Real.log α := by
  have hL := log_pos_of_one_lt hα
  have hA := pos_one_add hβ e
  have hA1 : (1 : ℝ) ≤ 1 + (β : ℝ) ^ (-(e : ℤ)) := by
    have := zpow_nonneg (show (0 : ℝ) ≤ β by positivity) (-(e : ℤ))
    linarith
  have hα0 : (0 : ℝ) < α := by
    have : (1 : ℝ) < α := by exact_mod_cast hα
    linarith
  have hω : 0 < 1 + ω α s := by
    unfold ω
    have := Real.rpow_pos_of_pos hα0 (1 - s)
    linarith
  have hle : Real.log (1 + ω α s) ≤ Real.log (1 + (β : ℝ) ^ (-(e : ℤ)) + x) :=
    Real.log_le_log hω (by linarith)
  have hlog : Real.log (1 + (β : ℝ) ^ (-(e : ℤ)) + x) ≤ Real.log (1 + (β : ℝ) ^ (-(e : ℤ))) + x := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 + (β : ℝ) ^ (-(e : ℤ)) + x) / (1 + (β : ℝ) ^ (-(e : ℤ))) by positivity)
    rw [Real.log_div (by positivity) hA.ne'] at h1
    have h2 : (1 + (β : ℝ) ^ (-(e : ℤ)) + x) / (1 + (β : ℝ) ^ (-(e : ℤ))) - 1
        = x / (1 + (β : ℝ) ^ (-(e : ℤ))) := by
      field_simp
      ring
    have h3 : x / (1 + (β : ℝ) ^ (-(e : ℤ))) ≤ x := div_le_self hx hA1
    linarith
  have hK := log_one_add_omega hα s
  have hu : u α β e * Real.log α = Real.log (1 + (β : ℝ) ^ (-(e : ℤ))) := by
    rw [u_eq]; field_simp
  have hfin : (1 - s - u α β e) * Real.log α ≤ x := by
    have : (1 - s - u α β e) * Real.log α = (1 - s) * Real.log α - u α β e * Real.log α := by ring
    linarith
  have := (le_div_iff₀ hL).mpr hfin
  linarith

private lemma one_sub_le_omega {α : ℕ} (hα : 1 < α) (s : ℝ) :
    (1 - s) * Real.log α ≤ ω α s := by
  have hα0 : (0 : ℝ) < α := by
    have : (1 : ℝ) < α := by exact_mod_cast hα
    linarith
  have hω : 0 < 1 + ω α s := by
    unfold ω
    have := Real.rpow_pos_of_pos hα0 (1 - s)
    linarith
  have h1 := Real.log_le_sub_one_of_pos hω
  rw [log_one_add_omega hα s] at h1
  linarith

private lemma zpow_one_sub {β : ℕ} (hβ : 1 < β) (e : ℕ) :
    (β : ℝ) ^ (1 - (e : ℤ)) = β * (β : ℝ) ^ (-(e : ℤ)) := by
  have hβ0 : (β : ℝ) ≠ 0 := by
    have : (1 : ℝ) < β := by exact_mod_cast hβ
    linarith
  rw [show (1 - (e : ℤ)) = 1 + -(e : ℤ) by ring, zpow_add₀ hβ0, zpow_one]

private lemma kappa_anti {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂) :
    κ α β e₂ ≤ κ α β e₁ := by
  have hL := log_pos_of_one_lt hα
  unfold κ
  apply div_le_div_of_nonneg_right _ hL.le
  have h1 : (1 : ℝ) ≤ β := by exact_mod_cast hβ.le
  apply zpow_le_zpow_right₀ h1
  have : (e₁ : ℤ) ≤ e₂ := by exact_mod_cast h
  linarith

private lemma kappa_ge {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (e : ℕ) :
    2 * (β : ℝ) ^ (-(e : ℤ)) ≤ κ α β e * Real.log α := by
  have hL := log_pos_of_one_lt hα
  have h2 : (2 : ℝ) ≤ β := by exact_mod_cast hβ
  unfold κ
  rw [div_mul_cancel₀ _ hL.ne', zpow_one_sub hβ e]
  have := zpow_nonneg (show (0 : ℝ) ≤ β by positivity) (-(e : ℤ))
  nlinarith


set_option maxHeartbeats 1000000 in
/-- Lemma 5.7, with `w = d₀ + |P|`, `N = β^{C_A w}` and `ℓ = ℓ(N)`: from an open interval `I` of
length at least `η` meeting no `T_d` with `d₀ < d ≤ ℓ`, some `e' ∈ [N, 2N]` makes
`G_{d₀+e'}(e', P) - (d₀+e')θ` a subset of `I` meeting no `T_d` with `d₀ < d < d₀ + e'`. -/
theorem nest {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β) {M : Machine}
    {μ c C_U : ℝ} {C_A : ℕ} (hm : Measure α β μ c) (hU : FormBound α β C_U)
    (hA : ConstantsHold α β M μ c C_U C_A) (d₀ : ℕ) (P : M.Config) {a b : ℝ}
    (hη : η α β M C_U C_A (d₀ + P.size) ≤ b - a)
    (hI : ∀ t : ℝ, ModIn t (Ioo a b) → ∀ d : ℕ, d₀ < d →
      d ≤ ell α β C_U (β ^ (C_A * (d₀ + P.size))) → ¬ InT α β M d t) :
    ∃ e' : ℕ, β ^ (C_A * (d₀ + P.size)) ≤ e' ∧ e' ≤ 2 * β ^ (C_A * (d₀ + P.size)) ∧
      ∀ t : ℝ, ModIn (t + (d₀ + e' : ℕ) * θ α β) (G α β (d₀ + e') e' P) →
        ModIn t (Ioo a b) ∧ ∀ d : ℕ, d₀ < d → d < d₀ + e' → ¬ InT α β M d t := by
  have hα1 : (1 : ℝ) < α := by exact_mod_cast hα
  have hβ1 : (1 : ℝ) < β := by exact_mod_cast hβ
  have hβpos : (0 : ℝ) < β := by linarith
  have hβ2 : (2 : ℝ) ≤ β := by exact_mod_cast hβ
  have hLα := log_pos_of_one_lt hα
  have hCU := CU_pos hU
  have hR2 : (2 : ℝ) ≤ M.R := by exact_mod_cast M.two_le
  obtain ⟨hC2, hcons⟩ := hA
  have hw8 : 8 ≤ d₀ + P.size := by
    have := M.two_le
    unfold Machine.Config.size
    omega
  obtain ⟨h2κ, _, h4κ, hLN⟩ := hcons (d₀ + P.size) hw8
  obtain ⟨hell1, hellS⟩ := ell_spec hα hβ hCU (β ^ (C_A * (d₀ + P.size)))
  have hNpos : 0 < β ^ (C_A * (d₀ + P.size)) := pow_pos (by omega) _
  have hℓR : (1 : ℝ) ≤ (ell α β C_U (β ^ (C_A * (d₀ + P.size))) : ℝ) := by exact_mod_cast hell1
  have hηpos : 0 < η α β M C_U C_A (d₀ + P.size) := by
    unfold η
    apply lt_min
    · apply div_pos one_pos
      apply mul_pos (by linarith) (pow_pos (by linarith) 2)
    · exact div_pos (zpow_pos hβpos _) (by linarith)
  have hη14 : η α β M C_U C_A (d₀ + P.size) ≤ 1 / 4 := by
    unfold η
    refine le_trans (min_le_left _ _) ?_
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have hηb : η α β M C_U C_A (d₀ + P.size) ≤ b - a := hη
  obtain ⟨m, hm0, hm1, hmod⟩ := hit hα hβ hind hm (a := a + κ α β (β ^ (C_A * (d₀ + P.size))))
    (ε := η α β M C_U C_A (d₀ + P.size) / 2) (by linarith) (by linarith)
    (-((d₀ : ℤ) + 2 * (β ^ (C_A * (d₀ + P.size)) : ℕ)))
  have hm1' : (m : ℝ) ≤ -((d₀ : ℝ)) - ((β ^ (C_A * (d₀ + P.size)) : ℕ) : ℝ) := by
    push_cast at hm1 hLN ⊢
    linarith
  have hmN : m ≤ -(d₀ : ℤ) - ((β ^ (C_A * (d₀ + P.size)) : ℕ) : ℤ) := by
    exact_mod_cast hm1'
  have hm0' : -((d₀ : ℤ) + 2 * ((β ^ (C_A * (d₀ + P.size)) : ℕ) : ℤ)) ≤ m := hm0
  obtain ⟨e', he'⟩ : ∃ e' : ℕ, (e' : ℤ) = -m - d₀ := ⟨(-m - d₀).toNat, by omega⟩
  have hN1 : β ^ (C_A * (d₀ + P.size)) ≤ e' := by omega
  have hN2 : e' ≤ 2 * β ^ (C_A * (d₀ + P.size)) := by omega
  have hDint : ((d₀ + e' : ℕ) : ℤ) = -m := by push_cast; omega
  have hDR : ((d₀ + e' : ℕ) : ℝ) = -(m : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hDint
    push_cast at this ⊢
    linarith
  refine ⟨e', hN1, hN2, ?_⟩
  set N : ℕ := β ^ (C_A * (d₀ + P.size)) with hN
  intro t ht
  obtain ⟨k, hk⟩ := ht
  obtain ⟨hs0, hs1, hlo1, hhi1⟩ := G_mem_bounds hβ hk
  generalize hs1def : t + ((d₀ + e' : ℕ) : ℝ) * θ α β + (k : ℝ) = s1 at hs0 hs1 hlo1 hhi1
  have hβ3 : (β : ℝ) ^ (-(3 : ℤ)) ≤ 1 / 8 := by
    rw [show (-(3 : ℤ)) = -((3 : ℕ) : ℤ) by norm_num, zp_nat]
    have hx0 : (0 : ℝ) ≤ (β : ℝ)⁻¹ := by positivity
    have hx1 : (β : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hβ2
    have h8 : ((1 : ℝ) / 2) ^ 3 = 1 / 8 := by norm_num
    have := pow_le_pow_left₀ hx0 hx1 3
    linarith
  have hpos_e' : 0 < (β : ℝ) ^ (-(e' : ℤ)) := zpow_pos hβpos _
  have hD' : (β : ℝ) ^ (-((d₀ + e' : ℕ) : ℤ)) ≤ (β : ℝ) ^ (-(e' : ℤ)) :=
    zpow_le_zpow_right₀ hβ1.le (by push_cast; omega)
  have hωs1 : ω α s1 ≤ 5 / 4 * (β : ℝ) ^ (-(e' : ℤ)) := by
    have h1 := mul_le_mul hD' hβ3 (zpow_nonneg hβpos.le _) hpos_e'.le
    nlinarith [hhi1, h1]
  have hσ1 : 1 - s1 < κ α β e' := by
    have h5 := one_sub_le_omega hα s1
    have h6 := kappa_ge hα hβ e'
    have : (1 - s1) * Real.log α < κ α β e' * Real.log α := by linarith
    exact lt_of_mul_lt_mul_right this hLα.le
  have hκle : κ α β e' ≤ κ α β N := kappa_anti hα hβ hN1
  have hκN0 : 0 ≤ κ α β N := by
    unfold κ; exact div_nonneg (zpow_nonneg hβpos.le _) hLα.le
  have hσ : 1 - s1 < κ α β N := by linarith
  obtain ⟨k₀, hk₀⟩ := hmod
  obtain ⟨hk₀l, hk₀u⟩ := hk₀
  have hab : ModIn t (Ioo a b) := by
    refine ⟨k₀ + k - 1, ?_⟩
    have eq : t + ((k₀ + k - 1 : ℤ) : ℝ) = (m : ℝ) * θ α β + k₀ - (1 - s1) := by
      rw [← hs1def, hDR]
      push_cast
      ring
    rw [eq, Set.mem_Ioo]
    constructor <;> linarith
  refine ⟨hab, ?_⟩
  intro d hd0 hdD hT
  have hdle : d ≤ ell α β C_U N := by
    obtain ⟨j, hj⟩ := hT
    obtain ⟨e2, he21, he2d, P2, hs2⟩ := hj
    generalize hs2def : t + (d : ℝ) * θ α β + (j : ℝ) = s2 at hs2
    obtain ⟨hs20, hs21, hlo2, hhi2⟩ := G_mem_bounds hβ hs2
    have hτ0 := u_le_one_sub hα hβ e2 hlo2
    have hx0 : 0 ≤ 2 * (β : ℝ) ^ (-(d : ℤ)) * (β : ℝ) ^ (-(3 : ℤ)) :=
      mul_nonneg (mul_nonneg two_pos.le (zpow_nonneg hβpos.le _)) (zpow_nonneg hβpos.le _)
    have hτL := one_sub_le_u hα hβ e2 hx0 hhi2
    obtain ⟨m', hm'⟩ : ∃ m' : ℕ, m' + d = d₀ + e' := ⟨d₀ + e' - d, by omega⟩
    have hm'1 : 1 ≤ m' := by omega
    have hm'2 : m' ≤ 2 * N := by omega
    have hm'R : (m' : ℝ) = ((d₀ + e' : ℕ) : ℝ) - (d : ℝ) := by
      have := congrArg (fun z : ℕ => (z : ℝ)) hm'
      push_cast at this ⊢
      linarith
    have hF := (hU m' e2 hm'1 he21).1
    have key : (m' : ℝ) * θ α β + y α β e2 - ((1 - (k - j) : ℤ) : ℝ)
        = (1 - s2 - u α β e2) - (1 - s1) := by
      unfold y
      rw [hm'R, ← hs1def, ← hs2def]
      push_cast
      ring
    have hcd : cdist ((m' : ℝ) * θ α β + y α β e2) ≤ |(1 - s2 - u α β e2) - (1 - s1)| := by
      unfold cdist
      have := round_le ((m' : ℝ) * θ α β + y α β e2) (1 - (k - j))
      rw [key] at this
      exact this
    have habs : |(1 - s2 - u α β e2) - (1 - s1)| ≤
        (2 * (β : ℝ) ^ (-(d : ℤ)) * (β : ℝ) ^ (-(3 : ℤ))) / Real.log α + κ α β N := by
      rw [abs_le]
      constructor <;> linarith
    have hm'N : (m' : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hm'2
    have hδ2 : δ C_U (2 * (N : ℝ)) ≤ δ C_U m' :=
      δ_anti hCU.le (by positivity) hm'N
    have hfin : δ C_U (2 * (N : ℝ)) <
        2 * ((2 * (β : ℝ) ^ (-(d : ℤ)) * (β : ℝ) ^ (-(3 : ℤ))) / Real.log α) := by
      linarith
    by_contra hgt
    push Not at hgt
    have hpow : (β : ℝ) ^ (-(d : ℤ)) ≤ (β : ℝ) ^ (-(ell α β C_U N : ℤ)) :=
      zpow_le_zpow_right₀ hβ1.le (by omega)
    have h4 : 4 * (β : ℝ) ^ (-(d : ℤ)) / Real.log α ≤ 4 * (β : ℝ) ^ (-(ell α β C_U N : ℤ)) / Real.log α :=
      div_le_div_of_nonneg_right (by linarith) hLα.le
    have hB : 2 * ((2 * (β : ℝ) ^ (-(d : ℤ)) * (β : ℝ) ^ (-(3 : ℤ))) / Real.log α) ≤
        4 * (β : ℝ) ^ (-(d : ℤ)) / Real.log α := by
      have e1 : 2 * ((2 * (β : ℝ) ^ (-(d : ℤ)) * (β : ℝ) ^ (-(3 : ℤ))) / Real.log α)
          = (4 * (β : ℝ) ^ (-(d : ℤ)) * (β : ℝ) ^ (-(3 : ℤ))) / Real.log α := by ring
      rw [e1]
      apply div_le_div_of_nonneg_right _ hLα.le
      have hY : (β : ℝ) ^ (-(3 : ℤ)) ≤ 1 := by linarith
      calc 4 * (β : ℝ) ^ (-(d : ℤ)) * (β : ℝ) ^ (-(3 : ℤ))
          ≤ 4 * (β : ℝ) ^ (-(d : ℤ)) * 1 :=
            mul_le_mul_of_nonneg_left hY (mul_nonneg (by norm_num) (zpow_nonneg hβpos.le _))
        _ = 4 * (β : ℝ) ^ (-(d : ℤ)) := mul_one _
    linarith
  exact hI t hab d hd0 hdle hT

end PresburgerPowers
