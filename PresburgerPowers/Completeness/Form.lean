import PresburgerPowers.Completeness.Measure

namespace PresburgerPowers

open Real

/-- `cdist` is at most the distance to any integer. -/
private lemma cdist_le_int (t : ℝ) (z : ℤ) : cdist t ≤ |t - z| :=
  round_le t z

/-- `cdist` is invariant under integer translation. -/
private lemma cdist_add_int (t : ℝ) (z : ℤ) : cdist (t + z) = cdist t := by
  unfold cdist
  have h1 := round_le (t + z) (round t + z)
  have h2 := round_le t (round (t + z) - z)
  push_cast at h1 h2
  have e1 : t + z - (round t + z : ℝ) = t - round t := by ring
  have e2 : t - ((round (t + z) : ℝ) - z) = t + z - round (t + z) := by ring
  rw [e1] at h1
  rw [e2] at h2
  exact le_antisymm h1 h2

/-- `cdist` changes by at most the size of a shift. -/
private lemma cdist_le_add (t s : ℝ) : cdist t ≤ cdist (t + s) + |s| := by
  unfold cdist
  have h := round_le t (round (t + s))
  have e : t - (round (t + s) : ℝ) = (t + s - round (t + s)) + (-s) := by ring
  have h2 := abs_add_le (t + s - (round (t + s) : ℝ)) (-s)
  rw [abs_neg, ← e] at h2
  linarith

/-- A value at an integer has `cdist` zero. -/
private lemma cdist_int (z : ℤ) : cdist (z : ℝ) = 0 := by
  unfold cdist
  rw [round_intCast]
  simp

/-- `mθ - u_e` is never an integer for `m, e ≥ 1`: that would give `β^{m+e} = α^k (β^e + 1)`. -/
private lemma no_minus {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) {m e : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e)
    (k : ℤ) (h : (m:ℝ) * θ α β - u α β e = k) : False := by
  have hαr : (1:ℝ) < α := by exact_mod_cast hα
  have hβr : (1:ℝ) < β := by exact_mod_cast hβ
  have hlα : 0 < Real.log α := Real.log_pos hαr
  have hlβ : 0 < Real.log β := Real.log_pos hβr
  have hβe : 2 ≤ β ^ e := le_trans hβ (Nat.le_self_pow (by omega) β)
  have hpos : (0:ℝ) < (β:ℝ) ^ (-(e:ℤ)) := by positivity
  have hlr : Real.log (1 + (β:ℝ) ^ (-(e:ℤ))) = Real.log ((β ^ e + 1 : ℕ) : ℝ) - e * Real.log β := by
    have : (1 + (β:ℝ) ^ (-(e:ℤ))) = ((β ^ e + 1 : ℕ) : ℝ) / (β:ℝ) ^ e := by
      rw [zpow_neg, zpow_natCast]
      have : (β:ℝ) ^ e ≠ 0 := by positivity
      push_cast
      field_simp
    rw [this, Real.log_div, Real.log_pow]
    · positivity
    · have : (0:ℝ) < (β:ℝ) ^ e := by positivity
      exact this.ne'
  have hθ : θ α β = Real.log β / Real.log α := rfl
  have hu : u α β e = Real.log (1 + (β:ℝ) ^ (-(e:ℤ))) / Real.log α := rfl
  rw [hθ, hu] at h
  have h2 : (m:ℝ) * Real.log β - Real.log (1 + (β:ℝ) ^ (-(e:ℤ))) = k * Real.log α := by
    field_simp at h
    linarith
  rw [hlr] at h2
  have hαpos : (0:ℝ) < α := by linarith
  have hbig : (β:ℝ) ^ (m + e) = (α:ℝ) ^ k * ((β ^ e + 1 : ℕ) : ℝ) := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
    · apply Set.mem_Ioi.mpr
      have : (0:ℝ) < ((β ^ e + 1 : ℕ) : ℝ) := by positivity
      positivity
    · rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_zpow]
      push_cast at h2 ⊢
      linarith
  have hβcop : Nat.Coprime (β ^ e + 1) β := by
    have h1 : Nat.Coprime (β ^ e + 1) (β ^ e) := by
      simp
    exact Nat.Coprime.coprime_dvd_right (dvd_pow_self β (by omega)) h1
  obtain ⟨K, hK | hK⟩ := Int.eq_nat_or_neg k
  · subst hK
    rw [zpow_natCast] at hbig
    have hN : β ^ (m + e) = α ^ K * (β ^ e + 1) := by exact_mod_cast hbig
    have hdvd : β ^ e + 1 ∣ β ^ (m + e) := ⟨α ^ K, by rw [hN]; ring⟩
    have hcop : Nat.Coprime (β ^ e + 1) (β ^ (m + e)) := Nat.Coprime.pow_right _ hβcop
    have := Nat.Coprime.eq_one_of_dvd hcop hdvd
    omega
  · subst hK
    rw [zpow_neg, zpow_natCast] at hbig
    have hαK : (0:ℝ) < (α:ℝ) ^ K := by positivity
    field_simp at hbig
    have hN : β ^ (m + e) * α ^ K = β ^ e + 1 := by exact_mod_cast hbig
    have h1 : β ^ (e + 1) ≤ β ^ (m + e) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2' : 1 ≤ α ^ K := Nat.one_le_pow _ _ (by omega)
    have h3 : β ^ (e + 1) = β ^ e * β := pow_succ β e
    have h4 : β ^ (m + e) * 1 ≤ β ^ (m + e) * α ^ K := Nat.mul_le_mul_left _ h2'
    nlinarith

/-- Matveev's bound applied to `mθ + s u_e`, with `s = ±1` and `q` the rational `(1 + β^{-e})^{-s}`. -/
private lemma lin_gen {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (cB : ℝ)
    (hcB : ∀ (r : ℚ) (N₀ N : ℕ) (k n : ℤ), 0 < r → 2 ≤ N₀ → height r ≤ N₀ → 2 ≤ N →
      |k| ≤ N → |n| ≤ N →
      (let L : ℝ := k * Real.log α - n * Real.log β + Real.log r;
        L = 0 ∨ Real.exp (-cB * Real.log N₀ * Real.log N) ≤ |L|))
    (m e : ℕ) (hm : 1 ≤ m) (he : 1 ≤ e) (s : ℝ) (hs : s = 1 ∨ s = -1) (q : ℚ) (hq0 : 0 < q)
    (hqh : height q ≤ β ^ e + 1)
    (hqlog : Real.log (q:ℝ) = -s * Real.log (1 + (β:ℝ) ^ (-(e:ℤ))))
    (K1 : ℕ) (hK1 : Real.log β / Real.log α + Real.log 2 / Real.log α + 1 ≤ K1) (hK1' : 1 ≤ K1) :
    ∃ k : ℤ, (m:ℝ) * θ α β + s * u α β e = k ∨
      Real.exp (-cB * Real.log ((β ^ e + 1 : ℕ) : ℝ) * Real.log ((K1 * (m + 2) : ℕ) : ℝ)) ≤
        Real.log α * cdist ((m:ℝ) * θ α β + s * u α β e) := by
  have hαr : (1:ℝ) < α := by exact_mod_cast hα
  have hβr : (1:ℝ) < β := by exact_mod_cast hβ
  have hlα : 0 < Real.log α := Real.log_pos hαr
  have hlβ : 0 < Real.log β := Real.log_pos hβr
  have hβe : 2 ≤ β ^ e := le_trans hβ (Nat.le_self_pow (by omega) β)
  have hβe' : (2:ℝ) ≤ (β:ℝ) ^ e := by exact_mod_cast hβe
  have hβinv : (β:ℝ) ^ (-(e:ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hℓr0 : 0 ≤ Real.log (1 + (β:ℝ) ^ (-(e:ℤ))) :=
    Real.log_nonneg (by have : (0:ℝ) < (β:ℝ) ^ (-(e:ℤ)) := by positivity
                        linarith)
  have hℓr2 : Real.log (1 + (β:ℝ) ^ (-(e:ℤ))) ≤ Real.log 2 :=
    Real.log_le_log (by have : (0:ℝ) < (β:ℝ) ^ (-(e:ℤ)) := by positivity
                        linarith) (by linarith)
  have hθ : θ α β = Real.log β / Real.log α := rfl
  have hu : u α β e = Real.log (1 + (β:ℝ) ^ (-(e:ℤ))) / Real.log α := rfl
  have hu0 : 0 ≤ u α β e := by rw [hu]; exact div_nonneg hℓr0 hlα.le
  have hu2 : u α β e ≤ Real.log 2 / Real.log α := by
    rw [hu]; exact div_le_div_of_nonneg_right hℓr2 hlα.le
  have hsu : |s * u α β e| ≤ Real.log 2 / Real.log α := by
    rcases hs with rfl | rfl
    · rw [one_mul, abs_of_nonneg hu0]; exact hu2
    · rw [neg_one_mul, abs_neg, abs_of_nonneg hu0]; exact hu2
  have hab0 : 0 ≤ Real.log β / Real.log α := div_nonneg hlβ.le hlα.le
  have hl20 : 0 ≤ Real.log 2 / Real.log α := div_nonneg (Real.log_nonneg (by norm_num)) hlα.le
  set X := (m:ℝ) * θ α β + s * u α β e with hXdef
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = round X := ⟨_, rfl⟩
  have hXb : |X| ≤ (m:ℝ) * (Real.log β / Real.log α) + Real.log 2 / Real.log α := by
    have h1 : |(m:ℝ) * θ α β| = (m:ℝ) * (Real.log β / Real.log α) := by
      rw [hθ, abs_of_nonneg (by positivity)]
    calc |X| ≤ |(m:ℝ) * θ α β| + |s * u α β e| := abs_add_le _ _
      _ ≤ _ := by rw [h1]; linarith
  have hXk : |X - k| ≤ 1 / 2 := by rw [hk]; exact abs_sub_round X
  obtain ⟨hXl, hXr⟩ := abs_le.mp hXb
  obtain ⟨hk1, hk2⟩ := abs_le.mp hXk
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hK1R : Real.log β / Real.log α + Real.log 2 / Real.log α + 1 ≤ (K1:ℝ) := hK1
  have hbound : (m:ℝ) * (Real.log β / Real.log α) + Real.log 2 / Real.log α + 1 / 2 ≤
      (K1:ℝ) * (m:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right hK1R (by linarith : (0:ℝ) ≤ m),
      mul_nonneg (by linarith : (0:ℝ) ≤ (m:ℝ) - 1) hl20]
  have hKm : (K1:ℝ) * (m:ℝ) ≤ (K1 * (m + 2) : ℕ) := by
    push_cast; nlinarith
  have hkR1 : (k:ℝ) ≤ ((K1 * (m + 2) : ℕ) : ℝ) := by
    rw [hk] at *; linarith
  have hkR2 : -((K1 * (m + 2) : ℕ) : ℝ) ≤ (k:ℝ) := by
    linarith
  have hkN : |k| ≤ ((K1 * (m + 2) : ℕ) : ℤ) := by
    rw [abs_le]
    constructor
    · have : (-((K1 * (m + 2) : ℕ) : ℤ) : ℝ) ≤ (k:ℝ) := by push_cast; linarith
      exact_mod_cast this
    · exact_mod_cast hkR1
  have hnN : |((m:ℤ))| ≤ ((K1 * (m + 2) : ℕ) : ℤ) := by
    rw [abs_of_nonneg (by positivity)]
    have : m ≤ K1 * (m + 2) := by nlinarith
    exact_mod_cast this
  have hN2 : 2 ≤ K1 * (m + 2) := by nlinarith
  have hH := hcB q (β ^ e + 1) (K1 * (m + 2)) k (m:ℤ) hq0 (by omega) hqh hN2 hkN hnN
  dsimp only at hH
  simp only [Int.cast_natCast] at hH
  have hkey : Real.log α * (X - k) =
      -((k:ℝ) * Real.log α - (m:ℝ) * Real.log β + Real.log (q:ℝ)) := by
    rw [hqlog, hXdef, hθ, hu]
    field_simp
    ring
  rcases hH with hH | hH
  · have h0 : Real.log α * (X - k) = 0 := by rw [hkey, hH, neg_zero]
    have := (mul_eq_zero.mp h0).resolve_left hlα.ne'
    exact ⟨k, Or.inl (by linarith)⟩
  · refine ⟨k, Or.inr ?_⟩
    have hc : cdist X = |X - k| := by unfold cdist; rw [hk]
    have habs : |-((k:ℝ) * Real.log α - (m:ℝ) * Real.log β + Real.log (q:ℝ))| =
        Real.log α * cdist X := by
      rw [hc, ← hkey, abs_mul, abs_of_pos hlα]
    rw [← habs, abs_neg]
    exact hH

/-- The height of `n/(n+1)` and of `(n+1)/n` for `n ≥ 1` is at most `n + 1`. -/
private lemma height_frac (n : ℕ) (hn : 1 ≤ n) :
    height (((n:ℤ):ℚ) / (((n:ℤ) + 1 : ℤ):ℚ)) ≤ n + 1 ∧
      height ((((n:ℤ) + 1 : ℤ):ℚ) / ((n:ℤ):ℚ)) ≤ n + 1 := by
  have hc0 : Nat.Coprime n (n + 1) := by simp
  have hc1 : Nat.Coprime (n:ℤ).natAbs ((n:ℤ) + 1).natAbs := by
    rw [show (n:ℤ).natAbs = n by omega, show ((n:ℤ) + 1).natAbs = n + 1 by omega]
    exact hc0
  have hc2 : Nat.Coprime ((n:ℤ) + 1).natAbs (n:ℤ).natAbs := hc1.symm
  have hpos1 : (0:ℤ) < (n:ℤ) + 1 := by omega
  have hpos2 : (0:ℤ) < (n:ℤ) := by omega
  constructor
  · have hd := Rat.den_div_eq_of_coprime hpos1 hc1
    have hnum := Rat.num_div_eq_of_coprime hpos1 hc1
    unfold height
    rw [hnum]
    refine max_le ?_ ?_
    · omega
    · omega
  · have hd := Rat.den_div_eq_of_coprime hpos2 hc2
    have hnum := Rat.num_div_eq_of_coprime hpos2 hc2
    unfold height
    rw [hnum]
    refine max_le ?_ ?_
    · omega
    · omega

/-- The lower bound of case A: `exp(-C ℓ²)` is below `c m^{1-μ} / 2`. -/
private lemma delta_le_A (c μ C_U : ℝ) (hc : 0 < c) (hμ : 1 ≤ μ)
    (hC : |Real.log (c / 2)| + (μ - 1) ≤ C_U) (m : ℕ) (hm : 1 ≤ m) :
    Real.exp (-C_U * Real.log ((m:ℝ) + 2) ^ 2) ≤ c * (m:ℝ) ^ (1 - μ) / 2 := by
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0:ℝ) < m := by linarith
  have hℓ1 : 1 ≤ Real.log ((m:ℝ) + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hℓm : Real.log (m:ℝ) ≤ Real.log ((m:ℝ) + 2) :=
    Real.log_le_log hmpos (by linarith)
  have hlm0 : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg hmR
  have hrw : c * (m:ℝ) ^ (1 - μ) / 2 = Real.exp (Real.log (c / 2) + Real.log (m:ℝ) * (1 - μ)) := by
    rw [Real.rpow_def_of_pos hmpos, Real.exp_add, Real.exp_log (div_pos hc (by norm_num))]
    ring
  rw [hrw]
  apply Real.exp_le_exp.mpr
  set ℓ := Real.log ((m:ℝ) + 2) with hℓ
  have h1 := abs_nonneg (Real.log (c / 2))
  have h2 : -|Real.log (c / 2)| ≤ Real.log (c / 2) := neg_abs_le _
  have h3 : -(μ - 1) * ℓ ≤ Real.log (m:ℝ) * (1 - μ) := by
    have : Real.log (m:ℝ) * (1 - μ) ≥ ℓ * (1 - μ) :=
      mul_le_mul_of_nonpos_right hℓm (by linarith)
    nlinarith
  have hsq : ℓ ≤ ℓ ^ 2 := by nlinarith
  have hpos : 0 ≤ |Real.log (c / 2)| + (μ - 1) := by linarith
  have h4 : (|Real.log (c / 2)| + (μ - 1)) * ℓ ≤ (|Real.log (c / 2)| + (μ - 1)) * ℓ ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hpos
  have h5 : (|Real.log (c / 2)| + (μ - 1)) * ℓ ^ 2 ≤ C_U * ℓ ^ 2 :=
    mul_le_mul_of_nonneg_right hC (sq_nonneg ℓ)
  nlinarith

/-- Case B: a lower bound `exp(-K ℓ²) ≤ a x` gives `exp(-C ℓ²) ≤ x` once `C ≥ K + |log a|`. -/
private lemma delta_le_B (a K C_U x ℓ : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hℓ : 1 ≤ ℓ)
    (hC : K + |Real.log a| ≤ C_U) (h : Real.exp (-K * ℓ ^ 2) ≤ a * x) :
    Real.exp (-C_U * ℓ ^ 2) ≤ x := by
  have hsq : 1 ≤ ℓ ^ 2 := by nlinarith
  have h1 : Real.exp (-C_U * ℓ ^ 2) ≤ Real.exp (-(K + |Real.log a|) * ℓ ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg ℓ]
  have h2 : Real.exp (-(K + |Real.log a|) * ℓ ^ 2) =
      Real.exp (-K * ℓ ^ 2) * Real.exp (-|Real.log a| * ℓ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : a ≤ Real.exp (|Real.log a| * ℓ ^ 2) := by
    calc a = Real.exp (Real.log a) := (Real.exp_log ha).symm
      _ ≤ Real.exp (|Real.log a| * ℓ ^ 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [le_abs_self (Real.log a), abs_nonneg (Real.log a)]
  have h4 : a * Real.exp (-|Real.log a| * ℓ ^ 2) ≤ 1 := by
    calc a * Real.exp (-|Real.log a| * ℓ ^ 2)
        ≤ Real.exp (|Real.log a| * ℓ ^ 2) * Real.exp (-|Real.log a| * ℓ ^ 2) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; simp
  have h5 : Real.exp (-K * ℓ ^ 2) * Real.exp (-|Real.log a| * ℓ ^ 2) ≤
      (a * x) * Real.exp (-|Real.log a| * ℓ ^ 2) :=
    mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
  have h6 : (a * x) * Real.exp (-|Real.log a| * ℓ ^ 2) = x * (a * Real.exp (-|Real.log a| * ℓ ^ 2)) := by
    ring
  have h7 : x * (a * Real.exp (-|Real.log a| * ℓ ^ 2)) ≤ x := mul_le_of_le_one_right hx h4
  linarith

set_option maxHeartbeats 4000000 in
/-- Lemma 5.2 for a single pair `(m, e)`. -/
private lemma form_pt {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (cB : ℝ) (hcB1 : 1 ≤ cB)
    (hcB : ∀ (r : ℚ) (N₀ N : ℕ) (k n : ℤ), 0 < r → 2 ≤ N₀ → height r ≤ N₀ → 2 ≤ N →
      |k| ≤ N → |n| ≤ N →
      (let L : ℝ := k * Real.log α - n * Real.log β + Real.log r;
        L = 0 ∨ Real.exp (-cB * Real.log N₀ * Real.log N) ≤ |L|))
    (μ c : ℝ) (hμ : 1 ≤ μ) (hc : 0 < c)
    (hmeas : ∀ m : ℕ, 1 ≤ m → c * (m:ℝ) ^ (1 - μ) ≤ cdist ((m:ℝ) * θ α β))
    (C_U : ℝ) (K1 : ℕ) (hK1 : Real.log β / Real.log α + Real.log 2 / Real.log α + 1 ≤ K1)
    (hK1' : 1 ≤ K1)
    (hC1 : |Real.log (c / 2)| + (μ - 1) ≤ C_U)
    (hC2 : cB * ((|Real.log (2 / (c * Real.log α) + 1)| + (μ - 1)) * (Real.log K1 + 1)) +
      |Real.log (Real.log α)| ≤ C_U)
    (m e : ℕ) (hm : 1 ≤ m) (he : 1 ≤ e) :
    δ C_U (m:ℝ) ≤ cdist ((m:ℝ) * θ α β + y α β e) ∧
      (δ C_U (m:ℝ) ≤ cdist ((m:ℝ) * θ α β - y α β e) ∨
        ∃ j : ℤ, (m:ℝ) * θ α β - y α β e = j) := by
  have hαr : (1:ℝ) < α := by exact_mod_cast hα
  have hβr : (1:ℝ) < β := by exact_mod_cast hβ
  have hlα : 0 < Real.log α := Real.log_pos hαr
  have hlβ : 0 < Real.log β := Real.log_pos hβr
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0:ℝ) < m := by linarith
  have hβe : 2 ≤ β ^ e := le_trans hβ (Nat.le_self_pow (by omega) β)
  have hβe' : (2:ℝ) ≤ (β:ℝ) ^ e := by exact_mod_cast hβe
  have hβepos : (0:ℝ) < (β:ℝ) ^ e := by linarith
  have hℓ1 : 1 ≤ Real.log ((m:ℝ) + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hθ : θ α β = Real.log β / Real.log α := rfl
  have hu : u α β e = Real.log (1 + (β:ℝ) ^ (-(e:ℤ))) / Real.log α := rfl
  have hy : y α β e = 1 - u α β e := rfl
  have hunfold : δ C_U (m:ℝ) = Real.exp (-C_U * Real.log ((m:ℝ) + 2) ^ 2) := rfl
  rw [hunfold]
  set ℓ := Real.log ((m:ℝ) + 2) with hℓ
  have hu0 : 0 ≤ (u α β e) := by
    rw [hu]
    apply div_nonneg _ hlα.le
    apply Real.log_nonneg
    have : (0:ℝ) < (β:ℝ) ^ (-(e:ℤ)) := by positivity
    linarith
  have hY1 : cdist ((m:ℝ) * θ α β + y α β e) = cdist ((m:ℝ) * θ α β + (-1:ℝ) * (u α β e)) := by
    have : (m:ℝ) * θ α β + y α β e = ((m:ℝ) * θ α β + (-1:ℝ) * (u α β e)) + ((1:ℤ):ℝ) := by
      rw [hy]; push_cast; ring
    rw [this, cdist_add_int]
  have hY2 : cdist ((m:ℝ) * θ α β - y α β e) = cdist ((m:ℝ) * θ α β + (1:ℝ) * (u α β e)) := by
    have : (m:ℝ) * θ α β - y α β e = ((m:ℝ) * θ α β + (1:ℝ) * (u α β e)) + ((-1:ℤ):ℝ) := by
      rw [hy]; push_cast; ring
    rw [this, cdist_add_int]
  by_cases hA : 2 * (m:ℝ) ^ (μ - 1) ≤ (β:ℝ) ^ e * (c * Real.log α)
  · -- Case A: the shift `u` is small compared with `c m^{1-μ}`.
    have hT : 0 < (m:ℝ) ^ (μ - 1) := Real.rpow_pos_of_pos hmpos _
    have hmR' : (m:ℝ) ^ (1 - μ) = ((m:ℝ) ^ (μ - 1))⁻¹ := by
      rw [show 1 - μ = -(μ - 1) by ring, Real.rpow_neg hmpos.le]
    have hβinv : (β:ℝ) ^ (-(e:ℤ)) = ((β:ℝ) ^ e)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    have hu_le : (u α β e) ≤ c * (m:ℝ) ^ (1 - μ) / 2 := by
      have h1 : (u α β e) ≤ (β:ℝ) ^ (-(e:ℤ)) / Real.log α := by
        rw [hu]
        apply div_le_div_of_nonneg_right _ hlα.le
        have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + (β:ℝ) ^ (-(e:ℤ)) by positivity)
        linarith
      rw [hβinv] at h1
      rw [hmR']
      have e1 : ((β:ℝ) ^ e)⁻¹ / Real.log α = 1 / ((β:ℝ) ^ e * Real.log α) := by
        field_simp
      have e2 : c * ((m:ℝ) ^ (μ - 1))⁻¹ / 2 = c / (2 * (m:ℝ) ^ (μ - 1)) := by
        field_simp
      rw [e1] at h1
      rw [e2]
      refine le_trans h1 ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hA]
    have hA_s : ∀ s : ℝ, (s = 1 ∨ s = -1) →
        c * (m:ℝ) ^ (1 - μ) / 2 ≤ cdist ((m:ℝ) * θ α β + s * (u α β e)) := by
      intro s hs
      have hsu : |s * (u α β e)| ≤ (u α β e) := by
        rcases hs with rfl | rfl
        · rw [one_mul, abs_of_nonneg hu0]
        · rw [neg_one_mul, abs_neg, abs_of_nonneg hu0]
      have h1 := cdist_le_add ((m:ℝ) * θ α β) (s * (u α β e))
      have h2 := hmeas m hm
      linarith
    have hδA := delta_le_A c μ C_U hc hμ hC1 m hm
    constructor
    · rw [hY1]
      exact le_trans hδA (hA_s (-1) (Or.inr rfl))
    · left
      rw [hY2]
      exact le_trans hδA (hA_s 1 (Or.inl rfl))
  · -- Case B: `β^e` is bounded by a power of `m`, and Matveev applies.
    have hA' : (β:ℝ) ^ e * (c * Real.log α) < 2 * (m:ℝ) ^ (μ - 1) := not_le.mp hA
    have hW1 : 1 ≤ ((m:ℝ) + 2) ^ (μ - 1) := Real.one_le_rpow (by linarith) (by linarith)
    have hTW : (m:ℝ) ^ (μ - 1) ≤ ((m:ℝ) + 2) ^ (μ - 1) :=
      Real.rpow_le_rpow hmpos.le (by linarith) (by linarith)
    have hca : 0 < c * Real.log α := mul_pos hc hlα
    have hK3pos : 0 < 2 / (c * Real.log α) + 1 := by positivity
    have hb : (β:ℝ) ^ e ≤ 2 * ((m:ℝ) + 2) ^ (μ - 1) / (c * Real.log α) := by
      rw [le_div_iff₀ hca]; nlinarith
    have hK3 : (β:ℝ) ^ e + 1 ≤ (2 / (c * Real.log α) + 1) * ((m:ℝ) + 2) ^ (μ - 1) := by
      have e3 : (2 / (c * Real.log α) + 1) * ((m:ℝ) + 2) ^ (μ - 1) =
          2 * ((m:ℝ) + 2) ^ (μ - 1) / (c * Real.log α) + ((m:ℝ) + 2) ^ (μ - 1) := by ring
      rw [e3]; linarith
    have hℓ0 : 0 ≤ ℓ := by linarith
    have hlogA : Real.log ((β ^ e + 1 : ℕ) : ℝ) ≤
        (|Real.log (2 / (c * Real.log α) + 1)| + (μ - 1)) * ℓ := by
      have h1 : Real.log ((β ^ e + 1 : ℕ) : ℝ) ≤
          Real.log ((2 / (c * Real.log α) + 1) * ((m:ℝ) + 2) ^ (μ - 1)) := by
        apply Real.log_le_log (by positivity)
        push_cast; linarith [hK3]
      rw [Real.log_mul hK3pos.ne' (by positivity), Real.log_rpow (by linarith), ← hℓ] at h1
      have h2 : Real.log (2 / (c * Real.log α) + 1) ≤
          |Real.log (2 / (c * Real.log α) + 1)| * ℓ :=
        le_trans (le_abs_self _) (le_mul_of_one_le_right (abs_nonneg _) hℓ1)
      linarith
    have hK1R : (1:ℝ) ≤ K1 := by exact_mod_cast hK1'
    have hlogK : 0 ≤ Real.log K1 := Real.log_nonneg hK1R
    have hlogN : Real.log ((K1 * (m + 2) : ℕ) : ℝ) ≤ (Real.log K1 + 1) * ℓ ∧
        0 ≤ Real.log ((K1 * (m + 2) : ℕ) : ℝ) := by
      rw [show ((K1 * (m + 2) : ℕ) : ℝ) = (K1:ℝ) * ((m:ℝ) + 2) by push_cast; ring,
        Real.log_mul (by positivity) (by positivity), ← hℓ]
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left hℓ1 hlogK]
      · linarith
    have hlogB : 0 ≤ Real.log ((β ^ e + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by push_cast; linarith)
    have hP1 : 0 ≤ |Real.log (2 / (c * Real.log α) + 1)| + (μ - 1) := by
      have := abs_nonneg (Real.log (2 / (c * Real.log α) + 1)); linarith
    have hP2 : 0 ≤ Real.log K1 + 1 := by linarith
    have hA12 : Real.log ((β ^ e + 1 : ℕ) : ℝ) * Real.log ((K1 * (m + 2) : ℕ) : ℝ) ≤
        ((|Real.log (2 / (c * Real.log α) + 1)| + (μ - 1)) * ℓ) * ((Real.log K1 + 1) * ℓ) :=
      mul_le_mul hlogA hlogN.1 hlogN.2 (mul_nonneg hP1 hℓ0)
    have hexp : ∀ x : ℝ, 0 ≤ x →
        Real.exp (-cB * Real.log ((β ^ e + 1 : ℕ) : ℝ) * Real.log ((K1 * (m + 2) : ℕ) : ℝ)) ≤
          Real.log α * x → Real.exp (-C_U * ℓ ^ 2) ≤ x := by
      intro x hx hxh
      have hcomp : Real.exp (-(cB * ((|Real.log (2 / (c * Real.log α) + 1)| + (μ - 1)) *
          (Real.log K1 + 1))) * ℓ ^ 2) ≤
          Real.exp (-cB * Real.log ((β ^ e + 1 : ℕ) : ℝ) * Real.log ((K1 * (m + 2) : ℕ) : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have h8 := mul_le_mul_of_nonneg_left hA12 (zero_le_one.trans hcB1)
        have e4 : cB * (((|Real.log (2 / (c * Real.log α) + 1)| + (μ - 1)) * ℓ) *
            ((Real.log K1 + 1) * ℓ)) =
            cB * ((|Real.log (2 / (c * Real.log α) + 1)| + (μ - 1)) * (Real.log K1 + 1)) * ℓ ^ 2 := by
          ring
        have e5 : -cB * Real.log ((β ^ e + 1 : ℕ) : ℝ) * Real.log ((K1 * (m + 2) : ℕ) : ℝ) =
            -(cB * (Real.log ((β ^ e + 1 : ℕ) : ℝ) * Real.log ((K1 * (m + 2) : ℕ) : ℝ))) := by
          ring
        rw [e5]
        have e6 : -(cB * ((|Real.log (2 / (c * Real.log α) + 1)| + (μ - 1)) *
            (Real.log K1 + 1))) * ℓ ^ 2 =
            -(cB * ((|Real.log (2 / (c * Real.log α) + 1)| + (μ - 1)) *
            (Real.log K1 + 1)) * ℓ ^ 2) := by ring
        rw [e6]
        exact neg_le_neg (h8.trans e4.le)
      exact delta_le_B (Real.log α) (cB * ((|Real.log (2 / (c * Real.log α) + 1)| + (μ - 1)) *
          (Real.log K1 + 1))) C_U x ℓ hlα hx hℓ1 hC2 (le_trans hcomp hxh)
    obtain ⟨qP, hqPdef⟩ : ∃ q : ℚ, q = (((β ^ e : ℕ) : ℤ) : ℚ) /
        ((((β ^ e : ℕ) : ℤ) + 1 : ℤ) : ℚ) := ⟨_, rfl⟩
    obtain ⟨qM, hqMdef⟩ : ∃ q : ℚ, q = ((((β ^ e : ℕ) : ℤ) + 1 : ℤ) : ℚ) /
        (((β ^ e : ℕ) : ℤ) : ℚ) := ⟨_, rfl⟩
    have hqp0 : 0 < qP := by
      rw [hqPdef]
      apply div_pos
      · exact_mod_cast (show (0:ℤ) < ((β ^ e : ℕ) : ℤ) by omega)
      · exact_mod_cast (show (0:ℤ) < ((β ^ e : ℕ) : ℤ) + 1 by omega)
    have hqm0 : 0 < qM := by
      rw [hqMdef]
      apply div_pos
      · exact_mod_cast (show (0:ℤ) < ((β ^ e : ℕ) : ℤ) + 1 by omega)
      · exact_mod_cast (show (0:ℤ) < ((β ^ e : ℕ) : ℤ) by omega)
    have hqph : height qP ≤ β ^ e + 1 := by rw [hqPdef]; exact (height_frac (β ^ e) (by omega)).1
    have hqmh : height qM ≤ β ^ e + 1 := by rw [hqMdef]; exact (height_frac (β ^ e) (by omega)).2
    have hqpl : Real.log (qP : ℝ) = -(1:ℝ) * Real.log (1 + (β:ℝ) ^ (-(e:ℤ))) := by
      have : (qP : ℝ) = (1 + (β:ℝ) ^ (-(e:ℤ)))⁻¹ := by
        rw [hqPdef]
        push_cast
        rw [zpow_neg, zpow_natCast]
        field_simp
      rw [this, Real.log_inv]; ring
    have hqml : Real.log (qM : ℝ) = -(-1:ℝ) * Real.log (1 + (β:ℝ) ^ (-(e:ℤ))) := by
      have : (qM : ℝ) = 1 + (β:ℝ) ^ (-(e:ℤ)) := by
        rw [hqMdef]
        push_cast
        rw [zpow_neg, zpow_natCast]
        field_simp
      rw [this]; ring
    have hMp := lin_gen hα hβ cB hcB m e hm he 1 (Or.inl rfl) qP hqp0 hqph hqpl K1 hK1 hK1'
    have hMm := lin_gen hα hβ cB hcB m e hm he (-1) (Or.inr rfl) qM hqm0 hqmh hqml K1 hK1 hK1'
    have hplus : Real.exp (-C_U * ℓ ^ 2) ≤ cdist ((m:ℝ) * θ α β + (1:ℝ) * u α β e) ∨
        ∃ j : ℤ, (m:ℝ) * θ α β - y α β e = j := by
      rcases hMp with ⟨k1, hk1 | hb1⟩
      · right
        exact ⟨k1 - 1, by rw [hy]; push_cast; linarith [hk1]⟩
      · left
        exact hexp _ (by unfold cdist; positivity) hb1
    have hminus : Real.exp (-C_U * ℓ ^ 2) ≤ cdist ((m:ℝ) * θ α β + (-1:ℝ) * u α β e) := by
      rcases hMm with ⟨k2, hk2 | hb2⟩
      · exact (no_minus hα hβ hm he k2 (by linarith [hk2])).elim
      · exact hexp _ (by unfold cdist; positivity) hb2
    constructor
    · rw [hY1]; exact hminus
    · rcases hplus with h | h
      · left; rw [hY2]; exact h
      · right; exact h

/-- Lemma 5.2. -/
theorem form {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β)
    (hB : MatveevBound α β) : ∃ C_U : ℝ, 1 ≤ C_U ∧ FormBound α β C_U := by
  obtain ⟨μ, c, hμ1, hc, hmeas⟩ := measure hα hβ hind hB
  obtain ⟨cB, hcB1, hcB⟩ := hB
  obtain ⟨K1, hK1def⟩ : ∃ K1 : ℕ, K1 = ⌈Real.log β / Real.log α + Real.log 2 / Real.log α⌉₊ + 1 :=
    ⟨_, rfl⟩
  have hK1 : Real.log β / Real.log α + Real.log 2 / Real.log α + 1 ≤ K1 := by
    have := Nat.le_ceil (Real.log β / Real.log α + Real.log 2 / Real.log α)
    rw [hK1def]
    push_cast
    linarith
  have hK1' : 1 ≤ K1 := by omega
  have hK1R : (1:ℝ) ≤ K1 := by exact_mod_cast hK1'
  have hlogK : 0 ≤ Real.log K1 := Real.log_nonneg hK1R
  have hP1 : 0 ≤ |Real.log (2 / (c * Real.log α) + 1)| + (μ - 1) := by
    have := abs_nonneg (Real.log (2 / (c * Real.log α) + 1)); linarith
  have hP : 0 ≤ cB * ((|Real.log (2 / (c * Real.log α) + 1)| + (μ - 1)) * (Real.log K1 + 1)) :=
    mul_nonneg (by linarith) (mul_nonneg hP1 (by linarith))
  have hA0 : 0 ≤ |Real.log (c / 2)| := abs_nonneg _
  have hA1 : 0 ≤ |Real.log (Real.log α)| := abs_nonneg _
  refine ⟨1 + |Real.log (c / 2)| + (μ - 1) +
    cB * ((|Real.log (2 / (c * Real.log α) + 1)| + (μ - 1)) * (Real.log K1 + 1)) +
    |Real.log (Real.log α)|, ?_, ?_⟩
  · linarith
  · intro m e hm he
    exact form_pt hα hβ cB hcB1 hcB μ c hμ1 hc hmeas _ K1 hK1 hK1' (by linarith) (by linarith) m e hm he

end PresburgerPowers
