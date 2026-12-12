import PresburgerPowers.Completeness.Defs

namespace PresburgerPowers

/-- For `m ≥ 1`, the form `k ln α - m ln β` does not vanish, by multiplicative independence. -/
private lemma no_form_zero {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β)
    {m : ℕ} (hm : 1 ≤ m) (k : ℤ) (h : (k : ℝ) * Real.log α = (m : ℝ) * Real.log β) : False := by
  have hαr : (0:ℝ) < α := by exact_mod_cast (by omega : 0 < α)
  have hβr : (0:ℝ) < β := by exact_mod_cast (by omega : 0 < β)
  have hlα : 0 < Real.log α := Real.log_pos (by exact_mod_cast hα)
  have hlβ : 0 < Real.log β := Real.log_pos (by exact_mod_cast hβ)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hk : 0 < k := by
    by_contra hc
    have hc' : (k:ℝ) ≤ 0 := by exact_mod_cast (not_lt.mp hc)
    nlinarith [mul_pos hm' hlβ]
  obtain ⟨K, rfl⟩ : ∃ K : ℕ, k = (K:ℤ) := ⟨k.toNat, (Int.toNat_of_nonneg hk.le).symm⟩
  push_cast at h
  have hpow : (α:ℝ)^K = (β:ℝ)^m := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (pow_pos hαr K)) (Set.mem_Ioi.mpr (pow_pos hβr m))
    rw [Real.log_pow, Real.log_pow]
    exact h
  have hnat : α^K = β^m := by exact_mod_cast hpow
  have := (hind K m hnat).2
  omega

/-- The irrationality measure (1) of the paper, from Lemma 2.2 with `r = 1` and `N₀ = 2`. -/
theorem measure {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β)
    (hB : MatveevBound α β) : ∃ μ c : ℝ, Measure α β μ c := by
  obtain ⟨cB, hcB1, hcB⟩ := hB
  have hα' : (1:ℝ) < α := by exact_mod_cast hα
  have hβ' : (1:ℝ) < β := by exact_mod_cast hβ
  have hlα : 0 < Real.log α := Real.log_pos hα'
  have hlβ : 0 < Real.log β := Real.log_pos hβ'
  have hθdef : θ α β = Real.log β / Real.log α := rfl
  have hθpos : 0 < θ α β := by rw [hθdef]; exact div_pos hlβ hlα
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcl : 0 ≤ cB * Real.log 2 := mul_nonneg (by linarith) hl2.le
  refine ⟨1 + cB * Real.log 2,
    Real.exp (-(cB * Real.log 2) * Real.log (θ α β + 4)) / Real.log α,
    by linarith, div_pos (Real.exp_pos _) hlα, ?_⟩
  intro m hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0:ℝ) < m := by linarith
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = round ((m:ℝ) * θ α β) := ⟨_, rfl⟩
  have hround : |(m:ℝ) * θ α β - k| ≤ 1 / 2 := by rw [hk]; exact abs_sub_round _
  have hcd : cdist ((m:ℝ) * θ α β) = |(m:ℝ) * θ α β - k| := by rw [hk]; rfl
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈((θ α β + 3) * m : ℝ)⌉₊ := ⟨_, rfl⟩
  have hNr0 : (0:ℝ) ≤ (θ α β + 3) * m := by positivity
  have hNr : (θ α β + 3) * m ≤ (N:ℝ) := by rw [hN]; exact Nat.le_ceil _
  have hNr1 : (N:ℝ) < (θ α β + 3) * m + 1 := by rw [hN]; exact Nat.ceil_lt_add_one hNr0
  have hN3 : (3:ℝ) ≤ (N:ℝ) := by nlinarith
  have hN2 : 2 ≤ N := by exact_mod_cast (by linarith : (2:ℝ) ≤ N)
  have hNpos : (0:ℝ) < N := by linarith
  have ht0 : (0:ℝ) ≤ (m:ℝ) * θ α β := by positivity
  have htm : (m:ℝ) * θ α β ≤ (θ α β + 3) * m := by nlinarith
  have htm' : (m:ℝ) * θ α β + 3 ≤ (θ α β + 3) * m := by nlinarith
  have hmN : (m:ℝ) ≤ N := by nlinarith
  have hkN1 : (k:ℝ) ≤ N := by linarith [(abs_le.mp hround).1]
  have hkN2 : -(N:ℝ) ≤ k := by linarith [(abs_le.mp hround).2]
  have hkZ1 : k ≤ (N:ℤ) := by exact_mod_cast hkN1
  have hkZ2 : -(N:ℤ) ≤ k := by exact_mod_cast hkN2
  have hkabs : |k| ≤ (N:ℤ) := abs_le.mpr ⟨hkZ2, hkZ1⟩
  have hmZ : |(m:ℤ)| ≤ (N:ℤ) := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hmN
  have hheight : height (1:ℚ) ≤ 2 := by norm_num [height]
  have hM := hcB 1 2 N k m one_pos (by norm_num) hheight (by exact_mod_cast hN2) hkabs hmZ
  dsimp only at hM
  push_cast at hM
  simp only [Real.log_one, add_zero] at hM
  rcases hM with h | h
  · exact (no_form_zero hα hβ hind hm k (by linarith)).elim
  have hlb : (m:ℝ) * Real.log β = (m:ℝ) * θ α β * Real.log α := by
    rw [hθdef]; field_simp
  have habs : |(k:ℝ) * Real.log α - (m:ℝ) * Real.log β| = Real.log α * cdist ((m:ℝ) * θ α β) := by
    rw [hcd, hlb, show (k:ℝ) * Real.log α - (m:ℝ) * θ α β * Real.log α
      = Real.log α * (-((m:ℝ) * θ α β - k)) by ring, abs_mul, abs_neg, abs_of_pos hlα]
  have hlogN : Real.log N ≤ Real.log (θ α β + 4) + Real.log m := by
    rw [← Real.log_mul (by linarith : (0:ℝ) < θ α β + 4).ne' hmpos.ne']
    exact Real.log_le_log hNpos (by nlinarith)
  have hpow : (m:ℝ) ^ (1 - (1 + cB * Real.log 2)) = Real.exp (-(cB * Real.log 2) * Real.log m) := by
    rw [Real.rpow_def_of_pos hmpos]
    congr 1
    ring
  have hsplit : Real.exp (-(cB * Real.log 2) * Real.log (θ α β + 4)) *
      Real.exp (-(cB * Real.log 2) * Real.log m) =
      Real.exp (-(cB * Real.log 2) * (Real.log (θ α β + 4) + Real.log m)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hfinal : Real.exp (-(cB * Real.log 2) * Real.log (θ α β + 4)) *
      (m:ℝ) ^ (1 - (1 + cB * Real.log 2)) ≤ Real.log α * cdist ((m:ℝ) * θ α β) := by
    rw [hpow, hsplit, ← habs]
    refine le_trans (Real.exp_le_exp.mpr ?_) h
    nlinarith [mul_le_mul_of_nonneg_left hlogN hcl]
  rw [hcd] at hfinal ⊢
  rw [div_mul_eq_mul_div, div_le_iff₀ hlα]
  linarith [hfinal]

end PresburgerPowers
