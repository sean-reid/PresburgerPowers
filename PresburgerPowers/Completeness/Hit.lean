import PresburgerPowers.Completeness.Defs

namespace PresburgerPowers

open Set

/-- Walking by a positive step `t` from `v` reaches a window of width `t` after `i < 1/t` steps. -/
private lemma walk_pos (v t : ℝ) (ht : 0 < t) :
    ∃ i : ℕ, ∃ k : ℤ, (i : ℝ) * t < 1 ∧ 0 ≤ v - i * t - k ∧ v - i * t - k < t := by
  have hF0 : 0 ≤ v - (⌊v⌋ : ℝ) := by linarith [Int.floor_le v]
  have hF1 : v - (⌊v⌋ : ℝ) < 1 := by linarith [Int.lt_floor_add_one v]
  have hq0 : 0 ≤ (v - (⌊v⌋ : ℝ)) / t := div_nonneg hF0 ht.le
  have h1 := Nat.floor_le hq0
  have h2 : (⌊(v - (⌊v⌋ : ℝ)) / t⌋₊ : ℝ) * t ≤ v - (⌊v⌋ : ℝ) := by
    have := mul_le_mul_of_nonneg_right h1 ht.le
    rwa [div_mul_cancel₀ _ ht.ne'] at this
  have h4 := Nat.lt_floor_add_one ((v - (⌊v⌋ : ℝ)) / t)
  have h5 : v - (⌊v⌋ : ℝ) < ((⌊(v - (⌊v⌋ : ℝ)) / t⌋₊ : ℝ) + 1) * t := by
    have := mul_lt_mul_of_pos_right h4 ht
    rwa [div_mul_cancel₀ _ ht.ne'] at this
  have h3 : ((⌊(v - (⌊v⌋ : ℝ)) / t⌋₊ : ℝ) + 1) * t
      = (⌊(v - (⌊v⌋ : ℝ)) / t⌋₊ : ℝ) * t + t := by ring
  refine ⟨⌊(v - (⌊v⌋ : ℝ)) / t⌋₊, ⌊v⌋, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith

/-- The number of steps of a walk with step `t ≥ c h^{1-μ}` is at most `L`. -/
private lemma index_bound (c μ ε : ℝ) (hc : 0 < c) (hμ : 1 ≤ μ) (hε₀ : 0 < ε)
    (h i : ℕ) (hh : 1 ≤ h) (hhε : (h : ℝ) ≤ 3 / ε) (t : ℝ)
    (hlow : c * (h : ℝ) ^ (1 - μ) ≤ t) (hit : (i : ℝ) * t < 1) :
    (i : ℝ) * h ≤ L μ c ε := by
  have hhpos : (0 : ℝ) < h := by
    have : 0 < h := by omega
    exact_mod_cast this
  have hp : 0 < (h : ℝ) ^ μ := Real.rpow_pos_of_pos hhpos _
  have hsh : (h : ℝ) ^ (1 - μ) * (h : ℝ) ^ μ = h := by
    rw [← Real.rpow_add hhpos, sub_add_cancel, Real.rpow_one]
  have A1 : (i : ℝ) * (c * (h : ℝ) ^ (1 - μ)) ≤ (i : ℝ) * t :=
    mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg _)
  have A2 : ((i : ℝ) * (c * (h : ℝ) ^ (1 - μ))) * (h : ℝ) ^ μ < 1 * (h : ℝ) ^ μ :=
    mul_lt_mul_of_pos_right (lt_of_le_of_lt A1 hit) hp
  have A3 : ((i : ℝ) * (c * (h : ℝ) ^ (1 - μ))) * (h : ℝ) ^ μ = (i : ℝ) * h * c := by
    linear_combination ((i : ℝ) * c) * hsh
  have hpow : (h : ℝ) ^ μ ≤ (3 / ε) ^ μ :=
    Real.rpow_le_rpow hhpos.le hhε (by linarith)
  have hL : (i : ℝ) * h * c ≤ (3 / ε) ^ μ := by linarith
  have hdiv : (i : ℝ) * h ≤ (3 / ε) ^ μ / c := by
    rw [le_div_iff₀ hc]; linarith
  have h3 : (0 : ℝ) < 3 / ε := by positivity
  unfold L
  linarith

/-- Lemma 5.3, for an open interval of length `ε`. -/
theorem hit {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β) {μ c : ℝ}
    (hm : Measure α β μ c) {a ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (m₀ : ℤ) :
    ∃ m : ℤ, m₀ ≤ m ∧ (m : ℝ) ≤ m₀ + L μ c ε ∧ ModIn (m * θ α β) (Ioo a (a + ε)) := by
  unfold Measure at hm
  obtain ⟨hμ, hc, hmeas⟩ := hm
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = ⌈2 / ε⌉₊ := ⟨_, rfl⟩
  have h2ε : (0 : ℝ) < 2 / ε := by positivity
  have hQ2 : 2 / ε ≤ (Q : ℝ) := by rw [hQ]; exact Nat.le_ceil _
  have hQlt : (Q : ℝ) < 2 / ε + 1 := by rw [hQ]; exact Nat.ceil_lt_add_one h2ε.le
  have h3ε : 3 / ε = 2 / ε + 1 / ε := by ring
  have h1ε : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε₀]; linarith
  have hQpos : 0 < Q := by
    have : (0 : ℝ) < Q := by linarith
    exact_mod_cast this
  have hQε : 2 ≤ (Q : ℝ) * ε := (div_le_iff₀ hε₀).mp hQ2
  obtain ⟨j, h, hpos, hle, hd⟩ := Real.exists_int_int_abs_mul_sub_le (θ α β) hQpos
  lift h to ℕ using hpos.le
  have hh1 : 1 ≤ h := by
    have : 0 < h := by exact_mod_cast hpos
    omega
  have hhpos : (0 : ℝ) < h := by
    have : 0 < h := by omega
    exact_mod_cast this
  have hhQ : (h : ℝ) ≤ Q := by exact_mod_cast hle
  have hhε : (h : ℝ) ≤ 3 / ε := by linarith
  push_cast at hd
  have hdle : |(h : ℝ) * θ α β - j| < ε / 2 := by
    refine lt_of_le_of_lt hd ?_
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hround : round ((h : ℝ) * θ α β) = j := by
    rw [round_eq, Int.floor_eq_iff]
    obtain ⟨hl, hu⟩ := abs_lt.mp hdle
    constructor <;> linarith
  have hcd : cdist ((h : ℝ) * θ α β) = |(h : ℝ) * θ α β - j| := by
    unfold cdist; rw [hround]
  have hlow := hmeas h hh1
  rw [hcd] at hlow
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = (h : ℝ) * θ α β - j := ⟨_, rfl⟩
  rw [← hgdef] at hlow hdle
  have hcs : 0 < c * (h : ℝ) ^ (1 - μ) := mul_pos hc (Real.rpow_pos_of_pos hhpos _)
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hlow
    linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (m₀ : ℝ) * θ α β := ⟨_, rfl⟩
  have hmθ : ∀ i : ℕ, ((m₀ + (i : ℤ) * (h : ℤ) : ℤ) : ℝ) * θ α β = x + i * g + i * j := by
    intro i
    rw [hx, hgdef]
    push_cast
    ring
  have hmpos : ∀ i : ℕ, m₀ ≤ m₀ + (i : ℤ) * (h : ℤ) := fun i => by
    have : (0 : ℤ) ≤ (i : ℤ) * (h : ℤ) := by positivity
    linarith
  rcases lt_or_gt_of_ne hg0 with hneg | hposg
  · have hgε : -g < ε / 2 := by
      rw [abs_of_neg hneg] at hdle; exact hdle
    obtain ⟨i, k, hik, hk0, hk1⟩ := walk_pos (-(a + ε / 2 - x)) (-g) (by linarith)
    have hb := index_bound c μ ε hc hμ hε₀ h i hh1 hhε |g| hlow
      (by rw [abs_of_neg hneg]; linarith)
    refine ⟨m₀ + (i : ℤ) * (h : ℤ), hmpos i, ?_, ?_⟩
    · push_cast
      linarith
    · unfold ModIn
      refine ⟨-k - (i : ℤ) * j, ?_⟩
      rw [hmθ i]
      push_cast
      rw [Set.mem_Ioo]
      constructor <;> nlinarith
  · have hgε : g < ε / 2 := by
      rw [abs_of_pos hposg] at hdle; exact hdle
    obtain ⟨i, k, hik, hk0, hk1⟩ := walk_pos (a + ε / 2 - x) g hposg
    have hb := index_bound c μ ε hc hμ hε₀ h i hh1 hhε |g| hlow
      (by rw [abs_of_pos hposg]; exact hik)
    refine ⟨m₀ + (i : ℤ) * (h : ℤ), hmpos i, ?_, ?_⟩
    · push_cast
      linarith
    · unfold ModIn
      refine ⟨k - (i : ℤ) * j, ?_⟩
      rw [hmθ i]
      push_cast
      rw [Set.mem_Ioo]
      constructor <;> nlinarith

end PresburgerPowers
