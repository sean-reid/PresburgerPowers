import PresburgerPowers.Completeness.Corr

namespace PresburgerPowers

/-- Lemma 5.1, last claim: `β^{n₀+d}` is tagged iff `{n₀θ} ∈ T_d`. -/
theorem corr_tagged {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β)
    {M : Machine} {n₀ : ℕ} (hn₀ : 2 + M.R ≤ n₀) {d : ℕ} (hd : 1 ≤ d) :
    (∃ (A C X₁ X₂ : ℚ) (x : M.Config),
        Block α β M ((β : ℚ) ^ n₀) ((β : ℚ) ^ (n₀ + d)) A C X₁ X₂ x) ↔
      InT α β M d (n₀ * θ α β) := by
  have hβq : (1 : ℚ) < β := by exact_mod_cast hβ
  constructor
  · rintro ⟨A, C, X₁, X₂, x, hB⟩
    have hB' := hB
    unfold Block at hB'
    obtain ⟨-, ⟨j, hCj⟩, -, -, -, hpat, -, -⟩ := hB'
    unfold Pat at hpat
    obtain ⟨hC1, hC2, -⟩ := hpat
    rw [hCj] at hC1 hC2
    have hnj : n₀ ≤ j := (pow_le_pow_iff_right₀ hβq).mp hC1
    have hjn : j < n₀ + d := (pow_lt_pow_iff_right₀ hβq).mp hC2
    have hBe : Block α β M ((β : ℚ) ^ n₀) ((β : ℚ) ^ (n₀ + d)) A ((β : ℚ) ^ (n₀ + d - (n₀ + d - j)))
        X₁ X₂ x := by
      rw [show n₀ + d - (n₀ + d - j) = j by omega, ← hCj]
      exact hB
    obtain ⟨he1, hed, hmem⟩ := (corr hα hβ hind hn₀ hd (n₀ + d - j) x).mp ⟨A, X₁, X₂, hBe⟩
    have ht : (n₀ * θ α β + (d : ℝ) * θ α β) + ((-⌊((n₀ + d : ℕ) : ℝ) * θ α β⌋ : ℤ) : ℝ) =
        Int.fract (((n₀ + d : ℕ) : ℝ) * θ α β) := by
      unfold Int.fract
      push_cast
      ring
    unfold InT ModIn
    refine ⟨-⌊((n₀ + d : ℕ) : ℝ) * θ α β⌋, ?_⟩
    rw [ht]
    exact ⟨n₀ + d - j, he1, hed, x, hmem⟩
  · intro hI
    unfold InT ModIn at hI
    obtain ⟨k, e, he1, hed, P, hP⟩ := hI
    have hr : Int.fract (((n₀ + d : ℕ) : ℝ) * θ α β) = (n₀ * θ α β + (d : ℝ) * θ α β) + k := by
      have hG := hP
      simp only [G, Set.mem_ofPred_eq] at hG
      rw [Int.fract_eq_iff]
      refine ⟨by linarith [hG.1], by linarith [hG.2.1], -k, ?_⟩
      push_cast
      ring
    have hmem : Int.fract (((n₀ + d : ℕ) : ℝ) * θ α β) ∈ G α β d e P := by
      rw [hr]
      exact hP
    obtain ⟨A, X₁, X₂, hB⟩ := (corr hα hβ hind hn₀ hd e P).mpr ⟨he1, hed, hmem⟩
    exact ⟨A, (β : ℚ) ^ (n₀ + d - e), X₁, X₂, P, hB⟩

end PresburgerPowers
