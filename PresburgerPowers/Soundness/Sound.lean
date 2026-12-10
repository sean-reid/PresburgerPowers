import PresburgerPowers.Soundness.Clause

namespace PresburgerPowers

/-- Proposition 4.4: if `Φ_M` holds, `M` halts from `(0, 0, 0)`. -/
theorem halts_of_phi (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) (M : Machine) (h : Phi α β M) :
    M.Halts := by
  have hβq : (1 : ℚ) < β := by exact_mod_cast hβ
  obtain ⟨Y₀, Yₛ, hY₀p, hYₛp, hP⟩ := (phi_iff_exists_phiAt α β M).mp h
  have one_β : IsPow β 1 := ⟨0, by simp⟩
  have one_α : IsPow α 1 := ⟨0, by simp⟩
  obtain ⟨hpow, hlt⟩ := (hP 1 1 1 1 1 one_β one_β one_β one_β one_β 1 1 one_α one_α).1
  obtain ⟨n₀, hY₀⟩ := hY₀p
  have hn₀ : 2 + M.R ≤ n₀ := by
    rw [hY₀] at hpow
    exact (pow_le_pow_iff_right₀ hβq).mp hpow
  obtain ⟨hR1, hR2⟩ := (clause hα hβ hY₀ hn₀ hYₛp hlt).mp hP
  have key : ∀ k : ℕ, ∀ Y' : ℚ, Y' = (β : ℚ) ^ k → Y₀ < Y' → Y' ≤ Yₛ →
      ∀ A C X₁ X₂ : ℚ, ∀ x : M.Config, Block α β M Y₀ Y' A C X₁ X₂ x →
        ∃ n : ℕ, M.step^[n] ⟨M.start, fun _ => 0⟩ = x := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro Y' hk hlt' hle' A C X₁ X₂ x hB
      obtain ⟨h1, h2⟩ := hR2 Y' A C X₁ X₂ x ⟨k, hk⟩ hlt' hle' hB
      by_cases hC : C = Y₀
      · exact ⟨1, by rw [Function.iterate_one]; exact (h1 hC).symm⟩
      · have hY0C : Y₀ ≤ C := hB.2.2.2.2.2.1.1
        have hCY : C < Y' := hB.2.2.2.2.2.1.2.1
        have hCgt : Y₀ < C := lt_of_le_of_ne hY0C (Ne.symm hC)
        obtain ⟨A₂, C₂, X₁', X₂', x', -, hB', hstep⟩ := h2 hCgt
        obtain ⟨j, hj⟩ := hB.2.1
        have hlt_pow : (β : ℚ) ^ j < (β : ℚ) ^ k := by
          rw [← hj, ← hk]; exact hCY
        have hjk : j < k := (pow_lt_pow_iff_right₀ hβq).mp hlt_pow
        obtain ⟨n, hn⟩ := ih j hjk C hj hCgt (le_of_lt (lt_of_lt_of_le hCY hle'))
          A₂ C₂ X₁' X₂' x' hB'
        exact ⟨n + 1, by rw [Function.iterate_succ_apply', hn]; exact hstep⟩
  obtain ⟨As, Cs, X₁s, X₂s, xs, hxs, hBs⟩ := hR1
  obtain ⟨ks, hks⟩ := hYₛp
  obtain ⟨n, hn⟩ := key ks Yₛ hks hlt le_rfl As Cs X₁s X₂s xs hBs
  exact ⟨n, by rw [hn]; exact hxs⟩

end PresburgerPowers
