import PresburgerPowers.Soundness.ReadA
import PresburgerPowers.Soundness.ReadC

namespace PresburgerPowers

variable {α β : ℕ} {M : Machine} {n₀ : ℕ} {Y₀ Y A C : ℚ}

/-- Natural powers of `β > 1` with equal values have equal exponents. -/
private lemma bu_pow_eq {β : ℕ} (hβ : 1 < β) {a b : ℕ} (h : (β : ℚ) ^ a = (β : ℚ) ^ b) :
    a = b := by
  have hβq : (1 : ℚ) < β := by exact_mod_cast hβ
  exact (pow_right_inj₀ (by linarith) hβq.ne').mp h

/-- The leading power of `β` in `g` is unique. -/
private lemma bu_lead_pow_eq {β : ℕ} (hβ : 1 < β) {c d : ℕ} {g : ℚ}
    (hc : (β : ℚ) ^ c ≤ g ∧ g < (β : ℚ) * (β : ℚ) ^ c)
    (hd : (β : ℚ) ^ d ≤ g ∧ g < (β : ℚ) * (β : ℚ) ^ d) : c = d := by
  have hβq : (1 : ℚ) < β := by exact_mod_cast hβ
  rcases lt_trichotomy c d with h | h | h
  · exfalso
    have h1 : (β : ℚ) ^ (c + 1) ≤ (β : ℚ) ^ d := pow_le_pow_right₀ hβq.le (Nat.succ_le_of_lt h)
    rw [pow_succ'] at h1
    linarith [hd.1, hc.2]
  · exact h
  · exfalso
    have h1 : (β : ℚ) ^ (d + 1) ≤ (β : ℚ) ^ c := pow_le_pow_right₀ hβq.le (Nat.succ_le_of_lt h)
    rw [pow_succ'] at h1
    linarith [hc.1, hd.2]

/-- A leading power of `β` in `g` is determined by `g`. -/
private lemma bu_lead_eq {β : ℕ} (hβ : 1 < β) {X X' g : ℚ} (h : Leading β X g)
    (h' : Leading β X' g) : X = X' := by
  obtain ⟨⟨c, rfl⟩, h1, h2⟩ := h
  obtain ⟨⟨d, rfl⟩, h1', h2'⟩ := h'
  rw [bu_lead_pow_eq hβ ⟨h1, h2⟩ ⟨h1', h2'⟩]

/-- An integer power of `β` is an integer power, negative exponents allowed. -/
private lemma bu_zpow_of_pow {γ : ℕ} {x : ℚ} (h : IsPow γ x) : IsZPow γ x := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨(n : ℤ), (zpow_natCast _ _).symm⟩

/-- The state, the block and the encoded configuration of a tagged `Y` are unique. -/
theorem block_unique (hα : 1 < α) (hβ : 1 < β) (hY₀ : Y₀ = (β : ℚ) ^ n₀)
    (hn₀ : 2 + M.R ≤ n₀) (hY : IsPow β Y) {A' C' X₁ X₂ X₁' X₂' : ℚ} {x x' : M.Config}
    (h : Block α β M Y₀ Y A C X₁ X₂ x) (h' : Block α β M Y₀ Y A' C' X₁' X₂' x') :
    A = A' ∧ C = C' ∧ X₁ = X₁' ∧ X₂ = X₂' ∧ x = x' := by
  obtain ⟨hA, hC, hX₁, hX₂, hdet, hpat, hX₁e, hX₂e⟩ := h
  obtain ⟨hA', hC', hX₁', hX₂', hdet', hpat', hX₁e', hX₂e'⟩ := h'
  have hpair : (A, C) = (A', C') :=
    (read_a hα hβ hY).unique (show IsPow α A ∧ IsPow β C ∧ Det α β Y A C from ⟨hA, hC, hdet⟩)
      (show IsPow α A' ∧ IsPow β C' ∧ Det α β Y A' C' from ⟨hA', hC', hdet'⟩)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  have hr1 := read_c hβ hY₀ hn₀ hY hA hC x.q (bu_zpow_of_pow hX₁) (bu_zpow_of_pow hX₂) hpat
  have hr2 := read_c hβ hY₀ hn₀ hY hA hC x'.q (bu_zpow_of_pow hX₁') (bu_zpow_of_pow hX₂') hpat'
  have hq : x.q = x'.q := by
    by_contra hne
    exact hr1.2.2.1 x'.q (fun h => hne h.symm) X₁' X₂' (bu_zpow_of_pow hX₁') (bu_zpow_of_pow hX₂') hpat'
  have hL1 : Leading β X₁ (rq β M Y₀ x'.q Y A C) := by
    rw [← hq]; exact hr1.1
  have hX1eq : X₁ = X₁' := bu_lead_eq hβ hL1 hr2.1
  have hL2 : Leading β X₂ (rq β M Y₀ x'.q Y A C - X₁) := by
    rw [← hq]; exact hr1.2.1
  have hL3 : Leading β X₂' (rq β M Y₀ x'.q Y A C - X₁) := by
    rw [hX1eq]; exact hr2.2.1
  have hX2eq : X₂ = X₂' := bu_lead_eq hβ hL2 hL3
  subst hX1eq
  subst hX2eq
  have hβq : (1 : ℚ) < β := by exact_mod_cast hβ
  have hβ0 : (β : ℚ) ≠ 0 := by linarith
  have hY0 : Y₀ ≠ 0 := by rw [hY₀]; exact pow_ne_zero _ hβ0
  have hX1ne : X₁ ≠ 0 := by rw [hX₁e]; exact div_ne_zero hY0 (pow_ne_zero _ hβ0)
  have hc0 : x.c 0 = x'.c 0 := by
    have e : (β : ℚ) ^ (4 + M.R + x.c 0) = (β : ℚ) ^ (4 + M.R + x'.c 0) := by
      have h := hX₁e.symm.trans hX₁e'
      rw [div_eq_div_iff (pow_ne_zero _ hβ0) (pow_ne_zero _ hβ0)] at h
      exact (mul_left_cancel₀ hY0 h).symm
    have := bu_pow_eq hβ e
    omega
  have hc1 : x.c 1 = x'.c 1 := by
    have e : (β : ℚ) ^ (1 + x.c 1) = (β : ℚ) ^ (1 + x'.c 1) := by
      have h := hX₂e.symm.trans hX₂e'
      rw [div_eq_div_iff (pow_ne_zero _ hβ0) (pow_ne_zero _ hβ0)] at h
      exact (mul_left_cancel₀ hX1ne h).symm
    have := bu_pow_eq hβ e
    omega
  obtain ⟨q, c⟩ := x
  obtain ⟨q', c'⟩ := x'
  simp only at hq
  subst hq
  have hcc : c = c' := by
    funext i
    fin_cases i
    · exact hc0
    · exact hc1
  subst hcc
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end PresburgerPowers
