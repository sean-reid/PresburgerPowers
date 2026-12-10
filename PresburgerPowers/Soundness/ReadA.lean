import PresburgerPowers.Soundness.Defs

namespace PresburgerPowers

variable {α β : ℕ} {M : Machine} {n₀ : ℕ} {Y₀ Y A C : ℚ}

/-- The natural power of `α` in `(Y, αY]` is unique. -/
private lemma pow_eq_of_mem_alpha {α : ℕ} {Y : ℚ} (hα : 1 < α) {a b : ℕ}
    (ha : Y < (α : ℚ) ^ a ∧ (α : ℚ) ^ a ≤ (α : ℚ) * Y)
    (hb : Y < (α : ℚ) ^ b ∧ (α : ℚ) ^ b ≤ (α : ℚ) * Y) : a = b := by
  have hαq : (1 : ℚ) < α := by exact_mod_cast hα
  have hpos : (0 : ℚ) < α := by linarith
  rcases lt_trichotomy a b with h | h | h
  · exfalso
    have h1 : (α : ℚ) ^ (a + 1) ≤ (α : ℚ) ^ b := pow_le_pow_right₀ hαq.le (Nat.succ_le_of_lt h)
    rw [pow_succ'] at h1
    have h2 : (α : ℚ) * Y < (α : ℚ) * (α : ℚ) ^ a := mul_lt_mul_of_pos_left ha.1 hpos
    linarith [hb.2]
  · exact h
  · exfalso
    have h1 : (α : ℚ) ^ (b + 1) ≤ (α : ℚ) ^ a := pow_le_pow_right₀ hαq.le (Nat.succ_le_of_lt h)
    rw [pow_succ'] at h1
    have h2 : (α : ℚ) * Y < (α : ℚ) * (α : ℚ) ^ b := mul_lt_mul_of_pos_left hb.1 hpos
    linarith [ha.2]

/-- The leading power of `β` in `g` is unique. -/
private lemma pow_eq_of_lead {β : ℕ} {g : ℚ} (hβ : 1 < β) {c d : ℕ}
    (hc : (β : ℚ) ^ c ≤ g ∧ g < (β : ℚ) * (β : ℚ) ^ c)
    (hd : (β : ℚ) ^ d ≤ g ∧ g < (β : ℚ) * (β : ℚ) ^ d) : c = d := by
  have hβq : (1 : ℚ) < β := by exact_mod_cast hβ
  have hpos : (0 : ℚ) < β := by linarith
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

/-- Every rational `g ≥ 1` has a leading power of `β`. -/
private lemma exists_lead_pow {β : ℕ} (hβ : 1 < β) {g : ℚ} (hg : 1 ≤ g) :
    ∃ c : ℕ, (β : ℚ) ^ c ≤ g ∧ g < (β : ℚ) * (β : ℚ) ^ c := by
  have hβq : (1 : ℚ) < β := by exact_mod_cast hβ
  have hex : ∃ m : ℕ, g < (β : ℚ) ^ m := pow_unbounded_of_one_lt g hβq
  classical
  have hm := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at hm
    simp only [pow_zero] at hm
    linarith
  obtain ⟨c, hc⟩ : ∃ c, Nat.find hex = c + 1 := ⟨Nat.find hex - 1, by omega⟩
  refine ⟨c, ?_, ?_⟩
  · have := Nat.find_min hex (show c < Nat.find hex by omega)
    exact not_lt.mp this
  · rw [hc, pow_succ'] at hm
    exact hm

theorem read_a (hα : 1 < α) (hβ : 1 < β) (hY : IsPow β Y) :
    ∃! p : ℚ × ℚ, IsPow α p.1 ∧ IsPow β p.2 ∧ Det α β Y p.1 p.2 := by
  obtain ⟨n, rfl⟩ := hY
  have hβq : (1 : ℚ) < β := by exact_mod_cast hβ
  have hαq : (1 : ℚ) < α := by exact_mod_cast hα
  have hY1 : (1 : ℚ) ≤ (β : ℚ) ^ n := one_le_pow₀ hβq.le
  -- the power of α in (Y, αY]
  have hexA : ∃ m : ℕ, (β : ℚ) ^ n < (α : ℚ) ^ m := pow_unbounded_of_one_lt _ hαq
  classical
  have hmA := Nat.find_spec hexA
  have hmA0 : Nat.find hexA ≠ 0 := by
    intro h
    rw [h] at hmA
    simp only [pow_zero] at hmA
    linarith
  obtain ⟨a, ha⟩ : ∃ a, Nat.find hexA = a + 1 := ⟨Nat.find hexA - 1, by omega⟩
  have hA1 : (β : ℚ) ^ n < (α : ℚ) ^ (a + 1) := by
    rw [← ha]; exact hmA
  have hA2 : (α : ℚ) ^ a ≤ (β : ℚ) ^ n := by
    have := Nat.find_min hexA (show a < Nat.find hexA by omega)
    exact not_lt.mp this
  have hA3 : (α : ℚ) ^ (a + 1) ≤ (α : ℚ) * (β : ℚ) ^ n := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hA2 (by linarith)
  have hAmem : (β : ℚ) ^ n < (α : ℚ) ^ (a + 1) ∧ (α : ℚ) ^ (a + 1) ≤ (α : ℚ) * (β : ℚ) ^ n :=
    ⟨hA1, hA3⟩
  -- the leading power of β in g = A - Y, an integer at least 1
  have hnat : β ^ n < α ^ (a + 1) := by exact_mod_cast hA1
  have hg1 : (1 : ℚ) ≤ (α : ℚ) ^ (a + 1) - (β : ℚ) ^ n := by
    have h2 : β ^ n + 1 ≤ α ^ (a + 1) := hnat
    have h3 : ((β ^ n + 1 : ℕ) : ℚ) ≤ ((α ^ (a + 1) : ℕ) : ℚ) := by exact_mod_cast h2
    push_cast at h3
    linarith
  obtain ⟨c, hc1, hc2⟩ := exists_lead_pow hβ hg1
  refine ⟨((α : ℚ) ^ (a + 1), (β : ℚ) ^ c), ⟨⟨a + 1, rfl⟩, ⟨c, rfl⟩, ?_⟩, ?_⟩
  · exact ⟨hA1, hA3, hc1, hc2⟩
  · intro p hp
    obtain ⟨A', C'⟩ := p
    obtain ⟨⟨a', ha'⟩, ⟨c', hc'⟩, hd⟩ := hp
    simp only at ha' hc' hd
    obtain ⟨hd1, hd2, hd3, hd4⟩ := hd
    subst ha' hc'
    have hae : a' = a + 1 :=
      pow_eq_of_mem_alpha hα ⟨hd1, hd2⟩ hAmem
    subst hae
    have hce : c' = c :=
      pow_eq_of_lead hβ ⟨hd3, hd4⟩ ⟨hc1, hc2⟩
    subst hce
    rfl

end PresburgerPowers
