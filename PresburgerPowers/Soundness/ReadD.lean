import PresburgerPowers.Soundness.Defs

namespace PresburgerPowers

variable {α β : ℕ} {M : Machine} {n₀ : ℕ} {Y₀ Y A C : ℚ}

/-- For a natural `u`, some power `β ^ i` lies in `(u, β u + 1]`. -/
private lemma pw_exists (β : ℕ) (hβ : 1 < β) (u : ℕ) :
    ∃ i : ℕ, u < β ^ i ∧ β ^ i ≤ β * u + 1 := by
  classical
  have hex : ∃ i : ℕ, u < β ^ i := ⟨u, Nat.lt_pow_self hβ⟩
  obtain ⟨i, hi, hmin⟩ : ∃ i : ℕ, u < β ^ i ∧ ∀ k < i, ¬ u < β ^ k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  refine ⟨i, hi, ?_⟩
  cases i with
  | zero => rw [pow_zero]; exact Nat.le_add_left _ _
  | succ k =>
    have hk' : β ^ k ≤ u := not_lt.mp (hmin k (Nat.lt_succ_self k))
    rw [pow_succ]
    nlinarith

/-- The exponent of a power of `β` in `(u, β u + 1]` is unique. -/
private lemma pw_unique (β : ℕ) (hβ : 1 < β) (u i j : ℕ)
    (hi : u < β ^ i ∧ β ^ i ≤ β * u + 1) (hj : u < β ^ j ∧ β ^ j ≤ β * u + 1) : i = j := by
  have hβ2 : 2 ≤ β := hβ
  rcases lt_trichotomy i j with h | h | h
  · exfalso
    have h1 : β ^ (i + 1) ≤ β ^ j := Nat.pow_le_pow_right (by omega) h
    have h2 : β ^ (i + 1) = β ^ i * β := pow_succ _ _
    have h4 : (u + 1) * β ≤ β ^ i * β := Nat.mul_le_mul_right β hi.1
    nlinarith [hj.2]
  · exact h
  · exfalso
    have h1 : β ^ (j + 1) ≤ β ^ i := Nat.pow_le_pow_right (by omega) h
    have h2 : β ^ (j + 1) = β ^ j * β := pow_succ _ _
    have h4 : (u + 1) * β ≤ β ^ j * β := Nat.mul_le_mul_right β hj.1
    nlinarith [hi.2]

/-- Lemma 4.1(d). -/
theorem read_d (hβ : 1 < β) (hY₀ : Y₀ = (β : ℚ) ^ n₀) (hn₀ : 2 + M.R ≤ n₀) (hY : IsPow β Y)
    (hA : IsPow α A) (hC : IsPow β C) (q : Fin M.R) (h : State β M Y₀ q Y A C) :
    ∃! p : ℚ × ℚ, IsPow β p.1 ∧ IsPow β p.2 ∧ DetQ β M Y₀ q Y A C p.1 p.2 := by
  classical
  obtain ⟨m, hm⟩ := hY
  obtain ⟨a, ha⟩ := hA
  obtain ⟨c, hc⟩ := hC
  obtain ⟨hS1, -⟩ := h
  have hβ0 : (β : ℚ) ≠ 0 := by
    have : (0 : ℚ) < β := by exact_mod_cast (by omega : 0 < β)
    exact this.ne'
  obtain ⟨k, hk⟩ : ∃ k, n₀ = k + (3 + q.val) :=
    ⟨n₀ - (3 + q.val), by have := q.isLt; omega⟩
  have hS : S β M Y₀ q = ((β ^ k : ℕ) : ℚ) := by
    unfold S
    rw [hY₀, hk, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero _ hβ0)]
    push_cast
    ring
  have hrq : ∃ z : ℤ, rq β M Y₀ q Y A C = z := by
    refine ⟨(α : ℤ) ^ a - (β : ℤ) ^ m - (β : ℤ) ^ c - (β : ℤ) ^ k, ?_⟩
    unfold rq
    rw [hS, ha, hm, hc]
    push_cast
    ring
  obtain ⟨z, hz⟩ := hrq
  have hz0 : 0 ≤ z := by
    have h0 : (0 : ℚ) ≤ rq β M Y₀ q Y A C := by
      unfold rq
      linarith [hS1]
    rw [hz] at h0
    exact_mod_cast h0
  obtain ⟨n, hn⟩ : ∃ n : ℕ, rq β M Y₀ q Y A C = n := by
    refine ⟨z.toNat, ?_⟩
    rw [hz]
    have := Int.toNat_of_nonneg hz0
    exact_mod_cast this.symm
  obtain ⟨i0, hi0a, hi0b⟩ := pw_exists β hβ n
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = β * n + 1 - β ^ i0 := ⟨_, rfl⟩
  have hρ : ρq β M Y₀ q Y A C ((β : ℚ) ^ i0) = (t : ℚ) := by
    have hsub : β ^ i0 ≤ β * n + 1 := hi0b
    unfold ρq
    rw [hn, ht, Nat.cast_sub hsub]
    push_cast
    ring
  obtain ⟨j0, hj0a, hj0b⟩ := pw_exists β hβ t
  refine ⟨((β : ℚ) ^ i0, (β : ℚ) ^ j0), ⟨⟨i0, rfl⟩, ⟨j0, rfl⟩, ?_⟩, ?_⟩
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hn]
      exact_mod_cast hi0a
    · rw [hn]
      exact_mod_cast hi0b
    · rw [hρ]
      exact_mod_cast hj0a
    · rw [hρ]
      exact_mod_cast hj0b
  · rintro ⟨p1, p2⟩ ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hd⟩
    obtain ⟨h1, h2, h3, h4⟩ := hd
    dsimp only at h1 h2 h3 h4
    rw [hn] at h1 h2
    have hi : i = i0 :=
      pw_unique β hβ n i i0 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩ ⟨hi0a, hi0b⟩
    rw [hi] at h3 h4 ⊢
    rw [hρ] at h3 h4
    have hj : j = j0 :=
      pw_unique β hβ t j j0 ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩ ⟨hj0a, hj0b⟩
    rw [hj]

end PresburgerPowers
