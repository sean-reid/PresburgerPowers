import PresburgerPowers.Soundness.Trans
import PresburgerPowers.Soundness.ReadD

namespace PresburgerPowers

variable {α β : ℕ} {M : Machine} {n₀ : ℕ} {Y₀ : ℚ}

private lemma cl_zpow_div {β : ℕ} (hβ : 1 < β) {X : ℚ} (hX : IsPow β X)
    (m : ℕ) : IsZPow β (X / (β : ℚ) ^ m) := by
  have hβq : (1 : ℚ) < β := by exact_mod_cast hβ
  have hβ0 : (β : ℚ) ≠ 0 := by intro h0; linarith
  obtain ⟨k, hk⟩ := hX
  refine ⟨(k : ℤ) - (m : ℤ), ?_⟩
  rw [hk, zpow_sub₀ hβ0, zpow_natCast, zpow_natCast]

private lemma cl_zpow_of_pow {γ : ℕ} {x : ℚ} (h : IsPow γ x) : IsZPow γ x := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨n, (zpow_natCast _ n).symm⟩

private lemma cl_pow_mul {β : ℕ} {X : ℚ} (h : IsPow β X) : IsPow β ((β : ℚ) * X) := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨n + 1, by ring⟩

private lemma cl_pow_mul2 {β : ℕ} {X : ℚ} (h : IsPow β X) : IsPow β ((β : ℚ) ^ 2 * X) := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨n + 2, by ring⟩

private lemma cl_det_unique (hα : 1 < α) (hβ : 1 < β) {Y A C A' C' : ℚ} (hY : IsPow β Y)
    (hA : IsPow α A) (hC : IsPow β C) (hdet : Det α β Y A C)
    (hA' : IsPow α A') (hC' : IsPow β C') (hdet' : Det α β Y A' C') :
    A = A' ∧ C = C' :=
  Prod.mk.inj ((read_a hα hβ hY).unique (y₁ := (A, C)) (y₂ := (A', C'))
    ⟨hA, hC, hdet⟩ ⟨hA', hC', hdet'⟩)

/-- Lemma 4.3. -/
theorem clause (hα : 1 < α) (hβ : 1 < β) (hY₀ : Y₀ = (β : ℚ) ^ n₀) (hn₀ : 2 + M.R ≤ n₀)
    {Yₛ : ℚ} (hYₛ : IsPow β Yₛ) (hlt : Y₀ < Yₛ) :
    PhiAt α β M Y₀ Yₛ ↔
      (∃ (A C X₁ X₂ : ℚ) (x : M.Config), x.q = M.halt ∧ Block α β M Y₀ Yₛ A C X₁ X₂ x) ∧
      ∀ (Y' A C X₁ X₂ : ℚ) (x : M.Config), IsPow β Y' → Y₀ < Y' → Y' ≤ Yₛ →
        Block α β M Y₀ Y' A C X₁ X₂ x →
          (C = Y₀ → x = M.step ⟨M.start, fun _ => 0⟩) ∧
          (Y₀ < C → ∃ (A₂ C₂ X₁' X₂' : ℚ) (x' : M.Config), x'.q ≠ M.halt ∧
            Block α β M Y₀ C A₂ C₂ X₁' X₂' x' ∧ M.step x' = x) := by
  constructor
  · intro hP
    have one_β : IsPow β 1 := ⟨0, by simp⟩
    have one_α : IsPow α 1 := ⟨0, by simp⟩
    obtain ⟨⟨A, C⟩, ⟨hA, hC, hdet⟩, -⟩ := read_a hα hβ hYₛ
    simp only at hA hC hdet
    obtain ⟨-, h2, -, -⟩ := hP Yₛ C 1 1 1 hYₛ hC one_β one_β one_β A 1 hA one_α
    have hstate := h2 ⟨rfl, hdet⟩
    obtain ⟨⟨D₁, D₂⟩, ⟨hD₁, hD₂, hdq⟩, -⟩ := read_d hβ hY₀ hn₀ hYₛ hA hC M.halt hstate
    simp only at hD₁ hD₂ hdq
    have hpat := ((hP Yₛ C D₁ D₂ 1 hYₛ hC hD₁ hD₂ one_β A 1 hA one_α).2.2.1
      ⟨rfl, hdet, hstate, hdq⟩)
    have hX₁ : IsZPow β (D₁ / (β : ℚ)) := by
      have := cl_zpow_div hβ hD₁ 1
      rwa [pow_one] at this
    have hX₂ : IsZPow β (D₂ / (β : ℚ) ^ 2) := cl_zpow_div hβ hD₂ 2
    obtain ⟨-, hCY, c₁, c₂, e₁, e₂, -, -⟩ := (read_b hβ hY₀ hn₀ hYₛ hA hC M.halt hX₁ hX₂).mp hpat
    obtain ⟨-, hX₁pw, hX₂pw⟩ := read_b_pow hβ hY₀ hn₀ hYₛ hA hC M.halt e₁ e₂ hpat
    have hBlk : Block α β M Y₀ Yₛ A C (D₁ / (β : ℚ)) (D₂ / (β : ℚ) ^ 2) ⟨M.halt, ![c₁, c₂]⟩ :=
      ⟨hA, hC, hX₁pw, hX₂pw, hdet, hpat, e₁, e₂⟩
    refine ⟨⟨A, C, D₁ / (β : ℚ), D₂ / (β : ℚ) ^ 2, ⟨M.halt, ![c₁, c₂]⟩, rfl, hBlk⟩, ?_⟩
    intro Y' A' C' X₁ X₂ x hY'pow hlt' hle' hB
    have hB0 := hB
    obtain ⟨hA', hC', hX₁p, hX₂p, hdetY, hpat', -, -⟩ := hB
    obtain ⟨⟨A₂, C₂⟩, ⟨hA₂, hC₂, hdetC⟩, -⟩ := read_a hα hβ hC'
    simp only at hA₂ hC₂ hdetC
    have h4 := (hP Y' C' X₁ X₂ C₂ hY'pow hC' hX₁p hX₂p hC₂ A' A₂ hA' hA₂).2.2.2 x.q
      ⟨hlt', hle', hdetY, hdetC, hpat'⟩
    refine ⟨fun hC0 => (trans hα hβ hY₀ hn₀ hY'pow hB0 hA₂ hC₂ hdetC).1.mp (h4.1 hC0), fun hCgt => ?_⟩
    obtain ⟨X₁', X₂', x', h1, h2, h3⟩ := (trans hα hβ hY₀ hn₀ hY'pow hB0 hA₂ hC₂ hdetC).2.mp (h4.2 hCgt)
    exact ⟨A₂, C₂, X₁', X₂', x', h1, h2, h3⟩
  · rintro ⟨hR1, hR2⟩
    have hβq : (1 : ℚ) < β := by exact_mod_cast hβ
    have hpow : (β : ℚ) ^ (2 + M.R) ≤ Y₀ := by
      rw [hY₀]; exact pow_le_pow_right₀ hβq.le hn₀
    obtain ⟨As, Cs, X₁s, X₂s, xs, hxs, hBs⟩ := hR1
    obtain ⟨hAs, hCs, hX₁s, hX₂s, hdets, hpats, -, -⟩ := hBs
    rw [hxs] at hpats
    unfold PhiAt
    dsimp only
    intro Y' C D₁ D₂ C₂ hY'pow hCpow hD₁ hD₂ hC₂ A A₂ hA hA₂
    refine ⟨⟨hpow, hlt⟩, ?_, ?_, ?_⟩
    · rintro ⟨rfl, hdet⟩
      obtain ⟨rfl, rfl⟩ := cl_det_unique hα hβ hYₛ hA hCpow hdet hAs hCs hdets
      exact (read_c hβ hY₀ hn₀ hYₛ hAs hCs M.halt (cl_zpow_of_pow hX₁s)
        (cl_zpow_of_pow hX₂s) hpats).2.2.2.1
    · rintro ⟨rfl, hdet, hstate, hdq⟩
      obtain ⟨rfl, rfl⟩ := cl_det_unique hα hβ hYₛ hA hCpow hdet hAs hCs hdets
      have hc := read_c hβ hY₀ hn₀ hYₛ hAs hCs M.halt (cl_zpow_of_pow hX₁s)
        (cl_zpow_of_pow hX₂s) hpats
      have hpair := (read_d hβ hY₀ hn₀ hYₛ hAs hCs M.halt hc.2.2.2.1).unique
        (y₁ := (D₁, D₂)) (y₂ := ((β : ℚ) * X₁s, (β : ℚ) ^ 2 * X₂s))
        ⟨hD₁, hD₂, hdq⟩ ⟨cl_pow_mul hX₁s, cl_pow_mul2 hX₂s, hc.2.2.2.2⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have e1 : (β : ℚ) * X₁s / (β : ℚ) = X₁s := by
        field_simp
      have e2 : (β : ℚ) ^ 2 * X₂s / (β : ℚ) ^ 2 = X₂s := by
        field_simp
      rw [e1, e2]
      exact hpats
    · intro q
      rintro ⟨hlt', hle', hdetY, hdetC, hpat'⟩
      obtain ⟨-, -, c₁, c₂, e₁, e₂, -, -⟩ :=
        (read_b hβ hY₀ hn₀ hY'pow hA hCpow q (cl_zpow_of_pow hD₁) (cl_zpow_of_pow hD₂)).mp hpat'
      have hBlk : Block α β M Y₀ Y' A C D₁ D₂ ⟨q, ![c₁, c₂]⟩ :=
        ⟨hA, hCpow, hD₁, hD₂, hdetY, hpat', e₁, e₂⟩
      obtain ⟨h1, h2⟩ := hR2 Y' A C D₁ D₂ ⟨q, ![c₁, c₂]⟩ hY'pow hlt' hle' hBlk
      refine ⟨fun hC0 => (trans hα hβ hY₀ hn₀ hY'pow hBlk hA₂ hC₂ hdetC).1.mpr (h1 hC0),
        fun hCgt => ?_⟩
      obtain ⟨A₂', C₂', X₁', X₂', x', hx', hB', hstep⟩ := h2 hCgt
      obtain ⟨hA₂', hC₂', -, -, hdetC', -, -, -⟩ := id hB'
      obtain ⟨rfl, rfl⟩ := cl_det_unique hα hβ hCpow hA₂ hC₂ hdetC hA₂' hC₂' hdetC'
      exact (trans hα hβ hY₀ hn₀ hY'pow hBlk hA₂ hC₂ hdetC).2.mpr ⟨X₁', X₂', x', hx', hB', hstep⟩

end PresburgerPowers
