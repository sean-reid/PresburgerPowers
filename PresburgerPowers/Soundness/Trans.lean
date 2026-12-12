import PresburgerPowers.Soundness.BlockUnique

namespace PresburgerPowers

variable {α β : ℕ} {M : Machine} {n₀ : ℕ} {Y₀ : ℚ}

/-- Powers of `β > 1` with equal values have equal exponents. -/
private lemma tr_pow_inj {β : ℕ} (hβ : 1 < β) {a b : ℕ} (h : (β : ℚ) ^ a = (β : ℚ) ^ b) :
    a = b := by
  have hβq : (1 : ℚ) < β := by exact_mod_cast hβ
  exact (pow_right_inj₀ (by linarith) hβq.ne').mp h

/-- A nonzero `Y` divided by powers of `β > 1` determines the exponent. -/
private lemma tr_div_inj {β : ℕ} (hβ : 1 < β) {Y : ℚ} (hY : Y ≠ 0) {a b : ℕ}
    (h : Y / (β : ℚ) ^ a = Y / (β : ℚ) ^ b) : a = b := by
  have hβq : (1 : ℚ) < β := by exact_mod_cast hβ
  have hβ0 : (β : ℚ) ≠ 0 := by intro h0; linarith
  rw [div_eq_div_iff (pow_ne_zero _ hβ0) (pow_ne_zero _ hβ0)] at h
  exact tr_pow_inj hβ (mul_left_cancel₀ hY h).symm

private lemma tr_div_div (X : ℚ) (β a b : ℕ) :
    X / (β : ℚ) ^ a / (β : ℚ) ^ b = X / (β : ℚ) ^ (a + b) := by
  rw [div_div, pow_add]

private lemma tr_mul_div_succ {β : ℕ} (hβ : 1 < β) (X : ℚ) (a : ℕ) :
    (β : ℚ) * (X / (β : ℚ) ^ (a + 1)) = X / (β : ℚ) ^ a := by
  have hβq : (1 : ℚ) < β := by exact_mod_cast hβ
  have hβ0 : (β : ℚ) ≠ 0 := by intro h0; linarith
  rw [pow_succ]
  field_simp

/-- `β^j X / β^m = X / β^n` exactly when `j + n = m`, for `X ≠ 0`. -/
private lemma tr_mul_div_iff {β : ℕ} (hβ : 1 < β) {X : ℚ} (hX : X ≠ 0) (j m n : ℕ) :
    (β : ℚ) ^ j * (X / (β : ℚ) ^ m) = X / (β : ℚ) ^ n ↔ j + n = m := by
  have hβq : (1 : ℚ) < β := by exact_mod_cast hβ
  have hβ0 : (β : ℚ) ≠ 0 := by intro h0; linarith
  rw [mul_div_assoc', div_eq_div_iff (pow_ne_zero _ hβ0) (pow_ne_zero _ hβ0)]
  constructor
  · intro h
    have h2 : (β : ℚ) ^ (j + n) = (β : ℚ) ^ m := by
      rw [pow_add]
      apply mul_left_cancel₀ hX
      linear_combination h
    exact tr_pow_inj hβ h2
  · rintro rfl
    rw [pow_add]
    ring

/-- `β^j X / β^m = X` exactly when `j = m`, for `X ≠ 0`. -/
private lemma tr_mul_div_eq {β : ℕ} (hβ : 1 < β) {X : ℚ} (hX : X ≠ 0) (j m : ℕ) :
    (β : ℚ) ^ j * (X / (β : ℚ) ^ m) = X ↔ j = m := by
  have h := tr_mul_div_iff hβ hX j m 0
  rw [pow_zero, div_one] at h
  rw [h]
  constructor <;> intro h <;> omega

private lemma tr_config_ext (x y : M.Config) (hq : x.q = y.q)
    (h0 : x.c 0 = y.c 0) (h1 : x.c 1 = y.c 1) : x = y := by
  obtain ⟨q, c⟩ := x
  obtain ⟨q', c'⟩ := y
  simp only at hq
  subst hq
  have : c = c' := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
  subst this
  rfl

private lemma tr_config_iff (x y : M.Config) :
    x = y ↔ x.q = y.q ∧ x.c 0 = y.c 0 ∧ x.c 1 = y.c 1 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact tr_config_ext x y h1 h2 h3

private lemma tr_start_ne (M : Machine) : M.start ≠ M.halt := by
  have := M.two_le
  intro h
  have h' := congrArg Fin.val h
  simp [Machine.start, Machine.halt] at h'
  omega

private lemma tr_div_succ (β : ℕ) (X : ℚ) (a : ℕ) :
    X / (β : ℚ) ^ a / (β : ℚ) = X / (β : ℚ) ^ (a + 1) := by
  have := tr_div_div X β a 1
  rw [pow_one] at this
  exact this

/-- The predecessor of `x` in the rows with target `x.q`: a block of `x'` gives `Pred`. -/
private lemma tr_pred_back (hβ : 1 < β) (hY₀ : Y₀ = (β : ℚ) ^ n₀) {C A₂ C₂ X₁ X₂ X₁' X₂' : ℚ}
    {x x' : M.Config} (hx' : x'.q ≠ M.halt) (hpat' : Pat β M Y₀ x'.q C A₂ C₂ X₁' X₂')
    (hX₁' : X₁' = Y₀ / (β : ℚ) ^ (4 + M.R + x'.c 0)) (hX₂' : X₂' = X₁' / (β : ℚ) ^ (1 + x'.c 1))
    (hstep : M.step x' = x) (hX₁ : X₁ = Y₀ / (β : ℚ) ^ (4 + M.R + x.c 0))
    (hX₂ : X₂ = X₁ / (β : ℚ) ^ (1 + x.c 1)) :
    Pred β M Y₀ x.q C A₂ C₂ X₁ X₂ := by
  have hβq : (1 : ℚ) < β := by exact_mod_cast hβ
  have hβ0 : (β : ℚ) ≠ 0 := by intro h0; linarith
  have hY0 : Y₀ ≠ 0 := by rw [hY₀]; exact pow_ne_zero _ hβ0
  have hX1 : X₁ ≠ 0 := by rw [hX₁]; exact div_ne_zero hY0 (pow_ne_zero _ hβ0)
  refine ⟨x'.q, hx', ?_⟩
  cases hi : M.instr x'.q with
  | inc i r =>
    fin_cases i
    · have hq : x.q = r := by rw [← hstep]; simp [Machine.step, hx', hi]
      have hc0 : x.c 0 = x'.c 0 + 1 := by rw [← hstep]; simp [Machine.step, hx', hi]
      have hc1 : x.c 1 = x'.c 1 := by rw [← hstep]; simp [Machine.step, hx', hi]
      have h1 : (β : ℚ) * X₁ = X₁' := by
        rw [hX₁, hc0, ← add_assoc, tr_mul_div_succ hβ, hX₁']
      have h2 : (β : ℚ) * X₂ = X₂' := by
        rw [hX₂, hc1, hX₂', ← h1]; ring
      simp only [Row, hi]
      exact ⟨hq.symm, by rw [h1, h2]; exact hpat'⟩
    · have hq : x.q = r := by rw [← hstep]; simp [Machine.step, hx', hi]
      have hc0 : x.c 0 = x'.c 0 := by rw [← hstep]; simp [Machine.step, hx', hi]
      have hc1 : x.c 1 = x'.c 1 + 1 := by rw [← hstep]; simp [Machine.step, hx', hi]
      have h1 : X₁ = X₁' := by rw [hX₁, hc0, hX₁']
      have h2 : (β : ℚ) * X₂ = X₂' := by
        rw [hX₂, hc1, ← add_assoc, tr_mul_div_succ hβ, hX₂', h1]
      simp only [Row, hi]
      exact ⟨hq.symm, by rw [h1, h2]; exact hpat'⟩
  | dec i r r' =>
    fin_cases i
    · by_cases h0 : x'.c 0 = 0
      · have hq : x.q = r := by rw [← hstep]; simp [Machine.step, hx', hi, h0]
        have hc0 : x.c 0 = 0 := by rw [← hstep]; simp [Machine.step, hx', hi, h0]
        have hc1 : x.c 1 = x'.c 1 := by rw [← hstep]; simp [Machine.step, hx', hi, h0]
        have h1 : X₁ = X₁' := by rw [hX₁, hc0, hX₁', h0]
        have h2 : X₂ = X₂' := by rw [hX₂, hc1, hX₂', h1]
        have hβ4 : (β : ℚ) ^ (4 + M.R) * X₁ = Y₀ := by
          rw [hX₁]; exact (tr_mul_div_eq hβ hY0 _ _).mpr (by omega)
        simp only [Row, hi]
        exact Or.inl ⟨hq.symm, hβ4, by rw [h1, h2]; exact hpat'⟩
      · obtain ⟨k, hk⟩ : ∃ k, x'.c 0 = k + 1 := ⟨x'.c 0 - 1, by omega⟩
        have hq : x.q = r' := by rw [← hstep]; simp [Machine.step, hx', hi, h0]
        have hc0 : x.c 0 = k := by rw [← hstep]; simp [Machine.step, hx', hi, hk]
        have hc1 : x.c 1 = x'.c 1 := by rw [← hstep]; simp [Machine.step, hx', hi, h0]
        have h1 : X₁ / (β : ℚ) = X₁' := by
          rw [hX₁, hc0, hX₁', hk, ← add_assoc, tr_div_succ β]
        have h2 : X₂ / (β : ℚ) = X₂' := by
          rw [hX₂, hc1, hX₂', ← h1]; ring
        simp only [Row, hi]
        exact Or.inr ⟨hq.symm, by rw [h1, h2]; exact hpat'⟩
    · by_cases h1' : x'.c 1 = 0
      · have hq : x.q = r := by rw [← hstep]; simp [Machine.step, hx', hi, h1']
        have hc0 : x.c 0 = x'.c 0 := by rw [← hstep]; simp [Machine.step, hx', hi, h1']
        have hc1 : x.c 1 = 0 := by rw [← hstep]; simp [Machine.step, hx', hi, h1']
        have h1 : X₁ = X₁' := by rw [hX₁, hc0, hX₁']
        have h2 : X₂ = X₂' := by rw [hX₂, hc1, hX₂', h1']; rw [h1]
        have hβ2 : (β : ℚ) * X₂ = X₁ := by
          rw [hX₂]
          have := (tr_mul_div_eq hβ hX1 1 (1 + x.c 1)).mpr (by omega)
          rwa [pow_one] at this
        simp only [Row, hi]
        exact Or.inl ⟨hq.symm, hβ2, by rw [h1, h2]; exact hpat'⟩
      · obtain ⟨k, hk⟩ : ∃ k, x'.c 1 = k + 1 := ⟨x'.c 1 - 1, by omega⟩
        have hq : x.q = r' := by rw [← hstep]; simp [Machine.step, hx', hi, h1']
        have hc0 : x.c 0 = x'.c 0 := by rw [← hstep]; simp [Machine.step, hx', hi, h1']
        have hc1 : x.c 1 = k := by rw [← hstep]; simp [Machine.step, hx', hi, hk]
        have h1 : X₁ = X₁' := by rw [hX₁, hc0, hX₁']
        have h2 : X₂ / (β : ℚ) = X₂' := by
          rw [hX₂, hc1, hX₂', hk, h1, tr_div_succ β, ← add_assoc]
        simp only [Row, hi]
        exact Or.inr ⟨hq.symm, by rw [h1, h2]; exact hpat'⟩

private lemma tr_zpow_of_pow {γ : ℕ} {x : ℚ} (h : IsPow γ x) : IsZPow γ x := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨(n : ℤ), (zpow_natCast _ _).symm⟩

private lemma tr_zpow_mul {γ : ℕ} {x : ℚ} (hγ : (γ : ℚ) ≠ 0) (h : IsZPow γ x) :
    IsZPow γ ((γ : ℚ) * x) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k + 1, by rw [zpow_add_one₀ hγ, mul_comm]⟩

private lemma tr_zpow_div {γ : ℕ} {x : ℚ} (hγ : (γ : ℚ) ≠ 0) (h : IsZPow γ x) :
    IsZPow γ (x / (γ : ℚ)) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k - 1, by rw [zpow_sub_one₀ hγ, div_eq_mul_inv]⟩

/-- A row's `Pat` gives the block of the predecessor, with its counters `c₁, c₂`. -/
private lemma tr_pat_block (hβ : 1 < β) (hY₀ : Y₀ = (β : ℚ) ^ n₀) (hn₀ : 2 + M.R ≤ n₀)
    {C A₂ C₂ P₁ P₂ : ℚ} (hC : IsPow β C) (hA₂ : IsPow α A₂) (hC₂ : IsPow β C₂)
    (hdet : Det α β C A₂ C₂) (q' : Fin M.R) (hP₁ : IsZPow β P₁) (hP₂ : IsZPow β P₂)
    (hpat : Pat β M Y₀ q' C A₂ C₂ P₁ P₂) :
    ∃ c₁ c₂ : ℕ, P₁ = Y₀ / (β : ℚ) ^ (4 + M.R + c₁) ∧ P₂ = P₁ / (β : ℚ) ^ (1 + c₂) ∧
      Block α β M Y₀ C A₂ C₂ P₁ P₂ ⟨q', ![c₁, c₂]⟩ := by
  obtain ⟨-, -, c₁, c₂, h1, h2, -, -⟩ := (read_b hβ hY₀ hn₀ hC hA₂ hC₂ q' hP₁ hP₂).mp hpat
  obtain ⟨-, hP1pow, hP2pow⟩ := read_b_pow hβ hY₀ hn₀ hC hA₂ hC₂ q' h1 h2 hpat
  exact ⟨c₁, c₂, h1, h2, ⟨hA₂, hC₂, hP1pow, hP2pow, hdet, hpat, h1, h2⟩⟩

/-- `Pred` gives a predecessor block with a step to `x`. -/
private lemma tr_pred_fwd (hβ : 1 < β) (hY₀ : Y₀ = (β : ℚ) ^ n₀) (hn₀ : 2 + M.R ≤ n₀)
    {C A₂ C₂ X₁ X₂ : ℚ} {x : M.Config} (hX₁p : IsPow β X₁) (hX₂p : IsPow β X₂)
    (hX₁e : X₁ = Y₀ / (β : ℚ) ^ (4 + M.R + x.c 0)) (hX₂e : X₂ = X₁ / (β : ℚ) ^ (1 + x.c 1))
    (hC : IsPow β C) (hA₂ : IsPow α A₂) (hC₂ : IsPow β C₂) (hdet : Det α β C A₂ C₂)
    (hPred : Pred β M Y₀ x.q C A₂ C₂ X₁ X₂) :
    ∃ (X₁' X₂' : ℚ) (x' : M.Config), x'.q ≠ M.halt ∧
      Block α β M Y₀ C A₂ C₂ X₁' X₂' x' ∧ M.step x' = x := by
  have hβq : (1 : ℚ) < β := by exact_mod_cast hβ
  have hβ0 : (β : ℚ) ≠ 0 := by intro h0; linarith
  have hY0 : Y₀ ≠ 0 := by rw [hY₀]; exact pow_ne_zero _ hβ0
  have hX1 : X₁ ≠ 0 := by rw [hX₁e]; exact div_ne_zero hY0 (pow_ne_zero _ hβ0)
  have e0 : (β : ℚ) * (X₁ / (β : ℚ)) = X₁ := by field_simp
  obtain ⟨q', hq', hrow⟩ := hPred
  have hz1 := tr_zpow_of_pow hX₁p
  have hz2 := tr_zpow_of_pow hX₂p
  cases hi : M.instr q' with
  | inc i r =>
    fin_cases i
    · simp only [Row, hi] at hrow
      obtain ⟨hr, hpat⟩ := hrow
      obtain ⟨c₁, c₂, h1, h2, hB⟩ :=
        tr_pat_block hβ hY₀ hn₀ hC hA₂ hC₂ hdet q' (tr_zpow_mul hβ0 hz1) (tr_zpow_mul hβ0 hz2) hpat
      refine ⟨_, _, ⟨q', ![c₁, c₂]⟩, hq', hB, ?_⟩
      have e1 : (β : ℚ) * X₁ = Y₀ / (β : ℚ) ^ (4 + M.R + c₁) := h1
      rw [hX₁e] at e1
      have hc0 : x.c 0 = c₁ + 1 := by
        have := (tr_mul_div_iff hβ hY0 1 (4 + M.R + x.c 0) (4 + M.R + c₁)).mp
          (by rw [pow_one]; exact e1)
        omega
      have e2 : (β : ℚ) * X₂ = (β : ℚ) * (X₁ / (β : ℚ) ^ (1 + c₂)) := by
        rw [h2]; ring
      have hX₂' : X₂ = X₁ / (β : ℚ) ^ (1 + c₂) := mul_left_cancel₀ hβ0 e2
      have hc1 : x.c 1 = c₂ := by
        have := tr_div_inj hβ hX1 (hX₂e.symm.trans hX₂')
        omega
      rw [tr_config_iff]
      simp [Machine.step, hq', hi, hr, hc0, hc1]
    · simp only [Row, hi] at hrow
      obtain ⟨hr, hpat⟩ := hrow
      obtain ⟨c₁, c₂, h1, h2, hB⟩ :=
        tr_pat_block hβ hY₀ hn₀ hC hA₂ hC₂ hdet q' hz1 (tr_zpow_mul hβ0 hz2) hpat
      refine ⟨_, _, ⟨q', ![c₁, c₂]⟩, hq', hB, ?_⟩
      have hc0 : x.c 0 = c₁ := by
        have := tr_div_inj hβ hY0 (hX₁e.symm.trans h1)
        omega
      have hc1 : x.c 1 = c₂ + 1 := by
        have e : (β : ℚ) * (X₁ / (β : ℚ) ^ (1 + x.c 1)) = X₁ / (β : ℚ) ^ (1 + c₂) := by
          rw [← hX₂e]; exact h2
        have := (tr_mul_div_iff hβ hX1 1 (1 + x.c 1) (1 + c₂)).mp (by rw [pow_one]; exact e)
        omega
      rw [tr_config_iff]
      simp [Machine.step, hq', hi, hr, hc0, hc1]
  | dec i r r' =>
    fin_cases i
    · simp only [Row, hi] at hrow
      rcases hrow with ⟨hr, hβ4, hpat⟩ | ⟨hr, hpat⟩
      · obtain ⟨c₁, c₂, h1, h2, hB⟩ :=
          tr_pat_block hβ hY₀ hn₀ hC hA₂ hC₂ hdet q' hz1 hz2 hpat
        refine ⟨_, _, ⟨q', ![c₁, c₂]⟩, hq', hB, ?_⟩
        have hc0 : x.c 0 = c₁ := by
          have := tr_div_inj hβ hY0 (hX₁e.symm.trans h1)
          omega
        have hc1 : x.c 1 = c₂ := by
          have := tr_div_inj hβ hX1 (hX₂e.symm.trans h2)
          omega
        have hz : x.c 0 = 0 := by
          rw [hX₁e] at hβ4
          have := (tr_mul_div_eq hβ hY0 _ _).mp hβ4
          omega
        have hcc : c₁ = 0 := by omega
        rw [tr_config_iff]
        simp [Machine.step, hq', hi, hr, hc0, hc1, hcc]
      · have hX1' := tr_zpow_div hβ0 hz1
        have hX2' := tr_zpow_div hβ0 hz2
        obtain ⟨c₁, c₂, h1, h2, hB⟩ :=
          tr_pat_block hβ hY₀ hn₀ hC hA₂ hC₂ hdet q' hX1' hX2' hpat
        refine ⟨_, _, ⟨q', ![c₁, c₂]⟩, hq', hB, ?_⟩
        have e : (β : ℚ) * (Y₀ / (β : ℚ) ^ (4 + M.R + c₁)) =
            Y₀ / (β : ℚ) ^ (4 + M.R + x.c 0) := by
          rw [← h1, e0]; exact hX₁e
        have hcc : c₁ = x.c 0 + 1 := by
          have := (tr_mul_div_iff hβ hY0 1 (4 + M.R + c₁) (4 + M.R + x.c 0)).mp
            (by rw [pow_one]; exact e)
          omega
        have hX₂' : X₂ = X₁ / (β : ℚ) ^ (1 + c₂) := by
          have e3 : X₂ = (β : ℚ) * (X₂ / (β : ℚ)) := by field_simp
          rw [e3, h2]
          field_simp
        have hc1 : x.c 1 = c₂ := by
          have := tr_div_inj hβ hX1 (hX₂e.symm.trans hX₂')
          omega
        rw [tr_config_iff]
        simp [Machine.step, hq', hi, hr, hc1, hcc]
    · simp only [Row, hi] at hrow
      rcases hrow with ⟨hr, hβ2, hpat⟩ | ⟨hr, hpat⟩
      · obtain ⟨c₁, c₂, h1, h2, hB⟩ :=
          tr_pat_block hβ hY₀ hn₀ hC hA₂ hC₂ hdet q' hz1 hz2 hpat
        refine ⟨_, _, ⟨q', ![c₁, c₂]⟩, hq', hB, ?_⟩
        have hc0 : x.c 0 = c₁ := by
          have := tr_div_inj hβ hY0 (hX₁e.symm.trans h1)
          omega
        rw [hX₂e] at hβ2
        have hc1 : x.c 1 = 0 := by
          have := (tr_mul_div_eq hβ hX1 1 (1 + x.c 1)).mp (by rw [pow_one]; exact hβ2)
          omega
        have hc2 : c₂ = 0 := by
          have := tr_div_inj hβ hX1 (hX₂e.symm.trans h2)
          omega
        rw [tr_config_iff]
        simp [Machine.step, hq', hi, hr, hc0, hc1, hc2]
      · have hX2' := tr_zpow_div hβ0 hz2
        obtain ⟨c₁, c₂, h1, h2, hB⟩ :=
          tr_pat_block hβ hY₀ hn₀ hC hA₂ hC₂ hdet q' hz1 hX2' hpat
        refine ⟨_, _, ⟨q', ![c₁, c₂]⟩, hq', hB, ?_⟩
        have hc0 : x.c 0 = c₁ := by
          have := tr_div_inj hβ hY0 (hX₁e.symm.trans h1)
          omega
        have hcomb : X₂ / (β : ℚ) = X₁ / (β : ℚ) ^ (1 + x.c 1 + 1) := by
          rw [hX₂e, tr_div_succ β]
        have hc1 : c₂ = x.c 1 + 1 := by
          have := tr_div_inj hβ hX1 (hcomb.symm.trans h2)
          omega
        rw [tr_config_iff]
        simp [Machine.step, hq', hi, hr, hc0, hc1]

/-- `Init_q` at the initial configuration. -/
private lemma tr_init_iff (hβ : 1 < β) (hY₀ : Y₀ = (β : ℚ) ^ n₀) {X₁ X₂ : ℚ} {x : M.Config}
    (hX₁ : X₁ = Y₀ / (β : ℚ) ^ (4 + M.R + x.c 0)) (hX₂ : X₂ = X₁ / (β : ℚ) ^ (1 + x.c 1)) :
    Init β M Y₀ x.q X₁ X₂ ↔ x = M.step ⟨M.start, fun _ => 0⟩ := by
  have hβq : (1 : ℚ) < β := by exact_mod_cast hβ
  have hβ0 : (β : ℚ) ≠ 0 := by intro h0; linarith
  have hY0 : Y₀ ≠ 0 := by rw [hY₀]; exact pow_ne_zero _ hβ0
  have hX1 : X₁ ≠ 0 := by rw [hX₁]; exact div_ne_zero hY0 (pow_ne_zero _ hβ0)
  have hne := tr_start_ne M
  have e1 : (β : ℚ) ^ (4 + M.R) * X₁ = Y₀ ↔ 4 + M.R = 4 + M.R + x.c 0 := by
    rw [hX₁]; exact tr_mul_div_eq hβ hY0 _ _
  have e1' : (β : ℚ) ^ (5 + M.R) * X₁ = Y₀ ↔ 5 + M.R = 4 + M.R + x.c 0 := by
    rw [hX₁]; exact tr_mul_div_eq hβ hY0 _ _
  have e2 : (β : ℚ) * X₂ = X₁ ↔ 1 = 1 + x.c 1 := by
    rw [hX₂]
    have h := tr_mul_div_eq hβ hX1 1 (1 + x.c 1)
    rw [pow_one] at h
    exact h
  have e3 : (β : ℚ) ^ 2 * X₂ = X₁ ↔ 2 = 1 + x.c 1 := by
    rw [hX₂]; exact tr_mul_div_eq hβ hX1 _ _
  rw [tr_config_iff]
  cases hi : M.instr M.start with
  | inc i r =>
    fin_cases i
    · have hq1 : (M.step ⟨M.start, fun _ => 0⟩).q = r := by simp [Machine.step, hne, hi]
      have hc0 : (M.step ⟨M.start, fun _ => 0⟩).c 0 = 1 := by simp [Machine.step, hne, hi]
      have hc1 : (M.step ⟨M.start, fun _ => 0⟩).c 1 = 0 := by simp [Machine.step, hne, hi]
      rw [hq1, hc0, hc1]
      simp only [Init, hi]
      rw [e1', e2]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1.symm, by omega, by omega⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1.symm, by omega, by omega⟩
    · have hq1 : (M.step ⟨M.start, fun _ => 0⟩).q = r := by simp [Machine.step, hne, hi]
      have hc0 : (M.step ⟨M.start, fun _ => 0⟩).c 0 = 0 := by simp [Machine.step, hne, hi]
      have hc1 : (M.step ⟨M.start, fun _ => 0⟩).c 1 = 1 := by simp [Machine.step, hne, hi]
      rw [hq1, hc0, hc1]
      simp only [Init, hi]
      rw [e1, e3]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1.symm, by omega, by omega⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1.symm, by omega, by omega⟩
  | dec i r r' =>
    have hq1 : (M.step ⟨M.start, fun _ => 0⟩).q = r := by simp [Machine.step, hne, hi]
    have hc0 : (M.step ⟨M.start, fun _ => 0⟩).c 0 = 0 := by simp [Machine.step, hne, hi]
    have hc1 : (M.step ⟨M.start, fun _ => 0⟩).c 1 = 0 := by simp [Machine.step, hne, hi]
    rw [hq1, hc0, hc1]
    simp only [Init, hi]
    rw [e1, e2]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1.symm, by omega, by omega⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1.symm, by omega, by omega⟩

/-- Lemma 5.2. -/
theorem trans (hα : 1 < α) (hβ : 1 < β) (hY₀ : Y₀ = (β : ℚ) ^ n₀) (hn₀ : 2 + M.R ≤ n₀)
    {Y A C X₁ X₂ A₂ C₂ : ℚ} {x : M.Config} (hY : IsPow β Y)
    (h : Block α β M Y₀ Y A C X₁ X₂ x) (hA₂ : IsPow α A₂) (hC₂ : IsPow β C₂)
    (hdet : Det α β C A₂ C₂) :
    (Init β M Y₀ x.q X₁ X₂ ↔ x = M.step ⟨M.start, fun _ => 0⟩) ∧
      (Pred β M Y₀ x.q C A₂ C₂ X₁ X₂ ↔
        ∃ (X₁' X₂' : ℚ) (x' : M.Config), x'.q ≠ M.halt ∧
          Block α β M Y₀ C A₂ C₂ X₁' X₂' x' ∧ M.step x' = x) := by
  obtain ⟨hA, hC, hX₁p, hX₂p, -, hpat, hX₁e, hX₂e⟩ := h
  refine ⟨tr_init_iff hβ hY₀ hX₁e hX₂e, fun hP => ?_, ?_⟩
  · exact tr_pred_fwd hβ hY₀ hn₀ hX₁p hX₂p hX₁e hX₂e hC hA₂ hC₂ hdet hP
  · rintro ⟨X₁', X₂', x', hx', hB, hstep⟩
    obtain ⟨-, -, -, -, -, hpat', hX₁'e, hX₂'e⟩ := hB
    exact tr_pred_back hβ hY₀ hx' hpat' hX₁'e hX₂'e hstep hX₁e hX₂e

end PresburgerPowers
