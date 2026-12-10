import PresburgerPowers.Completeness.Form
import PresburgerPowers.Completeness.Constants
import PresburgerPowers.Completeness.Base
import PresburgerPowers.Completeness.Near
import PresburgerPowers.Completeness.Nest

namespace PresburgerPowers

open Real Set

lemma place_log_lower {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    (q - p) / 2 ≤ Real.log (1 + q) - Real.log (1 + p) := by
  have hq0 : (0:ℝ) < 1 + q := by linarith
  have hp0 : (0:ℝ) < 1 + p := by linarith
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 + p) / (1 + q) from div_pos hp0 hq0)
  rw [Real.log_div hp0.ne' hq0.ne'] at h1
  have h2 : (1 + p) / (1 + q) - 1 = (p - q) / (1 + q) := by
    rw [div_sub_one hq0.ne']
    ring_nf
  have h3 : (p - q) / (1 + q) ≤ -(q - p) / 2 := by
    rw [div_le_iff₀ hq0]
    nlinarith
  linarith

lemma place_window {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) {M : Machine} {d e : ℕ} (he : 1 ≤ e)
    (P : M.Config) :
    ∃ a b : ℝ, (β : ℝ) ^ (-((d + P.size : ℕ) : ℤ)) / (2 * Real.log α) ≤ b - a ∧
      ∀ t : ℝ, a < t → t < b → t + (d : ℝ) * θ α β ∈ G α β d e P := by
  have hb2 : (2 : ℝ) ≤ β := by exact_mod_cast hβ
  have ha1 : (1 : ℝ) < α := by exact_mod_cast hα
  have hla : 0 < Real.log α := Real.log_pos ha1
  obtain ⟨hpl0, hpl1⟩ := base_piLo_bounds (show 2 ≤ β by omega) (M := M) P
  set pl := piLo β P with hpl
  set lo : ℝ := (β : ℝ) ^ (-(e : ℤ)) + (β : ℝ) ^ (-(d : ℤ)) * pl with hlo
  set hi : ℝ := (β : ℝ) ^ (-(e : ℤ)) + (β : ℝ) ^ (-(d : ℤ)) * (pl + (β : ℝ) ^ (-(P.size : ℤ)))
    with hhi
  have hbe : (β : ℝ) ^ (-(e : ℤ)) ≤ 1 / 2 := by
    rw [base_zpow_neg]
    have : (2 : ℝ) ≤ (β : ℝ) ^ e := le_trans hb2 (by
      calc (β : ℝ) = (β : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (β : ℝ) ^ e := pow_le_pow_right₀ (by linarith) he)
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by linarith) this
  have hbd0 : (0 : ℝ) ≤ (β : ℝ) ^ (-(d : ℤ)) := zpow_nonneg (by linarith) _
  have hbd1 : (β : ℝ) ^ (-(d : ℤ)) ≤ 1 := by
    rw [base_zpow_neg]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hlo0 : 0 < lo := by
    have : 0 < (β : ℝ) ^ (-(e : ℤ)) := zpow_pos (by linarith) _
    have : 0 ≤ (β : ℝ) ^ (-(d : ℤ)) * pl := mul_nonneg hbd0 hpl0
    linarith
  have hhi1 : hi ≤ 3 / 4 := by
    have h8 : ((β : ℝ) ^ 3)⁻¹ ≤ 1 / 8 := by
      have : (8 : ℝ) ≤ (β : ℝ) ^ 3 := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ (β : ℝ) ^ 3 := by gcongr
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) this
    have hx : (β : ℝ) ^ (-(d : ℤ)) * (pl + (β : ℝ) ^ (-(P.size : ℤ))) ≤ 1 * (2 * ((β : ℝ) ^ 3)⁻¹) :=
      mul_le_mul hbd1 hpl1 (by nlinarith [zpow_nonneg (show (0:ℝ) ≤ β by linarith) (-(P.size : ℤ))]) zero_le_one
    rw [hhi]
    linarith
  have hbnn : (0 : ℝ) ≤ (β : ℝ) ^ (-(P.size : ℤ)) := zpow_nonneg (by linarith) _
  have hsplit : (β : ℝ) ^ (-((d + P.size : ℕ) : ℤ)) =
      (β : ℝ) ^ (-(d : ℤ)) * (β : ℝ) ^ (-(P.size : ℤ)) := by
    rw [← zpow_add₀ (ne_of_gt (show (0:ℝ) < β by linarith))]
    congr 1
    push_cast
    ring
  have hdiff : hi - lo = (β : ℝ) ^ (-(d : ℤ)) * (β : ℝ) ^ (-(P.size : ℤ)) := by
    rw [hhi, hlo]; ring
  have hlh : lo ≤ hi := by
    have : 0 ≤ (β : ℝ) ^ (-(d : ℤ)) * (β : ℝ) ^ (-(P.size : ℤ)) := mul_nonneg hbd0 hbnn
    linarith
  have hlen := place_log_lower hlo0.le hlh (by linarith)
  refine ⟨(1 - Real.logb α (1 + hi)) - (d : ℝ) * θ α β,
    (1 - Real.logb α (1 + lo)) - (d : ℝ) * θ α β, ?_, ?_⟩
  · rw [hsplit]
    have key : (β : ℝ) ^ (-(d : ℤ)) * (β : ℝ) ^ (-(P.size : ℤ)) / 2 ≤
        Real.log (1 + hi) - Real.log (1 + lo) := by linarith
    have hdiv : ((1 - Real.logb α (1 + lo)) - (d : ℝ) * θ α β) -
        ((1 - Real.logb α (1 + hi)) - (d : ℝ) * θ α β) =
        (Real.log (1 + hi) - Real.log (1 + lo)) / Real.log α := by
      simp only [Real.logb]
      ring
    rw [hdiv]
    calc (β : ℝ) ^ (-(d : ℤ)) * (β : ℝ) ^ (-(P.size : ℤ)) / (2 * Real.log α)
        = ((β : ℝ) ^ (-(d : ℤ)) * (β : ℝ) ^ (-(P.size : ℤ)) / 2) / Real.log α := by ring
      _ ≤ (Real.log (1 + hi) - Real.log (1 + lo)) / Real.log α :=
          div_le_div_of_nonneg_right key hla.le
  · intro t ht1 ht2
    have ha2 : (2 : ℝ) ≤ α := by exact_mod_cast hα
    have hL1 : (α : ℝ) ^ (Real.logb α (1 + lo)) = 1 + lo :=
      Real.rpow_logb (by linarith) (ne_of_gt ha1) (by linarith)
    have hL2 : (α : ℝ) ^ (Real.logb α (1 + hi)) = 1 + hi :=
      Real.rpow_logb (by linarith) (ne_of_gt ha1) (by linarith)
    have hx1 : 1 - (t + (d : ℝ) * θ α β) < Real.logb α (1 + hi) := by linarith
    have hx2 : Real.logb α (1 + lo) < 1 - (t + (d : ℝ) * θ α β) := by linarith
    have hp1 : 1 + lo < (α : ℝ) ^ (1 - (t + (d : ℝ) * θ α β)) := by
      rw [← hL1]
      exact Real.rpow_lt_rpow_of_exponent_lt ha1 hx2
    have hp2 : (α : ℝ) ^ (1 - (t + (d : ℝ) * θ α β)) < 1 + hi := by
      rw [← hL2]
      exact Real.rpow_lt_rpow_of_exponent_lt ha1 hx1
    simp only [G, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra h
      push Not at h
      have h1 : (α : ℝ) ^ (1 : ℝ) ≤ (α : ℝ) ^ (1 - (t + (d : ℝ) * θ α β)) :=
        Real.rpow_le_rpow_of_exponent_le ha1.le (by linarith)
      rw [Real.rpow_one] at h1
      linarith
    · by_contra h
      push Not at h
      have h1 : (α : ℝ) ^ (1 - (t + (d : ℝ) * θ α β)) ≤ (α : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ha1.le (by linarith)
      rw [Real.rpow_zero] at h1
      linarith
    · unfold ω
      linarith [hp1, hlo]
    · unfold ω
      linarith [hp2, hhi]


lemma place_ell_mono {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) {C_U : ℝ} (hC : 0 ≤ C_U)
    {N1 N2 : ℕ} (hN1 : 1 ≤ N1) (h : N1 ≤ N2) :
    ell α β C_U N1 ≤ ell α β C_U N2 := by
  have h2a := (ell_spec α β hα hβ hC N2 (by omega)).1
  have hne : ({l : ℕ | 1 ≤ l ∧ 4 * (β : ℝ) ^ (-(l : ℤ)) / Real.log α ≤ δ C_U (2 * N2)}).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have h0 : ell α β C_U N2 = 0 := by
      unfold ell
      rw [hne, Nat.sInf_empty]
    omega
  have hmem := Nat.sInf_mem hne
  have hN : (N1 : ℝ) ≤ N2 := by exact_mod_cast h
  have hN0 : (0 : ℝ) ≤ 2 * N1 := by positivity
  have hdel : δ C_U (2 * N2) ≤ δ C_U (2 * N1) := delta_anti hC hN0 (by linarith)
  unfold ell
  apply Nat.sInf_le
  exact ⟨hmem.1, hmem.2.trans hdel⟩

lemma place_kappa_anti {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) {N e : ℕ} (h : N ≤ e) :
    κ α β e ≤ κ α β N := by
  unfold κ
  have hla : 0 ≤ Real.log α := Real.log_nonneg (by exact_mod_cast hα.le)
  apply div_le_div_of_nonneg_right _ hla
  exact zpow_le_zpow_right₀ (by exact_mod_cast hβ.le) (by omega)

lemma place_size_ge {M : Machine} (P : M.Config) : 8 ≤ P.size := by
  unfold Machine.Config.size
  have := M.two_le
  omega

lemma place_inv {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β) {M : Machine}
    {μ c C_U : ℝ} {C_A : ℕ} (hm : Measure α β μ c) (hU : FormBound α β C_U)
    (hA : ConstantsHold α β M μ c C_U C_A) (hC : 0 ≤ C_U) (s : ℕ) (P : ℕ → M.Config)
    (hP : ∀ j : ℕ, 1 < j → j ≤ s →
      (P j).size ≤ (P (j - 1)).size + 1 ∧ (P (j - 1)).size ≤ (P j).size + 1) :
    ∀ k : ℕ, k ≤ s → ∃ (d : ℕ → ℕ) (a b : ℝ), d 0 = 0 ∧ (∀ j : ℕ, j < k → d j < d (j + 1)) ∧
      a < b ∧
      (k < s → η α β M C_U C_A (d k + (P (k + 1)).size) ≤ b - a ∧
        ∀ t : ℝ, ModIn t (Set.Ioo a b) → ∀ dd : ℕ, d k < dd →
          dd ≤ ell α β C_U (β ^ (C_A * (d k + (P (k + 1)).size))) → ¬ InT α β M dd t) ∧
      (∀ t : ℝ, ModIn t (Set.Ioo a b) → ∀ j : ℕ, 1 ≤ j → j ≤ k →
        ModIn (t + (d j : ℝ) * θ α β) (G α β (d j) (d j - d (j - 1)) (P j)) ∧
          ∀ dd : ℕ, d (j - 1) < dd → dd < d j → ¬ InT α β M dd t) := by
  intro k
  induction k with
  | zero =>
    intro _
    have hl1 : 1 ≤ ell α β C_U (β ^ (C_A * (0 + (P (0 + 1)).size))) :=
      (ell_spec α β hα hβ hC _ (Nat.one_le_pow _ _ (by omega))).1
    obtain ⟨a, ha⟩ := base hα hβ M hl1
    have hR : (2 : ℝ) ≤ M.R := by exact_mod_cast M.two_le
    have hl' : (1 : ℝ) ≤ (ell α β C_U (β ^ (C_A * (0 + (P (0 + 1)).size))) : ℝ) := by
      exact_mod_cast hl1
    have hε : 0 < 1 / (2 * (M.R : ℝ) * (ell α β C_U (β ^ (C_A * (0 + (P (0 + 1)).size))) : ℝ) ^ 2) := by
      apply div_pos one_pos
      nlinarith
    refine ⟨fun _ => 0, a, a + 1 / (2 * (M.R : ℝ) *
      (ell α β C_U (β ^ (C_A * (0 + (P (0 + 1)).size))) : ℝ) ^ 2), rfl, ?_, ?_, ?_, ?_⟩
    · intro j hj
      exact absurd hj (Nat.not_lt_zero _)
    · linarith
    · intro _
      constructor
      · show η α β M C_U C_A (0 + (P (0 + 1)).size) ≤ _
        rw [add_sub_cancel_left]
        exact min_le_left _ _
      · intro t ht dd hdd hdl
        exact ha t ht dd (show 0 < dd from hdd) hdl
    · intro t _ j hj1 hj0
      omega
  | succ k ih =>
    intro hk
    obtain ⟨d, a, b, hd0, hmono, hab, hcond, hchain⟩ := ih (by omega)
    have hks : k < s := by omega
    obtain ⟨hη, hI⟩ := hcond hks
    obtain ⟨e', hN1, hN2, hQ⟩ := nest hα hβ hind hm hU hA (d k) (P (k + 1)) hη hI
    have hβpos : 0 < β := by omega
    have he1 : 1 ≤ e' := by
      have := Nat.one_le_pow (C_A * (d k + (P (k + 1)).size)) β hβpos
      omega
    obtain ⟨a', b', hlen, hwin⟩ :=
      place_window hα hβ (d := d k + e') (e := e') he1 (P (k + 1))
    have hRpos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβpos
    have hla : (0 : ℝ) < Real.log α := Real.log_pos (by exact_mod_cast hα)
    have hpos : 0 < (β : ℝ) ^ (-((d k + e' + (P (k + 1)).size : ℕ) : ℤ)) / (2 * Real.log α) :=
      div_pos (zpow_pos hRpos _) (by linarith)
    have hab' : a' < b' := by linarith
    set d' : ℕ → ℕ := fun j => if j = k + 1 then d k + e' else d j with hd'def
    have hd'ne : ∀ j, j ≠ k + 1 → d' j = d j := fun j hj => if_neg hj
    have hd'k1 : d' (k + 1) = d k + e' := if_pos rfl
    have hd'k : d' k = d k := hd'ne k (by omega)
    have hd'0 : d' 0 = 0 := by rw [hd'ne 0 (by omega), hd0]
    have hGt_of : ∀ t : ℝ, ModIn t (Set.Ioo a' b') →
        ModIn (t + ((d k + e' : ℕ) : ℝ) * θ α β) (G α β (d k + e') e' (P (k + 1))) := by
      intro t ht
      unfold ModIn at ht ⊢
      obtain ⟨m, hm1, hm2⟩ := ht
      refine ⟨m, ?_⟩
      have := hwin (t + m) hm1 hm2
      convert this using 1
      ring
    refine ⟨d', a', b', hd'0, ?_, hab', ?_, ?_⟩
    · intro j hj
      by_cases hjk : j < k
      · rw [hd'ne j (by omega), hd'ne (j + 1) (by omega)]
        exact hmono j hjk
      · rw [show j = k by omega, hd'k, hd'k1]
        omega
    · intro hks2
      have hPk1 : (P (k + 1)).size ≤ (P (k + 1 + 1)).size + 1 :=
        (hP (k + 1 + 1) (by omega) (by omega)).2
      have hPk2 : (P (k + 1 + 1)).size ≤ (P (k + 1)).size + 1 :=
        (hP (k + 1 + 1) (by omega) (by omega)).1
      constructor
      · rw [hd'k1]
        have hm2 : (β : ℝ) ^ (-((d k + e' + (P (k + 1 + 1)).size + 1 : ℕ) : ℤ)) /
            (2 * Real.log α) ≤ (β : ℝ) ^ (-((d k + e' + (P (k + 1)).size : ℕ) : ℤ)) /
            (2 * Real.log α) := by
          apply div_le_div_of_nonneg_right _ (by linarith)
          apply zpow_le_zpow_right₀ (by exact_mod_cast hβ.le)
          omega
        unfold η
        exact le_trans (min_le_right _ _) (le_trans hm2 hlen)
      · intro t ht dd hdd hdl
        rw [hd'k1] at hdd hdl
        have hGt := hGt_of t ht
        have hw8 : 8 ≤ d k + (P (k + 1)).size := by
          have := place_size_ge (P (k + 1))
          omega
        have hK := hA.2 (d k + (P (k + 1)).size) hw8
        have hκle := place_kappa_anti hα hβ hN1
        have hexp : β ^ (C_A * (d k + e' + (P (k + 1 + 1)).size)) ≤
            β ^ (C_A * (d k + (P (k + 1)).size + 1 + 2 * β ^ (C_A * (d k + (P (k + 1)).size)))) :=
          Nat.pow_le_pow_right hβpos (Nat.mul_le_mul_left _ (by omega))
        have hellle := place_ell_mono hα hβ hC
          (Nat.one_le_pow _ _ hβpos) hexp
        have hdel : δ C_U ((ell α β C_U (β ^ (C_A * (d k + (P (k + 1)).size + 1 +
            2 * β ^ (C_A * (d k + (P (k + 1)).size))))) : ℝ)) ≤
            δ C_U ((ell α β C_U (β ^ (C_A * (d k + e' + (P (k + 1 + 1)).size))) : ℕ) : ℝ) :=
          delta_anti hC (Nat.cast_nonneg _) (by exact_mod_cast hellle)
        have hκ : 2 * κ α β e' <
            δ C_U (ell α β C_U (β ^ (C_A * (d k + e' + (P (k + 1 + 1)).size)))) := by
          linarith [hK.2.1, hκle, hdel]
        have hl' : 1 ≤ ell α β C_U (β ^ (C_A * (d k + e' + (P (k + 1 + 1)).size))) :=
          (ell_spec α β hα hβ hC _ (Nat.one_le_pow _ _ hβpos)).1
        have hnear := near hα hβ hU (e₀ := e') (d₀ := d k + e')
          (l := ell α β C_U (β ^ (C_A * (d k + e' + (P (k + 1 + 1)).size))))
          (P' := P (k + 1)) he1 (by omega) hl' hκ t hGt
        exact hnear dd hdd hdl
    · intro t ht j hj1 hjk
      by_cases hjk1 : j = k + 1
      · subst hjk1
        have hGt := hGt_of t ht
        have hQt := hQ t hGt
        simp only [Nat.add_sub_cancel]
        rw [hd'k1, hd'k, Nat.add_sub_cancel_left]
        exact ⟨hGt, hQt.2⟩
      · have hjk' : j ≤ k := by omega
        have hQt := hQ t (hGt_of t ht)
        have hchk := hchain t hQt.1 j hj1 hjk'
        rw [hd'ne j hjk1, hd'ne (j - 1) (by omega)]
        exact hchk


/-- Theorem 5.8: configurations `P 1, …, P s` whose sizes move by at most one per step get an
`n₀ ≥ 2 + R` and levels `0 = d 0 < d 1 < … < d s` with `n₀θ + d_j θ ∈ G_{d_j}(d_j - d_{j-1}, P_j)`
modulo `1`, and `n₀θ ∉ T_d` for every other `d < d s`. -/
theorem place {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β)
    (hB : MatveevBound α β) {M : Machine} (s : ℕ) (hs : 1 ≤ s) (P : ℕ → M.Config)
    (hP : ∀ j : ℕ, 1 < j → j ≤ s →
      (P j).size ≤ (P (j - 1)).size + 1 ∧ (P (j - 1)).size ≤ (P j).size + 1) :
    ∃ n₀ : ℕ, 2 + M.R ≤ n₀ ∧ ∃ d : ℕ → ℕ, d 0 = 0 ∧ (∀ j : ℕ, j < s → d j < d (j + 1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ s →
        ModIn (n₀ * θ α β + d j * θ α β) (G α β (d j) (d j - d (j - 1)) (P j))) ∧
      ∀ d' : ℕ, d' < d s → (∀ j : ℕ, j ≤ s → d' ≠ d j) → ¬ InT α β M d' (n₀ * θ α β) := by
  classical
  obtain ⟨μ, c, hm⟩ := measure hα hβ hind hB
  have hmu := hm
  unfold Measure at hmu
  obtain ⟨hμ, hc, -⟩ := hmu
  obtain ⟨C_U, hC1, hU⟩ := form hα hβ hind hB
  obtain ⟨C_A, hA⟩ := constants hα hβ M hμ hc hC1
  have hC : 0 ≤ C_U := by linarith
  obtain ⟨d, a, b, hd0, hmono, hab, -, hchain⟩ :=
    place_inv hα hβ hind hm hU hA hC s P hP s le_rfl
  have hε0 : 0 < min (b - a) (1 / 2) := lt_min (by linarith) (by norm_num)
  have hε1 : min (b - a) (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨m, hm0, -, hmI⟩ := hit hα hβ hind hm (a := a) hε0 hε1 ((2 + M.R : ℕ) : ℤ)
  have hmnn : 0 ≤ m := by omega
  have hcast' : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hmnn
  have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hcast'
  have htI : ModIn ((m.toNat : ℕ) * θ α β) (Set.Ioo a b) := by
    obtain ⟨k0, hk0⟩ := hmI
    refine ⟨k0, ?_⟩
    rw [hcast]
    obtain ⟨h1, h2⟩ := hk0
    exact ⟨h1, lt_of_lt_of_le h2 (by linarith [min_le_left (b - a) (1 / 2)])⟩
  refine ⟨m.toNat, by omega, d, hd0, hmono, ?_, ?_⟩
  · intro j h1 h2
    exact (hchain _ htI j h1 h2).1
  · intro dd hdd hnd
    have ex : ∃ j, dd < d j := ⟨s, hdd⟩
    have hspec := Nat.find_spec ex
    have hle : Nat.find ex ≤ s := Nat.find_min' ex hdd
    have hj1 : 1 ≤ Nat.find ex := by
      by_contra h0
      have h00 : Nat.find ex = 0 := by omega
      rw [h00, hd0] at hspec
      omega
    have hmin : ¬ dd < d (Nat.find ex - 1) := Nat.find_min ex (by omega)
    have hne : dd ≠ d (Nat.find ex - 1) := hnd (Nat.find ex - 1) (by omega)
    have hlo : d (Nat.find ex - 1) < dd := by omega
    exact (hchain _ htI (Nat.find ex) hj1 (by omega)).2 dd hlo hspec

end PresburgerPowers
