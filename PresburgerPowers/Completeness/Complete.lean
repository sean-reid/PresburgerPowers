import PresburgerPowers.Completeness.Place
import PresburgerPowers.Completeness.CorrTagged
import PresburgerPowers.Soundness.Clause

namespace PresburgerPowers

/-- One step away from the halting state changes the total size by at most one. -/
lemma cp_size_step {M : Machine} (x : M.Config) (hx : x.q ≠ M.halt) :
    (M.step x).size ≤ x.size + 1 ∧ x.size ≤ (M.step x).size + 1 := by
  unfold Machine.step
  simp only [hx, ite_false]
  cases hI : M.instr x.q with
  | inc i r =>
    fin_cases i <;> simp [Machine.Config.size] <;> omega
  | dec i r r' =>
    simp only [hI]
    split_ifs with h0 <;> fin_cases i <;>
      simp_all [Machine.Config.size] <;> omega

/-- The run of `M` from `(0, 0, 0)`. -/
def cpRun (M : Machine) : ℕ → M.Config := fun j => M.step^[j] ⟨M.start, fun _ => 0⟩

lemma cp_strict (d : ℕ → ℕ) (s : ℕ) (h : ∀ j, j < s → d j < d (j + 1)) :
    ∀ i j, i < j → j ≤ s → d i < d j := by
  intro i j
  induction j with
  | zero => intro hij; exact absurd hij (Nat.not_lt_zero _)
  | succ k ih =>
    intro hij hks
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h1 | h1
    · exact lt_trans (ih h1 (by omega)) (h k (by omega))
    · rw [h1]; exact h k (by omega)

/-- A window `G_d(e, P)` containing `{(n₀ + d)θ}` modulo `1` gives a block at `β^{n₀+d}`. -/
lemma cp_block_of_G {α β : ℕ} (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β)
    {M : Machine} {n₀ : ℕ} (hn₀ : 2 + M.R ≤ n₀) {d : ℕ} (hd : 1 ≤ d) (e : ℕ) (P : M.Config)
    (he : 1 ≤ e) (hed : e ≤ d) (hmem : ModIn (n₀ * θ α β + d * θ α β) (G α β d e P)) :
    ∃ A X₁ X₂ : ℚ, Block α β M ((β : ℚ) ^ n₀) ((β : ℚ) ^ (n₀ + d)) A
      ((β : ℚ) ^ (n₀ + d - e)) X₁ X₂ P := by
  obtain ⟨k, hk⟩ := hmem
  have hG := hk
  simp only [G, Set.mem_ofPred_eq] at hG
  have hfr : Int.fract (((n₀ + d : ℕ) : ℝ) * θ α β) = n₀ * θ α β + d * θ α β + k := by
    rw [Int.fract_eq_iff]
    refine ⟨by linarith [hG.1], by linarith [hG.2.1], -k, ?_⟩
    push_cast
    ring
  have hmem' : Int.fract (((n₀ + d : ℕ) : ℝ) * θ α β) ∈ G α β d e P := by
    rw [hfr]; exact hk
  obtain ⟨A, X₁, X₂, hB⟩ := (corr hα hβ hind hn₀ hd e P).mpr ⟨he, hed, hmem'⟩
  exact ⟨A, X₁, X₂, hB⟩

/-- Proposition 6.1: if `M` halts from `(0, 0, 0)`, `Φ_M` holds. -/
theorem phi_of_halts (α β : ℕ) (hα : 1 < α) (hβ : 1 < β) (hind : MulIndependent α β)
    (hB : MatveevBound α β) (M : Machine) (h : M.Halts) : Phi α β M := by
  have hβq : (1 : ℚ) < β := by exact_mod_cast hβ
  have hex : ∃ j, (cpRun M j).q = M.halt := h
  obtain ⟨s, hs_spec, hs_min⟩ : ∃ s, (cpRun M s).q = M.halt ∧
      ∀ j < s, (cpRun M j).q ≠ M.halt :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hne : M.start ≠ M.halt := by
    intro heq
    have h1 := congrArg Fin.val heq
    have h2 := M.two_le
    simp [Machine.start, Machine.halt] at h1
    omega
  have hs1 : 1 ≤ s := by
    by_contra hcon
    have h0 : s = 0 := by omega
    have hq : (cpRun M s).q = M.start := by rw [h0]; rfl
    exact hne (hq.symm.trans hs_spec)
  have hPstep : ∀ j, cpRun M (j + 1) = M.step (cpRun M j) :=
    fun j => Function.iterate_succ_apply' _ _ _
  have hsize : ∀ j : ℕ, 1 < j → j ≤ s →
      (cpRun M j).size ≤ (cpRun M (j - 1)).size + 1 ∧
        (cpRun M (j - 1)).size ≤ (cpRun M j).size + 1 := by
    intro j hj1 hjs
    have hq : (cpRun M (j - 1)).q ≠ M.halt := hs_min (j - 1) (by omega)
    have h1 : M.step (cpRun M (j - 1)) = cpRun M j := by
      rw [← hPstep, show j - 1 + 1 = j from by omega]
    have := cp_size_step (cpRun M (j - 1)) hq
    rw [h1] at this
    exact this
  obtain ⟨n₀, hn₀, d, hd0, hdstep, hmem, hnot⟩ :=
    place hα hβ hind hB s hs1 (cpRun M) hsize
  have hdpos : ∀ j, 1 ≤ j → j ≤ s → 0 < d j := by
    intro j h1 h2
    have := cp_strict d s hdstep 0 j (by omega) h2
    omega
  have hblock : ∀ j, 1 ≤ j → j ≤ s → ∃ A X₁ X₂ : ℚ,
      Block α β M ((β : ℚ) ^ n₀) ((β : ℚ) ^ (n₀ + d j)) A
        ((β : ℚ) ^ (n₀ + d (j - 1))) X₁ X₂ (cpRun M j) := by
    intro j hj1 hjs
    have hlt := cp_strict d s hdstep (j - 1) j (by omega) hjs
    have hmemj := hmem j hj1 hjs
    have h := cp_block_of_G hα hβ hind hn₀ (d := d j) (by have := hdpos j hj1 hjs; omega)
      (d j - d (j - 1)) (cpRun M j) (by omega) (by omega) hmemj
    have hexp : n₀ + d j - (d j - d (j - 1)) = n₀ + d (j - 1) := by omega
    rw [hexp] at h
    exact h
  have hds : 0 < d s := hdpos s hs1 le_rfl
  have hlt : (β : ℚ) ^ n₀ < (β : ℚ) ^ (n₀ + d s) := pow_lt_pow_right₀ hβq (by omega)
  refine (phi_iff_exists_phiAt α β M).mpr
    ⟨(β : ℚ) ^ n₀, (β : ℚ) ^ (n₀ + d s), ⟨n₀, rfl⟩, ⟨n₀ + d s, rfl⟩,
      (clause hα hβ rfl hn₀ (show IsPow β ((β : ℚ) ^ (n₀ + d s)) from ⟨_, rfl⟩) hlt).mpr
        ⟨?_, ?_⟩⟩
  · obtain ⟨A, X₁, X₂, hBs⟩ := hblock s hs1 le_rfl
    exact ⟨A, (β : ℚ) ^ (n₀ + d (s - 1)), X₁, X₂, cpRun M s, hs_spec, hBs⟩
  · intro Y' A C X₁ X₂ x hYp hlt' hle' hBx
    obtain ⟨k, rfl⟩ := hYp
    have hk1 : n₀ < k := (pow_lt_pow_iff_right₀ hβq).mp hlt'
    have hk2 : k ≤ n₀ + d s := (pow_le_pow_iff_right₀ hβq).mp hle'
    obtain ⟨d', rfl⟩ : ∃ d', k = n₀ + d' := ⟨k - n₀, by omega⟩
    have hd'1 : 1 ≤ d' := by omega
    have hd'le : d' ≤ d s := by omega
    have hex' : ∃ j, j ≤ s ∧ d' = d j := by
      by_contra hcon
      push Not at hcon
      rcases Nat.lt_or_ge d' (d s) with hlt2 | hge2
      · exact hnot d' hlt2 hcon ((corr_tagged hα hβ hind hn₀ hd'1).mp
          ⟨A, C, X₁, X₂, x, hBx⟩)
      · exact hcon s le_rfl (by omega)
    obtain ⟨j, hjs, hdj⟩ := hex'
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0; rw [hd0] at hdj; omega
      · exact h0
    subst hdj
    obtain ⟨A₀, X₁₀, X₂₀, hB0⟩ := hblock j hj1 hjs
    obtain ⟨-, hCe, -, -, hxe⟩ := block_unique hα hβ rfl hn₀
      (show IsPow β ((β : ℚ) ^ (n₀ + d j)) from ⟨_, rfl⟩) hBx hB0
    subst hxe
    subst hCe
    constructor
    · intro hC
      have he : n₀ + d (j - 1) = n₀ := (pow_right_inj₀ (by linarith) hβq.ne').mp hC
      have hj : j = 1 := by
        by_contra hne1
        have := hdpos (j - 1) (by omega) (by omega)
        omega
      subst hj
      rfl
    · intro hCgt
      have hj2 : 2 ≤ j := by
        by_contra hne1
        have hj : j = 1 := by omega
        subst hj
        have : n₀ + d (1 - 1) = n₀ := by simp [hd0]
        rw [this] at hCgt
        simp at hCgt
      obtain ⟨A₁, X₁₁, X₂₁, hB1⟩ := hblock (j - 1) (by omega) (by omega)
      refine ⟨A₁, (β : ℚ) ^ (n₀ + d (j - 1 - 1)), X₁₁, X₂₁, cpRun M (j - 1), ?_, hB1, ?_⟩
      · exact hs_min (j - 1) (by omega)
      · rw [← hPstep, show j - 1 + 1 = j from by omega]

end PresburgerPowers
