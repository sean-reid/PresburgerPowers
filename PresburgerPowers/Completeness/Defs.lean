import PresburgerPowers.Soundness.Defs

/-!
# Completeness: definitions

Sections 5 and 6 of the paper: if `M` halts from `(0, 0, 0)`, `Φ_M` holds. The circle `ℝ/ℤ` is
not a type here: a set of reals `S` is read modulo `1` through `ModIn t S`, which says that some
integer translate of `t` lies in `S`.
-/

namespace PresburgerPowers

open Real Set

variable (α β : ℕ)

/-- `θ = log_α β`. -/
noncomputable def θ : ℝ := Real.logb α β

/-- `‖t‖`, the distance from `t` to the nearest integer. -/
noncomputable def cdist (t : ℝ) : ℝ := |t - round t|

/-- `t` lies in `S` modulo `1`. -/
def ModIn (t : ℝ) (S : Set ℝ) : Prop := ∃ k : ℤ, t + k ∈ S

/-- `ω(t) = α^{1-t} - 1`. -/
noncomputable def ω (t : ℝ) : ℝ := (α : ℝ) ^ (1 - t) - 1

/-- `u_e = log_α (1 + β^{-e})`. -/
noncomputable def u (e : ℕ) : ℝ := Real.logb α (1 + (β : ℝ) ^ (-(e : ℤ)))

/-- `y_e = 1 - u_e = ω^{-1}(β^{-e})`. -/
noncomputable def y (e : ℕ) : ℝ := 1 - u α β e

/-- `κ_e = β^{1-e} / ln α`. -/
noncomputable def κ (e : ℕ) : ℝ := (β : ℝ) ^ (1 - (e : ℤ)) / Real.log α

namespace Machine

variable {M : Machine}

/-- `|P| = 6 + R + c₁ + c₂`. -/
def Config.size (P : M.Config) : ℕ := 6 + M.R + P.c 0 + P.c 1

end Machine

variable {M : Machine}

/-- The least point of `Π_P`: `β^{-3-q} + β^{-4-R-c₁} + β^{-5-R-c₁-c₂}`. `Π_P` is
`[piLo P, piLo P + β^{-|P|})`. -/
noncomputable def piLo (P : M.Config) : ℝ :=
  (β : ℝ) ^ (-((3 + P.q.val : ℕ) : ℤ)) + (β : ℝ) ^ (-((4 + M.R + P.c 0 : ℕ) : ℤ)) +
    (β : ℝ) ^ (-((5 + M.R + P.c 0 + P.c 1 : ℕ) : ℤ))

/-- The window `G_d(e, P) = ω^{-1}(β^{-e} + β^{-d} Π_P)`, as a set of reals in `(0, 1)`. -/
def G (d e : ℕ) (P : M.Config) : Set ℝ :=
  {t | 0 < t ∧ t < 1 ∧
    (β : ℝ) ^ (-(e : ℤ)) + (β : ℝ) ^ (-(d : ℤ)) * piLo β P ≤ ω α t ∧
    ω α t < (β : ℝ) ^ (-(e : ℤ)) + (β : ℝ) ^ (-(d : ℤ)) * (piLo β P + (β : ℝ) ^ (-(P.size : ℤ)))}

/-- `Tag_d`, the union of `G_d(e, P)` over `1 ≤ e ≤ d` and all configurations `P`. -/
def Tag (M : Machine) (d : ℕ) : Set ℝ :=
  {t | ∃ e : ℕ, 1 ≤ e ∧ e ≤ d ∧ ∃ P : M.Config, t ∈ G α β d e P}

/-- `t ∈ T_d = Tag_d - dθ` modulo `1`. -/
def InT (M : Machine) (d : ℕ) (t : ℝ) : Prop := ModIn (t + d * θ α β) (Tag α β M d)

/-! ## Constants -/

/-- `δ(m) = exp(-C_U (ln(m + 2))²)`. -/
noncomputable def δ (C_U : ℝ) (m : ℝ) : ℝ := Real.exp (-C_U * Real.log (m + 2) ^ 2)

/-- `L(ε) = (3/ε)^μ / c_μ + 3/ε`. -/
noncomputable def L (μ c : ℝ) (ε : ℝ) : ℝ := (3 / ε) ^ μ / c + 3 / ε

/-- `ℓ(N)`, the least `ℓ ≥ 1` with `4 β^{-ℓ} / ln α ≤ δ(2N)`. -/
noncomputable def ell (C_U : ℝ) (N : ℕ) : ℕ :=
  sInf {l : ℕ | 1 ≤ l ∧ 4 * (β : ℝ) ^ (-(l : ℤ)) / Real.log α ≤ δ C_U (2 * N)}

/-- `η = min(1 / (2 R ℓ²), β^{-w-1} / (2 ln α))` with `ℓ = ℓ(β^{C_A w})`. -/
noncomputable def η (M : Machine) (C_U : ℝ) (C_A w : ℕ) : ℝ :=
  min (1 / (2 * M.R * (ell α β C_U (β ^ (C_A * w)) : ℝ) ^ 2))
    ((β : ℝ) ^ (-((w + 1 : ℕ) : ℤ)) / (2 * Real.log α))

/-- The irrationality measure (2) of the paper: `‖mθ‖ ≥ c_μ m^{1-μ}` for `m ≥ 1`. -/
def Measure (μ c : ℝ) : Prop :=
  1 ≤ μ ∧ 0 < c ∧ ∀ m : ℕ, 1 ≤ m → c * (m : ℝ) ^ (1 - μ) ≤ cdist (m * θ α β)

/-- The two bounds of Lemma 5.2 with the constant `C_U`. -/
def FormBound (C_U : ℝ) : Prop :=
  ∀ m e : ℕ, 1 ≤ m → 1 ≤ e →
    δ C_U m ≤ cdist (m * θ α β + y α β e) ∧
      (δ C_U m ≤ cdist (m * θ α β - y α β e) ∨ ∃ j : ℤ, m * θ α β - y α β e = j)

/-- The four inequalities (3) of Lemma 5.4 for the constant `C_A`, at every `w ≥ 8`. -/
def ConstantsHold (M : Machine) (μ c C_U : ℝ) (C_A : ℕ) : Prop :=
  2 ≤ C_A ∧ ∀ w : ℕ, 8 ≤ w →
    2 * κ α β (β ^ (C_A * w)) < δ C_U (2 * (β ^ (C_A * w) : ℕ)) ∧
    2 * κ α β (β ^ (C_A * w)) <
      δ C_U (ell α β C_U (β ^ (C_A * (w + 1 + 2 * β ^ (C_A * w))))) ∧
    4 * κ α β (β ^ (C_A * w)) ≤ η α β M C_U C_A w ∧
    L μ c (η α β M C_U C_A w / 2) ≤ (β ^ (C_A * w) : ℕ)

end PresburgerPowers
