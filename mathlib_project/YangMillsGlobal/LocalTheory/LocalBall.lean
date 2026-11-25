module

public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.SolNorm
public import YangMillsGlobal.Frozen.Params.LambdaOf
public import YangMillsGlobal.Frozen.Params.Reg1Of
public import YangMillsGlobal.Frozen.Params.Reg2Of
public import YangMillsGlobal.Frozen.Section5.HiggsAct

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import YangMillsGlobal.Frozen.Section7.SolDifferentRegularitiesWeights
import YangMillsGlobal.LocalTheory.FixedPoint

/-!
# The fixed-point ball for the local theory

The five-component carrier, its supported ball and completeness, the abstract fixed-point and
cutoff convergence results, and the reconstruction bounds for the unknowns.

Source: `Yang-Mills_Global.tex` L10575–10588, L10609–10610, L10647–10665.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology TensorProduct

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

@[expose] section

/-- Internal (five-component carrier)
The five unknowns `(X^w_⋆, X^b_⋆, φ_{X,⋆}, Y_⋆, φ_{Y,⋆})` of L10578, as ℕ-indexed block
sequences (`N = 2^j`). Internal carrier. -/
structure LocalUnknowns (𝔤 V : Type*) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  xWhite : ℕ → ℝ → Torus2 → OneFormVal 𝔤
  xBlack : ℕ → ℝ → Torus2 → OneFormVal 𝔤
  xHiggs : ℕ → ℝ → Torus2 → V
  yConn : ℕ → ℝ → Torus2 → OneFormVal 𝔤
  yHiggs : ℕ → ℝ → Torus2 → V

end

/-- Internal (zero carrier)
The zero element of the carrier. -/
@[expose] def LocalUnknowns.zero : LocalUnknowns 𝔤 V := ⟨0, 0, 0, 0, 0⟩

/-- Internal (product distance)
The product distance of L10579–10585: the maximum of the five component distances, with
`S^{1−ϱ₁,0}` for the three paracontrolled components and `S^{1+ϱ₂,−λ}` for the two smooth ones. -/
@[expose] noncomputable def localUnknownsDist (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (u v : LocalUnknowns 𝔤 V) : ℝ≥0∞ :=
  max (max (max (max
    (solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0 (u.xWhite - v.xWhite))
    (solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0 (u.xBlack - v.xBlack)))
    (solNorm (higgsAct S) B T (1 - reg1Of ϰ) 0 (u.xHiggs - v.xHiggs)))
    (solNorm (oneFormAct S.bracket) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (u.yConn - v.yConn)))
    (solNorm (higgsAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (u.yHiggs - v.yHiggs))

/-- Internal (normalised block support)
The support and normalisation of a block sequence: the block vanishes at inadmissible scales
`2^j < N_lo`, at all times `t ≤ c/N²` (this includes `t = 0` and negative times when `c > 0`;
L10586 with `c = 1/16`) and after the horizon `t > T`. Values off `(0, T]` and at inadmissible
scales are invisible to `solNorm`; the normalisation makes `localUnknownsDist` separating. -/
@[expose] def IsLocalBlockSupported {E : Type*} [Zero E] (T c : ℝ)
    (φ : ℕ → ℝ → Torus2 → E) : Prop :=
  ∀ j t, (¬ lowDyadicScale T ≤ (2 : ℝ) ^ j ∨ t ≤ c / ((2 : ℝ) ^ j) ^ 2 ∨ T < t) → φ j t = 0

/-- Internal (fixed-point ball)
The ball 𝔹 of `local:eq-ball` (L10575–10588) of radius `R`, with the support constant `c`. -/
@[expose] def localBall (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (R : ℝ≥0∞) (c : ℝ) : Set (LocalUnknowns 𝔤 V) :=
  {u | localUnknownsDist S B T ϰ u LocalUnknowns.zero ≤ R ∧
    IsLocalBlockSupported T c u.xWhite ∧ IsLocalBlockSupported T c u.xBlack ∧
    IsLocalBlockSupported T c u.xHiggs ∧ IsLocalBlockSupported T c u.yConn ∧
    IsLocalBlockSupported T c u.yHiggs}

section ComponentNorms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤} {T α η : ℝ}

omit [FiniteDimensional ℝ 𝔤] in
private theorem localBall_solNorm_zero :
    solNorm act B T α η (0 : ℕ → ℝ → Torus2 → E) = 0 :=
  le_antisymm ((solNorm_le_iff α η _).mpr fun j _ =>
    (solBlockNorm_zero α η ((2 : ℝ) ^ j)).le) bot_le

omit [FiniteDimensional ℝ 𝔤] in
private theorem localBall_solNorm_sub_comm (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η : ℝ) (φ ψ : ℕ → ℝ → Torus2 → E) :
    solNorm act B T α η (φ - ψ) = solNorm act B T α η (ψ - φ) := by
  unfold solNorm
  refine iSup_congr fun j => iSup_congr fun _ => ?_
  simpa only [Pi.sub_apply, neg_sub] using
    (solBlockNorm_neg (act := act) (B := B) (T := T) α η ((2 : ℝ) ^ j) (ψ j - φ j))

omit [FiniteDimensional ℝ 𝔤] in
private theorem localBall_solNorm_sub_le_add {φ ψ χ : ℕ → ℝ → Torus2 → E}
    {A D : ℝ≥0∞} (h₁ : solNorm act B T α η (φ - ψ) ≤ A)
    (h₂ : solNorm act B T α η (ψ - χ) ≤ D) :
    solNorm act B T α η (φ - χ) ≤ A + D := by
  simpa only [sub_add_sub_cancel] using
    (solNorm_add_le α η (φ - ψ) (ψ - χ)).trans (add_le_add h₁ h₂)

end ComponentNorms

private theorem localBall_dist_le_iff (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (u v : LocalUnknowns 𝔤 V) (R : ℝ≥0∞) :
    localUnknownsDist S B T ϰ u v ≤ R ↔
      solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0 (u.xWhite - v.xWhite) ≤ R ∧
      solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0 (u.xBlack - v.xBlack) ≤ R ∧
      solNorm (higgsAct S) B T (1 - reg1Of ϰ) 0 (u.xHiggs - v.xHiggs) ≤ R ∧
      solNorm (oneFormAct S.bracket) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (u.yConn - v.yConn) ≤ R ∧
      solNorm (higgsAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (u.yHiggs - v.yHiggs) ≤ R := by
  simp only [localUnknownsDist, max_le_iff, and_assoc]

private theorem localBall_dist_self (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (u : LocalUnknowns 𝔤 V) :
    localUnknownsDist S B T ϰ u u = 0 := by
  simp only [localUnknownsDist, sub_self, localBall_solNorm_zero, max_self]

private theorem localBall_component_bounds (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T ϰ c : ℝ} {R : ℝ≥0∞} {u : LocalUnknowns 𝔤 V}
    (hu : u ∈ localBall S B T ϰ R c) :
    solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0 u.xWhite ≤ R ∧
    solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0 u.xBlack ≤ R ∧
    solNorm (higgsAct S) B T (1 - reg1Of ϰ) 0 u.xHiggs ≤ R ∧
    solNorm (oneFormAct S.bracket) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) u.yConn ≤ R ∧
    solNorm (higgsAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) u.yHiggs ≤ R := by
  simpa only [LocalUnknowns.zero, sub_zero] using
    (localBall_dist_le_iff S B T ϰ u LocalUnknowns.zero R).mp hu.1

/-- Internal (C1a)
C1a: symmetry of the product distance. -/
theorem localUnknownsDist_comm (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T ϰ : ℝ) (u v : LocalUnknowns 𝔤 V) :
    localUnknownsDist S B T ϰ u v = localUnknownsDist S B T ϰ v u := by
  unfold localUnknownsDist
  rw [localBall_solNorm_sub_comm (oneFormAct S.bracket) B T _ _ u.xWhite v.xWhite,
    localBall_solNorm_sub_comm (oneFormAct S.bracket) B T _ _ u.xBlack v.xBlack,
    localBall_solNorm_sub_comm (higgsAct S) B T _ _ u.xHiggs v.xHiggs,
    localBall_solNorm_sub_comm (oneFormAct S.bracket) B T _ _ u.yConn v.yConn,
    localBall_solNorm_sub_comm (higgsAct S) B T _ _ u.yHiggs v.yHiggs]

/-- Internal (C1b)
C1b: the triangle inequality of the product distance. -/
theorem localUnknownsDist_triangle (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T ϰ : ℝ) (u v w : LocalUnknowns 𝔤 V) :
    localUnknownsDist S B T ϰ u w ≤
      localUnknownsDist S B T ϰ u v + localUnknownsDist S B T ϰ v w := by
  have huv := (localBall_dist_le_iff S B T ϰ u v _).mp le_rfl
  have hvw := (localBall_dist_le_iff S B T ϰ v w _).mp le_rfl
  exact (localBall_dist_le_iff S B T ϰ u w _).mpr
    ⟨localBall_solNorm_sub_le_add huv.1 hvw.1,
      localBall_solNorm_sub_le_add huv.2.1 hvw.2.1,
      localBall_solNorm_sub_le_add huv.2.2.1 hvw.2.2.1,
      localBall_solNorm_sub_le_add huv.2.2.2.1 hvw.2.2.2.1,
      localBall_solNorm_sub_le_add huv.2.2.2.2 hvw.2.2.2.2⟩

/-- Internal (C1c)
C1c: the distance is at most `2R` on the ball, hence finite for a finite radius. -/
theorem localUnknownsDist_le_two_mul_of_mem_localBall (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T ϰ c : ℝ} {R : ℝ≥0∞} {u v : LocalUnknowns 𝔤 V}
    (hu : u ∈ localBall S B T ϰ R c) (hv : v ∈ localBall S B T ϰ R c) :
    localUnknownsDist S B T ϰ u v ≤ 2 * R := by
  rw [two_mul]
  calc
    localUnknownsDist S B T ϰ u v ≤
        localUnknownsDist S B T ϰ u LocalUnknowns.zero +
          localUnknownsDist S B T ϰ LocalUnknowns.zero v :=
      localUnknownsDist_triangle S B T ϰ u LocalUnknowns.zero v
    _ ≤ R + R := add_le_add hu.1
      ((localUnknownsDist_comm S B T ϰ LocalUnknowns.zero v).trans_le hv.1)

private theorem localBall_dist_ne_top (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T ϰ c : ℝ} {R : ℝ≥0} {u v : LocalUnknowns 𝔤 V}
    (hu : u ∈ localBall S B T ϰ R c) (hv : v ∈ localBall S B T ϰ R c) :
    localUnknownsDist S B T ϰ u v ≠ ⊤ :=
  ((localUnknownsDist_le_two_mul_of_mem_localBall S B hu hv).trans_lt
    (ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top)).ne

omit [FiniteDimensional ℝ 𝔤] in
private theorem localBall_component_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤} {T α η c : ℝ}
    {φ ψ : ℕ → ℝ → Torus2 → E} (hc : 0 < c)
    (hφ : IsLocalBlockSupported T c φ) (hψ : IsLocalBlockSupported T c ψ)
    (h : solNorm act B T α η (φ - ψ) = 0) : φ = ψ := by
  funext j t
  by_cases ht : lowDyadicScale T ≤ (2 : ℝ) ^ j ∧ t ∈ Ioc (0 : ℝ) T
  · exact sub_eq_zero.mp (eq_zero_of_solNorm_eq_zero h ht.1 t ht.2)
  · have hout : ¬ lowDyadicScale T ≤ (2 : ℝ) ^ j ∨
        t ≤ c / ((2 : ℝ) ^ j) ^ 2 ∨ T < t := by
      by_cases hj : lowDyadicScale T ≤ (2 : ℝ) ^ j
      · by_cases h₀ : 0 < t
        · exact Or.inr (Or.inr (lt_of_not_ge fun hT => ht ⟨hj, h₀, hT⟩))
        · exact Or.inr (Or.inl ((le_of_not_gt h₀).trans (by positivity)))
      · exact Or.inl hj
    rw [hφ j t hout, hψ j t hout]

/-- Internal (C2)
C2: separation on the normalised carrier: distance zero means equality. -/
theorem eq_of_localUnknownsDist_eq_zero (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T ϰ c : ℝ} (hc : 0 < c) {R R' : ℝ≥0∞}
    {u v : LocalUnknowns 𝔤 V} (hu : u ∈ localBall S B T ϰ R c)
    (hv : v ∈ localBall S B T ϰ R' c) (h : localUnknownsDist S B T ϰ u v = 0) : u = v := by
  obtain ⟨hw, hb, hx, hy, hh⟩ := (localBall_dist_le_iff S B T ϰ u v 0).mp h.le
  obtain ⟨_, huw, hub, hux, huy, huh⟩ := hu
  obtain ⟨_, hvw, hvb, hvx, hvy, hvh⟩ := hv
  have ew := localBall_component_eq hc huw hvw (le_antisymm hw bot_le)
  have eb := localBall_component_eq hc hub hvb (le_antisymm hb bot_le)
  have ex := localBall_component_eq hc hux hvx (le_antisymm hx bot_le)
  have ey := localBall_component_eq hc huy hvy (le_antisymm hy bot_le)
  have eh := localBall_component_eq hc huh hvh (le_antisymm hh bot_le)
  cases u
  cases v
  simp only [LocalUnknowns.mk.injEq]
  exact ⟨ew, eb, ex, ey, eh⟩

private theorem localBall_exists_component_limits {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B : ℝ → Torus2 → OneFormVal 𝔤} {T c : ℝ}
    (α η : ι → ℝ) {R : ℝ≥0}
    (hB : ∀ t ∈ Ioc (0 : ℝ) T, ∃ C : ℝ, ∀ y : Torus2, ‖B t y‖ ≤ C)
    {u : ℕ → ι → ℕ → ℝ → Torus2 → E}
    (hR : ∀ k i, solNorm act B T (α i) (η i) (u k i) ≤ R)
    (hsupp : ∀ k i, IsLocalBlockSupported T c (u k i))
    (hcau : Tendsto (fun p : ℕ × ℕ =>
      ⨆ i, solNorm act B T (α i) (η i) (u p.1 i - u p.2 i)) (atTop ×ˢ atTop) (𝓝 0)) :
    ∃ v : ι → ℕ → ℝ → Torus2 → E,
      (∀ i, solNorm act B T (α i) (η i) (v i) ≤ R) ∧
      (∀ i, IsLocalBlockSupported T c (v i)) ∧
      Tendsto (fun k => ⨆ i, solNorm act B T (α i) (η i) (u k i - v i)) atTop (𝓝 0) := by
  classical
  obtain ⟨w, hw, hsw, hlw⟩ := exists_tendsto_of_cauchy_solNormBall
    (fun _ => act) α η hB hR (fun k i j t _ ht => hsupp k i j t (Or.inr (Or.inl ht))) hcau
  -- Normalising the limit leaves every admissible block unchanged on the positive slab.
  let v (i : ι) (j : ℕ) (t : ℝ) : Torus2 → E :=
    if ¬ lowDyadicScale T ≤ (2 : ℝ) ^ j ∨ t ≤ c / ((2 : ℝ) ^ j) ^ 2 ∨ T < t then 0 else w i j t
  have hagree (i : ι) (j : ℕ) (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j)
      (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) : v i j t = w i j t := by
    by_cases htc : t ≤ c / ((2 : ℝ) ^ j) ^ 2
    · rw [show v i j t = 0 from ite_eq_left (Or.inr (Or.inl htc)), hsw i j t ht htc]
    · exact ite_eq_right (fun h => h.elim (fun h' => h' hj)
        (fun h' => h'.elim htc (not_lt.mpr ht.2)))
  have hnorm (i : ι) : solNorm act B T (α i) (η i) (v i) = solNorm act B T (α i) (η i) (w i) := by
    unfold solNorm
    exact iSup_congr fun j => iSup_congr fun hj =>
      solBlockNorm_congr_Ioc _ _ _ (hagree i j hj)
  have hdist (k : ℕ) (i : ι) :
      solNorm act B T (α i) (η i) (u k i - v i) = solNorm act B T (α i) (η i) (u k i - w i) := by
    unfold solNorm
    refine iSup_congr fun j => iSup_congr fun hj => solBlockNorm_congr_Ioc _ _ _ fun t ht => ?_
    simp only [Pi.sub_apply, hagree i j hj t ht]
  refine ⟨v, fun i => (hnorm i).trans_le (hw i), fun i j t ht => ite_eq_left ht, ?_⟩
  simp only [hdist]
  exact hlw

/-- Internal (C3)
C3: completeness of the ball (L10575–10588; the `hcomplete` input of
`exists_fixedPoint_of_contraction`). Bounded background on each positive time slice, as in
`exists_tendsto_of_cauchy_solNormBall`. -/
theorem exists_tendsto_of_cauchy_localBall (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T ϰ c : ℝ} {R : ℝ≥0}
    (hB : ∀ t ∈ Ioc (0 : ℝ) T, ∃ C : ℝ, ∀ y : Torus2, ‖B t y‖ ≤ C)
    (u : ℕ → LocalUnknowns 𝔤 V) (hu : ∀ k, u k ∈ localBall S B T ϰ R c)
    (hcau : Tendsto (fun p : ℕ × ℕ => localUnknownsDist S B T ϰ (u p.1) (u p.2))
      (atTop ×ˢ atTop) (𝓝 0)) :
    ∃ v ∈ localBall S B T ϰ R c,
      Tendsto (fun k => localUnknownsDist S B T ϰ (u k) v) atTop (𝓝 0) := by
  let conn (u : LocalUnknowns 𝔤 V) : Fin 3 → ℕ → ℝ → Torus2 → OneFormVal 𝔤 :=
    ![u.xWhite, u.xBlack, u.yConn]
  let higgs (u : LocalUnknowns 𝔤 V) : Fin 2 → ℕ → ℝ → Torus2 → V :=
    ![u.xHiggs, u.yHiggs]
  let αc : Fin 3 → ℝ := ![1 - reg1Of ϰ, 1 - reg1Of ϰ, 1 + reg2Of ϰ]
  let ηc : Fin 3 → ℝ := ![0, 0, -lambdaOf ϰ]
  let αh : Fin 2 → ℝ := ![1 - reg1Of ϰ, 1 + reg2Of ϰ]
  let ηh : Fin 2 → ℝ := ![0, -lambdaOf ϰ]
  have hrc (k : ℕ) (i : Fin 3) :
      solNorm (oneFormAct S.bracket) B T (αc i) (ηc i) (conn (u k) i) ≤ R := by
    obtain ⟨hw, hb, _, hy, _⟩ := localBall_component_bounds S (hu k)
    fin_cases i
    · exact hw
    · exact hb
    · exact hy
  have hrh (k : ℕ) (i : Fin 2) :
      solNorm (higgsAct S) B T (αh i) (ηh i) (higgs (u k) i) ≤ R := by
    obtain ⟨_, _, hx, _, hh⟩ := localBall_component_bounds S (hu k)
    fin_cases i
    · exact hx
    · exact hh
  have hsc (k : ℕ) (i : Fin 3) : IsLocalBlockSupported T c (conn (u k) i) := by
    obtain ⟨_, hw, hb, _, hy, _⟩ := hu k
    fin_cases i
    · exact hw
    · exact hb
    · exact hy
  have hsh (k : ℕ) (i : Fin 2) : IsLocalBlockSupported T c (higgs (u k) i) := by
    obtain ⟨_, _, _, hx, _, hh⟩ := hu k
    fin_cases i
    · exact hx
    · exact hh
  have hcc : Tendsto (fun p : ℕ × ℕ =>
      ⨆ i, solNorm (oneFormAct S.bracket) B T (αc i) (ηc i)
        (conn (u p.1) i - conn (u p.2) i)) (atTop ×ˢ atTop) (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hcau ε hε] with p hp
    obtain ⟨hw, hb, _, hy, _⟩ := (localBall_dist_le_iff S B T ϰ (u p.1) (u p.2) ε).mp hp
    refine iSup_le fun i => ?_
    fin_cases i
    · exact hw
    · exact hb
    · exact hy
  have hch : Tendsto (fun p : ℕ × ℕ =>
      ⨆ i, solNorm (higgsAct S) B T (αh i) (ηh i)
        (higgs (u p.1) i - higgs (u p.2) i)) (atTop ×ˢ atTop) (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hcau ε hε] with p hp
    obtain ⟨_, _, hx, _, hh⟩ := (localBall_dist_le_iff S B T ϰ (u p.1) (u p.2) ε).mp hp
    refine iSup_le fun i => ?_
    fin_cases i
    · exact hx
    · exact hh
  obtain ⟨vc, hvc, hsvc, hlc⟩ :=
    localBall_exists_component_limits (oneFormAct S.bracket) αc ηc hB hrc hsc hcc
  obtain ⟨vh, hvh, hsvh, hlh⟩ :=
    localBall_exists_component_limits (higgsAct S) αh ηh hB hrh hsh hch
  let v : LocalUnknowns 𝔤 V := ⟨vc 0, vc 1, vh 0, vc 2, vh 1⟩
  refine ⟨v, ⟨?_, hsvc 0, hsvc 1, hsvh 0, hsvc 2, hsvh 1⟩, ?_⟩
  · apply (localBall_dist_le_iff S B T ϰ v LocalUnknowns.zero _).mpr
    simp only [LocalUnknowns.zero, sub_zero]
    exact ⟨hvc 0, hvc 1, hvh 0, hvc 2, hvh 1⟩
  · refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hlc ε hε,
      ENNReal.tendsto_nhds_zero.mp hlh ε hε] with k hk hl
    exact (localBall_dist_le_iff S B T ϰ (u k) v ε).mpr
      ⟨(le_iSup _ (0 : Fin 3)).trans hk, (le_iSup _ (1 : Fin 3)).trans hk,
        (le_iSup _ (0 : Fin 2)).trans hl, (le_iSup _ (2 : Fin 3)).trans hk,
        (le_iSup _ (1 : Fin 2)).trans hl⟩

/-- Internal (C4)
C4: the Banach fixed point on the ball, with genuine uniqueness (L10609–10610). Abstract:
the self-map and contraction properties of `Γ` are the hypotheses of the fixed-point theorem. -/
theorem existsUnique_fixedPoint_localBall (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T ϰ c : ℝ} (hc : 0 < c) {R : ℝ≥0}
    (hB : ∀ t ∈ Ioc (0 : ℝ) T, ∃ C : ℝ, ∀ y : Torus2, ‖B t y‖ ≤ C)
    (Γ : LocalUnknowns 𝔤 V → LocalUnknowns 𝔤 V)
    (hΓ : ∀ u ∈ localBall S B T ϰ R c, Γ u ∈ localBall S B T ϰ R c) {q : ℝ≥0} (hq : q < 1)
    (hcontr : ∀ u ∈ localBall S B T ϰ R c, ∀ v ∈ localBall S B T ϰ R c,
      localUnknownsDist S B T ϰ (Γ u) (Γ v) ≤ q * localUnknownsDist S B T ϰ u v) :
    ∃ u ∈ localBall S B T ϰ R c, Γ u = u ∧ ∀ v ∈ localBall S B T ϰ R c, Γ v = v → v = u := by
  have hzero : LocalUnknowns.zero ∈ localBall S B T ϰ R c :=
    ⟨(localBall_dist_self S B T ϰ _).trans_le bot_le,
      fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨u, hu, hfix, huniq⟩ := exists_fixedPoint_of_contraction
    (localUnknownsDist S B T ϰ) ⟨LocalUnknowns.zero, hzero⟩
    (localUnknownsDist_comm S B T ϰ) (localUnknownsDist_triangle S B T ϰ)
    (fun _ hu _ hv => localBall_dist_ne_top S hu hv)
    (exists_tendsto_of_cauchy_localBall S hB) Γ hΓ hq hcontr
  refine ⟨u, hu, eq_of_localUnknownsDist_eq_zero S B hc (hΓ u hu) hu hfix, ?_⟩
  intro v hv hvfix
  have hd := huniq v hv (by rw [hvfix, localBall_dist_self])
  exact (eq_of_localUnknownsDist_eq_zero S B hc hu hv hd).symm

/-- Internal (C5)
C5: the cutoff fixed points form a Cauchy family once the two-cutoff defects are uniformly
small on the common ball (L10609–10610, L10696). Abstract, from
`tendsto_fixedPoints_dist_zero_of_uniform_defect`. -/
theorem tendsto_localUnknownsDist_fixedPoints_of_uniform_defect (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T ϰ c : ℝ} {R : ℝ≥0}
    (Γ : ℕ → LocalUnknowns 𝔤 V → LocalUnknowns 𝔤 V) (u : ℕ → LocalUnknowns 𝔤 V)
    (hu : ∀ k, u k ∈ localBall S B T ϰ R c) (hfix : ∀ k, Γ k (u k) = u k)
    {q : ℝ≥0} (hq : q < 1)
    (hcontr : ∀ k, ∀ v ∈ localBall S B T ϰ R c, ∀ w ∈ localBall S B T ϰ R c,
      localUnknownsDist S B T ϰ (Γ k v) (Γ k w) ≤ q * localUnknownsDist S B T ϰ v w)
    (defect : ℕ × ℕ → ℝ≥0∞)
    (hdefect : ∀ p : ℕ × ℕ, ∀ v ∈ localBall S B T ϰ R c,
      localUnknownsDist S B T ϰ (Γ p.1 v) (Γ p.2 v) ≤ defect p)
    (hlim : Tendsto defect (atTop ×ˢ atTop) (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => localUnknownsDist S B T ϰ (u p.1) (u p.2))
      (atTop ×ˢ atTop) (𝓝 0) := by
  exact tendsto_fixedPoints_dist_zero_of_uniform_defect (localUnknownsDist S B T ϰ)
    (localUnknownsDist_comm S B T ϰ) (localUnknownsDist_triangle S B T ϰ)
    (fun _ hu _ hv => localBall_dist_ne_top S hu hv)
    Γ u hu (fun k => by rw [hfix k, localBall_dist_self]) hq hcontr defect hdefect hlim

/-- Internal (C6)
C6: the ball bound passes to a limit in the product distance (L10665, "taking the limit
`ε → 0`", for the five components). -/
theorem localUnknownsDist_zero_le_of_tendsto (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T ϰ : ℝ} {R : ℝ≥0∞}
    {u : ℕ → LocalUnknowns 𝔤 V} {v : LocalUnknowns 𝔤 V}
    (hR : ∀ᶠ k in atTop, localUnknownsDist S B T ϰ (u k) LocalUnknowns.zero ≤ R)
    (hlim : Tendsto (fun k => localUnknownsDist S B T ϰ (u k) v) atTop (𝓝 0)) :
    localUnknownsDist S B T ϰ v LocalUnknowns.zero ≤ R := by
  have hdist : Tendsto (fun k => localUnknownsDist S B T ϰ v (u k)) atTop (𝓝 0) := by
    simpa only [localUnknownsDist_comm S B T ϰ v] using hlim
  have hsum := hdist.add (tendsto_const_nhds (x := R))
  rw [zero_add] at hsum
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hsum
  filter_upwards [hR] with k hk
  exact (localUnknownsDist_triangle S B T ϰ v (u k) LocalUnknowns.zero).trans
    (add_le_add le_rfl hk)

private theorem localBall_eventually_kappa_lt_one : ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), 0 < ϰ ∧ ϰ < 1 := by
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with ϰ h₀ h₁
  exact ⟨h₀, h₁⟩

section Reconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [FiniteDimensional ℝ 𝔤] in
private theorem localBall_solNorm_mono_regularities (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T η : ℝ) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    (φ : ℕ → ℝ → Torus2 → E) :
    solNorm act B T α₁ η φ ≤ solNorm act B T α₂ η φ := by
  refine (solNorm_le_iff α₁ η φ).mpr fun j hj => ?_
  exact (solBlockNorm_mono_alpha η ((2 : ℝ) ^ j) (φ j) hα
    (one_le_pow₀ (by norm_num))).trans ((solNorm_le_iff α₂ η φ).mp le_rfl j hj)

private theorem localBall_exists_smooth_norm_bound {lam reg c : ℝ}
    (hlam : 0 ≤ lam) (hreg : 0 ≤ reg) (hc : 0 < c) :
    ∃ C : ℝ, ∀ (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤) (T : ℝ)
      (φ : ℕ → ℝ → Torus2 → E), 0 < T → T ≤ 1 / 128 → IsLocalBlockSupported T c φ →
      solNorm act B T (1 - lam) 0 φ ≤ ENNReal.ofReal C * solNorm act B T (1 + reg) (-lam) φ := by
  obtain ⟨C, hC⟩ := Section7Draft.sol_different_regularities_weights (𝔤 := 𝔤) (E := E)
    (α₁ := 1 - lam) (α₂ := 1 + reg) (η₁ := 0) (η₂ := -lam)
    le_rfl (neg_nonpos.mpr hlam) (by linarith) (neg_nonpos.mpr hlam) hc
  refine ⟨C, fun act B T φ hT hT' hφ => (solNorm_le_iff (1 - lam) 0 φ).mpr fun j hj => ?_⟩
  have hpow : ENNReal.ofReal (T ^ ((1 + reg + -lam - (1 - lam + 0)) / 2)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_one hT.le (hT'.trans (by norm_num)) (by linarith))
  have hblock := hC act B T j (φ j) hT hT' hj
    (fun t _ ht => hφ j t (Or.inr (Or.inl ht.le)))
  calc
    solBlockNorm act B T (1 - lam) 0 ((2 : ℝ) ^ j) (φ j) ≤ _ := hblock
    _ ≤ ENNReal.ofReal C * solBlockNorm act B T (1 + reg) (-lam) ((2 : ℝ) ^ j) (φ j) := by
      exact mul_le_mul_left (mul_le_of_le_one_right' hpow) _
    _ ≤ _ := mul_le_mul_right ((solNorm_le_iff (1 + reg) (-lam) φ).mp le_rfl j hj) _

end Reconstruction

/-- Internal (C7a)
C7a (reviewer addition; L10652–10657, the step before the uniform bound): on the ball, the
unknowns' contribution to `𝓡 = (R, φ_R)` is bounded in `S^{1−λ,0}`:
`‖X^w + X^b + Y‖_{S^{1−λ,0}} + ‖φ_X + φ_Y‖_{S^{1−λ,0}} ≲ R`. The `𝒳` components use
`ϱ₁ ≤ λ` and `N ≥ N_lo ≥ 1`; the `𝒴` components use the support `t > c N^{−2}`
(`local:lem-sol-different-regularities-weights`), hence `c > 0`. A consumer adds the stochastic
blocks of `𝓡` by `solNorm_add_le` and then applies `iSup_enorm_tsum_le_rpow_mul_solNorm` once to
the whole family (C7 is that composition for the unknowns alone). -/
theorem solNorm_reconstruction_le_of_mem_localBall :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
      ∀ (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) (T : ℝ) (R : ℝ≥0∞)
        (u : LocalUnknowns 𝔤 V), 0 < T → T ≤ 1 / 128 → u ∈ localBall S B T ϰ R c →
        solNorm (oneFormAct S.bracket) B T (1 - lambdaOf ϰ) 0
            (u.xWhite + u.xBlack + u.yConn) ≤ ENNReal.ofReal C * R ∧
        solNorm (higgsAct S) B T (1 - lambdaOf ϰ) 0 (u.xHiggs + u.yHiggs) ≤
          ENNReal.ofReal C * R := by
  filter_upwards [localBall_eventually_kappa_lt_one] with ϰ hϰ
  intro c hc
  have hlam : 0 ≤ lambdaOf ϰ := pow_nonneg hϰ.1.le _
  have hreg : 0 ≤ reg2Of ϰ := pow_nonneg hϰ.1.le _
  have hreglam : reg1Of ϰ ≤ lambdaOf ϰ :=
    pow_le_pow_of_le_one hϰ.1.le hϰ.2.le (by decide)
  obtain ⟨Cc, hCc⟩ := localBall_exists_smooth_norm_bound (𝔤 := 𝔤) (E := OneFormVal 𝔤) hlam hreg hc
  obtain ⟨Ch, hCh⟩ := localBall_exists_smooth_norm_bound (𝔤 := 𝔤) (E := V) hlam hreg hc
  let D := max 0 (max Cc Ch)
  have hD : 0 ≤ D := le_max_left _ _
  refine ⟨2 + D, by linarith, ?_⟩
  intro S B T R u hT hT' hu
  obtain ⟨hw, hb, hx, hy, hh⟩ := localBall_component_bounds S hu
  obtain ⟨_, _, _, _, hys, hhs⟩ := hu
  have hα : 1 - lambdaOf ϰ ≤ 1 - reg1Of ϰ := sub_le_sub_left hreglam 1
  have hw' :=
    (localBall_solNorm_mono_regularities (oneFormAct S.bracket) B T 0 hα u.xWhite).trans hw
  have hb' :=
    (localBall_solNorm_mono_regularities (oneFormAct S.bracket) B T 0 hα u.xBlack).trans hb
  have hx' := (localBall_solNorm_mono_regularities (higgsAct S) B T 0 hα u.xHiggs).trans hx
  have hy' : solNorm (oneFormAct S.bracket) B T (1 - lambdaOf ϰ) 0 u.yConn ≤ ENNReal.ofReal D * R :=
    (hCc _ B T _ hT hT' hys).trans <|
      mul_le_mul' (ENNReal.ofReal_le_ofReal ((le_max_left Cc Ch).trans (le_max_right 0 _))) hy
  have hh' : solNorm (higgsAct S) B T (1 - lambdaOf ϰ) 0 u.yHiggs ≤ ENNReal.ofReal D * R :=
    (hCh _ B T _ hT hT' hhs).trans <|
      mul_le_mul' (ENNReal.ofReal_le_ofReal ((le_max_right Cc Ch).trans (le_max_right 0 _))) hh
  have htwo : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  rw [ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2) hD, htwo, add_mul, two_mul]
  constructor
  · exact (solNorm_add_le _ 0 _ _).trans (add_le_add
      ((solNorm_add_le _ 0 _ _).trans (add_le_add hw' hb')) hy')
  · exact (solNorm_add_le _ 0 _ _).trans (add_le_add
      (hx'.trans (le_add_of_nonneg_right bot_le)) hh')

/-- Internal (C7)
C7: the uniform reconstruction of the unknowns' contribution to `R` and `φ_R`
(L10659–10664): on the ball, `sup_{(0,T]×𝕋²} ‖Σ_{N ≥ N_lo} (X^w + X^b + Y)_N‖ ≲ T^{(1−λ)/2} R`
and the same for `φ_X + φ_Y`. Uses `local:lem-sol-different-regularities-weights` for the
`S^{1+ϱ₂,−λ}` components, hence the support constant `c > 0`. -/
theorem iSup_enorm_reconstruction_le_of_mem_localBall :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
      ∀ (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) (T : ℝ) (R : ℝ≥0∞)
        (u : LocalUnknowns 𝔤 V), 0 < T → T ≤ 1 / 128 → u ∈ localBall S B T ϰ R c →
        (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
            ‖∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j},
              (u.xWhite j t x + u.xBlack j t x + u.yConn j t x)‖ₑ) ≤
          ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambdaOf ϰ) / 2)) * R ∧
        (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
            ‖∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j},
              (u.xHiggs j t x + u.yHiggs j t x)‖ₑ) ≤
          ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambdaOf ϰ) / 2)) * R := by
  filter_upwards [localBall_eventually_kappa_lt_one,
    solNorm_reconstruction_le_of_mem_localBall (n := n) (𝔤 := 𝔤) (V := V)] with ϰ hϰ hnorm
  intro c hc
  have hlam : lambdaOf ϰ < 1 := pow_lt_one₀ hϰ.1.le hϰ.2 (by decide)
  obtain ⟨C, hC, hbound⟩ := hnorm c hc
  obtain ⟨Cc, hCc⟩ := iSup_enorm_tsum_le_rpow_mul_solNorm (𝔤 := 𝔤) (E := OneFormVal 𝔤) hlam
  obtain ⟨Ch, hCh⟩ := iSup_enorm_tsum_le_rpow_mul_solNorm (𝔤 := 𝔤) (E := V) hlam
  let K := max 1 (max Cc Ch)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨K * C, mul_pos hK hC, ?_⟩
  intro S B T R u hT hT' hu
  obtain ⟨hconn, hhiggs⟩ := hbound S B T R u hT hT' hu
  let τ := ENNReal.ofReal (T ^ ((1 - lambdaOf ϰ) / 2))
  have hfinish {D : ℝ} (hD : D ≤ K) {L N : ℝ≥0∞}
      (hL : L ≤ ENNReal.ofReal D * τ * N) (hN : N ≤ ENNReal.ofReal C * R) :
      L ≤ ENNReal.ofReal (K * C) * τ * R := by
    calc
      L ≤ ENNReal.ofReal D * τ * N := hL
      _ ≤ (ENNReal.ofReal K * τ) * (ENNReal.ofReal C * R) :=
        mul_le_mul' (mul_le_mul_left (ENNReal.ofReal_le_ofReal hD) τ) hN
      _ = _ := by rw [ENNReal.ofReal_mul hK.le]; ac_rfl
  exact ⟨hfinish ((le_max_left Cc Ch).trans (le_max_right 1 _))
      (hCc (oneFormAct S.bracket) B T (u.xWhite + u.xBlack + u.yConn) hT hT') hconn,
    hfinish ((le_max_right Cc Ch).trans (le_max_right 1 _))
      (hCh (higgsAct S) B T (u.xHiggs + u.yHiggs) hT hT') hhiggs⟩

end YangMillsGlobal.Proofs
