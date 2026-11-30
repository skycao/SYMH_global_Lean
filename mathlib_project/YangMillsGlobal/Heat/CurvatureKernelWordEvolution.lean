/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.IteratedCovariantKernelGradients
public import YangMillsGlobal.Heat.HigherCovariantCommutation
public import YangMillsGlobal.Heat.CurvatureKernelBounds
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Heat.CovLapCurv
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import YangMillsGlobal.Heat.CurvatureGradientLocalization
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Ordered covariant derivatives of the curvature-coupled heat kernel

Internal groundwork for the all-order bound on the curvature kernel `𝔮_B`
(`Yang-Mills_Global.tex` L4350, Proposition `prop:qB-ptwise-bds`). The curvature
operator `Δ^F_A = Δ_A + 2F_A` (frozen `covLapCurv`) is the covariant Laplacian of the
componentwise action `oneFormAct act` plus the zeroth-order potential
`curvatureHeatPotential`. On an actual positive-time Yang–Mills flow every ordered
covariant derivative word of a classical solution therefore obeys the scalar word
equation for the action `oneFormAct act`, forced additionally by the same word applied
to the potential term. The kernel-column form is the terminal statement used by the
induction on the derivative order.

-/

public section

namespace YangMillsGlobal

open Set
open scoped ContDiff Topology

variable {𝔨 E V : Type*} {n : ℕ}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace Proofs

/-! ## The componentwise action on one-forms -/

omit [FiniteDimensional ℝ 𝔨] [FiniteDimensional ℝ E] in
/-- The componentwise action evaluated in one component. -/
theorem oneFormAct_apply_apply (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (X : 𝔨) (u : OneFormVal E)
    (j : Fin 2) :
    oneFormAct act X u j = act X (u j) :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- The componentwise action inherits the Lie-module identity of `act`. -/
theorem oneFormAct_bracket (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (X Y : 𝔨) (v : OneFormVal E) :
    oneFormAct act (S.bracket X Y) v =
      oneFormAct act X (oneFormAct act Y v) - oneFormAct act Y (oneFormAct act X v) := by
  apply PiLp.ext
  intro j
  simp only [PiLp.sub_apply, oneFormAct_apply_apply]
  exact hact X Y (v j)

omit [FiniteDimensional ℝ 𝔨] [FiniteDimensional ℝ E] in
/-- The componentwise action inherits skew-adjointness of `act`. -/
theorem oneFormAct_skew (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    (X : 𝔨) (u v : OneFormVal E) :
    inner ℝ (oneFormAct act X u) v = -inner ℝ u (oneFormAct act X v) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, oneFormAct_apply_apply]
  rw [hskew X (u 0), hskew X (u 1)]
  ring

/-! ## Splitting the curvature operator -/

omit [FiniteDimensional ℝ E] in
private theorem torusPartial_oneForm_component_word {u : Torus2 → OneFormVal E}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (j i : Fin 2) (x : Torus2) :
    torusPartial j (fun y => u y i) x = torusPartial j u x i := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  have hud := hu.differentiable (by simp) y
  have h := P.hasFDerivAt.comp y hud.hasFDerivAt
  change HasFDerivAt ((fun z => u z i) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hud, h.fderiv]
  rfl

/-- On smooth data the componentwise one-form Laplacian is the covariant Laplacian
of the componentwise action. -/
theorem covLap_oneFormAct_eq_covLapOneForm (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔨} {u : Torus2 → OneFormVal E}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj)) (x : Torus2) :
    covLap (oneFormAct act) A u x = covLapOneForm act A u x := by
  let P (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  have hD {v : Torus2 → OneFormVal E} (hv : ContDiff ℝ 1 (v ∘ torusProj))
      (j i : Fin 2) (y : Torus2) :
      covD (oneFormAct act) A j v y i = covD act A j (fun z => v z i) y := by
    change torusPartial j v y i + act (A y j) (v y i) =
      torusPartial j (fun z => v z i) y + act (A y j) (v y i)
    rw [torusPartial_oneForm_component_word hv]
  apply PiLp.ext
  intro i
  change P i (∑ j, covD (oneFormAct act) A j (covD (oneFormAct act) A j u) x) =
    ∑ j, covD act A j (covD act A j (fun y => u y i)) x
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hv : ContDiff ℝ 1 (covD (oneFormAct act) A j u ∘ torusProj) :=
    contDiff_covD_comp_torusProj _ hA (by simpa only [one_add_one_eq_two] using hu) j
  change covD (oneFormAct act) A j (covD (oneFormAct act) A j u) x i = _
  rw [hD hv, funext (hD (hu.of_le (by simp)) j i)]

/-- The frozen curvature operator `Δ^F_A = Δ_A + 2F_A` is the covariant Laplacian of
the componentwise action plus the curvature potential, on smooth data. -/
theorem covLapCurv_eq_covLap_oneFormAct_add_curvatureHeatPotential
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔨} {u : Torus2 → OneFormVal E}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj)) (x : Torus2) :
    covLapCurv S act A u x =
      covLap (oneFormAct act) A u x + curvatureHeatPotential S act A x (u x) := by
  rw [covLap_oneFormAct_eq_covLapOneForm act hA hu, curvatureHeatPotential_apply]
  rfl

/-! ## Smoothness of the word forcing on a time slice -/

private theorem contDiff_word_slice
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔨}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) {u : Torus2 → E}
    (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj)) (w : List (Fin 2)) :
    ContDiff ℝ (⊤ : ℕ∞) (covariantDerivativeWord act A u w ∘ torusProj) := by
  induction w with
  | nil => exact hu
  | cons j w ih =>
    exact contDiff_covD_comp_torusProj act hA (by simpa using ih) j

private theorem contDiff_contraction_slice
    (T : CovariantHeatContraction) (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔨}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hF : ∀ i l : Fin 2, ContDiff ℝ (⊤ : ℕ∞) ((fun z => curvature S A z i l) ∘ torusProj))
    {u : Torus2 → E} (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj)) :
    ContDiff ℝ (⊤ : ℕ∞) (T.evaluate S act A u ∘ torusProj) :=
  contDiff_curvatureContraction act
    (fun l => contDiff_word_slice S.bracket hA (hF T.row l) T.curvatureWord)
    (fun l => contDiff_word_slice act hA hu (T.sectionOuter ++ l :: T.sectionInner))

private theorem contDiff_contraction_list_slice
    (L : List CovariantHeatContraction) (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔨}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hF : ∀ i l : Fin 2, ContDiff ℝ (⊤ : ℕ∞) ((fun z => curvature S A z i l) ∘ torusProj))
    {u : Torus2 → E} (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj)) :
    ContDiff ℝ (⊤ : ℕ∞) ((fun x => (L.map (fun T => T.evaluate S act A u x)).sum) ∘ torusProj) := by
  induction L with
  | nil => exact contDiff_const
  | cons T L ih =>
    exact (contDiff_contraction_slice T S act hA hF hu).add ih

/-! ## Forced word evolution -/

/-- Exact differentiated forced heat equation for every ordered word on a forward
Yang–Mills slab. If `∂_t u = Δ_B u + G` at an interior time, then every word `D^w u`
obeys the scalar word equation, forced additionally by `D^w G`. -/
theorem hasDerivAt_covariantDerivativeWord_forced_evolution_of_isYMFlowOn
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u G : ℝ → Torus2 → E}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => G p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    {r : ℝ} (hr : r ∈ Ioo a b)
    (hdu : ∀ x, HasDerivAt (fun v => u v x) (covLap act (B r) (u r) x + G r x) r)
    (w : List (Fin 2)) (x : Torus2) :
    HasDerivAt (fun v => covariantDerivativeWord act (B v) (u v) w x)
      (covLap act (B r) (covariantDerivativeWord act (B r) (u r) w) x +
        (scalarHeatWordForcing S act (B r) (u r) w x +
          covariantDerivativeWord act (B r) (G r) w x)) r := by
  revert x
  have hrI := Ioo_subset_Icc_self hr
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨ha.trans_le hp.1.1, hp.1.2.trans hb⟩, hp.2⟩)
  have hA := contDiff_torusLift_slice (f := B) hBs hrI
  have hU := contDiff_torusLift_slice (f := u) hu hrI
  have hF (i l : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) ((fun z => curvature S (B r) z i l) ∘
      torusProj) :=
    contDiff_torusLift_slice (f := fun t z => curvature S (B t) z i l)
      (contDiffOn_curvature_torusLift S hab (m := (⊤ : ℕ∞)) (by simpa using hBs) i l) hrI
  induction w with
  | nil =>
    intro x
    simpa only [covariantDerivativeWord, scalarHeatWordForcing, scalarHeatCommutatorTerms,
      List.map_nil, List.sum_nil, zero_add] using hdu x
  | cons i w ih =>
    intro x
    let D (t : ℝ) := covariantDerivativeWord act (B t) (u t) w
    have hD : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => D p.1 (torusProj p.2))
        (Icc a b ×ˢ univ) :=
      contDiffOn_covariantDerivativeWord act hab hBs hu w
    have hDr : ContDiff ℝ 3 (D r ∘ torusProj) :=
      contDiff_torusLift_slice (f := D) (hD.of_le (by simp)) hrI
    let Fs := scalarHeatWordForcing S act (B r) (u r) w
    let Gw := covariantDerivativeWord act (B r) (G r) w
    have hFs : Differentiable ℝ (Fs ∘ torusProj) :=
      (contDiff_contraction_list_slice (scalarHeatCommutatorTerms w) S act
        hA hF hU).differentiable (by simp)
    have hGw' : ContDiff ℝ (⊤ : ℕ∞) (Gw ∘ torusProj) :=
      contDiff_torusLift_slice (f := fun t => covariantDerivativeWord act (B t) (G t) w)
        (contDiffOn_covariantDerivativeWord act hab hBs hG w) hrI
    have hGw : Differentiable ℝ (Gw ∘ torusProj) := hGw'.differentiable (by simp)
    have hsum : Differentiable ℝ ((fun z => Fs z + Gw z) ∘ torusProj) := hFs.add hGw
    have h := hasDerivAt_covD_forced_heat_of_isYMFlowOn S act hact ha hb hr hB
      (u := D) (F := fun z => Fs z + Gw z) (hD.of_le (by simp)) hDr hsum ih i x
    rw [scalarHeatWordForcing_cons S act hact hA hF hU]
    apply h.congr_deriv
    rw [covD_add_of_differentiable act (B r) hFs hGw i x]
    change covLap act (B r) (covD act (B r) i (D r)) x +
        (covD act (B r) i Fs x + covD act (B r) i Gw x) +
        curvatureContraction act (fun l => curvature S (B r) x i l)
          (fun l => covD act (B r) l (D r) x) =
      covLap act (B r) (covD act (B r) i (D r)) x +
        (curvatureContraction act (fun l => curvature S (B r) x i l)
            (fun l => covD act (B r) l (D r) x) + covD act (B r) i Fs x +
          covD act (B r) i Gw x)
    abel

/-! ## The curvature operator -/

private theorem contDiffOn_curvatureHeatPotential_apply_word
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hBs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    {u : ℝ → Torus2 → OneFormVal E}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      curvatureHeatPotential S act (B p.1) (torusProj p.2) (u p.1 (torusProj p.2)))
      (Icc a b ×ˢ univ) := by
  let F (p : ℝ × (Fin 2 → ℝ)) : Fin 2 → Fin 2 → 𝔨 := curvature S (B p.1) (torusProj p.2)
  have hFc : ContDiffOn ℝ (⊤ : ℕ∞) F (Icc a b ×ˢ univ) := by
    refine contDiffOn_pi.2 (fun i => contDiffOn_pi.2 (fun l => ?_))
    exact contDiffOn_curvature_torusLift S hab (m := (⊤ : ℕ∞)) (by simpa using hBs) i l
  have hFAct := ((curvatureHeatAction act).contDiff.comp_contDiffOn hFc).clm_apply hu
  simpa only [curvatureHeatPotential, smul_apply, Function.comp_apply, F]
    using hFAct.const_smul (2 : ℝ)

/-- Every ordered covariant derivative of a classical solution of the actual curvature
equation `∂_t u = Δ^F_B u` on a forward Yang–Mills slab obeys the word equation of the
componentwise action, forced by the same word of the curvature potential term. -/
theorem hasDerivAt_covariantDerivativeWord_covLapCurv_evolution_of_isYMFlowOn
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a b) u)
    (w : List (Fin 2)) {r : ℝ} (hr : r ∈ Ioo a b) (x : Torus2) :
    HasDerivAt (fun v => covariantDerivativeWord (oneFormAct act) (B v) (u v) w x)
      (covLap (oneFormAct act) (B r)
          (covariantDerivativeWord (oneFormAct act) (B r) (u r) w) x +
        (scalarHeatWordForcing S (oneFormAct act) (B r) (u r) w x +
          covariantDerivativeWord (oneFormAct act) (B r)
            (fun z => curvatureHeatPotential S act (B r) z (u r z)) w x)) r := by
  have hrI := Ioo_subset_Icc_self hr
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨ha.trans_le hp.1.1, hp.1.2.trans hb⟩, hp.2⟩)
  let G (t : ℝ) (z : Torus2) : OneFormVal E := curvatureHeatPotential S act (B t) z (u t z)
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => G p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) :=
    contDiffOn_curvatureHeatPotential_apply_word S act hab hBs hu.1
  have hdu (y : Torus2) :
      HasDerivAt (fun v => u v y) (covLap (oneFormAct act) (B r) (u r) y + G r y) r := by
    have hBr : ContDiff ℝ 1 (B r ∘ torusProj) :=
      contDiff_torusLift_slice (f := B) (hBs.of_le (by simp)) hrI
    have hur : ContDiff ℝ 2 (u r ∘ torusProj) :=
      contDiff_torusLift_slice (f := u) (hu.1.of_le (by simp)) hrI
    have h : HasDerivAt (fun v => u v y) (covLapCurv S act (B r) (u r) y) r :=
      hu.2 r (by rwa [interior_Icc]) y
    rw [covLapCurv_eq_covLap_oneFormAct_add_curvatureHeatPotential S act hBr hur] at h
    exact h
  exact hasDerivAt_covariantDerivativeWord_forced_evolution_of_isYMFlowOn S (oneFormAct act)
    (oneFormAct_bracket S act hact) ha hab hb hB (G := G) hu.1 hG hr hdu w x

/-- Terminal form: every ordered covariant derivative of a column of the actual curvature
kernel obeys the forced word equation at an interior time of a positive-gap slab. -/
theorem hasDerivAt_covariantDerivativeWord_isCovHeatKernelCurv_terminal
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (hs : 0 < s) (hst : s < t) (ht : t < T)
    (y x : Torus2) (v : OneFormVal E) (w : List (Fin 2)) :
    let u := fun r z => q s y r z v
    HasDerivAt (fun r => covariantDerivativeWord (oneFormAct act) (B r) (u r) w x)
      (covLap (oneFormAct act) (B t)
          (covariantDerivativeWord (oneFormAct act) (B t) (u t) w) x +
        (scalarHeatWordForcing S (oneFormAct act) (B t) (u t) w x +
          covariantDerivativeWord (oneFormAct act) (B t)
            (fun z => curvatureHeatPotential S act (B t) z (u t z)) w x)) t := by
  intro u
  let a := (s + t) / 2
  let b := (t + T) / 2
  have hsa : s < a := by dsimp only [a]; linarith
  have hat : a < t := by dsimp only [a]; linarith
  have htb : t < b := by dsimp only [b]; linarith
  have hbT : b ≤ T := by dsimp only [b]; linarith
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a T ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨(hs.trans hsa).trans_le hp.1.1, hp.1.2⟩, hp.2⟩)
  have hu : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a b) u :=
    isClassicalSolOn_isCovHeatKernelCurv_column S act hskew hs hsa (hat.trans htb) hbT hBa hq
      y v
  exact hasDerivAt_covariantDerivativeWord_covLapCurv_evolution_of_isYMFlowOn
    S act hact (hs.trans hsa) (hat.trans htb) hbT hB hu w ⟨hat, htb⟩ x

end Proofs

end YangMillsGlobal

end
