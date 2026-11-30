/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerNearYMProof
public import YangMillsGlobal.Heat.CurvatureGradientLocalization
public import YangMillsGlobal.Heat.LocalizedRayTransport
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos

import YangMillsGlobal.Heat.StationaryMehlerNearYMProfiles
import YangMillsGlobal.Prelim.CovariantCommutators

/-! # The source curvature and five-term flow profiles for the Mehler estimate -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

/-- The supremum of the pointwise norms on a time interval times the torus. -/
@[expose] noncomputable def slabUniformNorm {E : Type*} [NormedAddCommGroup E]
    (I : Set ℝ) (f : ℝ → Torus2 → E) : ℝ≥0∞ :=
  ⨆ p : I × Torus2, ‖f p.1 p.2‖ₑ

/-- A continuous profile on an open torus slab has the same pointwise
supremum and essential supremum. -/
theorem slabUniformNorm_eq_essSup_of_isOpen
    {E : Type*} [NormedAddCommGroup E]
    {I : Set ℝ} (hI : IsOpen I) {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (fun p : ℝ × Torus2 => f p.1 p.2) (I ×ˢ univ)) :
    slabUniformNorm I f = essSup (fun p : ℝ × Torus2 => ‖f p.1 p.2‖ₑ)
      ((volume : Measure (ℝ × Torus2)).restrict (I ×ˢ univ)) := by
  let D := I ×ˢ (univ : Set Torus2)
  let μ := (volume : Measure (ℝ × Torus2)).restrict D
  let F (p : ℝ × Torus2) := ‖f p.1 p.2‖ₑ
  have hD : IsOpen D := hI.prod isOpen_univ
  change slabUniformNorm I f = essSup F μ
  apply le_antisymm
  · refine iSup_le fun p => ?_
    let x : ℝ × Torus2 := (p.1, p.2)
    have hx : x ∈ D := ⟨p.1.property, mem_univ _⟩
    change F x ≤ essSup F μ
    by_contra! hlt
    have hcont : ContinuousAt F x := (hf.enorm x hx).continuousAt (hD.mem_nhds hx)
    have hnear : {y | ¬ F y ≤ essSup F μ} ∈ 𝓝 x := by
      simp only [not_le]
      change F ⁻¹' Ioi (essSup F μ) ∈ 𝓝 x
      exact hcont.tendsto (Ioi_mem_nhds hlt)
    have hnull : μ {y | ¬ F y ≤ essSup F μ} = 0 :=
      ae_iff.mp (ENNReal.ae_le_essSup (μ := μ) F)
    rw [Measure.restrict_apply' hD.measurableSet] at hnull
    exact (Measure.measure_pos_of_mem_nhds (volume : Measure (ℝ × Torus2))
      (inter_mem hnear (hD.mem_nhds hx))).ne' hnull
  · apply essSup_le_of_ae_le (hfbdd := isCobounded_le_of_bot)
    filter_upwards [ae_restrict_mem hD.measurableSet] with p hp
    exact le_iSup (fun x : I × Torus2 => ‖f x.1 x.2‖ₑ) (⟨p.1, hp.1⟩, p.2)

/-- A continuous profile on a closed positive torus slab has its same
essential supremum when the two time faces are included. -/
theorem slabUniformNorm_eq_essSup_Icc
    {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} (hT : 0 < T) {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (fun p : ℝ × Torus2 => f p.1 p.2) (Icc 0 T ×ˢ univ)) :
    slabUniformNorm (Icc 0 T) f = essSup (fun p : ℝ × Torus2 => ‖f p.1 p.2‖ₑ)
      ((volume : Measure (ℝ × Torus2)).restrict (Icc 0 T ×ˢ univ)) := by
  have hEq : slabUniformNorm (Icc 0 T) f = slabUniformNorm (Ioo 0 T) f := by
    apply le_antisymm
    · refine iSup_le fun x => ?_
      let r : ℝ := x.1
      have hr : r ∈ Icc 0 T := x.1.property
      have hClosure : r ∈ closure (Ioo 0 T) := by
        rw [closure_Ioo hT.ne]
        exact hr
      have : Filter.NeBot (𝓝[Ioo 0 T] r) := mem_closure_iff_nhdsWithin_neBot.mp hClosure
      have hCont : ContinuousOn (fun s => ‖f s x.2‖ₑ) (Icc 0 T) :=
        hf.enorm.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun _ hs => ⟨hs, mem_univ _⟩)
      apply le_of_tendsto ((hCont r hr).mono Ioo_subset_Icc_self)
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact le_iSup (fun p : Ioo (0 : ℝ) T × Torus2 => ‖f p.1 p.2‖ₑ) (⟨s, hs⟩, x.2)
    · exact iSup_le fun x => le_iSup
        (fun p : Icc (0 : ℝ) T × Torus2 => ‖f p.1 p.2‖ₑ)
        (⟨x.1, Ioo_subset_Icc_self x.1.property⟩, x.2)
  rw [hEq, slabUniformNorm_eq_essSup_of_isOpen isOpen_Ioo
    (hf.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))]
  have hSets : (Ioo (0 : ℝ) T ×ˢ (univ : Set Torus2)) =ᵐ[volume] (Icc 0 T ×ˢ univ) :=
    Measure.set_prod_ae_eq Ioo_ae_eq_Icc Filter.EventuallyEq.rfl
  rw [Measure.restrict_congr_set hSets]

private theorem slabUniformNorm_ne_top_of_bound {E : Type*} [NormedAddCommGroup E]
    {I : Set ℝ} {f : ℝ → Torus2 → E} {M : ℝ}
    (h : ∀ r ∈ I, ∀ x, ‖f r x‖ ≤ M) : slabUniformNorm I f ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M)) (iSup_le fun p => ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h p.1 p.1.property p.2)

private theorem enorm_le_slabUniformNorm {E : Type*} [NormedAddCommGroup E]
    {I : Set ℝ} (f : ℝ → Torus2 → E) {r : ℝ} (hr : r ∈ I) (x : Torus2) :
    ‖f r x‖ₑ ≤ slabUniformNorm I f :=
  le_iSup (fun p : I × Torus2 => ‖f p.1 p.2‖ₑ) (⟨r, hr⟩, x)

universe u

variable {n : ℕ} {𝔤 : Type u} {V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The uniform curvature size on the closed initial slab. In dimension two the
two-form norm of the curvature is the norm of its `01` component. -/
@[expose] noncomputable def nearYangMillsCurvatureSize
    (S : YMHSetting n 𝔤 V) (T : ℝ≥0) (B : ℝ → Torus2 → OneFormVal 𝔤) : ℝ≥0∞ :=
  slabUniformNorm (Icc 0 (T : ℝ)) (fun r x => curvature S (B r) x 0 1)

/-- The five terms of `e:YMFnorm` (TeX 5495–5502) on the initial slab.
The suprema use interior times for the time derivatives, so the expression
is invariant under changes to the flow outside the slab. On a smooth
positive slab, the continuous interior profiles have the uniform norm
represented by these suprema. -/
@[expose] noncomputable def nearYangMillsFlowNorm
    (S : YMHSetting n 𝔤 V) (T : ℝ≥0) (B : ℝ → Torus2 → OneFormVal 𝔤) : ℝ≥0∞ :=
  let I := Ioo (0 : ℝ) T
  let dB (r : ℝ) (x : Torus2) := deriv (fun s => B s x) r
  let F (r : ℝ) (x : Torus2) := curvature S (B r) x 0 1
  ENNReal.ofReal ((T : ℝ) ^ (3 / 2 : ℝ)) *
    slabUniformNorm I (fun r x => deriv (fun s => dB s x) r) +
    (T : ℝ≥0∞) * (slabUniformNorm I (fun r x => deriv (fun s => F s x) r) +
      slabUniformNorm I (fun r x => covariantGradientOneForm S.bracket (B r) (dB r) x)) +
    ENNReal.ofReal (Real.sqrt T) *
      (slabUniformNorm I (fun r x => covariantGradient S.bracket (B r) (F r) x) +
        slabUniformNorm I dB)

/-- The spatial and temporal essential supremum on a torus slab. -/
@[expose] noncomputable def slabEssentialNorm {E : Type*} [NormedAddCommGroup E]
    (I : Set ℝ) (f : ℝ → Torus2 → E) : ℝ≥0∞ :=
  essSup (fun p : ℝ × Torus2 => ‖f p.1 p.2‖ₑ)
    ((volume : Measure (ℝ × Torus2)).restrict (I ×ˢ univ))

/-- On a smooth positive slab the profiles used by the Mehler comparison are
the curvature and five (L^∞) terms in the source, including when the time
interval in the norms is written with its two endpoints. -/
theorem nearYangMills_sourceNorms_eq_essentialNorm
    (S : YMHSetting n 𝔤 V) {T : ℝ≥0} (hT : 0 < (T : ℝ))
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 (T : ℝ)) B) :
    let I := Icc 0 (T : ℝ)
    let dB (r : ℝ) (x : Torus2) := deriv (fun s => B s x) r
    let F (r : ℝ) (x : Torus2) := curvature S (B r) x 0 1
    nearYangMillsCurvatureSize S T B = slabEssentialNorm I F ∧
      nearYangMillsFlowNorm S T B =
        ENNReal.ofReal ((T : ℝ) ^ (3 / 2 : ℝ)) *
          slabEssentialNorm I (fun r x => deriv (fun s => dB s x) r) +
          (T : ℝ≥0∞) * (slabEssentialNorm I (fun r x => deriv (fun s => F s x) r) +
            slabEssentialNorm I (fun r x => covariantGradientOneForm S.bracket (B r) (dB r) x)) +
          ENNReal.ofReal (Real.sqrt T) *
            (slabEssentialNorm I (fun r x => covariantGradient S.bracket (B r) (F r) x) +
              slabEssentialNorm I dB) := by
  intro I dB F
  obtain ⟨hF, hB₁, hB₂, hF₁, hdB₁, hdF⟩ :=
    continuousOn_stationaryMehler_sourceProfiles S hT hB
  have hSets : (Ioo 0 (T : ℝ) ×ˢ (univ : Set Torus2)) =ᵐ[volume] (I ×ˢ univ) :=
    Measure.set_prod_ae_eq Ioo_ae_eq_Icc Filter.EventuallyEq.rfl
  have hNorm {E : Type u} [NormedAddCommGroup E] {f : ℝ → Torus2 → E}
      (hf : ContinuousOn (fun p : ℝ × Torus2 => f p.1 p.2) (Ioo 0 (T : ℝ) ×ˢ univ)) :
      slabUniformNorm (Ioo 0 (T : ℝ)) f = slabEssentialNorm I f := by
    rw [slabUniformNorm_eq_essSup_of_isOpen isOpen_Ioo hf, Measure.restrict_congr_set hSets]
    rfl
  have hN₁ := hNorm (f := fun r x => deriv (fun t => B t x) r) hB₁
  have hN₂ := hNorm (f := fun r x => deriv (fun t => deriv (fun s => B s x) t) r) hB₂
  have hN₃ := hNorm (f := fun r x => deriv (fun t => curvature S (B t) x 0 1) r) hF₁
  have hN₄ := hNorm (f := fun r x =>
    covariantGradientOneForm S.bracket (B r) (fun y => deriv (fun t => B t y) r) x) hdB₁
  have hN₅ := hNorm (f := fun r x =>
    covariantGradient S.bracket (B r) (fun y => curvature S (B r) y 0 1) x) hdF
  refine ⟨slabUniformNorm_eq_essSup_Icc hT hF, ?_⟩
  simp only [nearYangMillsFlowNorm, hN₁, hN₂, hN₃, hN₄, hN₅, dB, F]

private theorem sourceProfile_sizes_of_bounded
    (S : YMHSetting n 𝔤 V) {T : ℝ≥0} {B : ℝ → Torus2 → OneFormVal 𝔤} {M : ℝ}
    (hF : ∀ r ∈ Icc 0 (T : ℝ), ∀ x, ‖curvature S (B r) x 0 1‖ ≤ M)
    (hB : ∀ r ∈ Ioo 0 (T : ℝ), ∀ x,
      ‖deriv (fun t => B t x) r‖ ≤ M ∧
      ‖deriv (fun t => deriv (fun s => B s x) t) r‖ ≤ M ∧
      ‖deriv (fun t => curvature S (B t) x 0 1) r‖ ≤ M ∧
      ‖covariantGradientOneForm S.bracket (B r) (fun y => deriv (fun t => B t y) r) x‖ ≤ M ∧
      ‖covariantGradient S.bracket (B r) (fun y => curvature S (B r) y 0 1) x‖ ≤ M) :
    let Φ := nearYangMillsCurvatureSize S T B
    let Υ := nearYangMillsFlowNorm S T B
    Φ ≠ ⊤ ∧ Υ ≠ ⊤ ∧
      (∀ r ∈ Icc 0 (T : ℝ), ∀ x, ‖curvature S (B r) x 0 1‖ ≤ Φ.toReal) ∧
      (∀ r ∈ Ioo 0 (T : ℝ), ∀ x, Real.sqrt T *
        ‖covariantGradient S.bracket (B r) (fun y => curvature S (B r) y 0 1) x‖ ≤ Υ.toReal) ∧
      (∀ r ∈ Ioo 0 (T : ℝ), ∀ x, (T : ℝ) *
        ‖deriv (fun t => curvature S (B t) x 0 1) r‖ ≤ Υ.toReal) := by
  intro Φ Υ
  let I := Ioo 0 (T : ℝ)
  let dB (r : ℝ) (x : Torus2) := deriv (fun s => B s x) r
  let F (r : ℝ) (x : Torus2) := curvature S (B r) x 0 1
  let G (r : ℝ) (x : Torus2) := covariantGradient S.bracket (B r) (F r) x
  let dF (r : ℝ) (x : Torus2) := deriv (fun s => F s x) r
  let A := ENNReal.ofReal ((T : ℝ) ^ (3 / 2 : ℝ)) *
    slabUniformNorm I (fun r x => deriv (fun s => dB s x) r)
  let D := (T : ℝ≥0∞) * (slabUniformNorm I dF +
    slabUniformNorm I (fun r x => covariantGradientOneForm S.bracket (B r) (dB r) x))
  let E := ENNReal.ofReal (Real.sqrt T) * (slabUniformNorm I G + slabUniformNorm I dB)
  have hΦ : Φ ≠ ⊤ := slabUniformNorm_ne_top_of_bound hF
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (slabUniformNorm_ne_top_of_bound (fun r hr x => (hB r hr x).2.1))
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.2 ⟨slabUniformNorm_ne_top_of_bound (fun r hr x => (hB r hr x).2.2.1),
      slabUniformNorm_ne_top_of_bound (fun r hr x => (hB r hr x).2.2.2.1)⟩)
  have hE : E ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨slabUniformNorm_ne_top_of_bound (fun r hr x => (hB r hr x).2.2.2.2),
      slabUniformNorm_ne_top_of_bound (fun r hr x => (hB r hr x).1)⟩)
  have hΥ : Υ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hA, hD⟩, hE⟩
  refine ⟨hΦ, hΥ, ?_, ?_, ?_⟩
  · intro r hr x
    apply (ENNReal.ofReal_le_iff_le_toReal hΦ).1
    rw [ofReal_norm]
    exact enorm_le_slabUniformNorm F hr x
  · intro r hr x
    apply (ENNReal.ofReal_le_iff_le_toReal hΥ).1
    change ENNReal.ofReal (Real.sqrt T * ‖G r x‖) ≤ A + D + E
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_norm]
    have hTerm : ‖G r x‖ₑ ≤ slabUniformNorm I G + slabUniformNorm I dB :=
      (enorm_le_slabUniformNorm G hr x).trans le_self_add
    exact (mul_le_mul' le_rfl hTerm).trans le_add_self
  · intro r hr x
    apply (ENNReal.ofReal_le_iff_le_toReal hΥ).1
    change ENNReal.ofReal ((T : ℝ) * ‖dF r x‖) ≤ A + D + E
    rw [ENNReal.ofReal_mul T.coe_nonneg, ofReal_norm, ENNReal.ofReal_coe_nnreal]
    have hTerm : ‖dF r x‖ₑ ≤ slabUniformNorm I dF +
        slabUniformNorm I (fun r x => covariantGradientOneForm S.bracket (B r) (dB r) x) :=
      (enorm_le_slabUniformNorm dF hr x).trans le_self_add
    exact (mul_le_mul' le_rfl hTerm).trans (le_add_self.trans le_self_add)

/-- A smooth closed-slab flow has finite curvature size and five-term norm. -/
theorem nearYangMills_sourceNorms_ne_top_of_isYMFlowOn
    (S : YMHSetting n 𝔤 V) {T : ℝ≥0} (hT : 0 < (T : ℝ))
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 (T : ℝ)) B) :
    nearYangMillsCurvatureSize S T B ≠ ⊤ ∧ nearYangMillsFlowNorm S T B ≠ ⊤ := by
  obtain ⟨M, _, hCurv, hJets⟩ := exists_bound_stationaryMehler_sourceProfiles S hT hB
  have h := sourceProfile_sizes_of_bounded (T := T) S hCurv hJets
  exact ⟨h.1, h.2.1⟩

/-- The enclosing flow norm bounds the time and covariant spatial derivatives
of the independent curvature component with their source duration weights. -/
theorem nearYangMills_derivative_bounds_of_isYMFlowOn
    (S : YMHSetting n 𝔤 V) {T : ℝ≥0} (hT : 0 < (T : ℝ))
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 (T : ℝ)) B) :
    let Υ := (nearYangMillsFlowNorm S T B).toReal
    (∀ r ∈ Ioo 0 (T : ℝ), ∀ x, Real.sqrt T *
      ‖covariantGradient S.bracket (B r) (fun y => curvature S (B r) y 0 1) x‖ ≤ Υ) ∧
    ∀ r ∈ Ioo 0 (T : ℝ), ∀ x, (T : ℝ) *
      ‖deriv (fun t => curvature S (B t) x 0 1) r‖ ≤ Υ := by
  obtain ⟨M, _, hCurv, hJets⟩ := exists_bound_stationaryMehler_sourceProfiles S hT hB
  exact (sourceProfile_sizes_of_bounded (T := T) S hCurv hJets).2.2.2

section SkewAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The near–Yang–Mills operator estimate of TeX 5514–5522 in the centered
torus coordinates, using the curvature size and all five terms in the
printed flow norm. -/
theorem exists_norm_stationaryMehler_rayRemainder_le_sourceNorm_of_skewAction
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    {χ : (Fin 2 → ℝ) → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : tsupport χ ⊆ {z | planeSq z ≤ (1 / 10 : ℝ) ^ 2})
    (hχ₁ : ∀ z, planeSq z ≤ (1 / 20 : ℝ) ^ 2 → χ z = 1) :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧
      ∀ {T : ℝ≥0} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 (T : ℝ)) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q → (T : ℝ) ≤ 1 →
        ∀ {c₀ : ℝ},
          let Φ := (nearYangMillsCurvatureSize S T B).toReal
          let Υ := (nearYangMillsFlowNorm S T B).toReal
          (T : ℝ) * (1 + T * Φ) ^ 5 * Υ * (1 + T * Υ) ^ 5 ≤ c₀ →
          ∀ b ∈ Ioc 0 (T : ℝ), ∀ (y : Fin 2 → ℝ) (x : Torus2),
            let _ : CompleteSpace (OneFormVal E) :=
              FiniteDimensional.complete ℝ (OneFormVal E)
            let z := centredCellLift y x - y
            let X := curvature S (B 0) (torusProj y) 0 1
            let D := oneFormDiagonalAction act
            let P := transportAlongRay D
              (oneFormDiagonalAction_inner_skew act hskew)
              hB.1.continuousOn y b z 1
            let K := curvatureKernelTimeZeroTrace q b (torusProj y) x
            ‖χ z • (P.adjoint.comp K -
              stationaryMehlerF (act X) (hskew X) b z)‖ ≤
                C * (c₀ + b ^ (10 : ℕ)) * Real.exp (C₀ * T * Φ) *
                  b ^ (-1 : ℝ) * Real.exp (-(C₀⁻¹ * planeSq z / b)) := by
  obtain ⟨C₀, C, hC₀, hC, hRay⟩ :=
    exists_norm_stationaryMehler_rayRemainder_le_smallness_gaussian_of_skewAction
      S act hskew hLie hχ hχs hχ₁
  refine ⟨C₀, C, hC₀, hC, ?_⟩
  intro T B hB q hq hT₁ c₀ Φ Υ hSmall b hb y x _ z X D P K
  obtain ⟨M, _, hCurv, hJets⟩ :=
    exists_bound_stationaryMehler_sourceProfiles S (hb.1.trans_le hb.2) hB
  obtain ⟨_, _, hF, hGrad, hTime⟩ :=
    sourceProfile_sizes_of_bounded (T := T) S hCurv hJets
  have h := hRay hB hq hT₁ ENNReal.toReal_nonneg ENNReal.toReal_nonneg hGrad hF hTime
    hSmall b hb y z
  have hx : torusProj (y + z) = x := by
    dsimp only [z]
    rw [add_sub_cancel, torusProj_centredCellLift]
  simpa only [hx] using h

end SkewAction

/-- The adjoint operator norm comparison in the full source flow norm. -/
theorem exists_norm_stationaryMehler_rayRemainder_le_sourceNorm
    (S : YMHSetting n 𝔤 V) {χ : (Fin 2 → ℝ) → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : tsupport χ ⊆ {z | planeSq z ≤ (1 / 10 : ℝ) ^ 2})
    (hχ₁ : ∀ z, planeSq z ≤ (1 / 20 : ℝ) ^ 2 → χ z = 1) :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧
      ∀ {T : ℝ≥0} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 (T : ℝ)) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T B q → (T : ℝ) ≤ 1 →
        ∀ {c₀ : ℝ},
          let Φ := (nearYangMillsCurvatureSize S T B).toReal
          let Υ := (nearYangMillsFlowNorm S T B).toReal
          (T : ℝ) * (1 + T * Φ) ^ 5 * Υ * (1 + T * Υ) ^ 5 ≤ c₀ →
          ∀ b ∈ Ioc 0 (T : ℝ), ∀ (y : Fin 2 → ℝ) (x : Torus2),
            let _ : CompleteSpace (OneFormVal 𝔤) :=
              FiniteDimensional.complete ℝ (OneFormVal 𝔤)
            let z := centredCellLift y x - y
            let X := curvature S (B 0) (torusProj y) 0 1
            let D := oneFormDiagonalAction S.bracket
            let P := transportAlongRay D
              (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left)
              hB.1.continuousOn y b z 1
            let K := curvatureKernelTimeZeroTrace q b (torusProj y) x
            ‖χ z • (P.adjoint.comp K -
              stationaryMehlerF (S.bracket X) (S.inner_bracket_left X) b z)‖ ≤
                C * (c₀ + b ^ (10 : ℕ)) * Real.exp (C₀ * T * Φ) *
                  b ^ (-1 : ℝ) * Real.exp (-(C₀⁻¹ * planeSq z / b)) := by
  exact exists_norm_stationaryMehler_rayRemainder_le_sourceNorm_of_skewAction
    S S.bracket S.inner_bracket_left S.bracket_act hχ hχs hχ₁

end YangMillsGlobal.Proofs

end
