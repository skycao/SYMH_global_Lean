/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.RefinedUhWeighted
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.FlatCovHeatKernel
import YangMillsGlobal.Heat.ForcedCurvatureEnergy
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.TransportParametrix
import YangMillsGlobal.Stochastic.JumpKernel
import YangMillsGlobal.Stochastic.RefinedFluctuations
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.RoughBackgroundLateHessianLimit
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-!
# Weighted derivatives of the singular-start Duhamel field

Internal helpers for #107, `Yang-Mills_Global.tex` L12528–12540.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (generic torus calculus, for L12543–12552). A kernel that is jointly smooth on the
lift, integrated against a merely continuous datum, is smooth in the parameter. -/
theorem contDiff_torusIntegral_clm_apply_of_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : (Fin 2 → ℝ) → Torus2 → E →L[ℝ] E}
    (hK : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => K p.1 (torusProj p.2)))
    {g : Torus2 → E} (hg : Continuous g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ξ => ∫ z, K ξ z (g z)) := by
  rw [← contDiffOn_univ, contDiffOn_infty]
  intro k
  exact jump_contDiffOn_integral_clm_nat isOpen_univ k hK.contDiffOn
    ((ContinuousLinearMap.apply ℝ E).continuous.comp hg)

private theorem singularStart_curvature_kernel_restart (S : YMHSetting n 𝔤 V) {a m σ : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket (σ - a) (fun r => B (a + r)) q) (ham : a ≤ m) :
    IsCovHeatKernelCurv S S.bracket (σ - m) (fun r => B (m + r))
      (fun r y s x => q (m - a + r) y (m - a + s) x) := by
  have h := IsCovHeatKernelCurv.comp_const_add S S.bracket (sub_nonneg.mpr ham) hq
  simpa only [← add_assoc, add_sub_cancel, show σ - a - (m - a) = σ - m by ring] using h

/-- Internal (L12543–12552). Split the singular-start Duhamel integral at an interior
time m < r and pick m < m₁ < r. -/
theorem isClassicalSolOn_duhamel_isCovHeatKernelCurv_of_Ioc (S : YMHSetting n 𝔤 V) {a r b : ℝ}
    (har : a < r) (hrb : r < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc a b) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket (b - a) (fun τ => B (a + τ)) q)
    {h : ℝ → Torus2 → OneFormVal 𝔤}
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => h p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hInt : IntervalIntegrable (fun s => ⨆ z : Torus2, ‖curvature S (B s) z 0 1‖) volume a b) :
    IsClassicalSolOn (fun s f y => covLapCurv S S.bracket (B s) f y + h s y) (Icc r b)
      (fun t x => ∫ s in a..t, ∫ y, q (s - a) y (t - a) x (h s y)) := by
  obtain ⟨m, ham, hmr⟩ := exists_between har
  obtain ⟨k, hmk, hkr⟩ := exists_between hmr
  have hBshift : IsYMFlowOn S (Ioc 0 (b - a)) (fun s => B (a + s)) :=
    (hB.comp_const_add a).mono fun s hs => show a + s ∈ Ioc a b from
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let Q (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2) := q (s - a) y (t - a) x
  let H (t s : ℝ) (x : Torus2) := ∫ y, Q s y t x (h s y)
  let early (t : ℝ) (x : Torus2) := ∫ s in a..m, H t s x
  -- Descend the smooth kernel to the torus at each fixed terminal time.
  have hQc {t : ℝ} (ht : t ≤ b) :
      Continuous (fun z : Ioo a t × (Torus2 × Torus2) => Q z.1 z.2.1 t z.2.2) := by
    let shift (s : Ioo a t) : Ioo 0 (t - a) :=
      ⟨s.1 - a, sub_pos.mpr s.2.1, sub_lt_sub_right s.2.2 a⟩
    have hc : Continuous shift := (continuous_subtype_val.sub continuous_const).subtype_mk _
    exact (continuous_fundamentalSol_terminal_slice
      (show IsFundamentalSolOn _ _ q from hq) (sub_le_sub_right ht a)).comp
        (hc.prodMap continuous_id)
  have hQpair {s t : ℝ} (hs : s ∈ Ioo a t) (ht : t ≤ b) :
      Continuous (fun z : Torus2 × Torus2 => Q s z.1 t z.2) :=
    (hQc ht).comp ((continuous_const (y := (⟨s, hs⟩ : Ioo a t))).prodMk continuous_id)
  have hhOn {s t : ℝ} (hs : s ∈ Ioo a t) (ht : t ≤ b) : s ∈ Icc a b :=
    ⟨hs.1.le, hs.2.le.trans ht⟩
  have hhSlice {s t : ℝ} (hs : s ∈ Ioo a t) (ht : t ≤ b) : Continuous (h s) :=
    continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hh (hhOn hs ht)).continuous
  have hHc {t : ℝ} (ht : t ≤ b) :
      Continuous (fun z : Ioo a t × Torus2 => H t z.1 z.2) := by
    let lift (s : Ioo a t) : Icc a b := ⟨s, hhOn s.2 ht⟩
    have hLift : Continuous lift := continuous_subtype_val.subtype_mk _
    have hs : Continuous (fun z : (Ioo a t × Torus2) × Torus2 => z.1.1) :=
      continuous_fst.comp continuous_fst
    have hx : Continuous (fun z : (Ioo a t × Torus2) × Torus2 => z.1.2) :=
      continuous_snd.comp continuous_fst
    have hG : Continuous (fun z : (Ioo a t × Torus2) × Torus2 =>
        Q z.1.1 z.2 t z.1.2 (h z.1.1 z.2)) :=
      ((hQc ht).comp (hs.prodMk (continuous_snd.prodMk hx))).clm_apply
        ((continuous_torusLift_slab hh.continuousOn).comp
          ((hLift.comp hs).prodMk continuous_snd))
    let : LocallyCompactSpace (Ioo a t) := isOpen_Ioo.locallyCompactSpace
    simpa only [H, setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) hG isCompact_univ
  have hHon {c t : ℝ} (hct : c ≤ t) (ht : t ≤ b) :
      ContinuousOn (fun z : ℝ × Torus2 => H t z.1 z.2) (Ioo a c ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f (z : ↑(Ioo a c ×ˢ (univ : Set Torus2))) : Ioo a t :=
      ⟨z.1.1, z.2.1.1, z.2.1.2.trans_le hct⟩
    have hf : Continuous f := (continuous_fst.comp continuous_subtype_val).subtype_mk _
    exact (hHc ht).comp
      (hf.prodMk (continuous_snd.comp continuous_subtype_val))
  -- The Gaussian comparison and mass one give a time-uniform bound after space integration.
  obtain ⟨M, _, hhM⟩ := exists_bound_torusLift_slab hh.continuousOn
  let F (s : ℝ) := ⨆ z : Torus2, ‖curvature S (B s) z 0 1‖
  let C := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ * ∫ s in a..b, F s)
  have hQbound {s t : ℝ} (hs : s ∈ Ioo a t) (ht : t ≤ b) (y x : Torus2) :
      ‖Q s y t x‖ ≤ C * torusHeatKernel (t - s) (x - y) := by
    have hq' := Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S hBshift hq
      (sub_pos.mpr hs.1) (sub_lt_sub_right hs.2 a) (sub_le_sub_right ht a) y x
    change ‖Q s y t x‖ ≤ Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      (∫ u in (s - a)..(t - a), F (a + u))) * torusHeatKernel ((t - a) - (s - a)) (x - y) at hq'
    rw [intervalIntegral.integral_comp_add_left, add_sub_cancel, add_sub_cancel,
      sub_sub_sub_cancel_right] at hq'
    apply hq'.trans (mul_le_mul_of_nonneg_right _ (torusHeatKernel_pos (sub_pos.mpr hs.2) _).le)
    apply Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left _ (by positivity))
    exact intervalIntegral.integral_mono_interval hs.1.le hs.2.le ht
      (Eventually.of_forall fun s => Real.iSup_nonneg fun z => norm_nonneg _) hInt
  have hHbound {t s : ℝ} (ht : t ≤ b) (hs : s ∈ Ioo a t) (x : Torus2) :
      ‖H t s x‖ ≤ C * M := by
    let P (y : Torus2) := torusHeatKernel (t - s) (x - y)
    have hP : Continuous P :=
      (continuous_torusHeatKernel (sub_pos.mpr hs.2)).comp (continuous_const.sub continuous_id)
    have hPi : Integrable (fun y => (C * M) * P y) volume :=
      (hP.const_mul (C * M)).integrable_of_hasCompactSupport (.of_compactSpace _)
    calc
      ‖H t s x‖ ≤ ∫ y, (C * M) * P y := by
        apply norm_integral_le_of_norm_le hPi
        refine Eventually.of_forall fun y => ((Q s y t x).le_opNorm (h s y)).trans ?_
        calc
          _ ≤ (C * P y) * M := mul_le_mul (hQbound hs ht y x) (hhM s (hhOn hs ht) y)
            (norm_nonneg _)
            (mul_nonneg (Real.exp_pos _).le (torusHeatKernel_pos (sub_pos.mpr hs.2) _).le)
          _ = _ := by ring
      _ = C * M := by
        let τ := (t - s).toNNReal
        have hτ : (τ : ℝ) = t - s := Real.coe_toNNReal _ (sub_nonneg.mpr hs.2.le)
        have hflat := flatHeatEvolution_apply_pos_kernel_sub (t := τ)
          (show (0 : ℝ) < τ by rw [hτ]; exact sub_pos.mpr hs.2)
          (ContinuousMap.const Torus2 (1 : ℝ)) x
        rw [flatHeatEvolution_const] at hflat
        have hMass : (∫ y, P y) = 1 := by
          simpa only [P, ContinuousMap.const_apply, smul_eq_mul, mul_one, hτ] using hflat.symm
        rw [integral_const_mul, hMass, mul_one]
  have hHintegrable {t : ℝ} (hat : a < t) (ht : t ≤ b) (x : Torus2) :
      IntervalIntegrable (fun s => H t s x) volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hat.le, integrableOn_Ioc_iff_integrableOn_Ioo]
    have hc := (hHon le_rfl ht).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => show (s, x) ∈ Ioo a t ×ˢ univ from ⟨hs, mem_univ _⟩)
    exact (integrable_const (C * M)).mono' (hc.aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs => hHbound ht hs x))
  -- Pass the early contribution through any intermediate slice between m and t.
  let μ : Measure ℝ := volume.restrict (Ioo a m)
  have hEarly (t : ℝ) (x : Torus2) : early t x = ∫ s, H t s x ∂μ := by
    exact (intervalIntegral.integral_of_le ham.le).trans integral_Ioc_eq_integral_Ioo
  have hEarlyC {t : ℝ} (hmt : m < t) (ht : t ≤ b) : Continuous (early t) := by
    rw [funext (hEarly t)]
    apply continuous_of_dominated (bound := fun _ : ℝ => C * M)
    · intro x
      exact ((hHintegrable (ham.trans hmt) ht x).1.mono_set
        (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hmt.le))).aestronglyMeasurable
    · intro x
      filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
      exact hHbound ht ⟨hs.1, hs.2.trans hmt⟩ x
    · exact integrable_const _
    · filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
      exact (hHc ht).comp
        ((continuous_const (y := (⟨s, hs.1, hs.2.trans hmt⟩ : Ioo a t))).prodMk continuous_id)
  have hProp {d t : ℝ} (hmd : m < d) (hdt : d < t) (ht : t ≤ b) (x : Torus2) :
      early t x = ∫ z, Q d z t x (early d z) := by
    let : NormedAddCommGroup (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
      ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    let L (z : Torus2) := Q d z t x
    have hLc : Continuous L :=
      (hQpair ⟨ham.trans hmd, hdt⟩ ht).comp (continuous_id.prodMk continuous_const)
    have hEq (s : ℝ) (hs : s ∈ Ioo a m) : H t s x = ∫ z, L z (H d s z) := by
      have hsd : s ∈ Ioo a d := ⟨hs.1, hs.2.trans hmd⟩
      have hd := hdt.le.trans ht
      have hAc := hQpair hsd hd
      have hhc := hhSlice hsd hd
      have hJoint : Continuous (fun p : Torus2 × Torus2 =>
          L p.2 (Q s p.1 d p.2 (h s p.1))) :=
        (hLc.comp continuous_snd).clm_apply (hAc.clm_apply (hhc.comp continuous_fst))
      calc
        H t s x = ∫ y, ∫ z, L z (Q s y d z (h s y)) := by
          apply integral_congr_ae
          refine Eventually.of_forall fun y => ?_
          have hColumn : Continuous (fun z => Q s y d z) :=
            hAc.comp (continuous_const.prodMk continuous_id)
          have hComp : Integrable (fun z => (L z).comp (Q s y d z)) volume :=
            (hLc.clm_comp hColumn).integrable_of_hasCompactSupport (.of_compactSpace _)
          change Q s y t x (h s y) = _
          rw [show Q s y t x = ∫ z, (L z).comp (Q s y d z) from
            Proofs.isCovHeatKernelCurv_bracket_comp S hBshift hq (sub_pos.mpr hs.1)
              (sub_lt_sub_right hsd.2 a) (sub_lt_sub_right hdt a) (sub_le_sub_right ht a) y x,
            ContinuousLinearMap.integral_apply hComp]
          rfl
        _ = ∫ z, ∫ y, L z (Q s y d z (h s y)) :=
          integral_integral_swap (hJoint.integrable_of_hasCompactSupport (.of_compactSpace _))
        _ = ∫ z, L z (H d s z) := by
          apply integral_congr_ae
          refine Eventually.of_forall fun z => (L z).integral_comp_comm ?_
          have hRow : Continuous (fun y => Q s y d z) :=
            hAc.comp (continuous_id.prodMk continuous_const)
          exact (hRow.clm_apply hhc).integrable_of_hasCompactSupport (.of_compactSpace _)
    obtain ⟨N, hN⟩ := isCompact_univ.exists_bound_of_continuousOn hLc.continuousOn
    have hProd : Integrable (fun p : ℝ × Torus2 => L p.2 (H d p.1 p.2))
        (μ.prod volume) := by
      refine (integrable_const (N * (C * M))).mono' ?_ ?_
      · dsimp only [μ]
        rw [Measure.restrict_prod_eq_prod_univ]
        exact ((hLc.comp continuous_snd).continuousOn.clm_apply
          (hHon hmd.le (hdt.le.trans ht))).aestronglyMeasurable
            (measurableSet_Ioo.prod MeasurableSet.univ)
      · dsimp only [μ]
        rw [Measure.restrict_prod_eq_prod_univ,
          ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)]
        refine Eventually.of_forall fun p hp => ((L p.2).le_opNorm _).trans ?_
        exact mul_le_mul (hN p.2 (mem_univ _))
          (hHbound (hdt.le.trans ht) ⟨hp.1.1, hp.1.2.trans hmd⟩ p.2)
          (norm_nonneg _) ((norm_nonneg _).trans (hN p.2 (mem_univ _)))
    calc
      early t x = ∫ s, H t s x ∂μ := hEarly t x
      _ = ∫ s, (∫ z, L z (H d s z)) ∂μ := by
        apply integral_congr_ae
        filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo]
          with s hs
        exact hEq s hs
      _ = ∫ z, (∫ s, L z (H d s z) ∂μ) := integral_integral_swap hProd
      _ = ∫ z, Q d z t x (early d z) := by
        apply integral_congr_ae
        refine Eventually.of_forall fun z => ?_
        change (∫ s, L z (H d s z) ∂μ) = L z (early d z)
        rw [hEarly d z]
        exact (L z).integral_comp_comm
          ((hHintegrable (ham.trans hmd) (hdt.le.trans ht) z).1.mono_set
            (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hmd.le)))
  -- Smooth the datum at r using the positive lag from k to r.
  have hSliceK : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      Q k (torusProj p.2) r (torusProj p.1)) :=
    hq.1.comp_contDiff (contDiff_const.prodMk
      (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst)))
      (fun _ => ⟨sub_pos.mpr (ham.trans hmk), sub_lt_sub_right hkr a,
        sub_le_sub_right hrb.le a⟩)
  have hData : ContDiff ℝ (⊤ : ℕ∞) (early r ∘ torusProj) := by
    rw [show early r ∘ torusProj =
        (fun ξ => ∫ z, Q k z r (torusProj ξ) (early k z)) from
      funext fun ξ => hProp hmk hkr hrb.le (torusProj ξ)]
    exact contDiff_torusIntegral_clm_apply_of_continuous
      (K := fun ξ z => Q k z r (torusProj ξ)) hSliceK (hEarlyC hmk (hkr.le.trans hrb.le))
  obtain ⟨φ, hφ, hφr, hφeq⟩ := hq.2 (r - a)
    ⟨sub_pos.mpr har, sub_lt_sub_right hrb a⟩ (early r) hData
  let φa (t : ℝ) := φ (t - a)
  have hφa : IsClassicalSolOn (fun t => covLapCurv S S.bracket (B t)) (Icc r b) φa := by
    have hSet : (fun (t : ℝ) => -a + t) ⁻¹' Icc (r - a) (b - a) = Icc r b := by
      ext t
      simp only [mem_preimage, mem_Icc]
      constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith
    have hs := hφ.comp_const_add (-a)
    rw [hSet] at hs
    have hShift (t : ℝ) : a + (t - a) = t := by ring
    simpa only [φa, neg_add_eq_sub, hShift] using hs
  have hEarly_eq (t : ℝ) (ht : t ∈ Icc r b) (x : Torus2) : early t x = φa t x := by
    rcases ht.1.eq_or_lt with heq | hrt
    · subst t
      exact (congrFun hφr x).symm
    · rw [show φa t x = ∫ z, Q r z t x (early r z) from
        hφeq _ ⟨sub_lt_sub_right hrt a, sub_le_sub_right ht.2 a⟩ x]
      exact hProp hmr hrt ht.2 x
  let late (t : ℝ) (x : Torus2) := ∫ s in m..t, H t s x
  have hLate : IsClassicalSolOn (fun t f x => covLapCurv S S.bracket (B t) f x + h t x)
      (Icc m b) late := by
    have hL := isClassicalSolOn_duhamel_isCovHeatKernelCurv_horizon S
      (hB.mono (fun t ht => show t ∈ Ioc a b from ⟨ham.trans_le ht.1, ht.2⟩))
      (singularStart_curvature_kernel_restart S hq ham.le)
      (hh.mono (prod_mono_left (Icc_subset_Icc_left ham.le)))
    have hShift (t : ℝ) : m - a + (t - m) = t - a := by ring
    simpa only [late, H, Q, hShift] using hL
  have hTotal (t : ℝ) (ht : t ∈ Icc r b) (x : Torus2) :
      (∫ s in a..t, H t s x) = φa t x + late t x := by
    have hmt : m ≤ t := hmr.le.trans ht.1
    have hI := hHintegrable (har.trans_le ht.1) ht.2 x
    have hI₁ : IntervalIntegrable (fun s => H t s x) volume a m := hI.mono_set' (by
      simpa only [uIoc_of_le ham.le, uIoc_of_le (ham.le.trans hmt)] using
        (Ioc_subset_Ioc_right hmt : Ioc a m ⊆ Ioc a t))
    have hI₂ : IntervalIntegrable (fun s => H t s x) volume m t := hI.mono_set' (by
      simpa only [uIoc_of_le hmt, uIoc_of_le (ham.le.trans hmt)] using
        (Ioc_subset_Ioc_left ham.le : Ioc m t ⊆ Ioc a t))
    rw [← intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂]
    exact congrArg (· + late t x) (hEarly_eq t ht x)
  let u (t : ℝ) (x : Torus2) := ∫ s in a..t, H t s x
  change IsClassicalSolOn _ _ u
  have hSub : Icc r b ⊆ Icc m b := Icc_subset_Icc_left hmr.le
  refine ⟨(hφa.1.add (hLate.1.mono (prod_mono_left hSub))).congr
    (fun p hp => hTotal p.1 hp.1 (torusProj p.2)), ?_⟩
  intro t ht x
  have ht' : t ∈ Ioo r b := by simpa only [interior_Icc] using ht
  have ht₁ : t ∈ Icc r b := interior_subset ht
  have ht₂ := hSub ht₁
  have hB₁ : ContDiff ℝ 1 (B t ∘ torusProj) :=
    (contDiff_torusLift_slice hB.1 ⟨har.trans_le ht₁.1, ht₁.2⟩).of_le (by simp)
  have hφ₂ : ContDiff ℝ 2 (φa t ∘ torusProj) :=
    (contDiff_torusLift_slice hφa.1 ht₁).of_le (by simp)
  have hLate₂ : ContDiff ℝ 2 (late t ∘ torusProj) :=
    (contDiff_torusLift_slice hLate.1 ht₂).of_le (by simp)
  have hLap := covLapCurv_sub_of_spatialContDiff S S.bracket
    (u := fun y => φa t y + late t y) hB₁ (hφ₂.add hLate₂) hLate₂ x
  simp only [add_sub_cancel_right] at hLap
  have hLap' := (sub_eq_iff_eq_add.mp hLap.symm)
  have hSlice : u t = fun y => φa t y + late t y := funext (hTotal t ht₁)
  change HasDerivAt (fun s => u s x) (covLapCurv S S.bracket (B t) (u t) x + h t x) t
  rw [hSlice, hLap', add_assoc]
  refine ((hφa.2 t ht x).add (hLate.2 t (interior_mono hSub ht) x)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht'.1 ht'.2] with s hs
  exact hTotal s hs x

/-- Internal (L12548–12561). Use the product derivative proof of
`weighted_energy_integral_le` on every [r, b], where the weight is decreasing.
The boundary term at b is nonnegative, and the term at r tends to zero.
Pass with monotone convergence for nonnegative dissipation and majorant.
The extended bound allows a majorant that is locally integrable but divergent at a. -/
theorem weighted_energy_integral_le_of_Ioc {a b t α β : ℝ} (hab : a < b) (hbt : b < t)
    (hα₀ : 0 < α) (hβ : 0 < β) {E D P Q : ℝ → ℝ}
    (hEc : ContinuousOn E (Ioc a b)) (hDc : ContinuousOn D (Ioc a b))
    (hPc : ContinuousOn P (Ioc a b)) (hQc : ContinuousOn Q (Ioc a b))
    (hEn : ∀ s ∈ Ioc a b, 0 ≤ E s) (hDn : ∀ s ∈ Ioc a b, 0 ≤ D s)
    (hQn : ∀ s ∈ Ioc a b, 0 ≤ Q s)
    (hDeriv : ∀ s ∈ Ioo a b, HasDerivAt E (2 * (P s - D s)) s)
    (hPQ : ∀ s ∈ Ioo a b, (s - a) ^ (-α) * (t - s) ^ β * P s ≤ Q s)
    (hZero : Tendsto (fun s => (s - a) ^ (-α) * (t - s) ^ β * E s) (𝓝[>] a) (𝓝 0)) :
    (∫⁻ s in Ioc a b, ENNReal.ofReal ((s - a) ^ (-α) * (t - s) ^ β * D s)) ≤
      ∫⁻ s in Ioc a b, ENNReal.ofReal (Q s) := by
  let w (s : ℝ) := (s - a) ^ (-α) * (t - s) ^ β
  let w' (s : ℝ) :=
    (-α) * (s - a) ^ (-α - 1) * (t - s) ^ β -
      (s - a) ^ (-α) * (β * (t - s) ^ (β - 1))
  have hlag {s : ℝ} (hs : s ≤ b) : 0 < t - s := sub_pos.mpr (hs.trans_lt hbt)
  have hwn (s : ℝ) (hs : s ∈ Ioc a b) : 0 ≤ w s :=
    mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) _)
      (Real.rpow_nonneg (hlag hs.2).le _)
  have htrunc (r : ℝ) (hr : r ∈ Ioo a b) :
      (∫⁻ s in Ioc r b, ENNReal.ofReal (w s * D s)) ≤
        (∫⁻ s in Ioc a b, ENNReal.ofReal (Q s)) + ENNReal.ofReal (w r * E r / 2) := by
    have hsub : Icc r b ⊆ Ioc a b := fun _ hs => ⟨hr.1.trans_le hs.1, hs.2⟩
    have hleft (e : ℝ) : ContinuousOn (fun s => (s - a) ^ e) (Icc r b) :=
      (continuous_id.sub continuous_const).continuousOn.rpow_const
        (fun s hs => Or.inl (sub_ne_zero.mpr (hr.1.trans_le hs.1).ne'))
    have hright (e : ℝ) : ContinuousOn (fun s => (t - s) ^ e) (Icc r b) :=
      (continuous_const.sub continuous_id).continuousOn.rpow_const
        (fun s hs => Or.inl (hlag hs.2).ne')
    have hw : ContinuousOn w (Icc r b) := (hleft (-α)).mul (hright β)
    have hw' : ContinuousOn w' (Icc r b) :=
      ((continuousOn_const.mul (hleft (-α - 1))).mul (hright β)).sub
        ((hleft (-α)).mul (continuousOn_const.mul (hright (β - 1))))
    let F' (s : ℝ) := (w' s * E s + w s * (2 * (P s - D s))) / 2
    have hFc : ContinuousOn F' (Icc r b) :=
      ((hw'.mul (hEc.mono hsub)).add
        (hw.mul (continuousOn_const.mul ((hPc.sub hDc).mono hsub)))).div_const 2
    have hFi := hFc.intervalIntegrable_of_Icc (μ := volume) hr.2.le
    have hDi : IntervalIntegrable (fun s => w s * D s) volume r b :=
      (hw.mul (hDc.mono hsub)).intervalIntegrable_of_Icc hr.2.le
    have hQi : IntervalIntegrable Q volume r b :=
      (hQc.mono hsub).intervalIntegrable_of_Icc hr.2.le
    have hFTC : (∫ s in r..b, F' s) = w b * E b / 2 - w r * E r / 2 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.2.le
        ((hw.mul (hEc.mono hsub)).div_const 2) _ hFi
      intro s hs
      have hs' : s ∈ Ioo a b := ⟨hr.1.trans hs.1, hs.2⟩
      have h1 := ((hasDerivAt_id s).sub_const a).rpow_const
        (p := -α) (Or.inl (sub_ne_zero.mpr hs'.1.ne'))
      have h2 := ((hasDerivAt_id s).const_sub t).rpow_const
        (p := β) (Or.inl (hlag hs.2.le).ne')
      have hwD : HasDerivAt w (w' s) s :=
        (h1.mul h2).congr_deriv (by dsimp [w']; ring)
      exact (hwD.mul (hDeriv s hs')).div_const 2
    have hcompare := intervalIntegral.integral_mono_on_of_le_Ioo hr.2.le (hDi.add hFi) hQi
      (fun s hs => show w s * D s + F' s ≤ Q s from by
        have hs' : s ∈ Ioc a b := ⟨hr.1.trans hs.1, hs.2.le⟩
        have hw'n : w' s ≤ 0 := by
          unfold w'
          have hd := sub_nonneg.mpr hs'.1.le
          have hτ := (hlag hs'.2).le
          exact sub_nonpos.mpr
            ((mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα₀.le)
                (Real.rpow_nonneg hd _)) (Real.rpow_nonneg hτ _)).trans
              (mul_nonneg (Real.rpow_nonneg hd _)
                (mul_nonneg hβ.le (Real.rpow_nonneg hτ _))))
        have hz := mul_nonpos_of_nonpos_of_nonneg hw'n (hEn s hs')
        dsimp [F']
        linarith [hPQ s ⟨hs'.1, hs.2⟩])
    rw [intervalIntegral.integral_add hDi hFi, hFTC] at hcompare
    have hb : b ∈ Ioc a b := ⟨hab, le_rfl⟩
    have hlast : 0 ≤ w b * E b / 2 := div_nonneg (mul_nonneg (hwn b hb) (hEn b hb)) (by norm_num)
    have hcut : (∫ s in r..b, w s * D s) ≤ (∫ s in r..b, Q s) + w r * E r / 2 := by
      linarith only [hcompare, hlast]
    have hDae : 0 ≤ᵐ[volume.restrict (Ioc r b)] fun s => w s * D s :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
        have hs' := hsub (Ioc_subset_Icc_self hs)
        mul_nonneg (hwn s hs') (hDn s hs')
    have hQae : 0 ≤ᵐ[volume.restrict (Ioc r b)] Q :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => hQn s (hsub (Ioc_subset_Icc_self hs))
    have hcast := ENNReal.ofReal_le_ofReal hcut
    rw [ENNReal.ofReal_add (intervalIntegral.integral_nonneg hr.2.le fun s hs => hQn s (hsub hs))
      (div_nonneg (mul_nonneg (hwn r ⟨hr.1, hr.2.le⟩) (hEn r ⟨hr.1, hr.2.le⟩)) (by norm_num)),
      intervalIntegral.integral_of_le hr.2.le, intervalIntegral.integral_of_le hr.2.le,
      ofReal_integral_eq_lintegral_ofReal hDi.1 hDae,
      ofReal_integral_eq_lintegral_ofReal hQi.1 hQae] at hcast
    exact hcast.trans (add_le_add (lintegral_mono_set (Ioc_subset_Ioc_left hr.1.le)) le_rfl)
  let L := ∫⁻ s in Ioc a b, ENNReal.ofReal (Q s)
  change (∫⁻ s in Ioc a b, ENNReal.ofReal (w s * D s)) ≤ L
  by_cases hL : L = ⊤
  · simp [hL]
  obtain ⟨r, hrAnti, hrMem, hrLim⟩ := exists_seq_strictAnti_tendsto' hab
  have hrWithin : Tendsto r atTop (𝓝[>] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨hrLim, Eventually.of_forall fun k => (hrMem k).1⟩
  have hUnion : (⋃ k, Ioc (r k) b) = Ioc a b := by
    refine subset_antisymm (iUnion_subset fun k => Ioc_subset_Ioc_left (hrMem k).1.le) ?_
    intro s hs
    obtain ⟨k, hk⟩ := (hrLim.eventually_lt_const hs.1).exists
    exact mem_iUnion.mpr ⟨k, hk, hs.2⟩
  have hmono : Monotone (fun k => Ioc (r k) b) :=
    fun _ _ hjk => Ioc_subset_Ioc_left (hrAnti.antitone hjk)
  have hlim : Tendsto (fun k => ∫⁻ s in Ioc (r k) b, ENNReal.ofReal (w s * D s)) atTop
      (𝓝 (∫⁻ s in Ioc a b, ENNReal.ofReal (w s * D s))) := by
    rw [← hUnion, setLIntegral_iUnion_of_directed _ hmono.directed_le]
    exact tendsto_atTop_iSup (fun _ _ hjk => lintegral_mono_set (hmono hjk))
  have herror : Tendsto (fun k => ENNReal.ofReal (w (r k) * E (r k) / 2)) atTop (𝓝 0) := by
    simpa only [w, Function.comp_def, zero_div, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 / 2)).comp ((hZero.comp hrWithin).div_const 2)
  have hupper : Tendsto (fun k => L + ENNReal.ofReal (w (r k) * E (r k) / 2)) atTop (𝓝 L) := by
    simpa only [add_zero] using tendsto_const_nhds.add herror
  exact le_of_tendsto_of_tendsto hlim hupper (Eventually.of_forall fun k => htrunc (r k) (hrMem k))

private theorem singularStart_integral_mul_le_Lp_mul_Lq {f g : Torus2 → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf : Continuous f) (hg : Continuous g)
    (hf₀ : ∀ y, 0 ≤ f y) (hg₀ : ∀ y, 0 ≤ g y) :
    (∫ y, f y * g y) ≤ (∫ y, f y ^ p) ^ (1 / p) * (∫ y, g y ^ q) ^ (1 / q) :=
  integral_mul_le_Lp_mul_Lq_of_nonneg hpq (Eventually.of_forall hf₀) (Eventually.of_forall hg₀)
    (hf.memLp_of_hasCompactSupport (.of_compactSpace _))
    (hg.memLp_of_hasCompactSupport (.of_compactSpace _))

private theorem singularStart_rowIntegral_continuousOn {a b : ℝ} {f : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun z : Icc a b × Torus2 => f z.1 z.2)) :
    ContinuousOn (fun s => ∫ y, f s y) (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun s : Icc a b => ∫ y, f s y)
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ) (f := fun (s : Icc a b) y => f s y)
    hf isCompact_univ

private theorem singularStart_torusPartial_reflect (f : Torus2 → ℝ) (j : Fin 2) (x y : Torus2) :
    torusPartial j (fun z => f (x - z)) y = -torusPartial j f (x - y) := by
  have heq : (fun r : ℝ => f (x - (y + Pi.single j (r : AddCircle (2 * Real.pi))))) =
      (fun r : ℝ => f (x - y + Pi.single j ((-r : ℝ) : AddCircle (2 * Real.pi)))) := by
    funext r
    simp only [AddCircle.coe_neg, Pi.single_neg]
    congr 1
    abel
  unfold torusPartial
  rw [heq]
  simpa only [neg_zero] using
    deriv_comp_neg (fun r : ℝ => f (x - y + Pi.single j (r : AddCircle (2 * Real.pi)))) 0

private theorem singularStart_flatLap_reflect (f : Torus2 → ℝ) (x y : Torus2) :
    flatLap (fun z => f (x - z)) y = flatLap f (x - y) := by
  unfold flatLap
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [funext (singularStart_torusPartial_reflect f j x)]
  rw [show torusPartial j (fun z => -torusPartial j f (x - z)) y =
      -torusPartial j (fun z => torusPartial j f (x - z)) y from by
    simp only [torusPartial, deriv.fun_neg]]
  rw [singularStart_torusPartial_reflect, neg_neg]

private theorem singularStart_backwardHeat_slab {a b t : ℝ} (hbt : b < t) (x : Torus2) :
    ContDiffOn ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) => torusHeatKernel (t - z.1) (x - torusProj z.2))
      (Icc a b ×ˢ univ) ∧
    ∀ s ∈ Ioo a b, ∀ y, HasDerivAt (fun r => torusHeatKernel (t - r) (x - y))
      (-flatLap (fun z => torusHeatKernel (t - s) (x - z)) y) s := by
  constructor
  · obtain ⟨ξ, hξ⟩ := torusProj_surjective x
    let P (z : ℝ × (Fin 2 → ℝ)) := (t - z.1, ξ - z.2)
    have hP : ContDiff ℝ 2 P :=
      (contDiff_const.sub contDiff_fst).prodMk (contDiff_const.sub contDiff_snd)
    have heq : (fun z : ℝ × (Fin 2 → ℝ) =>
        torusHeatKernel (t - z.1) (x - torusProj z.2)) =
        (fun z : ℝ × (Fin 2 → ℝ) => torusHeatKernel z.1 (torusProj z.2)) ∘ P := by
      funext z
      rw [← hξ]
      apply congrArg (torusHeatKernel (t - z.1))
      funext i
      exact (AddCircle.coe_sub (2 * Real.pi) (ξ i) (z.2 i)).symm
    rw [heq]
    exact (contDiffOn_torusHeatKernel_lift.of_le (by simp)).comp hP.contDiffOn
      (fun z hz => ⟨sub_pos.mpr (hz.1.2.trans_lt hbt), mem_univ _⟩)
  · intro s hs y
    rw [singularStart_flatLap_reflect]
    simpa only [mul_neg, mul_one, Function.comp_def] using
      (hasDerivAt_torusHeatKernel_eq_flatLap (sub_pos.mpr (hs.2.trans hbt)) (x - y)).comp s
        ((hasDerivAt_id s).const_sub t)

private theorem singularStart_intervalIntegral_comp_add_left_from_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (a b : ℝ) :
    (∫ r in (0 : ℝ)..b - a, f (a + r)) = ∫ r in a..b, f r := by
  simpa only [add_zero, add_sub_cancel] using
    (intervalIntegral.integral_comp_add_left (a := 0) (b := b - a) f a)

/-- Internal (L12528–12534, L12548–12562). Rework
`exists_integral_weighted_covGradient_duhamel_shift_le` on positive closed slabs.
Use `isClassicalSolOn_duhamel_isCovHeatKernelCurv_of_Ioc` for the same Duhamel field
on every slab and the horizon-restricted core
`exists_integral_norm_rpow_duhamel_isCovHeatKernelCurv_le` for the three smoothing
exponents. Its p = 2 case gives the boundary squeeze, and the decreasing-weight
estimate passes to an extended integral via `weighted_energy_integral_le_of_Ioc`.
Use the endpoint L∞ heat-kernel estimate at l = 1/2. -/
theorem exists_integral_weighted_covGradient_duhamel_le_of_Ioc {α β l : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hβ : 0 < β) (hl₀ : 0 < l) (hl : l ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {a σ t : ℝ}
      {B : ℝ → Torus2 → OneFormVal 𝔤}
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {h u : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc a σ) B →
      IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => B (a + τ)) q →
      a < σ → σ < t → t ≤ a + 2 →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => h z.1 (torusProj z.2))
        (Icc a σ ×ˢ univ) →
      IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) volume a σ →
      (∀ s ∈ Ioc a σ, ∀ x', u s x' = ∫ r in a..s, ∫ y, q (r - a) y (s - a) x' (h r y)) →
      ∀ x : Torus2,
        let H := ∫⁻ r in Ioc a σ, ∫⁻ y, ‖h r y‖ₑ ^ 2
        (∫⁻ s in Ioc a σ, ENNReal.ofReal ((s - a) ^ (-α) * (t - s) ^ β) *
            ∫⁻ y, ENNReal.ofReal (torusHeatKernel (t - s) (x - y)) * ∑ i : Fin 2, ∑ j : Fin 2,
              ‖covD S.bracket (B s) j (fun z => u s z i) y‖ₑ ^ 2) ≤
          ENNReal.ofReal C * ENNReal.ofReal (Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
              ∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖)) ^ 2 *
            ∫⁻ s in Ioc a σ, ENNReal.ofReal ((s - a) ^ (-α + l) * (t - s) ^ (β - l)) *
              (ENNReal.ofReal ‖S.bracket.toContinuousBilinearMap‖ *
                  ENNReal.ofReal (⨆ z : Torus2, ‖curvature S (B s) z 0 1‖) * H +
                ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) *
                  (∫⁻ y, ‖h s y‖ₑ ^ 2) ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ)) := by
  have hp₂ : 2 ≤ 2 / l := (le_div_iff₀ hl₀).2 (by linarith)
  have hp₁ : 2 ≤ 1 / l := (le_div_iff₀ hl₀).2 (by linarith)
  obtain ⟨C₂, hC₂, hU₂⟩ := exists_integral_norm_rpow_duhamel_isCovHeatKernelCurv_le
    (n := n) (𝔤 := 𝔤) (V := V) (2 / l) hp₂
  obtain ⟨C₁, hC₁, hU₁⟩ := exists_integral_norm_rpow_duhamel_isCovHeatKernelCurv_le
    (n := n) (𝔤 := 𝔤) (V := V) (1 / l) hp₁
  obtain ⟨C₀, hC₀, hU₀⟩ := exists_integral_norm_rpow_duhamel_isCovHeatKernelCurv_le
    (n := n) (𝔤 := 𝔤) (V := V) 2 le_rfl
  obtain ⟨L, hL, hKernel⟩ := exists_torusHeatKernel_sub_integral_rpow_le
  let A := L ^ l * C₂ ^ 2
  let M := L ^ (1 / 2 + l) * C₁
  let C := max (2 * A) M
  have hM : 0 < M := by dsimp [M]; positivity
  have hC : 0 < C := hM.trans_le (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro S a σ t B q h u hB hq haσ hσt ht hh hInt hu x
  let K (s : ℝ) (y : Torus2) := torusHeatKernel (t - s) (x - y)
  let R (s : ℝ) (y : Torus2) := Proofs.curvatureHeatPotential S S.bracket (B s) y
  let E (s : ℝ) := ∫ y, K s y * ‖u s y‖ ^ 2
  let gradSq (s : ℝ) (y : Torus2) := ∑ i : Fin 2, ∑ j : Fin 2,
    ‖covD S.bracket (B s) j (fun z => u s z i) y‖ ^ 2
  let D (s : ℝ) := ∫ y, K s y * gradSq s y
  let U (s : ℝ) := ∫ y, K s y * inner ℝ (u s y) (R s y (u s y))
  let J (s : ℝ) := ∫ y, K s y * inner ℝ (u s y) (h s y)
  let F (s : ℝ) := ⨆ y : Torus2, ‖curvature S (B s) y 0 1‖
  let N := ‖S.bracket.toContinuousBilinearMap‖
  let Hs (s : ℝ) := ∫ y, ‖h s y‖ ^ 2
  let H := ∫ s in a..σ, Hs s
  let G := Real.exp (2 * N * ∫ s in a..σ, F s)
  let rhs (s : ℝ) := (s - a) ^ (-α + l) * (t - s) ^ (β - l) *
    (N * F s * H + (t - s) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Hs s) * Real.sqrt H)
  have hhC := continuous_torusLift_slab (f := h) hh.continuousOn
  have hhOn : ContinuousOn (fun z : ℝ × Torus2 => h z.1 z.2) (Icc a σ ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hhC.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk
      (fun z => z.2.1)).prodMk (continuous_snd.comp continuous_subtype_val))
  have hHs : ContinuousOn Hs (Icc a σ) := singularStart_rowIntegral_continuousOn (hhC.norm.pow 2)
  have hHs₀ (s : ℝ) : 0 ≤ Hs s := integral_nonneg fun _ => sq_nonneg _
  have hH₀ : 0 ≤ H := intervalIntegral.integral_nonneg_of_forall haσ.le hHs₀
  have hF₀ (s : ℝ) : 0 ≤ F s := Real.iSup_nonneg fun _ => norm_nonneg _
  have hN : 0 ≤ N := norm_nonneg S.bracket.toContinuousBilinearMap
  have hG : 1 ≤ G := Real.one_le_exp_iff.mpr
    (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg_of_forall haσ.le hF₀))
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  -- Translate the smoothing estimate from zero and bound its curvature factor by the full slab.
  have hT : σ - a ≤ 2 := by linarith
  have hT₀ : 0 < σ - a := sub_pos.mpr haσ
  have hBshift : IsYMFlowOn S (Ioc 0 (σ - a)) (fun r => B (a + r)) :=
    (hB.comp_const_add a).mono fun r hr =>
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hFin : IntervalIntegrable F volume a σ := hInt
  have hFshift : IntervalIntegrable (fun r => F (a + r)) volume 0 (σ - a) := by
    simpa only [sub_self] using hFin.comp_add_left a
  have hhShift : ContinuousOn (fun z : ℝ × Torus2 => h (a + z.1) z.2)
      (Icc 0 (σ - a) ×ˢ univ) := by
    refine hhOn.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn ?_
    intro z hz
    change (a + z.1, z.2) ∈ Icc a σ ×ˢ univ
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, mem_univ _⟩
  have hexp {s : ℝ} (hs : s ∈ Ioc a σ) :
      Real.exp (2 * N * ∫ r in a..s, F r) ≤ G := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval le_rfl hs.1.le hs.2
        (ae_of_all _ hF₀) hFin) (by positivity)
  have hsmooth (s : ℝ) (hs : s ∈ Ioc a σ) (p c k : ℝ)
      (hp : 0 < p) (hc : 0 < c) (hk : 0 ≤ k)
      (hb : (∫ y, ‖∫ r in (0 : ℝ)..min (s - a) (σ - a),
          ∫ z, q r z (s - a) y (h (a + r) z)‖ ^ p) ≤
        (c * Real.exp (2 * N * ∫ r in (0 : ℝ)..s - a, F (a + r)) *
          (min (s - a) (σ - a)) ^ (1 / p)) ^ p *
          (∫ r in (0 : ℝ)..σ - a, Hs (a + r)) ^ (p / 2)) :
      (∫ y, ‖u s y‖ ^ p) ^ (k / p) ≤ (c * G) ^ k * (s - a) ^ (k / p) * H ^ (k / 2) := by
    have hDuhamel (y : Torus2) :
        (∫ r in (0 : ℝ)..s - a, ∫ z, q r z (s - a) y (h (a + r) z)) = u s y := by
      rw [hu s hs y]
      simpa only [add_sub_cancel_left] using singularStart_intervalIntegral_comp_add_left_from_zero
        (fun r => ∫ z, q (r - a) z (s - a) y (h r z)) a s
    rw [min_eq_left (sub_le_sub_right hs.2 a),
      singularStart_intervalIntegral_comp_add_left_from_zero F a s,
      singularStart_intervalIntegral_comp_add_left_from_zero Hs a σ] at hb
    simp only [hDuhamel] at hb
    have hd := sub_pos.mpr hs.1
    refine weighted_root_smoothing (integral_nonneg fun _ => by positivity) (by positivity)
      hH₀ hd hp hk (hb.trans ?_)
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp hs) hc.le)
        (Real.rpow_nonneg hd.le _)) hp.le) (Real.rpow_nonneg hH₀ _)
  have hlag {s : ℝ} (hs : s ≤ σ) : 0 < t - s := sub_pos.mpr (hs.trans_lt hσt)
  have hlag₂ {s : ℝ} (hs : a ≤ s) : t - s ≤ 2 := by linarith
  have hKn (s : ℝ) (hs : s ≤ σ) (y : Torus2) : 0 ≤ K s y :=
    (torusHeatKernel_pos (hlag hs) _).le
  have hEn (s : ℝ) (hs : s ∈ Ioc a σ) : 0 ≤ E s :=
    integral_nonneg fun y => mul_nonneg (hKn s hs.2 y) (sq_nonneg _)
  have hDn (s : ℝ) (hs : s ∈ Ioc a σ) : 0 ≤ D s :=
    integral_nonneg fun y => mul_nonneg (hKn s hs.2 y) (by dsimp [gradSq]; positivity)
  -- Interior closed slabs supply the row continuity and the energy derivative.
  have hSlabIndex {s : ℝ} (hs : s ∈ Ioc a σ) : ∃ r : ℝ, a < r ∧ r < σ ∧ r < s := by
    obtain ⟨r, har, hrs⟩ := exists_between hs.1
    exact ⟨r, har, hrs.trans_le hs.2, hrs⟩
  have hslabCont {f : ℝ → ℝ} (hf : ∀ r ∈ Ioo a σ, ContinuousOn f (Icc r σ)) :
      ContinuousOn f (Ioc a σ) := by
    intro s hs
    obtain ⟨r, har, hrσ, hrs⟩ := hSlabIndex hs
    apply (hf r ⟨har, hrσ⟩ s ⟨hrs.le, hs.2⟩).mono_of_mem_nhdsWithin
    exact mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hrs))
      self_mem_nhdsWithin) (fun _ hz => ⟨hz.1.le, hz.2.2⟩)
  have hsub {r : ℝ} (hr : r ∈ Ioo a σ) : Icc r σ ⊆ Ioc a σ :=
    fun _ hs => ⟨hr.1.trans_le hs.1, hs.2⟩
  have hBs {r : ℝ} (hr : r ∈ Ioo a σ) :=
    (hB.1.mono (prod_mono (hsub hr) Subset.rfl)).of_le
      (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
  have hsol {r : ℝ} (hr : r ∈ Ioo a σ) :
      IsClassicalSolOn (fun s f y => covLapCurv S S.bracket (B s) f y + h s y) (Icc r σ) u := by
    let v (s : ℝ) (y : Torus2) := ∫ p in a..s, ∫ z, q (p - a) z (s - a) y (h p z)
    have hv : IsClassicalSolOn _ (Icc r σ) v :=
      isClassicalSolOn_duhamel_isCovHeatKernelCurv_of_Ioc S hr.1 hr.2 hB hq hh hInt
    have huv (s : ℝ) (hs : s ∈ Icc r σ) : u s = v s := funext (hu s (hsub hr hs))
    refine ⟨hv.1.congr (fun z hz => congrFun (huv z.1 hz.1) _), ?_⟩
    intro s hs y
    have hs' : s ∈ Ioo r σ := by simpa only [interior_Icc] using hs
    rw [huv s (Ioo_subset_Icc_self hs')]
    apply (hv.2 s hs y).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hs'.1 hs'.2] with p hp
    exact congrFun (huv p hp) y
  have hhCr {r : ℝ} (hr : r ∈ Ioo a σ) :=
    continuous_torusLift_slab (f := h)
      (hh.continuousOn.mono (prod_mono (Icc_subset_Icc_left hr.1.le) Subset.rfl))
  have huC {r : ℝ} (hr : r ∈ Ioo a σ) :=
    continuous_torusLift_slab (f := u) (hsol hr).1.continuousOn
  have hKC {r : ℝ} (_hr : r ∈ Ioo a σ) :=
    continuous_torusLift_slab (f := K)
      (singularStart_backwardHeat_slab (a := r) hσt x).1.continuousOn
  have hcurv {r : ℝ} (hr : r ∈ Ioo a σ) := continuous_curvature_on_torus_slab S hr.2 (hBs hr)
  have hFrow {r : ℝ} (hr : r ∈ Ioo a σ) :
      ContinuousOn F (Icc r σ) ∧
        ∀ s ∈ Icc r σ, ∀ y, ‖curvature S (B s) y 0 1‖ ≤ F s :=
    continuousOn_iSup_norm_torus_slab (F := fun s y => curvature S (B s) y 0 1)
      ((continuous_apply 1).comp ((continuous_apply 0).comp (hcurv hr)))
  have hRC {r : ℝ} (hr : r ∈ Ioo a σ) :
      Continuous (fun z : Icc r σ × Torus2 => R z.1 z.2) := by
    change Continuous (fun z : Icc r σ × Torus2 =>
      (2 : ℝ) • Proofs.curvatureHeatAction S.bracket (curvature S (B z.1) z.2))
    exact ((Proofs.curvatureHeatAction S.bracket).continuous.comp (hcurv hr)).const_smul (2 : ℝ)
  have hUC {r : ℝ} (hr : r ∈ Ioo a σ) :=
    (hKC hr).mul ((huC hr).inner ((hRC hr).clm_apply (huC hr)))
  have hJC {r : ℝ} (hr : r ∈ Ioo a σ) := (hKC hr).mul ((huC hr).inner (hhCr hr))
  have hDC {r : ℝ} (hr : r ∈ Ioo a σ) :
      Continuous (fun z : Icc r σ × Torus2 => K z.1 z.2 * gradSq z.1 z.2) :=
    (hKC hr).mul (weighted_continuous_covGradient_sq hr.2 S.bracket (hBs hr)
      ((hsol hr).1.of_le (by simp)))
  have hEc : ContinuousOn E (Ioc a σ) := hslabCont fun _ hr =>
    singularStart_rowIntegral_continuousOn ((hKC hr).mul ((huC hr).norm.pow 2))
  have hDc : ContinuousOn D (Ioc a σ) := hslabCont fun _ hr =>
    singularStart_rowIntegral_continuousOn (hDC hr)
  have hPc : ContinuousOn (fun s => U s + J s) (Ioc a σ) := hslabCont fun _ hr =>
    (singularStart_rowIntegral_continuousOn (hUC hr)).add
      (singularStart_rowIntegral_continuousOn (hJC hr))
  have hFc : ContinuousOn F (Ioc a σ) := hslabCont fun _ hr => (hFrow hr).1
  have hEd (s : ℝ) (hs : s ∈ Ioo a σ) :
      HasDerivAt E (2 * (U s + J s - D s)) s := by
    obtain ⟨r, har, hrσ, hrs⟩ := hSlabIndex (Ioo_subset_Ioc_self hs)
    have hr : r ∈ Ioo a σ := ⟨har, hrσ⟩
    have hsol' : IsClassicalSolOn
        (fun p f y => covLapOneForm S.bracket (B p) f y + R p y (f y) + h p y) (Icc r σ) u := by
      convert hsol hr using 3
      funext y
      simp only [R, Proofs.curvatureHeatPotential_apply, covLapCurv]
    obtain ⟨hK, hKb⟩ := singularStart_backwardHeat_slab (a := r) hσt x
    have hd := Proofs.hasDerivAt_integral_weighted_oneForm_norm_sq_forced
      S.bracket S.inner_bracket_left hrσ (hBs hr) (hRC hr) (hhCr hr) hsol' hK hKb ⟨hrs, hs.2⟩
    change HasDerivAt E (2 * U s + 2 * J s - 2 * D s) s at hd
    convert hd using 1
    ring
  have hright (e : ℝ) : ContinuousOn (fun s => (t - s) ^ e) (Icc a σ) :=
    (continuous_const.sub continuous_id).continuousOn.rpow_const
      (fun _ hs => Or.inl (hlag hs.2).ne')
  -- The p = 2 estimate gives a factor of s - a before multiplying by the time weight.
  have hBoundary : Tendsto (fun s => (s - a) ^ (-α) * (t - s) ^ β * E s)
      (𝓝[>] a) (𝓝 0) := by
    let f (s : ℝ) := L * (C₀ * G) ^ 2 * H * ((s - a) ^ (1 - α) * (t - s) ^ (β - 1))
    have hf : ContinuousOn f (Icc a σ) := continuousOn_const.mul
      (((continuous_id.sub continuous_const).continuousOn.rpow_const
        (fun _ _ => Or.inr (by linarith))).mul (hright _))
    have hlim : Tendsto f (𝓝[>] a) (𝓝 0) := by
      have hc := hf a (left_mem_Icc.mpr haσ.le)
      rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE haσ] at hc
      simpa only [f, sub_self, Real.zero_rpow (by linarith : 1 - α ≠ 0), zero_mul, mul_zero]
        using hc.mono_left (nhdsWithin_mono a Ioi_subset_Ici_self)
    rw [← nhdsWithin_Ioc_eq_nhdsGT haσ] at hlim ⊢
    apply tendsto_const_nhds.squeeze' hlim
    · exact eventually_mem_nhdsWithin.mono fun s hs =>
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) _)
          (Real.rpow_nonneg (hlag hs.2).le _)) (hEn s hs)
    · filter_upwards [eventually_mem_nhdsWithin (a := a) (s := Ioc a σ)] with s hs
      have hd := sub_pos.mpr hs.1
      have hτ := hlag hs.2
      have hLp := hsmooth s hs 2 C₀ 2 (by norm_num) hC₀ (by norm_num)
        (hU₀ S hBshift hq hT hFshift hT₀ hd (sub_le_sub_right hs.2 a) hhShift)
      norm_num [Real.rpow_two] at hLp
      have hle : E s ≤ L / (t - s) * ∫ y, ‖u s y‖ ^ 2 := by
        obtain ⟨r, har, hrσ, hrs⟩ := hSlabIndex hs
        have hr : r ∈ Ioo a σ := ⟨har, hrσ⟩
        let row (y : Torus2) : Icc r σ × Torus2 := (⟨s, hrs.le, hs.2⟩, y)
        have hrow : Continuous row := continuous_const.prodMk continuous_id
        have huc := (huC hr).comp hrow
        have hKc := (hKC hr).comp hrow
        rw [← integral_const_mul]
        apply integral_mono
          ((hKc.mul (huc.norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
          ((continuous_const.mul (huc.norm.pow 2)).integrable_of_hasCompactSupport
            (.of_compactSpace _))
        intro y
        exact mul_le_mul_of_nonneg_right
          ((hKernel _ hτ (hlag₂ hs.1.le) x).1 y) (sq_nonneg _)
      calc
        _ ≤ (s - a) ^ (-α) * (t - s) ^ β * (L / (t - s) * ((C₀ * G) ^ 2 * (s - a) * H)) :=
          mul_le_mul_of_nonneg_left
            (hle.trans (mul_le_mul_of_nonneg_left hLp (by positivity))) (by positivity)
        _ = f s := by
          have hd' := Real.rpow_add hd (-α) 1
          have hτ' := Real.rpow_add hτ β (-1)
          rw [Real.rpow_one, show -α + 1 = 1 - α by ring] at hd'
          rw [Real.rpow_neg_one, ← sub_eq_add_neg] at hτ'
          dsimp [f]
          rw [hd', hτ', div_eq_mul_inv]
          ring
  have haPow₀ (s : ℝ) (hs : a ≤ s) (e : ℝ) : 0 ≤ (s - a) ^ e :=
    Real.rpow_nonneg (sub_nonneg.mpr hs) e
  have htPow₀ (s : ℝ) (hs : s ≤ σ) (e : ℝ) : 0 ≤ (t - s) ^ e :=
    Real.rpow_nonneg (hlag hs).le e
  have hCurv₀ (s : ℝ) : 0 ≤ N * F s * H := mul_nonneg (mul_nonneg hN (hF₀ s)) hH₀
  have hForce₀ (s : ℝ) (hs : s ≤ σ) :
      0 ≤ (t - s) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Hs s) * Real.sqrt H :=
    mul_nonneg (mul_nonneg (htPow₀ s hs _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hRhs₀ (s : ℝ) (hs : s ∈ Ioc a σ) : 0 ≤ rhs s :=
    mul_nonneg (mul_nonneg (haPow₀ s hs.1.le _) (htPow₀ s hs.2 _))
      (add_nonneg (hCurv₀ s) (hForce₀ s hs.2))
  have hQc : ContinuousOn (fun s => C * G ^ 2 * rhs s) (Ioc a σ) := by
    have htPow (e : ℝ) := (hright e).mono (Ioc_subset_Icc_self (a := a) (b := σ))
    have haPow : ContinuousOn (fun s => (s - a) ^ (-α + l)) (Ioc a σ) :=
      (continuous_id.sub continuous_const).continuousOn.rpow_const
        (fun _ hs => Or.inl (sub_ne_zero.mpr hs.1.ne'))
    have hHsc := hHs.mono Ioc_subset_Icc_self
    exact continuousOn_const.mul ((haPow.mul (htPow _)).mul
      (((continuousOn_const.mul hFc).mul continuousOn_const).add
        (((htPow _).mul (Real.continuous_sqrt.comp_continuousOn hHsc)).mul continuousOn_const)))
  have hPQ (s : ℝ) (hs : s ∈ Ioo a σ) :
      (s - a) ^ (-α) * (t - s) ^ β * (U s + J s) ≤ C * G ^ 2 * rhs s := by
    have hsi : s ∈ Ioc a σ := Ioo_subset_Ioc_self hs
    have hτ := hlag hs.2.le
    have hd := sub_pos.mpr hs.1
    obtain ⟨r, har, hrσ, hrs⟩ := hSlabIndex hsi
    have hr : r ∈ Ioo a σ := ⟨har, hrσ⟩
    have hs' : s ∈ Icc r σ := ⟨hrs.le, hsi.2⟩
    let row (y : Torus2) : Icc r σ × Torus2 := (⟨s, hs'⟩, y)
    have hrow : Continuous row := continuous_const.prodMk continuous_id
    have hKn' := hKn s hsi.2
    have hKc : Continuous (K s) := (hKC hr).comp hrow
    have huc : Continuous (u s) := (huC hr).comp hrow
    have hhc : Continuous (h s) := (hhCr hr).comp hrow
    obtain ⟨hSup, hLp⟩ := hKernel _ hτ (hlag₂ hs.1.le) x
    have hSp₂ := hsmooth s hsi (2 / l) C₂ 2 (by linarith) hC₂ (by norm_num)
      (hU₂ S hBshift hq hT hFshift hT₀ hd (sub_le_sub_right hsi.2 a) hhShift)
    have he₂ : 2 / (2 / l) = l := by field_simp
    rw [he₂] at hSp₂
    norm_num [Real.rpow_two] at hSp₂
    have hElp := (weighted_torus_energy_le hL hτ hl₀ hl hKc huc.norm hKn'
      (fun y => norm_nonneg (u s y)) hLp).trans
        (mul_le_mul_of_nonneg_left hSp₂ (by positivity))
    have hEbound : E s ≤ A * G ^ 2 * ((s - a) ^ l * (t - s) ^ (-l)) * H := by
      refine hElp.trans_eq ?_
      dsimp [A]
      ring
    have hPotential : U s ≤ (2 * N * F s) * E s := by
      dsimp only [U, E]
      rw [← integral_const_mul]
      apply integral_mono
        (((hUC hr).comp hrow).integrable_of_hasCompactSupport (.of_compactSpace _))
        ((continuous_const.mul (hKc.mul (huc.norm.pow 2))).integrable_of_hasCompactSupport
          (.of_compactSpace _))
      intro y
      have hp := (Proofs.norm_curvatureHeatPotential_bracket_le S (B s) y).trans
        (mul_le_mul_of_nonneg_left ((hFrow hr).2 s hs' y) (by positivity : 0 ≤ 2 * N))
      have hinner := (real_inner_le_norm (u s y) (R s y (u s y))).trans
        (mul_le_mul_of_nonneg_left
          (((R s y).le_opNorm (u s y)).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _)))
          (norm_nonneg _))
      calc
        K s y * inner ℝ (u s y) (R s y (u s y)) ≤
            K s y * (‖u s y‖ * (2 * N * F s * ‖u s y‖)) :=
          mul_le_mul_of_nonneg_left hinner (hKn' y)
        _ = _ := by dsimp; ring
    have hSp₁ := hsmooth s hsi (1 / l) C₁ 1 (by linarith) hC₁ (by norm_num)
      (hU₁ S hBshift hq hT hFshift hT₀ hd (sub_le_sub_right hsi.2 a) hhShift)
    rw [show 1 / (1 / l) = l by simp, Real.rpow_one] at hSp₁
    have hKulp := (weighted_torus_L2_le hL hτ hl₀ hl hKc huc.norm hKn'
      (fun y => norm_nonneg (u s y)) hSup hLp).trans
        (mul_le_mul_of_nonneg_left hSp₁ (by positivity))
    have hForce : J s ≤ M * G * ((s - a) ^ l * (t - s) ^ (-(1 / 2 + l))) *
        Real.sqrt (Hs s) * Real.sqrt H := by
      have hcs := singularStart_integral_mul_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (hKc.mul huc.norm) hhc.norm (fun y => mul_nonneg (hKn' y) (norm_nonneg _))
        (fun y => norm_nonneg (h s y))
      simp only [Real.rpow_two] at hcs
      have hinner : J s ≤ ∫ y, (K s y * ‖u s y‖) * ‖h s y‖ := by
        apply integral_mono
          (((hJC hr).comp hrow).integrable_of_hasCompactSupport (.of_compactSpace _))
          (((hKc.mul huc.norm).mul hhc.norm).integrable_of_hasCompactSupport (.of_compactSpace _))
        intro y
        change K s y * inner ℝ (u s y) (h s y) ≤ (K s y * ‖u s y‖) * ‖h s y‖
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (real_inner_le_norm (u s y) (h s y)) (hKn' y)
      refine (hinner.trans (hcs.trans (mul_le_mul_of_nonneg_right hKulp ?_))).trans_eq ?_
      · exact Real.rpow_nonneg (hHs₀ s) _
      · dsimp [M, Hs]
        simp only [Real.sqrt_eq_rpow]
        ring
    let w := (s - a) ^ (-α) * (t - s) ^ β
    let T := (s - a) ^ (-α + l) * (t - s) ^ (β - l)
    let P := N * F s * H
    let Q := (t - s) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Hs s) * Real.sqrt H
    have hw : 0 ≤ w := by dsimp [w]; positivity
    have hT : 0 ≤ T := by dsimp [T]; positivity
    have hP : 0 ≤ P := mul_nonneg (mul_nonneg hN (hF₀ s)) hH₀
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have hupp := hPotential.trans (mul_le_mul_of_nonneg_left hEbound
      (by have := hF₀ s; positivity))
    have hwT : w * ((s - a) ^ l * (t - s) ^ (-l)) = T := by
      dsimp [w, T]
      rw [show β - l = β + -l by ring, Real.rpow_add hd, Real.rpow_add hτ]
      ring
    change w * (U s + J s) ≤ C * G ^ 2 * (T * (P + Q))
    calc
      _ ≤ w * ((2 * N * F s) * (A * G ^ 2 * ((s - a) ^ l * (t - s) ^ (-l)) * H) +
          M * G * ((s - a) ^ l * (t - s) ^ (-(1 / 2 + l))) *
            Real.sqrt (Hs s) * Real.sqrt H) :=
        mul_le_mul_of_nonneg_left (add_le_add hupp hForce) hw
      _ = (2 * A) * G ^ 2 * (T * P) + M * G * (T * Q) := by
        rw [show -(1 / 2 + l) = -l + -(1 / 2 : ℝ) by ring, Real.rpow_add hτ, ← hwT]
        dsimp [P, Q]
        ring
      _ ≤ C * G ^ 2 * (T * P) + C * G ^ 2 * (T * Q) := by
        apply add_le_add
        · gcongr
          exact le_max_left _ _
        · gcongr
          · exact le_max_right _ _
          · exact le_self_pow₀ hG (by norm_num)
      _ = _ := by ring
  have hEnergy := weighted_energy_integral_le_of_Ioc haσ hσt hα₀ hβ hEc hDc hPc hQc hEn hDn
    (fun s hs => mul_nonneg (mul_nonneg hC.le (sq_nonneg _)) (hRhs₀ s hs)) hEd hPQ hBoundary
  -- Convert the spatial integrals and the majorant on Ioc a σ.
  let Hsₑ (s : ℝ) := ∫⁻ y, ‖h s y‖ₑ ^ 2
  let Hₑ := ∫⁻ s in Ioc a σ, Hsₑ s
  have hMem : ∀ᵐ s ∂(volume.restrict (Ioc a σ)), s ∈ Ioc a σ :=
    self_mem_ae_restrict measurableSet_Ioc
  have hHsInt (s : ℝ) (hs : s ∈ Icc a σ) : Integrable (fun y => ‖h s y‖ ^ 2) := by
    have hrow : Continuous (h s) :=
      hhC.comp ((continuous_const (y := (⟨s, hs⟩ : Icc a σ))).prodMk continuous_id)
    exact (hrow.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hHsₑ (s : ℝ) (hs : s ∈ Icc a σ) : ENNReal.ofReal (Hs s) = Hsₑ s := by
    dsimp only [Hs]
    rw [ofReal_integral_eq_lintegral_ofReal (hHsInt s hs) (ae_of_all _ fun _ => sq_nonneg _)]
    simp only [Hsₑ, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hHₑ : ENNReal.ofReal H = Hₑ := by
    dsimp only [H]
    rw [intervalIntegral.integral_of_le haσ.le, ofReal_integral_eq_lintegral_ofReal
      (hHs.intervalIntegrable_of_Icc haσ.le).1 (ae_of_all _ hHs₀)]
    apply lintegral_congr_ae
    exact hMem.mono fun s hs => hHsₑ s (Ioc_subset_Icc_self hs)
  have hDₑ (s : ℝ) (hs : s ∈ Ioc a σ) :
      ENNReal.ofReal (D s) =
        ∫⁻ y, ENNReal.ofReal (K s y) * ∑ i : Fin 2, ∑ j : Fin 2,
          ‖covD S.bracket (B s) j (fun z => u s z i) y‖ₑ ^ 2 := by
    obtain ⟨r, har, hrσ, hrs⟩ := hSlabIndex hs
    have hr : r ∈ Ioo a σ := ⟨har, hrσ⟩
    let row (y : Torus2) : Icc r σ × Torus2 := (⟨s, hrs.le, hs.2⟩, y)
    have hrow : Continuous row := continuous_const.prodMk continuous_id
    have hrowInt : Integrable (fun y => K s y * gradSq s y) :=
      ((hDC hr).comp hrow).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hrow₀ (y : Torus2) : 0 ≤ K s y * gradSq s y :=
      mul_nonneg (hKn s hs.2 y) (by dsimp [gradSq]; positivity)
    dsimp only [D]
    rw [ofReal_integral_eq_lintegral_ofReal hrowInt (ae_of_all _ hrow₀)]
    apply lintegral_congr
    intro y
    rw [ENNReal.ofReal_mul (hKn s hs.2 y)]
    congr 1
    simp only [gradSq, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg
      fun _ _ => sq_nonneg _), ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  let rhsₑ (s : ℝ) := ENNReal.ofReal ((s - a) ^ (-α + l) * (t - s) ^ (β - l)) *
    (ENNReal.ofReal N * ENNReal.ofReal (F s) * Hₑ +
      ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * (Hsₑ s) ^ (1 / 2 : ℝ) * Hₑ ^ (1 / 2 : ℝ))
  have hRhsₑ (s : ℝ) (hs : s ∈ Ioc a σ) : ENNReal.ofReal (rhs s) = rhsₑ s := by
    have hSqrt : ENNReal.ofReal (Real.sqrt H) = Hₑ ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_rpow_of_nonneg hH₀ (by norm_num : (0 : ℝ) ≤ 1 / 2), hHₑ]
    have hSqrtRow : ENNReal.ofReal (Real.sqrt (Hs s)) = (Hsₑ s) ^ (1 / 2 : ℝ) := by
      dsimp only [Hs]
      rw [ofReal_sqrt_integral_eq_lintegral_rpow_half (hHsInt s (Ioc_subset_Icc_self hs))
        (ae_of_all _ fun _ => sq_nonneg _)]
      simp only [Hsₑ, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    dsimp only [rhs, rhsₑ]
    rw [ENNReal.ofReal_mul (mul_nonneg (haPow₀ s hs.1.le (-α + l)) (htPow₀ s hs.2 (β - l))),
      ENNReal.ofReal_add (hCurv₀ s) (hForce₀ s hs.2),
      ENNReal.ofReal_mul (mul_nonneg hN (hF₀ s)), ENNReal.ofReal_mul hN, hHₑ,
      ENNReal.ofReal_mul (mul_nonneg (htPow₀ s hs.2 (-(1 / 2 : ℝ))) (Real.sqrt_nonneg (Hs s))),
      ENNReal.ofReal_mul (htPow₀ s hs.2 (-(1 / 2 : ℝ))), hSqrtRow, hSqrt]
  have hLeft : (∫⁻ s in Ioc a σ, ENNReal.ofReal ((s - a) ^ (-α) * (t - s) ^ β * D s)) =
      ∫⁻ s in Ioc a σ, ENNReal.ofReal ((s - a) ^ (-α) * (t - s) ^ β) *
        ∫⁻ y, ENNReal.ofReal (K s y) * ∑ i : Fin 2, ∑ j : Fin 2,
          ‖covD S.bracket (B s) j (fun z => u s z i) y‖ₑ ^ 2 := by
    apply lintegral_congr_ae
    refine hMem.mono fun s hs => ?_
    dsimp only []
    rw [ENNReal.ofReal_mul (mul_nonneg (haPow₀ s hs.1.le (-α)) (htPow₀ s hs.2 β)), hDₑ s hs]
  have hRight : (∫⁻ s in Ioc a σ, ENNReal.ofReal (C * G ^ 2 * rhs s)) =
      ENNReal.ofReal C * ENNReal.ofReal G ^ 2 * ∫⁻ s in Ioc a σ, rhsₑ s := by
    calc
      _ = ∫⁻ s in Ioc a σ, ENNReal.ofReal (C * G ^ 2) * rhsₑ s := by
        apply lintegral_congr_ae
        refine hMem.mono fun s hs => ?_
        dsimp only []
        rw [ENNReal.ofReal_mul (mul_nonneg hC.le (sq_nonneg G)), hRhsₑ s hs]
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hC.le,
          ENNReal.ofReal_pow hG₀]
  rw [hLeft, hRight] at hEnergy
  exact hEnergy

private theorem singularStart_integral_eighth_weight_sq_le {a σ t : ℝ}
    (haσ : a < σ) (hσt : σ < t) :
    (∫ s in a..σ, ((s - a) ^ (1 / 8 : ℝ) * (t - s) ^ (-(3 / 8 : ℝ))) ^ 2) ≤
      (2 * ((σ - a) ^ (1 / 8 : ℝ) * (t - a) ^ (1 / 8 : ℝ))) ^ 2 := by
  have hlag (s : ℝ) (hs : s ∈ Icc a σ) : 0 < t - s := sub_pos.mpr (hs.2.trans_lt hσt)
  have hcL : Continuous (fun s => (s - a) ^ (1 / 8 : ℝ)) :=
    (continuous_id.sub continuous_const).rpow_const (fun _ => Or.inr (by norm_num))
  have hcR (e : ℝ) : ContinuousOn (fun s => (t - s) ^ e) (Icc a σ) :=
    (continuous_const.sub continuous_id).continuousOn.rpow_const
      (fun s hs => Or.inl (hlag s hs).ne')
  calc
    _ ≤ ∫ s in a..σ, (σ - a) ^ (1 / 4 : ℝ) * (t - s) ^ (-(3 / 4 : ℝ)) := by
      apply intervalIntegral.integral_mono_on haσ.le
        (((hcL.continuousOn.mul (hcR _)).pow 2).intervalIntegrable_of_Icc haσ.le)
        ((continuousOn_const.mul (hcR _)).intervalIntegrable_of_Icc haσ.le)
      intro s hs
      change ((s - a) ^ (1 / 8 : ℝ) * (t - s) ^ (-(3 / 8 : ℝ))) ^ 2 ≤ _
      rw [mul_pow, ← Real.rpow_mul_natCast (sub_nonneg.mpr hs.1),
        ← Real.rpow_mul_natCast (hlag s hs).le]
      norm_num
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (sub_nonneg.mpr hs.1) (sub_le_sub_right hs.2 a) (by norm_num))
        (Real.rpow_nonneg (hlag s hs).le _)
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun z : ℝ => z ^ (-(3 / 4 : ℝ))) t,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 / 4 : ℝ))),
        mul_pow, mul_pow, ← Real.rpow_mul_natCast (sub_nonneg.mpr haσ.le),
        ← Real.rpow_mul_natCast (sub_nonneg.mpr (haσ.trans hσt).le)]
      norm_num
      have hleft := Real.rpow_nonneg (sub_nonneg.mpr haσ.le) (1 / 4 : ℝ)
      have hright := Real.rpow_nonneg (sub_nonneg.mpr hσt.le) (1 / 4 : ℝ)
      nlinarith only [mul_nonneg hleft hright]

/-- Internal (L12535–12540, L12562–12565). Use the extended weighted estimate at
(1/4, 1/2, 3/8). The curvature weight is bounded by
(σ − a)^(1/8) (t − a)^(1/8), and the forcing term uses Cauchy–Schwarz in time
as in `exists_integral_weighted_covGradient_duhamel_shift_le_eighth`.
The unweighted curvature integrability suffices at these exponents. -/
theorem exists_integral_weighted_covGradient_duhamel_le_eighth_of_Ioc :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {a σ t : ℝ}
      {B : ℝ → Torus2 → OneFormVal 𝔤}
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {h u : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc a σ) B →
      IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => B (a + τ)) q →
      a < σ → σ < t → t ≤ a + 2 →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => h z.1 (torusProj z.2))
        (Icc a σ ×ˢ univ) →
      IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) volume a σ →
      (∀ s ∈ Ioc a σ, ∀ x', u s x' = ∫ r in a..s, ∫ y, q (r - a) y (s - a) x' (h r y)) →
      ∀ x : Torus2,
        (∫⁻ s in Ioc a σ, ENNReal.ofReal ((s - a) ^ (-(1 / 4) : ℝ) * (t - s) ^ (1 / 2 : ℝ)) *
            ∫⁻ y, ENNReal.ofReal (torusHeatKernel (t - s) (x - y)) * ∑ i : Fin 2, ∑ j : Fin 2,
              ‖covD S.bracket (B s) j (fun z => u s z i) y‖ₑ ^ 2) ≤
          ENNReal.ofReal (C * (σ - a) ^ (1 / 8 : ℝ) * (t - a) ^ (1 / 8 : ℝ)) *
            ENNReal.ofReal (Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
              ∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖)) ^ 2 *
            (1 + ENNReal.ofReal ‖S.bracket.toContinuousBilinearMap‖ *
              ENNReal.ofReal (∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖)) *
            ∫⁻ r in Ioc a σ, ∫⁻ y, ‖h r y‖ₑ ^ 2 := by
  obtain ⟨C, hC, hEst⟩ := exists_integral_weighted_covGradient_duhamel_le_of_Ioc
    (n := n) (𝔤 := 𝔤) (V := V) (α := 1 / 4) (β := 1 / 2) (l := 3 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨2 * C, by positivity, ?_⟩
  intro S a σ t B q h u hB hq haσ hσt ht hh hInt hu x
  have hbound := hEst S hB hq haσ hσt ht hh hInt hu x
  simp only [show -(1 / 4 : ℝ) + 3 / 8 = 1 / 8 by norm_num,
    show (1 / 2 : ℝ) - 3 / 8 = 1 / 8 by norm_num] at hbound
  refine hbound.trans ?_
  let μ := volume.restrict (Ioc a σ)
  let N := ‖S.bracket.toContinuousBilinearMap‖
  let F (s : ℝ) := ⨆ y : Torus2, ‖curvature S (B s) y 0 1‖
  let X := ENNReal.ofReal (∫ s in a..σ, F s)
  let G := ENNReal.ofReal (Real.exp (2 * N * ∫ s in a..σ, F s)) ^ 2
  let Hs (s : ℝ) := ∫⁻ y, ‖h s y‖ₑ ^ 2
  let H := ∫⁻ s, Hs s ∂μ
  let W (s : ℝ) := (s - a) ^ (1 / 8 : ℝ) * (t - s) ^ (1 / 8 : ℝ)
  let w (s : ℝ) := (s - a) ^ (1 / 8 : ℝ) * (t - s) ^ (-(3 / 8 : ℝ))
  let M := ENNReal.ofReal ((σ - a) ^ (1 / 8 : ℝ) * (t - a) ^ (1 / 8 : ℝ))
  let K := ENNReal.ofReal N
  let curvTerm (s : ℝ) := ENNReal.ofReal (W s) * (K * ENNReal.ofReal (F s) * H)
  let forceTerm (s : ℝ) := ENNReal.ofReal (w s) * Hs s ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ)
  have hlag (s : ℝ) (hs : s ∈ Icc a σ) : 0 < t - s := sub_pos.mpr (hs.2.trans_lt hσt)
  have hF₀ (s : ℝ) : 0 ≤ F s := Real.iSup_nonneg fun y => norm_nonneg _
  have hFm : AEMeasurable (fun s => ENNReal.ofReal (F s)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hInt.1.aestronglyMeasurable.aemeasurable
  have hX : (∫⁻ s, ENNReal.ofReal (F s) ∂μ) = X := by
    dsimp [X, μ]
    rw [intervalIntegral.integral_of_le haσ.le,
      ofReal_integral_eq_lintegral_ofReal hInt.1 (Eventually.of_forall hF₀)]
  have hWle (s : ℝ) (hs : s ∈ Ioc a σ) : ENNReal.ofReal (W s) ≤ M := by
    apply ENNReal.ofReal_le_ofReal
    dsimp [W, M]
    exact mul_le_mul
      (Real.rpow_le_rpow (sub_nonneg.mpr hs.1.le) (sub_le_sub_right hs.2 a) (by norm_num))
      (Real.rpow_le_rpow (hlag s (Ioc_subset_Icc_self hs)).le
        (sub_le_sub_left hs.1.le t) (by norm_num))
      (Real.rpow_nonneg (hlag s (Ioc_subset_Icc_self hs)).le _)
      (Real.rpow_nonneg (sub_nonneg.mpr haσ.le) _)
  have hCurv : (∫⁻ s, curvTerm s ∂μ) ≤ M * (K * X) * H := by
    calc
      _ ≤ ∫⁻ s, (M * K) * ENNReal.ofReal (F s) * H ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
        simpa only [curvTerm, mul_assoc] using
          mul_le_mul_left (hWle s hs) (K * ENNReal.ofReal (F s) * H)
      _ = _ := by
        have hm : AEMeasurable (fun s => (M * K) * ENNReal.ofReal (F s)) μ :=
          aemeasurable_const.mul hFm
        rw [lintegral_mul_const'' H hm, lintegral_const_mul'' _ hFm, hX,
          mul_assoc M K X]
  let clamp (s : ℝ) : Icc a σ :=
    ⟨max a (min σ s), le_max_left _ _, max_le haσ.le (min_le_left _ _)⟩
  have hc : Continuous clamp :=
    ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _)
  have hh' : Continuous (fun p : ℝ × Torus2 => h (clamp p.1) p.2) :=
    (continuous_torusLift_slab hh.continuousOn).comp (hc.prodMap continuous_id)
  have hHm : Measurable (fun s => ∫⁻ y, ‖h (clamp s) y‖ₑ ^ 2) :=
    (hh'.enorm.measurable.pow_const (2 : ℕ)).lintegral_prod_right'
  have hHs : AEMeasurable Hs μ := by
    refine hHm.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    have hclamp : (clamp s : ℝ) = s := by simp [clamp, min_eq_right hs.2, max_eq_right hs.1.le]
    change (∫⁻ y, ‖h (clamp s) y‖ₑ ^ 2) = ∫⁻ y, ‖h s y‖ₑ ^ 2
    rw [hclamp]
  have hw : Measurable (fun s => ENNReal.ofReal (w s)) := by dsimp [w]; fun_prop
  have hwi : IntervalIntegrable (fun s => w s ^ 2) volume a σ := by
    have hcL : Continuous (fun s => (s - a) ^ (1 / 8 : ℝ)) :=
      (continuous_id.sub continuous_const).rpow_const (fun _ => Or.inr (by norm_num))
    have hcR : ContinuousOn (fun s => (t - s) ^ (-(3 / 8 : ℝ))) (Icc a σ) :=
      (continuous_const.sub continuous_id).continuousOn.rpow_const
        (fun s hs => Or.inl (hlag s hs).ne')
    exact ((hcL.continuousOn.mul hcR).pow 2).intervalIntegrable_of_Icc haσ.le
  have hSq : (∫⁻ s, ENNReal.ofReal (w s) ^ (2 : ℝ) ∂μ) ≤ (2 * M) ^ (2 : ℝ) := by
    calc
      _ = ENNReal.ofReal (∫ s in a..σ, w s ^ 2) := by
        rw [intervalIntegral.integral_of_le haσ.le,
          ofReal_integral_eq_lintegral_ofReal hwi.1 (Eventually.of_forall fun s => sq_nonneg (w s))]
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
        rw [ENNReal.rpow_two, ENNReal.ofReal_pow _ 2]
        exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) _)
          (Real.rpow_nonneg (hlag s (Ioc_subset_Icc_self hs)).le _)
      _ ≤ _ := by
        have hpos : 0 ≤ 2 * ((σ - a) ^ (1 / 8 : ℝ) * (t - a) ^ (1 / 8 : ℝ)) :=
          mul_nonneg zero_le_two (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr haσ.le) _)
            (Real.rpow_nonneg (sub_nonneg.mpr (haσ.trans hσt).le) _))
        dsimp only [M]
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_pow hpos]
        exact ENNReal.ofReal_le_ofReal (singularStart_integral_eighth_weight_sq_le haσ hσt)
  have hRoot : (∫⁻ s, ENNReal.ofReal (w s) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ 2 * M := by
    simpa only [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] using
      ENNReal.rpow_le_rpow hSq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hcs : (∫⁻ s, ENNReal.ofReal (w s) * Hs s ^ (1 / 2 : ℝ) ∂μ) ≤
      (∫⁻ s, ENNReal.ofReal (w s) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) := by
    simpa only [Pi.mul_apply, H, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hw.aemeasurable
        (hHs.pow_const (1 / 2 : ℝ))
  have hForce : (∫⁻ s, forceTerm s ∂μ) ≤ (2 * M) * H := by
    have hm : AEMeasurable (fun s => ENNReal.ofReal (w s) * Hs s ^ (1 / 2 : ℝ)) μ :=
      hw.aemeasurable.mul (hHs.pow_const _)
    dsimp only [forceTerm]
    rw [lintegral_mul_const'' _ hm]
    calc
      _ ≤ ((2 * M) * H ^ (1 / 2 : ℝ)) * H ^ (1 / 2 : ℝ) :=
        mul_le_mul_left (hcs.trans (mul_le_mul_left hRoot _)) _
      _ = _ := by
        rw [mul_assoc, ← sq, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  have hSplit :
      (∫⁻ s, ENNReal.ofReal (W s) *
        (K * ENNReal.ofReal (F s) * H +
          ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * Hs s ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ)) ∂μ) =
      (∫⁻ s, curvTerm s ∂μ) + ∫⁻ s, forceTerm s ∂μ := by
    have hWm : Measurable (fun s => ENNReal.ofReal (W s)) := by dsimp [W]; fun_prop
    have hCm : AEMeasurable curvTerm μ :=
      hWm.aemeasurable.mul ((aemeasurable_const.mul hFm).mul_const H)
    rw [← lintegral_add_left' hCm]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    have hτ := hlag s (Ioc_subset_Icc_self hs)
    have hpow : ENNReal.ofReal (W s) * ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) =
        ENNReal.ofReal (w s) := by
      rw [← ENNReal.ofReal_mul (by
        dsimp [W]
        exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) _) (Real.rpow_nonneg hτ.le _))]
      simp only [W, w, mul_assoc, ← Real.rpow_add hτ,
        show (1 / 8 : ℝ) + -(1 / 2) = -(3 / 8) by norm_num]
    simp only [curvTerm, forceTerm, mul_add, ← mul_assoc, hpow]
  change ENNReal.ofReal C * G *
      (∫⁻ s, ENNReal.ofReal (W s) *
        (K * ENNReal.ofReal (F s) * H +
          ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * Hs s ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ)) ∂μ) ≤
    ENNReal.ofReal (2 * C * (σ - a) ^ (1 / 8 : ℝ) * (t - a) ^ (1 / 8 : ℝ)) *
      G * (1 + K * X) * H
  rw [hSplit]
  have hMle : M ≤ 2 * M := by
    simpa only [one_mul] using mul_le_mul_left (show (1 : ℝ≥0∞) ≤ 2 by norm_num) M
  have hSum : (∫⁻ s, curvTerm s ∂μ) + (∫⁻ s, forceTerm s ∂μ) ≤
      (2 * M) * (1 + K * X) * H := by
    rw [mul_add, mul_one, add_mul, add_comm ((2 * M) * H)]
    exact add_le_add (hCurv.trans (mul_le_mul_left (mul_le_mul_left hMle _) _)) hForce
  calc
    _ ≤ ENNReal.ofReal C * G * ((2 * M) * (1 + K * X) * H) := mul_le_mul_right hSum _
    _ = _ := by
      have hcoeff : ENNReal.ofReal (2 * C * (σ - a) ^ (1 / 8 : ℝ) * (t - a) ^ (1 / 8 : ℝ)) =
          ENNReal.ofReal C * (2 * M) := by
        dsimp only [M]
        rw [mul_assoc (2 * C), ENNReal.ofReal_mul (mul_nonneg zero_le_two hC.le),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
          mul_comm (2 : ℝ≥0∞) (ENNReal.ofReal C), mul_assoc]
      rw [hcoeff, ← mul_assoc (ENNReal.ofReal C * G), ← mul_assoc (ENNReal.ofReal C * G),
        mul_right_comm (ENNReal.ofReal C) G (2 * M)]

/-- Internal (L12532–12539). Identify the frozen flat kernel on the support of the
time integral. The substitution preserves the positive gap at every contributing time. -/
theorem flat_weighted_lintegral_congr {a σ t : ℝ} (hσt : σ < t) (ht : t ≤ a + 2)
    {p₀ : ℝ → Torus2 → ℝ → Torus2 → ℝ →L[ℝ] ℝ}
    (hp₀ : IsCovHeatKernel (0 : 𝔤 →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 2 (fun _ _ => 0) p₀)
    (x : Torus2) (w : ℝ → ℝ≥0∞) (d : ℝ → Torus2 → ℝ≥0∞) :
    (∫⁻ s in Ioc a σ, w s * ∫⁻ y, ENNReal.ofReal (p₀ (s - a) y (t - a) x 1) * d s y) =
      ∫⁻ s in Ioc a σ, w s * ∫⁻ y, ENNReal.ofReal (torusHeatKernel (t - s) (x - y)) * d s y := by
  refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  congr 1
  apply lintegral_congr
  intro y
  rw [isCovHeatKernel_zero_apply_eq_torusHeatKernel_mul hp₀
    (sub_pos.mpr hs.1) (sub_lt_sub_right (hs.2.trans_lt hσt) a)
    (by linarith) y x, mul_one, sub_sub_sub_cancel_right]

/-- Internal (L12532–12539). Transfer the real curvature exponential, square the
Gronwall factor, and increase its coefficient to the frozen threshold. -/
theorem ofReal_exp_curvature01_sq_le_gronwallFactor {a σ C₀ : ℝ} (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (haσ : a ≤ σ)
    (hC₀ : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀) :
    ENNReal.ofReal (Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
        ∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖)) ^ 2 ≤
      gronwallFactor (2 * C₀) (fun r => curvature S (B r)) a σ := by
  calc
    _ ≤ gronwallFactor (2 * ‖S.bracket.toContinuousBilinearMap‖)
        (fun r => curvature S (B r)) a σ ^ 2 :=
      pow_le_pow_left' (ofReal_exp_curvature01_le_gronwallFactor S B (by positivity) haσ) 2
    _ ≤ _ := by
      rw [gronwallFactor_sq]
      exact gronwallFactor_mono_const (by linarith) _ _ _

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (L12532–12533). On the open-left window all real-power weights are
strictly positive. Almost-everywhere vanishing of the weighted forcing would therefore
contradict its unit squared mass. Clamp the smooth lift in time for measurability. -/
theorem weighted_forcing_lintegral_ne_zero {a σ t e f : ℝ}
    (haσ : a < σ) (hσt : σ < t) {h : ℝ → Torus2 → OneFormVal 𝔤}
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => h p.1 (torusProj p.2))
      (Icc a σ ×ˢ univ))
    (hH : (∫⁻ s in Ioc a σ, ∫⁻ y, ‖h s y‖ₑ ^ 2) = 1) :
    (∫⁻ s in Ioc a σ, ENNReal.ofReal ((s - a) ^ e * (t - s) ^ f) *
        (ENNReal.ofReal ((t - s) ^ (-(1 / 2) : ℝ)) *
          (∫⁻ y, ‖h s y‖ₑ ^ 2) ^ (1 / 2 : ℝ))) ≠ 0 := by
  let clamp (s : ℝ) : Icc a σ :=
    ⟨max a (min σ s), le_max_left _ _, max_le haσ.le (min_le_left _ _)⟩
  have hc : Continuous clamp :=
    ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _)
  let h' (s : ℝ) (y : Torus2) := h (clamp s) y
  have hh' : Continuous (Function.uncurry h') :=
    (continuous_torusLift_slab hh.continuousOn).comp (hc.prodMap continuous_id)
  have hEq (s : ℝ) (hs : s ∈ Ioc a σ) : h' s = h s := by
    simp [h', clamp, min_eq_right hs.2, max_eq_right hs.1.le]
  have hm : Measurable (fun s => ∫⁻ y, ‖h' s y‖ₑ ^ 2) :=
    (hh'.enorm.measurable.pow_const (2 : ℕ)).lintegral_prod_right'
  have hmeas : Measurable (fun s => ENNReal.ofReal ((s - a) ^ e * (t - s) ^ f) *
      (ENNReal.ofReal ((t - s) ^ (-(1 / 2) : ℝ)) *
        (∫⁻ y, ‖h' s y‖ₑ ^ 2) ^ (1 / 2 : ℝ))) := by
    fun_prop
  intro hz
  have hz' : (∫⁻ s in Ioc a σ, ENNReal.ofReal ((s - a) ^ e * (t - s) ^ f) *
      (ENNReal.ofReal ((t - s) ^ (-(1 / 2) : ℝ)) *
        (∫⁻ y, ‖h' s y‖ₑ ^ 2) ^ (1 / 2 : ℝ))) = 0 := by
    refine (setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_).trans hz
    rw [hEq s hs]
  have hzero := (lintegral_eq_zero_iff hmeas).1 hz'
  have hMassZero : (∫⁻ s in Ioc a σ, ∫⁻ y, ‖h s y‖ₑ ^ 2) = 0 := by
    apply (lintegral_eq_zero_iff' (hm.aemeasurable.congr ?_)).2
    · filter_upwards [hzero, ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs hmem
      have hsa : 0 < s - a := sub_pos.mpr hmem.1
      have hts : 0 < t - s := sub_pos.mpr (hmem.2.trans_lt hσt)
      have h1 : ENNReal.ofReal ((s - a) ^ e * (t - s) ^ f) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have h2 : ENNReal.ofReal ((t - s) ^ (-(1 / 2) : ℝ)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      rw [← hEq s hmem]
      exact (ENNReal.rpow_eq_zero_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1
        ((mul_eq_zero.1 ((mul_eq_zero.1 hs).resolve_left h1)).resolve_left h2)
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
      rw [hEq s hs]
  exact one_ne_zero (hH.symm.trans hMassZero)

end YangMillsGlobal

end
