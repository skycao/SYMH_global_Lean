/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.Gauge.ChartCovariance
public import YangMillsGlobal.YMFlow.RoughBackgroundRegularity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import YangMillsGlobal.YMFlow.FlatHeat.NonlinearJetGain
import YangMillsGlobal.YMFlow.Gauge.ChartPointwiseForcing
import YangMillsGlobal.YMFlow.Gauge.ChartRestart
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundClassical
import YangMillsGlobal.YMFlow.RoughBackgroundPositiveRegularity
import YangMillsGlobal.Heat.RoughPropagation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import YangMillsGlobal.Prelim.GeometricIdentities

/-! # Positive-time regularity of exponential-chart mild paths -/

public section

open Set
open scoped ContDiff

namespace YangMillsGlobal

private theorem chartSlab_continuous_of_lift {E : Type*} [TopologicalSpace E]
    {a b : ℝ} {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    Continuous (fun p : Icc a b × Torus2 => f p.1 p.2) := by
  apply (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  exact hf.comp_continuous (continuous_subtype_val.prodMap continuous_id)
    (fun p => ⟨p.1.property, mem_univ _⟩)

private theorem exists_torusFirstJetPath_of_contDiffOn_slab {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} (hab : a < b)
    {f : ℝ → Torus2 → E}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ∃ J : C(Icc a b, torusC1Submodule E), ∀ (t : Icc a b) x, (J t).1.1 x = f t x := by
  let I := Icc a b
  have hSlice (t : I) : ContDiff ℝ 1 (f t ∘ torusProj) := contDiff_torus_slice hf t.2
  let J (t : I) := torusFirstJet (f t) (hSlice t)
  have hF : Continuous (fun p : I × Torus2 => f p.1 p.2) :=
    chartSlab_continuous_of_lift hf.continuousOn
  have hPart (j : Fin 2) : Continuous (fun p : I × Torus2 => torusPartial j (f p.1) p.2) :=
    chartSlab_continuous_of_lift (f := fun t => torusPartial j (f t))
      ((contDiffOn_torusPartial (f := f) (m := 0) hab
      (by simpa only [zero_add] using hf) j).continuousOn)
  have hComm (j : Fin 2) : Continuous (fun p : I × Torus2 =>
      ((ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight
        (torusPartial j (f p.1) p.2))) :=
    (((ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) E)
      (ContinuousLinearMap.proj j)).continuous).comp
      (hPart j)
  have hD : Continuous (fun p : I × Torus2 => torusSpatialDerivative (f p.1) p.2) := by
    simpa only [torusSpatialDerivative, Fin.sum_univ_two, Pi.add_def] using (hComm 0).add (hComm 1)
  have hJ : Continuous J := by
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    exact (ContinuousMap.continuous_of_continuous_uncurry (fun t => (J t).1.1) hF).prodMk
      (ContinuousMap.continuous_of_continuous_uncurry (fun t => (J t).1.2) hD)
  exact ⟨⟨J, hJ⟩, fun _ _ => rfl⟩

private theorem exists_gaugeChartBackgroundFirstJetPath
    {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ∃ J : C(Icc a b, torusC1Submodule (OneFormVal 𝔤 × 𝔤)),
      ∀ (t : Icc a b) x, (J t).1.1 x = (B t x, divFlat (B t) x) := by
  have hOne (j : Fin 2) : ContDiffOn ℝ 1
      (fun p : ℝ × (Fin 2 → ℝ) => torusPartial j (fun y => B p.1 y j) (torusProj p.2))
      (Icc a b ×ˢ univ) := by
    let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
    exact contDiffOn_torusPartial (f := fun t x => B t x j) (m := 1) hab
      (P.contDiff.comp_contDiffOn hB) j
  have hDiv : ContDiffOn ℝ 1
      (fun p : ℝ × (Fin 2 → ℝ) => divFlat (B p.1) (torusProj p.2))
      (Icc a b ×ˢ univ) := by
    simpa only [divFlat, Fin.sum_univ_two] using (hOne 0).add (hOne 1)
  exact exists_torusFirstJetPath_of_contDiffOn_slab (f := fun t x => (B t x, divFlat (B t) x)) hab
    ((hB.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).prodMk hDiv)

end YangMillsGlobal

namespace YangMillsGlobal.YMHSetting

open Filter Set
open scoped ContDiff Topology

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

private noncomputable local instance chartGluingDirectionGroup :
    NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

private noncomputable local instance chartGluingDirectionSpace :
    NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] 𝔤) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

private noncomputable local instance chartGluingCoefficientGroup :
    NormedAddCommGroup (ChartJetPoint 𝔤 →L[ℝ] 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

/-- The actual gauge chart mild path has continuous first spatial derivative paths
in the first-jet graph on the positive-time slab. -/
theorem exists_gaugeExpChartMild_firstJetPartials {T b : ℝ}
    (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hb : b < 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (J : C(Icc (0 : ℝ) T, torusC1Submodule 𝔤))
    (f : C(Icc (0 : ℝ) T, C(Torus2, 𝔤)))
    (hJ : ∀ t : Icc (0 : ℝ) T, J t = roughFlatJetDuhamel hT b f t)
    (hForce : ∀ (t : Ioc (0 : ℝ) T) x,
      let q : Icc (0 : ℝ) T := ⟨t, t.2.1.le, t.2.2⟩
      (S.gaugeExpRightLogDifferential ((J q).1.1 x)).IsInvertible ∧
        roughHeatUnweight hT b f t x = S.gaugeExpChartForcing (J q).1.1 (B t) x) :
    ∃ W : Fin 2 → C(Ioc (0 : ℝ) T, torusC1Submodule 𝔤),
      ∀ i (t : Ioc (0 : ℝ) T), (W i t).1.1 =
        torusFirstJetPartialCLM i (J ⟨t, t.2.1.le, t.2.2⟩) := by
  let I := Ioc (0 : ℝ) T
  let Jpos (t : I) := J ⟨t, t.2.1.le, t.2.2⟩
  let U := {z : ChartJetPoint 𝔤 | (S.gaugeExpRightLogDifferential z.2.1).IsInvertible}
  let Ψ := S.gaugeExpChartPointwiseForce
  have hU : IsOpen U := S.isOpen_gaugeExpChartPointwiseForce_domain
  have hΨ : ContDiffOn ℝ 1 Ψ U :=
    S.contDiffOn_gaugeExpChartPointwiseForce.of_le (by simp)
  have hLocal (t : I) : ∃ a c : ℝ, ∃ W : Fin 2 → C(Ioc a c, torusC1Submodule 𝔤),
      ∃ (ha : 0 < a) (hcT : c ≤ T),
        (t : ℝ) ∈ Ioc a c ∧ (fun p : I => (p : ℝ)) ⁻¹' Ioc a c ∈ 𝓝 t ∧
        ∀ i (s : Ioc a c),
          (W i s).1.1 = torusFirstJetPartialCLM i (Jpos ⟨s, ha.trans s.2.1, s.2.2.trans hcT⟩) := by
    let p₀ := (t : ℝ) / 2
    have hp₀ : 0 < p₀ := half_pos t.2.1
    have hp₀T : p₀ < T := (half_lt_self t.2.1).trans_le t.2.2
    let R := Icc p₀ T
    let : CompactSpace R := compactSpace_Icc p₀ T
    let toI (r : R) : Icc (0 : ℝ) T := ⟨r, hp₀.le.trans r.2.1, r.2.2⟩
    have hToI : Continuous toI := continuous_subtype_val.subtype_mk _
    let Jtail := J.comp ⟨toI, hToI⟩
    have hTail : Icc p₀ T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
      fun _ p => ⟨⟨hp₀.trans_le p.1.1, p.1.2⟩, p.2⟩
    obtain ⟨Bg, hBg⟩ := exists_gaugeChartBackgroundFirstJetPath hp₀T
      ((hB.1.mono hTail).of_le (by simp))
    let z (p : R × Torus2) : ChartJetPoint 𝔤 :=
      ((Bg p.1).1.1 p.2, (Jtail p.1).1.1 p.2, (Jtail p.1).1.2 p.2)
    have hz : Continuous z := by
      have h₁ := continuous_eval.comp
        (((continuous_fst.comp continuous_subtype_val).comp
          (Bg.continuous.comp continuous_fst)).prodMk continuous_snd)
      have h₂ := continuous_eval.comp
        (((continuous_fst.comp continuous_subtype_val).comp
          (Jtail.continuous.comp continuous_fst)).prodMk continuous_snd)
      have h₃ := continuous_eval.comp
        (((continuous_snd.comp continuous_subtype_val).comp
          (Jtail.continuous.comp continuous_fst)).prodMk continuous_snd)
      exact h₁.prodMk (h₂.prodMk h₃)
    have hzU (p : R × Torus2) : z p ∈ U :=
      (hForce ⟨p.1, hp₀.trans_le p.1.2.1, p.1.2.2⟩ p.2).1
    have hDc : Continuous (fun p : R × Torus2 => fderiv ℝ Ψ (z p)) := by
      apply continuousOn_univ.mp
      exact (hΨ.continuousOn_fderiv_of_isOpen hU le_rfl).comp hz.continuousOn (fun p _ => hzU p)
    let Dc : C(R × Torus2, ChartJetPoint 𝔤 →L[ℝ] 𝔤) := ⟨_, hDc⟩
    obtain ⟨δ, hδ, hGain⟩ := exists_short_firstJetPartials_of_smoothJetForcing ‖Dc‖
      (norm_nonneg Dc) hU hΨ
    let ε := min ((t : ℝ) / 4) (δ / 4)
    have hε : 0 < ε := lt_min (div_pos t.2.1 (by norm_num)) (div_pos hδ.1 (by norm_num))
    have hε₀ : ε ≤ (t : ℝ) / 4 := min_le_left _ _
    have hεδ : ε ≤ δ / 4 := min_le_right _ _
    let a := (t : ℝ) - ε
    let c := min T ((t : ℝ) + ε)
    have ha : 0 < a := by dsimp only [a]; linarith only [t.2.1, hε₀]
    have ha₀ : p₀ ≤ a := by dsimp only [a, p₀]; linarith only [t.2.1, hε₀]
    have hat : a < (t : ℝ) := sub_lt_self _ hε
    have htc : (t : ℝ) ≤ c := le_min t.2.2 (le_add_of_nonneg_right hε.le)
    have hcT : c ≤ T := min_le_left _ _
    let ℓ := c - a
    have hℓ : 0 ≤ ℓ := sub_nonneg.mpr (hat.le.trans htc)
    have haℓ : a + ℓ = c := by dsimp only [ℓ]; ring
    have hlen : ℓ ≤ δ := by
      have hc : c ≤ (t : ℝ) + ε := min_le_right _ _
      dsimp only [ℓ, a]
      linarith only [hc, hεδ, hδ.1]
    obtain ⟨g, hg, hRestart⟩ := exists_roughFlatJet_path_restart_shift hT hT₁ hb f J hJ ha hℓ
      (haℓ.trans_le hcT)
    let ir (s : Icc (0 : ℝ) ℓ) : R :=
      ⟨a + (s : ℝ), ha₀.trans (le_add_of_nonneg_right s.2.1),
        (add_le_add le_rfl s.2.2).trans (haℓ.trans_le hcT)⟩
    have hir : Continuous ir := (continuous_subtype_val.const_add a).subtype_mk _
    let J' := Jtail.comp ⟨ir, hir⟩
    let Bg' := Bg.comp ⟨ir, hir⟩
    have hJ' (s : Icc (0 : ℝ) ℓ) :
        J' s = flatHeatC1 s (J' ⟨0, le_rfl, hℓ⟩) + roughFlatJetDuhamel hℓ 0 g s := by
      have h0 : toI (ir ⟨0, le_rfl, hℓ⟩) = ⟨a, ha.le, (le_add_of_nonneg_right hℓ).trans
          (haℓ.trans_le hcT)⟩ := Subtype.ext (add_zero a)
      change J (toI (ir s)) = flatHeatC1 s (J (toI (ir ⟨0, le_rfl, hℓ⟩))) +
        roughFlatJetDuhamel hℓ 0 g s
      rw [h0]
      exact hRestart s
    obtain ⟨W, hW⟩ := hGain hℓ hlen J' Bg' g hJ'
      (fun s x => hzU (ir s, x)) (fun s x => by
        rw [hg]
        let r : I := ⟨ir s, hp₀.trans_le (ir s).2.1, (ir s).2.2⟩
        have he := (hForce r x).2
        change roughHeatUnweight hT b f r x = _
        rw [he]
        change S.gaugeExpChartForcing (J' s).1.1 (B r) x =
          Ψ ((Bg (ir s)).1.1 x, (J' s).1.1 x, (J' s).1.2 x)
        rw [hBg]
        exact (S.gaugeExpChartPointwiseForce_eq (J' s) (B (ir s)) x).symm)
      (fun s x => Dc.norm_coe_le_norm (ir s, x))
    let shift (s : Ioc a c) : Ioc (0 : ℝ) ℓ :=
      ⟨(s : ℝ) - a, sub_pos.mpr s.2.1, sub_le_sub_right s.2.2 _⟩
    have hShift : Continuous shift :=
      (continuous_subtype_val.sub (continuous_const :
        Continuous (fun _ : Ioc a c => a))).subtype_mk _
    have hL : (fun p : I => (p : ℝ)) ⁻¹' Ioi a ∈ 𝓝 t :=
      (isOpen_Ioi.preimage continuous_subtype_val).mem_nhds hat
    have hR : (fun p : I => (p : ℝ)) ⁻¹' Iio ((t : ℝ) + ε) ∈ 𝓝 t :=
      (isOpen_Iio.preimage continuous_subtype_val).mem_nhds (lt_add_of_pos_right _ hε)
    have hN : (fun p : I => (p : ℝ)) ⁻¹' Ioc a c ∈ 𝓝 t := by
      filter_upwards [hL, hR] with p hp₁ hp₂
      exact ⟨hp₁, le_min p.2.2 (le_of_lt hp₂)⟩
    refine ⟨a, c, fun j => (W j).comp ⟨shift, hShift⟩, ha, hcT, ⟨hat, htc⟩, hN, ?_⟩
    intro i s
    rw [ContinuousMap.comp_apply, hW]
    apply congrArg (fun v : Icc (0 : ℝ) T => torusFirstJetPartialCLM i (J v))
    apply Subtype.ext
    change a + ((s : ℝ) - a) = s
    ring
  choose a c W ha hc ht hN hEq using hLocal
  let V (i : Fin 2) (t : I) := W t i ⟨t, ht t⟩
  have hV (i : Fin 2) : Continuous (V i) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    let N := (fun p : I => (p : ℝ)) ⁻¹' Ioc (a t) (c t)
    apply ContinuousOn.continuousAt (s := N) _ (hN t)
    rw [continuousOn_iff_continuous_domRestrict]
    let e (p : N) : Ioc (a t) (c t) := ⟨(p.1 : ℝ), p.2⟩
    have he : Continuous e := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    apply ((W t i).continuous.comp he).congr
    intro p
    apply torusC1_ext_value
    intro x
    exact congrArg (fun f : C(Torus2, 𝔤) => f x)
      ((hEq t i (e p)).trans (hEq p.1 i ⟨p.1, ht p.1⟩).symm)
  exact ⟨fun i => ⟨V i, hV i⟩, fun i t => hEq t i ⟨t, ht t⟩⟩

end YangMillsGlobal.YMHSetting

namespace YangMillsGlobal.YMHSetting

open Set

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- The zero-start exponential-chart mild path solves its exact classical
equation at positive times, with a within derivative at the terminal face. -/
theorem exists_gaugeExpChartMild_classical {T b : ℝ}
    (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hb : b < 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (J : C(Icc (0 : ℝ) T, torusC1Submodule 𝔤))
    (f : C(Icc (0 : ℝ) T, C(Torus2, 𝔤)))
    (hJ : ∀ t : Icc (0 : ℝ) T, J t = roughFlatJetDuhamel hT b f t)
    (hForce : ∀ (t : Ioc (0 : ℝ) T) x,
      let q : Icc (0 : ℝ) T := ⟨t, t.2.1.le, t.2.2⟩
      (S.gaugeExpRightLogDifferential ((J q).1.1 x)).IsInvertible ∧
        roughHeatUnweight hT b f t x = S.gaugeExpChartForcing (J q).1.1 (B t) x) :
    let u (t : ℝ) := (J (projIcc 0 T hT t)).1.1
    ∃ velocity : ℝ → C(Torus2, 𝔤), ContinuousOn velocity (Ioc 0 T) ∧
      ∀ t ∈ Ioc 0 T,
        ContDiff ℝ 2 (u t ∘ torusProj) ∧
        HasDerivWithinAt u (velocity t) (Ioc 0 T) t ∧
        ∀ x : Torus2,
          velocity t x = flatLap (u t) x + S.gaugeExpChartForcing (u t) (B t) x ∧
          HasDerivWithinAt (fun s => u s x)
            (flatLap (u t) x + S.gaugeExpChartForcing (u t) (B t) x) (Ioc 0 T) t := by
  let u (t : ℝ) := (J (projIcc 0 T hT t)).1.1
  obtain ⟨W, hW⟩ := S.exists_gaugeExpChartMild_firstJetPartials hT hT₁ hb hB J f hJ hForce
  have hZero : (0 : TestDual 𝔤) ∈ negHolderSpace (-(1 : ℝ)) := by
    simpa only [map_zero] using
      torusContinuousTestDual_mem_negHolderSpace (by norm_num : -(1 : ℝ) < 0)
        (0 : C(Torus2, 𝔤))
  have hMild (t : Ioc (0 : ℝ) T) (x : Torus2) :
      (J ⟨t, t.2.1.le, t.2.2⟩).1.1 x =
        heatFlow t (0 : TestDual 𝔤) x + (roughFlatJetDuhamel hT b f t).1.1 x := by
    rw [hJ]
    simp only [heatFlow, LinearMap.zero_apply, smul_zero, add_zero, tsum_zero, zero_add]
  have hW' (i : Fin 2) (t : Ioc (0 : ℝ) T) :
      (W i t).1.1 = torusFirstJetPartialCLM i (J (projIcc 0 T hT t)) := by
    rw [projIcc_of_mem hT (Ioc_subset_Icc_self t.2)]
    exact hW i t
  obtain ⟨Δ, hΔ, hU₂, hLap, hDt⟩ :=
    exists_roughMildFirstJet_classical zero_lt_one hT hT₁ hb hZero f J hMild W hW'
  have hF : ContinuousOn (roughHeatUnweight hT b f) (Ioc 0 T) :=
    (continuousOn_id.rpow_const (fun _ (ht : _ ∈ Ioc 0 T) => Or.inl ht.1.ne')).smul
      (f.continuous.Icc_extend' (h := hT)).continuousOn
  let velocity (t : ℝ) := Δ t + roughHeatUnweight hT b f t
  refine ⟨velocity, hΔ.add hF, fun t ht => ⟨hU₂ t ht, hDt t ht, fun x => ?_⟩⟩
  have hPoint : velocity t x = flatLap (u t) x + S.gaugeExpChartForcing (u t) (B t) x := by
    rw [show velocity t x = Δ t x + roughHeatUnweight hT b f t x from rfl, hLap t ht]
    have hp := (hForce ⟨t, ht⟩ x).2
    change roughHeatUnweight hT b f t x =
      S.gaugeExpChartForcing (J ⟨t, ht.1.le, ht.2⟩).1.1 (B t) x at hp
    have hp' : roughHeatUnweight hT b f t x = S.gaugeExpChartForcing (u t) (B t) x := by
      simpa only [u, projIcc_of_mem hT (Ioc_subset_Icc_self ht)] using hp
    rw [hp']
    rfl
  refine ⟨hPoint, ?_⟩
  have h := (ContinuousMap.evalCLM ℝ (M := 𝔤) x).hasFDerivAt.comp_hasDerivWithinAt t (hDt t ht)
  change HasDerivWithinAt (fun s => u s x) (velocity t x) (Ioc 0 T) t at h
  rwa [hPoint] at h

end YangMillsGlobal.YMHSetting

namespace YangMillsGlobal.YMHSetting

open Set

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- The actual exponential-chart mild path has a joint first derivative
through both faces of every positive closed subslab. -/
theorem contDiffOn_gaugeExpChartMild_one_positive_slab {T b : ℝ}
    (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hb : b < 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (J : C(Icc (0 : ℝ) T, torusC1Submodule 𝔤)) (f : C(Icc (0 : ℝ) T, C(Torus2, 𝔤)))
    (hJ : ∀ t : Icc (0 : ℝ) T, J t = roughFlatJetDuhamel hT b f t)
    (hForce : ∀ (t : Ioc (0 : ℝ) T) x,
      let q : Icc (0 : ℝ) T := ⟨t, t.2.1.le, t.2.2⟩
      (S.gaugeExpRightLogDifferential ((J q).1.1 x)).IsInvertible ∧
        roughHeatUnweight hT b f t x = S.gaugeExpChartForcing (J q).1.1 (B t) x)
    {a c : ℝ} (ha : 0 < a) (hac : a < c) (hc : c ≤ T) :
    ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) =>
      (J (projIcc 0 T hT p.1)).1.1 (torusProj p.2)) (Icc a c ×ˢ univ) := by
  obtain ⟨V, hV, hClassical⟩ := S.exists_gaugeExpChartMild_classical hT hT₁ hb hB J f hJ hForce
  have hSub : Icc a c ⊆ Ioc (0 : ℝ) T := fun _ ht =>
    ⟨ha.trans_le ht.1, ht.2.trans hc⟩
  let embed (t : Icc a c) : Icc (0 : ℝ) T :=
    ⟨t, (hSub t.2).1.le, (hSub t.2).2⟩
  let R := J.comp ⟨embed, continuous_subtype_val.subtype_mk _⟩
  refine contDiffOn_one_of_firstJet_slab_of_velocity hac R
    (u := fun t => (J (projIcc 0 T hT t)).1.1)
    (hW := hV.mono hSub) ?_ (fun t ht => ?_)
  · intro t
    rw [projIcc_of_mem hT (Ioc_subset_Icc_self (hSub t.2))]
    rfl
  · have ht' := hSub (Ioo_subset_Icc_self ht)
    exact ((hClassical t ht').2.1).hasDerivAt (Ioc_mem_nhds ht'.1 (ht.2.trans_le hc))

end YangMillsGlobal.YMHSetting

/-! ## Third positive-time spatial derivative of the chart -/

namespace YangMillsGlobal

open Set
open scoped ContDiff

/-- Three joint derivatives of the background connection give continuous
first-jet paths for the coordinate derivatives of its chart background. -/
private theorem exists_gaugeChartBackgroundSecondJetPath
    {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ∃ Bg : C(Icc a b, torusC1Submodule (OneFormVal 𝔤 × 𝔤)),
      ∃ BgPart : Fin 2 → C(Icc a b, torusC1Submodule (OneFormVal 𝔤 × 𝔤)),
        (∀ (t : Icc a b) x, (Bg t).1.1 x = (B t x, divFlat (B t) x)) ∧
        ∀ i (t : Icc a b), (BgPart i t).1.1 = torusFirstJetPartialCLM i (Bg t) := by
  let c (t : ℝ) (x : Torus2) := (B t x, divFlat (B t) x)
  have hOne (j : Fin 2) : ContDiffOn ℝ 2
      (fun p : ℝ × (Fin 2 → ℝ) => torusPartial j (fun y => B p.1 y j) (torusProj p.2))
      (Icc a b ×ˢ univ) := by
    let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
    exact contDiffOn_torusPartial (f := fun t x => B t x j) (m := 2) hab
      (P.contDiff.comp_contDiffOn hB) j
  have hDiv : ContDiffOn ℝ 2
      (fun p : ℝ × (Fin 2 → ℝ) => divFlat (B p.1) (torusProj p.2))
      (Icc a b ×ˢ univ) := by
    simpa only [divFlat, Fin.sum_univ_two] using (hOne 0).add (hOne 1)
  have hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) := (hB.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)).prodMk hDiv
  obtain ⟨Bg, hBg⟩ := exists_torusFirstJetPath_of_contDiffOn_slab (f := c) hab
    (hc.of_le (by norm_num))
  have hPart (i : Fin 2) := exists_torusFirstJetPath_of_contDiffOn_slab
    (f := fun t => torusPartial i (c t)) hab (contDiffOn_torusPartial hab (f := c) (m := 1) hc i)
  choose BgPart hBgPart using hPart
  refine ⟨Bg, BgPart, hBg, fun i t => ?_⟩
  have hcB : c t = ((Bg t).1.1 : Torus2 → OneFormVal 𝔤 × 𝔤) :=
    funext fun y => (hBg t y).symm
  apply ContinuousMap.ext
  intro x
  exact (hBgPart i t x).trans ((congrArg (fun g => torusPartial i g x) hcB).trans
    (torusFirstJetPartialCLM_apply (Bg t) i x).symm)

end YangMillsGlobal

namespace YangMillsGlobal.YMHSetting

open Filter Set
open scoped ContDiff Topology

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

private noncomputable local instance chartThirdGluingDirectionGroup :
    NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

private noncomputable local instance chartThirdGluingDirectionSpace :
    NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] 𝔤) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

private noncomputable local instance chartThirdGluingCoefficientGroup :
    NormedAddCommGroup (((ChartJetPoint 𝔤 × (OneFormVal 𝔤 × 𝔤)) ×
      (𝔤 × ((Fin 2 → ℝ) →L[ℝ] 𝔤))) →L[ℝ] 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

/-- The coordinate derivatives of the actual gauge chart mild path have
continuous spatial derivative paths in the first-jet graph on the whole
positive-time slab, including the terminal face. -/
theorem exists_gaugeExpChartMild_secondJetPartials {T b : ℝ}
    (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hb : b < 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (J : C(Icc (0 : ℝ) T, torusC1Submodule 𝔤))
    (f : C(Icc (0 : ℝ) T, C(Torus2, 𝔤)))
    (hJ : ∀ t : Icc (0 : ℝ) T, J t = roughFlatJetDuhamel hT b f t)
    (hForce : ∀ (t : Ioc (0 : ℝ) T) x,
      let q : Icc (0 : ℝ) T := ⟨t, t.2.1.le, t.2.2⟩
      (S.gaugeExpRightLogDifferential ((J q).1.1 x)).IsInvertible ∧
        roughHeatUnweight hT b f t x = S.gaugeExpChartForcing (J q).1.1 (B t) x)
    (W : Fin 2 → C(Ioc (0 : ℝ) T, torusC1Submodule 𝔤))
    (hW : ∀ i (t : Ioc (0 : ℝ) T), (W i t).1.1 =
      torusFirstJetPartialCLM i (J ⟨t, t.2.1.le, t.2.2⟩)) :
    ∃ Z : Fin 2 → Fin 2 → C(Ioc (0 : ℝ) T, torusC1Submodule 𝔤),
      ∀ i j (t : Ioc (0 : ℝ) T), (Z i j t).1.1 = torusFirstJetPartialCLM j (W i t) := by
  let I := Ioc (0 : ℝ) T
  let U := {z : ChartJetPoint 𝔤 | (S.gaugeExpRightLogDifferential z.2.1).IsInvertible}
  let Ψ := S.gaugeExpChartPointwiseForce
  have hU : IsOpen U := S.isOpen_gaugeExpChartPointwiseForce_domain
  have hΨ : ContDiffOn ℝ 2 Ψ U :=
    S.contDiffOn_gaugeExpChartPointwiseForce.of_le (by simp)
  have hLocal (t : I) : ∃ a c : ℝ, ∃ Z : Fin 2 → Fin 2 → C(Ioc a c, torusC1Submodule 𝔤),
      ∃ (ha : 0 < a) (hcT : c ≤ T),
        (t : ℝ) ∈ Ioc a c ∧ (fun p : I => (p : ℝ)) ⁻¹' Ioc a c ∈ 𝓝 t ∧
        ∀ i j (s : Ioc a c), (Z i j s).1.1 =
          torusFirstJetPartialCLM j (W i ⟨s, ha.trans s.2.1, s.2.2.trans hcT⟩) := by
    let p₀ := (t : ℝ) / 2
    have hp₀ : 0 < p₀ := half_pos t.2.1
    have hp₀T : p₀ < T := (half_lt_self t.2.1).trans_le t.2.2
    let R := Icc p₀ T
    let : CompactSpace R := compactSpace_Icc p₀ T
    let toI (r : R) : Icc (0 : ℝ) T := ⟨r, hp₀.le.trans r.2.1, r.2.2⟩
    have hToI : Continuous toI := continuous_subtype_val.subtype_mk _
    let toPos (r : R) : I := ⟨r, hp₀.trans_le r.2.1, r.2.2⟩
    have hToPos : Continuous toPos := continuous_subtype_val.subtype_mk _
    let Jtail := J.comp ⟨toI, hToI⟩
    let Wtail (i : Fin 2) := (W i).comp ⟨toPos, hToPos⟩
    have hWtail (i : Fin 2) (r : R) :
        (Wtail i r).1.1 = torusFirstJetPartialCLM i (Jtail r) := hW i (toPos r)
    have hTail : Icc p₀ T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
      fun _ p => ⟨⟨hp₀.trans_le p.1.1, p.1.2⟩, p.2⟩
    obtain ⟨Bg, BgPart, hBg, hBgPart⟩ := exists_gaugeChartBackgroundSecondJetPath hp₀T
      ((hB.1.mono hTail).of_le (by simp))
    have hin (r : R) (x : Torus2) :
        ((Bg r).1.1 x, (Jtail r).1.1 x, (Jtail r).1.2 x) ∈ U :=
      (hForce (toPos r) x).1
    obtain ⟨F, Dbg, hΩ, hΦ, hF, hDmem, hDF⟩ :=
      exists_differentiatedTorusJetForcing hU hΨ Bg BgPart hBgPart Jtail Wtail hWtail hin
    let Ω : Set ((ChartJetPoint 𝔤 × (OneFormVal 𝔤 × 𝔤)) × (𝔤 × ((Fin 2 → ℝ) →L[ℝ] 𝔤))) :=
      {q | q.1.1 ∈ U}
    let Φ (q : (ChartJetPoint 𝔤 × (OneFormVal 𝔤 × 𝔤)) × (𝔤 × ((Fin 2 → ℝ) →L[ℝ] 𝔤))) :=
      fderiv ℝ Ψ q.1.1 (q.1.2, q.2)
    have hΦ' : ContDiffOn ℝ 1 Φ Ω := hΦ
    let q (i : Fin 2) (p : R × Torus2) :
        (ChartJetPoint 𝔤 × (OneFormVal 𝔤 × 𝔤)) × (𝔤 × ((Fin 2 → ℝ) →L[ℝ] 𝔤)) :=
      ((Dbg i p.1).1.1 p.2, (Wtail i p.1).1.1 p.2, (Wtail i p.1).1.2 p.2)
    have hq (i : Fin 2) : Continuous (q i) := by
      have h₁ := continuous_eval.comp
        (((continuous_fst.comp continuous_subtype_val).comp
          ((Dbg i).continuous.comp continuous_fst)).prodMk continuous_snd)
      have h₂ := continuous_eval.comp
        (((continuous_fst.comp continuous_subtype_val).comp
          ((Wtail i).continuous.comp continuous_fst)).prodMk continuous_snd)
      have h₃ := continuous_eval.comp
        (((continuous_snd.comp continuous_subtype_val).comp
          ((Wtail i).continuous.comp continuous_fst)).prodMk continuous_snd)
      exact h₁.prodMk (h₂.prodMk h₃)
    let DΦ (i : Fin 2) : C(R × Torus2,
        ((ChartJetPoint 𝔤 × (OneFormVal 𝔤 × 𝔤)) × (𝔤 × ((Fin 2 → ℝ) →L[ℝ] 𝔤))) →L[ℝ] 𝔤) :=
      ⟨fun p => fderiv ℝ Φ (q i p), continuousOn_univ.mp
        ((hΦ'.continuousOn_fderiv_of_isOpen hΩ le_rfl).comp (hq i).continuousOn
          (fun p _ => hDmem i p.1 p.2))⟩
    let M := ∑ i : Fin 2, ‖DΦ i‖
    have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => norm_nonneg (DΦ i)
    have hM' (i : Fin 2) (r : R) (x : Torus2) : ‖fderiv ℝ Φ (q i (r, x))‖ ≤ M := by
      have h : ‖DΦ i‖ ≤ M := Finset.single_le_sum (f := fun j => ‖DΦ j‖)
        (fun j _ => norm_nonneg (DΦ j)) (Finset.mem_univ i)
      exact ((DΦ i).norm_coe_le_norm (r, x)).trans h
    obtain ⟨d, hd, hGain⟩ := exists_short_firstJetPartials_of_smoothJetForcing M hM hΩ hΦ'
    let ε := min ((t : ℝ) / 4) (d / 4)
    have hε : 0 < ε := lt_min (div_pos t.2.1 (by norm_num)) (div_pos hd.1 (by norm_num))
    have hε₀ : ε ≤ (t : ℝ) / 4 := min_le_left _ _
    have hεd : ε ≤ d / 4 := min_le_right _ _
    let a := (t : ℝ) - ε
    let c := min T ((t : ℝ) + ε)
    have ha : 0 < a := by dsimp only [a]; linarith only [t.2.1, hε₀]
    have ha₀ : p₀ ≤ a := by dsimp only [a, p₀]; linarith only [t.2.1, hε₀]
    have hat : a < (t : ℝ) := sub_lt_self _ hε
    have htc : (t : ℝ) ≤ c := le_min t.2.2 (le_add_of_nonneg_right hε.le)
    have hcT : c ≤ T := min_le_left _ _
    let ℓ := c - a
    have hℓ : 0 ≤ ℓ := sub_nonneg.mpr (hat.le.trans htc)
    have haℓ : a + ℓ = c := by dsimp only [ℓ]; ring
    have hlen : ℓ ≤ d := by
      have hc : c ≤ (t : ℝ) + ε := min_le_right _ _
      dsimp only [ℓ, a]
      linarith only [hc, hεd, hd.1]
    have hℓ₁ : ℓ ≤ 1 := hlen.trans hd.2
    obtain ⟨g, hg, hRestart⟩ := exists_roughFlatJet_path_restart_shift hT hT₁ hb f J hJ ha hℓ
      (haℓ.trans_le hcT)
    let ir (s : Icc (0 : ℝ) ℓ) : R :=
      ⟨a + (s : ℝ), ha₀.trans (le_add_of_nonneg_right s.2.1),
        (add_le_add le_rfl s.2.2).trans (haℓ.trans_le hcT)⟩
    have hir : Continuous ir := (continuous_subtype_val.const_add a).subtype_mk _
    let e : C(Icc (0 : ℝ) ℓ, R) := ⟨ir, hir⟩
    let J' := Jtail.comp e
    have hJ' (s : Icc (0 : ℝ) ℓ) :
        J' s = flatHeatC1 s (J' ⟨0, le_rfl, hℓ⟩) + roughFlatJetDuhamel hℓ 0 g s := by
      have h0 : toI (ir ⟨0, le_rfl, hℓ⟩) = ⟨a, ha.le, (le_add_of_nonneg_right hℓ).trans
          (haℓ.trans_le hcT)⟩ := Subtype.ext (add_zero a)
      change J (toI (ir s)) = flatHeatC1 s (J (toI (ir ⟨0, le_rfl, hℓ⟩))) +
        roughFlatJetDuhamel hℓ 0 g s
      rw [h0]
      exact hRestart s
    have hgF (s : Icc (0 : ℝ) ℓ) : g s = (F (ir s)).1.1 := by
      apply ContinuousMap.ext
      intro x
      rw [hg, hF, hBg]
      exact (hForce (toPos (ir s)) x).2.trans
        (S.gaugeExpChartPointwiseForce_eq (Jtail (ir s)) (B (ir s)) x).symm
    obtain ⟨G, hG, hWD⟩ := exists_roughFlatJetMild_differentiated_restart hℓ hℓ₁ J' (F.comp e)
      g hgF hJ' (fun i => (Wtail i).comp e) (fun i s => hWtail i (ir s))
    have hLoc (i : Fin 2) := hGain hℓ hlen ((Wtail i).comp e) ((Dbg i).comp e) (G i) (hWD i)
      (fun s x => hDmem i (ir s) x)
      (fun s x => by
        change G i s x = Φ (q i (ir s, x))
        rw [hG]
        exact hDF i (ir s) x)
      (fun s x => hM' i (ir s) x)
    choose Zl hZl using hLoc
    let shift (s : Ioc a c) : Ioc (0 : ℝ) ℓ :=
      ⟨(s : ℝ) - a, sub_pos.mpr s.2.1, sub_le_sub_right s.2.2 _⟩
    have hShift : Continuous shift :=
      (continuous_subtype_val.sub (continuous_const :
        Continuous (fun _ : Ioc a c => a))).subtype_mk _
    have hL : (fun p : I => (p : ℝ)) ⁻¹' Ioi a ∈ 𝓝 t :=
      (isOpen_Ioi.preimage continuous_subtype_val).mem_nhds hat
    have hR : (fun p : I => (p : ℝ)) ⁻¹' Iio ((t : ℝ) + ε) ∈ 𝓝 t :=
      (isOpen_Iio.preimage continuous_subtype_val).mem_nhds (lt_add_of_pos_right _ hε)
    have hN : (fun p : I => (p : ℝ)) ⁻¹' Ioc a c ∈ 𝓝 t := by
      filter_upwards [hL, hR] with p hp₁ hp₂
      exact ⟨hp₁, le_min p.2.2 (le_of_lt hp₂)⟩
    refine ⟨a, c, fun i j => (Zl i j).comp ⟨shift, hShift⟩, ha, hcT, ⟨hat, htc⟩, hN, ?_⟩
    intro i j s
    rw [ContinuousMap.comp_apply, hZl]
    apply congrArg (fun v : I => torusFirstJetPartialCLM j (W i v))
    apply Subtype.ext
    change a + ((s : ℝ) - a) = s
    ring
  choose a c Z ha hc ht hN hEq using hLocal
  let V (i j : Fin 2) (t : I) := Z t i j ⟨t, ht t⟩
  have hV (i j : Fin 2) : Continuous (V i j) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    let N := (fun p : I => (p : ℝ)) ⁻¹' Ioc (a t) (c t)
    apply ContinuousOn.continuousAt (s := N) _ (hN t)
    rw [continuousOn_iff_continuous_domRestrict]
    let e (p : N) : Ioc (a t) (c t) := ⟨(p.1 : ℝ), p.2⟩
    have he : Continuous e := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    apply ((Z t i j).continuous.comp he).congr
    intro p
    apply torusC1_ext_value
    intro x
    exact congrArg (fun f : C(Torus2, 𝔤) => f x)
      ((hEq t i j (e p)).trans (hEq p.1 i j ⟨p.1, ht p.1⟩).symm)
  exact ⟨fun i j => ⟨V i j, hV i j⟩, fun i j t => hEq t i j ⟨t, ht t⟩⟩

/-- The actual gauge chart mild path has continuous first and second spatial
derivative paths in the first-jet graph on `Ioc 0 T`, hence continuous third
spatial derivatives at every positive time, including `T`. -/
theorem exists_gaugeExpChartMild_jetPartials_two {T b : ℝ}
    (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hb : b < 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (J : C(Icc (0 : ℝ) T, torusC1Submodule 𝔤))
    (f : C(Icc (0 : ℝ) T, C(Torus2, 𝔤)))
    (hJ : ∀ t : Icc (0 : ℝ) T, J t = roughFlatJetDuhamel hT b f t)
    (hForce : ∀ (t : Ioc (0 : ℝ) T) x,
      let q : Icc (0 : ℝ) T := ⟨t, t.2.1.le, t.2.2⟩
      (S.gaugeExpRightLogDifferential ((J q).1.1 x)).IsInvertible ∧
        roughHeatUnweight hT b f t x = S.gaugeExpChartForcing (J q).1.1 (B t) x) :
    ∃ W : Fin 2 → C(Ioc (0 : ℝ) T, torusC1Submodule 𝔤),
      ∃ Z : Fin 2 → Fin 2 → C(Ioc (0 : ℝ) T, torusC1Submodule 𝔤),
        (∀ i (t : Ioc (0 : ℝ) T), (W i t).1.1 =
          torusFirstJetPartialCLM i (J ⟨t, t.2.1.le, t.2.2⟩)) ∧
        ∀ i j (t : Ioc (0 : ℝ) T), (Z i j t).1.1 = torusFirstJetPartialCLM j (W i t) := by
  obtain ⟨W, hW⟩ := S.exists_gaugeExpChartMild_firstJetPartials hT hT₁ hb hB J f hJ hForce
  obtain ⟨Z, hZ⟩ :=
    S.exists_gaugeExpChartMild_secondJetPartials hT hT₁ hb hB J f hJ hForce W hW
  exact ⟨W, Z, hW, hZ⟩

end YangMillsGlobal.YMHSetting

namespace YangMillsGlobal.YMHSetting

open Set
open scoped ContDiff

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- The exponential-chart mild path has three spatial derivatives at every positive time,
including the terminal slice. -/
theorem contDiff_three_gaugeExpChartMild_positive {T b : ℝ}
    (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hb : b < 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (J : C(Icc (0 : ℝ) T, torusC1Submodule 𝔤))
    (f : C(Icc (0 : ℝ) T, C(Torus2, 𝔤)))
    (hJ : ∀ t : Icc (0 : ℝ) T, J t = roughFlatJetDuhamel hT b f t)
    (hForce : ∀ (t : Ioc (0 : ℝ) T) x,
      let q : Icc (0 : ℝ) T := ⟨t, t.2.1.le, t.2.2⟩
      (S.gaugeExpRightLogDifferential ((J q).1.1 x)).IsInvertible ∧
        roughHeatUnweight hT b f t x = S.gaugeExpChartForcing (J q).1.1 (B t) x)
    (t : Ioc (0 : ℝ) T) :
    ContDiff ℝ 3 ((J ⟨t, t.2.1.le, t.2.2⟩).1.1 ∘ torusProj) := by
  obtain ⟨W, Z, hW, hZ⟩ := S.exists_gaugeExpChartMild_jetPartials_two hT hT₁ hb hB J f hJ hForce
  exact contDiff_three_of_torusFirstJet_partials (J ⟨t, t.2.1.le, t.2.2⟩)
    (fun i => W i t) (fun i j => Z i j t) (fun i => hW i t) (fun i j => hZ i j t)

end YangMillsGlobal.YMHSetting
