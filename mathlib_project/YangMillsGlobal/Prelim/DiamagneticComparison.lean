/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.YMFlow.Defs
public import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Heat.Monotonicity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation
import YangMillsGlobal.Heat.TransportParametrix
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.YMFlow.FlatHeat.Strichartz

/-! # Pointwise comparison for the norm of a covariant heat solution -/

public section

namespace YangMillsGlobal.Proofs

open Filter MeasureTheory Set
open scoped NNReal Topology

private theorem comparison_flatHeat_mono (r : ℝ≥0) {f g : C(Torus2, ℝ)}
    (hfg : ∀ y, f y ≤ g y) (x : Torus2) :
    flatHeatEvolution r f x ≤ flatHeatEvolution r g x := by
  by_cases hr : r = 0
  · simpa only [hr, flatHeatEvolution_zero, ContinuousLinearMap.id_apply] using hfg x
  have hpos : (0 : ℝ) < r := by exact_mod_cast pos_iff_ne_zero.mpr hr
  rw [flatHeatEvolution_apply_pos hpos, flatHeatEvolution_apply_pos hpos]
  have hK := continuous_torusHeatKernel hpos
  have hfun (v : C(Torus2, ℝ)) :
      Integrable (fun y => torusHeatKernel r y • v (x - y)) :=
    (hK.smul (v.continuous.comp (continuous_const.sub continuous_id)))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  exact integral_mono (hfun f) (hfun g) fun y =>
    mul_le_mul_of_nonneg_left (hfg (x - y)) (torusHeatKernel_pos hpos y).le

private theorem comparison_time_slice {f : ℝ → Torus2 → ℝ} {a b : ℝ} {k : WithTop ℕ∞}
    (hf : ContDiffOn ℝ k (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) (x : Torus2) :
    ContDiffOn ℝ k (fun t => f t x) (Icc a b) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  exact hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ ht => ⟨ht, mem_univ y⟩)

private theorem comparison_continuous_timeDeriv {f : ℝ → Torus2 → ℝ} {a b : ℝ}
    (hab : a < b)
    (hf : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) :
    Continuous (fun p : Icc a b × Torus2 =>
      derivWithin (fun t => f t p.2) (Icc a b) p.1) := by
  let lift (q : ℝ × (Fin 2 → ℝ)) := f q.1 (torusProj q.2)
  let D := Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))
  let w : ℝ × (Fin 2 → ℝ) := (1, 0)
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hdf : ContDiffOn ℝ 0 (fderivWithin ℝ lift D) D :=
    hf.fderivWithin hD (by norm_num)
  refine continuous_torusLift_slab (f := fun t x => derivWithin (fun s => f s x) (Icc a b) t)
    (((ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp_contDiffOn hdf).continuousOn.congr ?_)
  rintro ⟨t, y⟩ hty
  have ht : t ∈ Icc a b := hty.1
  have hl : HasDerivAt (fun s : ℝ => (s, y)) w t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  have hmap : MapsTo (fun s : ℝ => (s, y)) (Icc a b) D :=
    fun _ hs => ⟨hs, mem_univ y⟩
  have hcomp := (hf.differentiableOn (by norm_num) (t, y) hty).hasFDerivWithinAt
    |>.comp_hasDerivWithinAt t hl.hasDerivWithinAt hmap
  exact hcomp.derivWithin (uniqueDiffOn_Icc hab t ht)

private theorem comparison_continuous_flatLap {f : ℝ → Torus2 → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) :
    Continuous (fun q : Icc a b × Torus2 => flatLap (f q.1) q.2) := by
  unfold flatLap
  refine continuous_finsetSum _ fun j _ => ?_
  have h₁ := contDiffOn_torusPartial_lift hab (m := 1) (hf.of_le (by norm_num)) j
  have h₁' : ContDiffOn ℝ (0 + 1)
      (fun q : ℝ × (Fin 2 → ℝ) => torusPartial j (f q.1) (torusProj q.2))
      (Icc a b ×ˢ univ) := by simpa only [zero_add] using h₁
  have h₂ := contDiffOn_torusPartial_lift (f := fun t => torusPartial j (f t)) hab (m := 0) h₁' j
  exact continuous_torusLift_slab (f := fun t => torusPartial j (torusPartial j (f t)))
    h₂.continuousOn

private theorem comparison_hasDerivAt_of_pointwise {u v : ℝ → C(Torus2, ℝ)} {a b : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hv : Continuous v)
    (hd : ∀ s ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x) (v s x) s)
    {s : ℝ} (hs : s ∈ Ioo a b) :
    HasDerivAt u (v s) s := by
  have hp := intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable a s)
    hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
  refine (hp.const_add (u a)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
  ext x
  let ev : C(Torus2, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  have hc : ContinuousOn (fun t => u t x) (Icc a r) :=
    ev.continuous.comp_continuousOn (hu.mono (Icc_subset_Icc_right hr.2.le))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1.le hc
    (fun q hq => hd q ⟨hq.1, hq.2.trans hr.2⟩ x)
    ((ev.continuous.comp hv).intervalIntegrable a r)
  change (∫ q in a..r, ev (v q)) = u r x - u a x at hi
  rw [ev.intervalIntegral_comp_comm (hv.intervalIntegrable a r)] at hi
  change u r x = u a x + ev (∫ q in a..r, v q)
  rw [hi]
  ring

variable {𝔨 E : Type*}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The norm of a smooth forced covariant heat solution is bounded pointwise by
flat heat evolution of the initial norm and the Duhamel integral of the forcing norm. -/
theorem norm_le_flatHeatEvolution_add_of_skew
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a t : ℝ} (hat : a ≤ t) {B : ℝ → Torus2 → OneFormVal 𝔨}
    {u G : ℝ → C(Torus2, E)}
    (hB : ∀ s ∈ Ioo a t, ContDiff ℝ 1 (B s ∘ torusProj))
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Icc a t ×ˢ univ))
    (hG : ContinuousOn G (Icc a t))
    (hheat : ∀ s ∈ Ioo a t, ∀ y,
      HasDerivAt (fun r => u r y) (covLap act (B s) (u s) y + G s y) s)
    (x : Torus2) :
    let normMap : C(E, ℝ) := ⟨fun v => ‖v‖, continuous_norm⟩
    ‖u t x‖ ≤ flatHeatEvolution (Real.toNNReal (t - a)) (normMap.comp (u a)) x +
      ∫ s in a..t, flatHeatEvolution (Real.toNNReal (t - s)) (normMap.comp (G s)) x := by
  rcases hat.eq_or_lt with rfl | hat
  · simp [flatHeatEvolution_zero]
  let normMap : C(E, ℝ) := ⟨fun v => ‖v‖, continuous_norm⟩
  let aNorm := normMap.comp (u a)
  let gNorm (s : ℝ) := normMap.comp (G s)
  change ‖u t x‖ ≤ flatHeatEvolution (Real.toNNReal (t - a)) aNorm x +
    ∫ s in a..t, flatHeatEvolution (Real.toNNReal (t - s)) (gNorm s) x
  have hgn : ContinuousOn gNorm (Icc a t) :=
    normMap.continuous_postcomp.comp_continuousOn hG
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let ε := δ ^ 2
  have hε : 0 < ε := sq_pos_of_pos hδ
  let regMap : C(E, ℝ) :=
    ⟨regularizedNorm ε, Real.continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const)⟩
  let w (s : ℝ) : C(Torus2, ℝ) := regMap.comp (u s)
  have hw : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => w q.1 (torusProj q.2))
      (Icc a t ×ˢ univ) :=
    ((hu.norm_sq (𝕜 := ℝ)).add contDiffOn_const).sqrt fun q _ =>
      (add_pos_of_nonneg_of_pos (sq_nonneg ‖u q.1 (torusProj q.2)‖) hε).ne'
  have hw₁ := hw.of_le one_le_two
  have hwc : ContinuousOn w (Icc a t) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (⟨_, continuous_torusLift_slab (f := fun s y => w s y) hw.continuousOn⟩ :
      C(Icc a t × Torus2, ℝ)).curry.continuous
  let wDtSlab : C(Icc a t, C(Torus2, ℝ)) :=
    (⟨fun q => derivWithin (fun s => w s q.2) (Icc a t) q.1,
      comparison_continuous_timeDeriv (f := fun s y => w s y) hat hw₁⟩ :
      C(Icc a t × Torus2, ℝ)).curry
  let wLapSlab : C(Icc a t, C(Torus2, ℝ)) :=
    (⟨fun q => flatLap (w q.1) q.2,
      comparison_continuous_flatLap (f := fun s y => w s y) hat hw⟩ :
      C(Icc a t × Torus2, ℝ)).curry
  let wDt := IccExtend hat.le wDtSlab
  let residual := IccExtend hat.le (wDtSlab - wLapSlab)
  have hDtC : Continuous wDt := wDtSlab.continuous.Icc_extend'
  have hResC : Continuous residual := (wDtSlab - wLapSlab).continuous.Icc_extend'
  have hDt {s : ℝ} (hs : s ∈ Icc a t) (y : Torus2) :
      wDt s y = derivWithin (fun r => w r y) (Icc a t) s := by
    rw [show wDt = IccExtend hat.le wDtSlab from rfl, IccExtend_of_mem _ _ hs]
    rfl
  have hRes {s : ℝ} (hs : s ∈ Icc a t) (y : Torus2) :
      residual s y = wDt s y - flatLap (w s) y := by
    rw [show residual = IccExtend hat.le (wDtSlab - wLapSlab) from rfl,
      IccExtend_of_mem _ _ hs, hDt hs y]
    rfl
  have hwPoint (s : ℝ) (hs : s ∈ Ioo a t) (y : Torus2) :
      HasDerivAt (fun r => w r y) (wDt s y) s := by
    rw [hDt ⟨hs.1.le, hs.2.le⟩ y]
    exact ((comparison_time_slice hw₁ y).differentiableOn (by norm_num) s
      ⟨hs.1.le, hs.2.le⟩).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hsol := flatHeatEvolution_duhamel (a := a) (t := t) (u := w)
    (v := wDt) (F := residual) hat.le hwc hResC.continuousOn
    (fun s hs => comparison_hasDerivAt_of_pointwise hwc hDtC hwPoint hs)
    (fun s hs => contDiff_torusLift_slice (f := fun r y => w r y) hw
      (show s ∈ Icc a t from ⟨hs.1.le, hs.2.le⟩)) (fun s hs y => by
      change wDt s y = flatLap (w s) y + residual s y
      rw [hRes ⟨hs.1.le, hs.2.le⟩]
      ring)
  let ev : C(Torus2, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  have hrInt : IntervalIntegrable
      (fun s => flatHeatEvolution (Real.toNNReal (t - s)) (residual s)) volume a t :=
    intervalIntegrable_flatHeatEvolution_delay hResC.continuousOn
  have hsolx := congrArg (fun f : C(Torus2, ℝ) => f x) hsol
  change w t x = flatHeatEvolution (Real.toNNReal (t - a)) (w a) x +
    ev (∫ s in a..t, flatHeatEvolution (Real.toNNReal (t - s)) (residual s)) at hsolx
  rw [← ev.intervalIntegral_comp_comm hrInt] at hsolx
  have hresInt :
      (∫ s in a..t, flatHeatEvolution (Real.toNNReal (t - s)) (residual s) x) ≤
        ∫ s in a..t, flatHeatEvolution (Real.toNNReal (t - s)) (gNorm s) x := by
    have hiR := (ev.continuous.comp_continuousOn
      (continuousOn_flatHeatEvolution_delay hResC.continuousOn t)).intervalIntegrable_of_Icc
        (μ := volume) hat.le
    have hiG := (ev.continuous.comp_continuousOn
      (continuousOn_flatHeatEvolution_delay hgn t)).intervalIntegrable_of_Icc (μ := volume) hat.le
    refine intervalIntegral.integral_mono_on_of_le_Ioo hat.le hiR hiG ?_
    intro s hs
    apply comparison_flatHeat_mono _ (x := x)
    intro y
    rw [hRes ⟨hs.1.le, hs.2.le⟩ y, ← (hwPoint s hs y).deriv]
    exact deriv_regularizedNorm_sub_flatLap_le_of_skew act hskew (hB s hs)
      (contDiff_torusLift_slice (f := fun r z => u r z) hu ⟨hs.1.le, hs.2.le⟩)
      y (G s y) (hheat s hs y) hε
  have hnorm : ‖w a - aNorm‖ ≤ δ := by
    apply (ContinuousMap.norm_le _ hδ.le).mpr
    intro y
    have he := regularizedNorm_error hε.le (u a y)
    change |regularizedNorm ε (u a y) - ‖u a y‖| ≤ δ
    simpa only [abs_of_nonneg he.1, ε, Real.sqrt_sq hδ.le] using he.2
  let S := flatHeatEvolution (E := ℝ) (Real.toNNReal (t - a))
  have hinit : S (w a) x ≤ S aNorm x + δ := by
    rw [add_comm (S aNorm x) δ, ← sub_le_iff_le_add, ← ContinuousMap.sub_apply, ← map_sub]
    calc
      S (w a - aNorm) x ≤ ‖S (w a - aNorm) x‖ := le_abs_self _
      _ ≤ ‖S (w a - aNorm)‖ := ContinuousMap.norm_coe_le_norm _ _
      _ ≤ ‖w a - aNorm‖ := by
        have hS : ‖S‖ ≤ 1 := norm_flatHeatEvolution_le_one _
        calc
          ‖S (w a - aNorm)‖ ≤ ‖S‖ * ‖w a - aNorm‖ := S.le_opNorm _
          _ ≤ 1 * ‖w a - aNorm‖ := mul_le_mul_of_nonneg_right hS (norm_nonneg _)
          _ = _ := one_mul _
      _ ≤ δ := hnorm
  have hout : ‖u t x‖ ≤ w t x := sub_nonneg.mp (regularizedNorm_error hε.le (u t x)).1
  apply hout.trans
  rw [hsolx]
  exact (add_le_add hinit hresInt).trans_eq (by
    dsimp [S]
    ring)

section CurvatureEndpoint

open scoped ContDiff

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#97; TeX L1064, L3470–3483). The lifted curvature component has two
joint derivatives on the closed time slab. -/
private theorem contDiffOn_curvature01_endpoint_lift [FiniteDimensional ℝ 𝔤]
    (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc a b) B) :
    ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => curvature S (B q.1) (torusProj q.2) 0 1)
      (Icc a b ×ˢ univ) := by
  have hcomp (j : Fin 2) : ContDiffOn ℝ (2 + 1)
      (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2) j) (Icc a b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn
      (hB.1.of_le (by simp))
  have hpartial (j k : Fin 2) : ContDiffOn ℝ 2
      (fun q : ℝ × (Fin 2 → ℝ) => torusPartial j (fun y => B q.1 y k) (torusProj q.2))
      (Icc a b ×ˢ univ) :=
    contDiffOn_torusPartial_lift (f := fun t x => B t x k) hab (hcomp k) j
  have horder : (2 : ℕ∞ω) ≤ 2 + 1 := by norm_num
  have hbr := S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn ((hcomp 0).of_le horder)
  exact ((hpartial 0 1).sub (hpartial 1 0)).add
    (hbr.clm_apply ((hcomp 1).of_le horder))

/-- Internal (#97; TeX L3470–3483, especially L3481). On a translated closed slab, the
squared curvature endpoint is controlled by the initial energy and the energy decrease. -/
theorem exists_curvature_endpoint_of_energy_decrease [FiniteDimensional ℝ 𝔤] :
    ∃ K : ℝ, 0 < K ∧ ∀ (S : YMHSetting n 𝔤 V)
      (B : ℝ → Torus2 → OneFormVal 𝔤) (a T : ℝ),
      0 < T → T ≤ 1 / 2 → IsYMFlowOn S (Icc a (a + T)) B →
      let E₀ := ∫ x, ‖curvature S (B a) x 0 1‖ ^ 2
      let E₁ := ∫ x, ‖curvature S (B (a + T)) x 0 1‖ ^ 2
      (∫ t in a..a + T, (⨆ x : Torus2, ‖curvature S (B t) x 0 1‖) ^ 2) ≤
        K * (T * E₀ + |Real.log T| * (E₀ - E₁)) := by
  let c : ℝ := 3 / (2 * Real.pi) ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c * 104, mul_pos hc (by norm_num), ?_⟩
  intro S B a T hT hThalf hB E₀ E₁
  have hab : a < a + T := lt_add_of_pos_right a hT
  let F (t : ℝ) (x : Torus2) := curvature S (B t) x 0 1
  have hF : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => F q.1 (torusProj q.2))
      (Icc a (a + T) ×ˢ univ) := contDiffOn_curvature01_endpoint_lift S hab hB
  let Fslab : C(Icc a (a + T) × Torus2, 𝔤) :=
    ⟨_, continuous_torusLift_slab (f := F) hF.continuousOn⟩
  let u := IccExtend hab.le Fslab.curry
  have hu (t : ℝ) (ht : t ∈ Icc a (a + T)) : (u t : Torus2 → 𝔤) = F t := by
    rw [show u t = Fslab.curry ⟨t, ht⟩ from IccExtend_of_mem hab.le Fslab.curry ht]
    rfl
  have huc : Continuous u := Fslab.curry.continuous.Icc_extend'
  let normMap : C(𝔤, ℝ) := ⟨fun v => ‖v‖, continuous_norm⟩
  let M := normMap.comp (u a)
  have hM (x : Torus2) : M x = ‖F a x‖ := by
    change ‖u a x‖ = _
    rw [hu a (left_mem_Icc.mpr hab.le)]
  let P (t : ℝ) := flatHeatEvolution (Real.toNNReal t) M
  have hPc : Continuous P := (continuous_flatHeatEvolution M).comp continuous_real_toNNReal
  have hcompare (t : ℝ) (ht : t ∈ Icc a (a + T)) (x : Torus2) :
      ‖F t x‖ ≤ P (t - a) x := by
    have hsub : Icc a t ⊆ Icc a (a + T) := Icc_subset_Icc_right ht.2
    have hus : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
        (Icc a t ×ˢ univ) :=
      (hF.mono (prod_mono hsub Subset.rfl)).congr fun q hq =>
        congrFun (hu q.1 (hsub hq.1)) (torusProj q.2)
    have hBs (s : ℝ) (hs : s ∈ Ioo a t) : ContDiff ℝ 1 (B s ∘ torusProj) :=
      (contDiff_torusLift_slice hB.1 (hsub (Ioo_subset_Icc_self hs))).of_le (by simp)
    have hheat (s : ℝ) (hs : s ∈ Ioo a t) (y : Torus2) :
        HasDerivAt (fun r => u r y) (covLap S.bracket (B s) (u s) y) s := by
      have hs' : s ∈ Ioo a (a + T) := ⟨hs.1, hs.2.trans_le ht.2⟩
      rw [hu s (Ioo_subset_Icc_self hs')]
      refine (hB.hasDerivAt_curvature (by rwa [interior_Icc]) y).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with r hr
      exact congrFun (hu r (Ioo_subset_Icc_self hr)) y
    have h := norm_le_flatHeatEvolution_add_of_skew S.bracket S.inner_bracket_left ht.1
      (G := fun _ => 0) hBs hus continuousOn_const
      (fun s hs y => by simpa only [ContinuousMap.zero_apply, add_zero] using hheat s hs y) x
    have hzero : normMap.comp (0 : C(Torus2, 𝔤)) = 0 := by
      apply ContinuousMap.ext
      intro y
      change ‖(0 : 𝔤)‖ = (0 : ℝ)
      exact norm_zero
    change ‖u t x‖ ≤ P (t - a) x + ∫ s in a..t,
      flatHeatEvolution (Real.toNNReal (t - s)) (normMap.comp (0 : C(Torus2, 𝔤))) x at h
    simpa only [hu t ht, hzero, map_zero, ContinuousMap.zero_apply,
      intervalIntegral.integral_zero, add_zero] using h
  have hsup (t : ℝ) (ht : t ∈ Icc a (a + T)) :
      (⨆ x : Torus2, ‖F t x‖) = ‖u t‖ := by
    rw [ContinuousMap.norm_eq_iSup_norm, hu t ht]
  have hint : IntervalIntegrable (fun t => (⨆ x : Torus2, ‖F t x‖) ^ 2) volume a (a + T) :=
    ((huc.norm.continuousOn.congr hsup).pow 2).intervalIntegrable_of_Icc hab.le
  have hpoint (t : ℝ) (ht : t ∈ Icc a (a + T)) :
      (⨆ x : Torus2, ‖F t x‖) ^ 2 ≤ ‖P (t - a)‖ ^ 2 := by
    apply pow_le_pow_left₀ (Real.iSup_nonneg fun _ => norm_nonneg _) _ 2
    exact ciSup_le fun x => (hcompare t ht x).trans
      ((Real.le_norm_self _).trans ((P (t - a)).norm_coe_le_norm x))
  have hshift : a + T - a = T := by ring
  have hright : a + T ∈ Icc a (a + T) := right_mem_Icc.mpr hab.le
  have hFc : Continuous (F (a + T)) := by
    rw [← hu (a + T) hright]
    exact (u (a + T)).continuous
  have hterminal : E₁ ≤ ∫ x, P T x ^ 2 := by
    refine integral_mono
      ((hFc.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
      (((P T).continuous.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
    intro x
    have h := hcompare (a + T) hright x
    rw [hshift] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hinitial : (∫ x, M x ^ 2) = E₀ := by simp only [hM, F, E₀]
  have hinitNonneg : 0 ≤ T * E₀ := mul_nonneg hT.le (integral_nonneg fun _ => sq_nonneg _)
  have hPint : IntervalIntegrable (fun t => ‖P (t - a)‖ ^ 2) volume a (a + T) :=
    ((hPc.comp (continuous_id.sub continuous_const)).norm.pow 2).intervalIntegrable a (a + T)
  change (∫ t in a..a + T, (⨆ x : Torus2, ‖F t x‖) ^ 2) ≤ _
  calc
    _ ≤ ∫ t in a..a + T, ‖P (t - a)‖ ^ 2 :=
      intervalIntegral.integral_mono_on hab.le hint hPint hpoint
    _ = ∫ t in (0 : ℝ)..T, ‖P t‖ ^ 2 := by
      rw [intervalIntegral.integral_comp_sub_right (fun t => ‖P t‖ ^ 2), sub_self, hshift]
    _ ≤ c * (T * E₀ + 104 * |Real.log T| * (E₀ - ∫ x, P T x ^ 2)) := by
      simpa only [hinitial] using integral_sq_norm_flatHeatEvolution_le_of_energy_decrease M hT
        hThalf
    _ ≤ c * (T * E₀ + 104 * |Real.log T| * (E₀ - E₁)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left hterminal E₀)
          (show 0 ≤ 104 * |Real.log T| by positivity))) hc.le
    _ ≤ c * 104 * (T * E₀ + |Real.log T| * (E₀ - E₁)) := by
      rw [mul_assoc c 104]
      apply mul_le_mul_of_nonneg_left _ hc.le
      linarith only [hinitNonneg]

end CurvatureEndpoint

section ClassicalFlatHeat

open scoped ContDiff

/-- Internal (#97; TeX L3430–3439). The scalar endpoint estimate for classical
solutions with their continuous time-zero trace on the closed slab. -/
theorem exists_classical_flatHeat_endpoint :
    ∃ K : ℝ, 0 < K ∧ ∀ (T : ℝ) (u : ℝ → Torus2 → ℝ),
      0 < T → T ≤ 1 → IsClassicalSolOn (fun _ => flatLap) (Icc 0 T) u →
      Real.sqrt (∫ t in (0 : ℝ)..T, (⨆ x : Torus2, |u t x|) ^ 2) ≤
        K * Real.sqrt (∫ x, (u 0 x) ^ 2) := by
  let c : ℝ := 48 / (2 * Real.pi) ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨Real.sqrt c, Real.sqrt_pos.2 hc, ?_⟩
  intro T u hT hT₁ hu
  have hu₂ : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Icc 0 T ×ˢ univ) := hu.1.of_le (by simp)
  let U : C(Icc (0 : ℝ) T × Torus2, ℝ) :=
    ⟨_, continuous_torusLift_slab (f := u) hu₂.continuousOn⟩
  let v := IccExtend hT.le U.curry
  have hv (t : ℝ) (ht : t ∈ Icc 0 T) : (v t : Torus2 → ℝ) = u t := by
    rw [show v t = U.curry ⟨t, ht⟩ from IccExtend_of_mem hT.le U.curry ht]
    rfl
  have hvc : Continuous v := U.curry.continuous.Icc_extend'
  let L : C(Icc (0 : ℝ) T × Torus2, ℝ) :=
    ⟨_, comparison_continuous_flatLap hT hu₂⟩
  let w := IccExtend hT.le L.curry
  have hw (t : ℝ) (ht : t ∈ Icc 0 T) : (w t : Torus2 → ℝ) = flatLap (u t) := by
    rw [show w t = L.curry ⟨t, ht⟩ from IccExtend_of_mem hT.le L.curry ht]
    rfl
  have hwc : Continuous w := L.curry.continuous.Icc_extend'
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) (x : Torus2) :
      HasDerivAt (fun r => v r x) (w s x) s := by
    rw [hw s (Ioo_subset_Icc_self hs)]
    refine (hu.2 s (by rwa [interior_Icc]) x).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact congrFun (hv r (Ioo_subset_Icc_self hr)) x
  have hsemigroup (t : ℝ) (ht : t ∈ Icc 0 T) :
      v t = flatHeatEvolution (Real.toNNReal t) (v 0) := by
    have hsub (s : ℝ) (hs : s ∈ Ioo 0 t) : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have h := flatHeatEvolution_duhamel (u := v) (v := w) (F := fun _ => 0)
      ht.1 hvc.continuousOn continuousOn_const
      (fun s hs => comparison_hasDerivAt_of_pointwise hvc.continuousOn hwc hd (hsub s hs))
      (fun s hs => by
        rw [hv s (Ioo_subset_Icc_self (hsub s hs))]
        exact contDiff_torusLift_slice hu₂ (Ioo_subset_Icc_self (hsub s hs)))
      (fun s hs x => by
        rw [hw s (Ioo_subset_Icc_self (hsub s hs)), hv s (Ioo_subset_Icc_self (hsub s hs))]
        simp only [flatLap, ContinuousMap.zero_apply, add_zero])
    simpa only [sub_zero, map_zero, intervalIntegral.integral_zero, add_zero] using h
  have hint :
      (∫ t in (0 : ℝ)..T, (⨆ x : Torus2, |u t x|) ^ 2) =
        ∫ t in (0 : ℝ)..T, ‖flatHeatEvolution (Real.toNNReal t) (v 0)‖ ^ 2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT.le]
    intro t ht
    change (⨆ x : Torus2, |u t x|) ^ 2 = ‖flatHeatEvolution (Real.toNNReal t) (v 0)‖ ^ 2
    rw [← hsemigroup t ht, ContinuousMap.norm_eq_iSup_norm, hv t ht]
    simp only [Real.norm_eq_abs]
  rw [hint]
  calc
    _ ≤ Real.sqrt (c * ∫ x, v 0 x ^ 2) :=
      Real.sqrt_le_sqrt (integral_sq_norm_flatHeatEvolution_le (v 0) hT.le hT₁)
    _ = _ := by rw [Real.sqrt_mul hc.le, hv 0 (left_mem_Icc.2 hT.le)]

/-- Internal (#97; TeX L3465–3467). The decrease of scalar heat energy is twice
the integrated squared spatial gradient. -/
theorem flatHeat_energy_decrease_eq_gradient (T : ℝ) (u : ℝ → Torus2 → ℝ)
    (_hT : 0 < T) (_hu : IsClassicalSolOn (fun _ => flatLap) (Icc 0 T) u) :
    (∫ x, (u 0 x) ^ 2) - (∫ x, (u T x) ^ 2) =
      2 * ∫ t in (0 : ℝ)..T, ∑ j : Fin 2, ∫ x, (torusPartial j (u t) x) ^ 2 := by
  have hu₂ : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Icc 0 T ×ˢ univ) := _hu.1.of_le (by simp)
  let act : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := 0
  have hD (A : Torus2 → OneFormVal ℝ) (j : Fin 2) (v : Torus2 → ℝ) :
      covD act A j v = torusPartial j v := by
    funext x
    simp [covD, act]
  have hgrad (j : Fin 2) :
      Continuous (fun q : Icc (0 : ℝ) T × Torus2 => torusPartial j (u q.1) q.2) := by
    have hu₁ : ContDiffOn ℝ (0 + 1) (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
        (Icc 0 T ×ˢ univ) := by simpa only [zero_add] using hu₂.of_le one_le_two
    exact continuous_torusLift_slab (f := fun t => torusPartial j (u t))
      (contDiffOn_torusPartial_lift _hT hu₁ j).continuousOn
  have h := integral_weighted_norm_sq_covHeat_identity act
    (show ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w) from by simp [act])
    _hT.le (B := fun _ _ => 0) (u := u) (ut := fun t => flatLap (u t))
    (G := fun _ _ => 0) (K := fun _ _ => 1) (Kt := fun _ _ => 0)
    continuous_const continuous_const (continuous_torusLift_slab hu₂.continuousOn)
    (comparison_continuous_flatLap _hT hu₂) continuous_const
    (fun j => by simpa only [hD] using hgrad j)
    (fun t _ _ => hasDerivAt_const t 1)
    (fun t ht x => _hu.2 t (by rwa [interior_Icc]) x)
    (fun _ _ => contDiff_const)
    (fun _ ht => contDiff_torusLift_slice hu₂ (Ioo_subset_Icc_self ht))
    (fun _ _ => contDiff_const) (fun _ _ _ => by simp [flatLap, torusPartial])
    (fun _ _ _ => by simp only [covLap, flatLap, hD, add_zero])
  have heq :
      (∫ x, (u T x) ^ 2) +
          2 * ∫ t in (0 : ℝ)..T, ∫ x, ∑ j : Fin 2, (torusPartial j (u t) x) ^ 2 =
        ∫ x, (u 0 x) ^ 2 := by
    simpa only [hD, Real.norm_eq_abs, sq_abs, one_mul, inner_zero_right, integral_zero,
      intervalIntegral.integral_zero, mul_zero, add_zero] using h
  rw [show (∫ t in (0 : ℝ)..T, ∑ j : Fin 2, ∫ x, (torusPartial j (u t) x) ^ 2) =
      ∫ t in (0 : ℝ)..T, ∫ x, ∑ j : Fin 2, (torusPartial j (u t) x) ^ 2 by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le _hT.le]
    intro t ht
    symm
    refine integral_finsetSum _ fun j _ => ?_
    have hslice : Continuous (fun x => torusPartial j (u t) x) :=
      (hgrad j).comp (continuous_const (y := (⟨t, ht⟩ : Icc (0 : ℝ) T)) |>.prodMk
        continuous_id)
    exact (hslice.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)]
  linarith only [heq]

end ClassicalFlatHeat

section DistributionalFlatHeat

open scoped ContDiff

/-- Internal (#97; TeX L3470–3483). Localize the pairing with the derivative
of a rescaled smooth step to its transition interval. -/
private theorem comparison_transition_integral (g : ℝ → ℝ) (hg : Continuous g)
    {a δ T : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (haT : a + δ ≤ T) :
    let w (s : ℝ) := Real.smoothTransition ((s - a) / δ)
    (∫ s in (0 : ℝ)..T, g s * deriv w s) = ∫ s in a..a + δ, g s * deriv w s := by
  intro w
  have hw : ContDiff ℝ 1 w :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const δ)
  have hi (l r : ℝ) : IntervalIntegrable (fun s => g s * deriv w s) volume l r :=
    (hg.mul hw.continuous_deriv_one).intervalIntegrable l r
  have hleft : (∫ s in (0 : ℝ)..a, g s * deriv w s) = 0 := by
    trans ∫ _ in (0 : ℝ)..a, (0 : ℝ)
    swap
    · exact intervalIntegral.integral_zero
    refine intervalIntegral.integral_congr_Ioo_of_le ha fun s hs => ?_
    have hd : HasDerivAt w 0 s := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hs.2] with r hr
      exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 hr.le) hδ.le))
    change g s * deriv w s = 0
    rw [hd.deriv, mul_zero]
  have hright : (∫ s in a + δ..T, g s * deriv w s) = 0 := by
    trans ∫ _ in a + δ..T, (0 : ℝ)
    swap
    · exact intervalIntegral.integral_zero
    refine intervalIntegral.integral_congr_Ioo_of_le haT fun s hs => ?_
    have hd : HasDerivAt w 0 s := (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hs.1] with r hr
      exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).2 (by
        have : a + δ < r := hr
        linarith)))
    change g s * deriv w s = 0
    rw [hd.deriv, mul_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (a + δ)) (hi (a + δ) T),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a (a + δ)),
    hleft, hright, zero_add, add_zero]

/-- Internal (#97; TeX L3470–3483). A continuous pairing with nonpositive
distributional time derivative decreases across the closed interval. -/
private theorem comparison_antitoneOn_of_weak_deriv {g : ℝ → ℝ} {R T : ℝ}
    (hRT : R ≤ T) (hg : Continuous g)
    (hweak : ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → tsupport η ⊆ Ioo 0 R →
      (∀ s, 0 ≤ η s) → (∫ s in (0 : ℝ)..T, g s * (-deriv η s)) ≤ 0) :
    AntitoneOn g (Icc 0 R) := by
  have hinterior : AntitoneOn g (Ioo 0 R) := by
    intro a ha b hb hab
    by_contra! hgab
    have ha0 : 0 < a := ha.1
    have hbR : b < R := hb.2
    let m := (g a + g b) / 2
    let M := (g a + 2 * g b) / 3
    have hm : g a < m := by dsimp [m]; linarith
    have hM : M < g b := by dsimp [M]; linarith
    obtain ⟨δa, hδa, hnearA⟩ := Metric.mem_nhds_iff.1
      (hg.continuousAt.preimage_mem_nhds (Iio_mem_nhds hm))
    obtain ⟨δb, hδb, hnearB⟩ := Metric.mem_nhds_iff.1
      (hg.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hM))
    let δ := min (min δa δb) (R - b) / 2
    have hδ : 0 < δ := half_pos (lt_min (lt_min hδa hδb) (sub_pos.2 hbR))
    have hsmall : δ < min (min δa δb) (R - b) :=
      half_lt_self (lt_min (lt_min hδa hδb) (sub_pos.2 hbR))
    have hbδ : b + δ < R := by linarith [hsmall.trans_le (min_le_right _ _)]
    let w (c s : ℝ) := Real.smoothTransition ((s - c) / δ)
    let η (s : ℝ) := w a s - w b s
    have hw (c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (w c) :=
      Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const δ)
    have hη : ContDiff ℝ (⊤ : ℕ∞) η := (hw a).sub (hw b)
    have hsupport : tsupport η ⊆ Icc a (b + δ) := by
      apply closure_minimal _ isClosed_Icc
      intro s hs
      by_contra h
      simp only [mem_Icc, not_and_or, not_le] at h
      change w a s - w b s ≠ 0 at hs
      apply hs
      rcases h with h | h
      · have hz (c : ℝ) (hc : s ≤ c) : w c s = 0 :=
          Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hc) hδ.le)
        rw [hz a h.le, hz b (h.le.trans hab), sub_self]
      · have ho (c : ℝ) (hc : c + δ ≤ s) : w c s = 1 :=
          Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).2 (by linarith))
        rw [ho a (by linarith), ho b h.le, sub_self]
    have hnonneg (s : ℝ) : 0 ≤ η s :=
      sub_nonneg.2 (Real.smoothTransition.monotone
        (div_le_div_of_nonneg_right (by linarith) hδ.le))
    have h := hweak η hη (hsupport.trans fun _ hs => ⟨ha0.trans_le hs.1, hs.2.trans_lt hbδ⟩)
      hnonneg
    have hd (c : ℝ) : Continuous (deriv (w c)) := (hw c).continuous_deriv (by simp)
    have hn (c s : ℝ) : 0 ≤ deriv (w c) s :=
      (Real.smoothTransition.monotone.comp
        (fun _ _ hst => div_le_div_of_nonneg_right (sub_le_sub_right hst c) hδ.le)).deriv_nonneg
    have hmass (c : ℝ) : (∫ s in c..c + δ, deriv (w c) s) = 1 := by
      rw [intervalIntegral.integral_deriv_eq_sub
        (fun s _ => (hw c).differentiable (by simp) s) ((hd c).intervalIntegrable _ _)]
      simp [w, hδ.ne']
    have hl : (∫ s in a..a + δ, g s * deriv (w a) s) ≤ m := by
      refine (intervalIntegral.integral_mono_on (le_add_of_nonneg_right hδ.le)
        ((hg.mul (hd a)).intervalIntegrable _ _)
        (((continuous_const (y := m)).mul (hd a)).intervalIntegrable _ _) ?_).trans_eq ?_
      · intro s hs
        have hdist : dist s a ≤ δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)]
          linarith [hs.2]
        have hs' : g s < m := hnearA (show s ∈ Metric.ball a δa from hdist.trans_lt
          (hsmall.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
        exact mul_le_mul_of_nonneg_right
          hs'.le (hn a s)
      · change (∫ s in a..a + δ, m * deriv (w a) s) = m
        rw [intervalIntegral.integral_const_mul, hmass a, mul_one]
    have hr : M ≤ (∫ s in b..b + δ, g s * deriv (w b) s) := by
      refine le_trans ?_ (intervalIntegral.integral_mono_on (le_add_of_nonneg_right hδ.le)
        (((continuous_const (y := M)).mul (hd b)).intervalIntegrable _ _)
        ((hg.mul (hd b)).intervalIntegrable _ _) ?_)
      · change M ≤ ∫ s in b..b + δ, M * deriv (w b) s
        rw [intervalIntegral.integral_const_mul, hmass b, mul_one]
      · intro s hs
        have hdist : dist s b ≤ δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)]
          linarith [hs.2]
        have hs' : M < g s := hnearB (show s ∈ Metric.ball b δb from hdist.trans_lt
          (hsmall.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
        exact mul_le_mul_of_nonneg_right hs'.le (hn b s)
    have hform (s : ℝ) : g s * (-deriv η s) =
        g s * deriv (w b) s - g s * deriv (w a) s := by
      rw [show η = w a - w b from rfl, deriv_sub
        ((hw a).differentiable (by simp) s) ((hw b).differentiable (by simp) s)]
      ring
    simp_rw [hform] at h
    have hi (c : ℝ) : IntervalIntegrable (fun s => g s * deriv (w c) s) volume 0 T :=
      (hg.mul (hd c)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hi b) (hi a),
      comparison_transition_integral g hg hb.1.le hδ (hbδ.le.trans hRT),
      comparison_transition_integral g hg ha.1.le hδ (by linarith)] at h
    dsimp [m, M] at hl hr
    linarith
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hab
  · rfl
  have hclosed (s : ℝ) (hs : s ∈ Ioo a b) : g b ≤ g s := by
    have hcl : b ∈ closure (Ioo s b) := by
      rw [closure_Ioo hs.2.ne]
      exact ⟨hs.2.le, le_rfl⟩
    apply closure_minimal _ (isClosed_le hg continuous_const) hcl
    intro t ht
    exact hinterior ⟨ha.1.trans_lt hs.1, hs.2.trans_le hb.2⟩
      ⟨ha.1.trans_lt (hs.1.trans ht.1), ht.2.trans_le hb.2⟩ ht.1.le
  have hcl : a ∈ closure (Ioo a b) := by
    rw [closure_Ioo hab.ne]
    exact ⟨le_rfl, hab.le⟩
  have hsub : Ioo a b ⊆ {s | g b ≤ g s} := fun s hs => hclosed s hs
  exact closure_minimal hsub (isClosed_le continuous_const hg) hcl

/-- Internal (#97; TeX L3470–3483). The torus Laplacian commutes with
translation and multiplication by a spatially constant scalar. -/
private theorem comparison_flatLap_const_mul_translate
    (c : ℝ) (h : Torus2 → ℝ) (x y : Torus2) :
    flatLap (fun z => c * h (z - x)) y = c * flatLap h (y - x) := by
  have hj (k : Torus2 → ℝ) (j : Fin 2) :
      torusPartial j (fun z => c * k (z - x)) = fun z => c * torusPartial j k (z - x) := by
    funext z
    unfold torusPartial
    rw [deriv_const_mul_field]
    congr 2
    funext r
    congr 1
    abel
  simp only [flatLap, hj, Finset.mul_sum]

/-- Internal (#97; TeX L3470–3483). A continuous weak subsolution is bounded
above by flat heat evolution of its time-zero trace. -/
private theorem comparison_subsolution_le_flatHeat {T : ℝ} (hT : 0 < T)
    (v : ℝ → C(Torus2, ℝ)) (hv : Continuous v)
    (hweak : ∀ ψ : ℝ → Torus2 → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => ψ q.1 (torusProj q.2)) →
      HasCompactSupport (Function.uncurry ψ) →
      tsupport (Function.uncurry ψ) ⊆ Ioo 0 T ×ˢ (univ : Set Torus2) →
      (∀ t x, 0 ≤ ψ t x) →
      (∫ t in (0 : ℝ)..T, ∫ x,
        v t x * (-deriv (fun s => ψ s x) t - flatLap (ψ t) x)) ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ x, v t x ≤ flatHeatEvolution (Real.toNNReal t) (v 0) x := by
  intro t ht x
  have hcompare (p : ℝ) (hp : t < p) :
      flatHeatEvolution (Real.toNNReal (p - t)) (v t) x ≤
        flatHeatEvolution (Real.toNNReal p) (v 0) x := by
    let R := min T p
    let g (s : ℝ) := flatHeatEvolution (Real.toNNReal (p - s)) (v s) x
    let K (s : ℝ) (y : Torus2) := torusHeatKernel (p - s) (y - x)
    have hg : Continuous g :=
      (continuous_eval_const x).comp (continuous_flatHeatEvolution_apply.comp
        ((continuous_real_toNNReal.comp (continuous_const.sub continuous_id)).prodMk hv))
    have hkernel (s : ℝ) (hs : s < p) : g s = ∫ y, v s y * K s y := by
      have hlag := sub_pos.2 hs
      have hcoe : (Real.toNNReal (p - s) : ℝ) = p - s := Real.coe_toNNReal _ hlag.le
      unfold g
      rw [flatHeatEvolution_apply_pos_kernel_sub (by rwa [hcoe]), hcoe]
      apply integral_congr_ae
      filter_upwards [] with y
      rw [smul_eq_mul, mul_comm, show x - y = -(y - x) by abel, torusHeatKernel_neg hlag]
    have hmono : AntitoneOn g (Icc 0 R) := by
      apply comparison_antitoneOn_of_weak_deriv (min_le_left T p) hg
      intro η hη hsupp hnonneg
      let ψ (s : ℝ) (y : Torus2) := η s * K s y
      have hηoff (s : ℝ) (hs : ¬ s < p) : s ∉ tsupport η :=
        fun h => hs ((hsupp h).2.trans_le (min_le_right T p))
      have hηlocal (s : ℝ) (hs : ¬ s < p) : η =ᶠ[𝓝 s] fun _ => 0 :=
        notMem_tsupport_iff_eventuallyEq.1 (hηoff s hs)
      have hsmooth : ContDiff ℝ (⊤ : ℕ∞)
          (fun q : ℝ × (Fin 2 → ℝ) => ψ q.1 (torusProj q.2)) := by
        obtain ⟨z, hz⟩ := torusProj_surjective x
        rw [contDiff_iff_contDiffAt]
        intro q
        by_cases hq : q.1 < p
        · let m (r : ℝ × (Fin 2 → ℝ)) := (p - r.1, r.2 - z)
          have hm : ContDiff ℝ (⊤ : ℕ∞) m :=
            (contDiff_const.sub contDiff_fst).prodMk (contDiff_snd.sub contDiff_const)
          have hK : ContDiffAt ℝ (⊤ : ℕ∞)
              (fun r : ℝ × (Fin 2 → ℝ) => K r.1 (torusProj r.2)) q := by
            have hmem : (Ioi 0 ×ˢ (univ : Set (Fin 2 → ℝ))) ∈ 𝓝 (m q) :=
              (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨sub_pos.2 hq, mem_univ _⟩
            have heq (y : Fin 2 → ℝ) : torusProj (y - z) = torusProj y - x := by
              rw [← hz]
              ext j
              exact AddCircle.coe_sub (2 * Real.pi) (y j) (z j)
            simpa only [Function.comp_def, m, K, heq] using
              (contDiffOn_torusHeatKernel_lift.contDiffAt hmem).comp q hm.contDiffAt
          exact (hη.comp contDiff_fst).contDiffAt.mul hK
        · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          filter_upwards [continuous_fst.continuousAt.eventually (hηlocal q.1 hq)] with r hr
          change η r.1 * K r.1 (torusProj r.2) = 0
          rw [hr, zero_mul]
      have hsψ : tsupport (Function.uncurry ψ) ⊆ tsupport η ×ˢ (univ : Set Torus2) := by
        apply closure_minimal _ ((isClosed_tsupport η).prod isClosed_univ)
        rintro ⟨s, y⟩ hs
        refine ⟨subset_tsupport _ ?_, mem_univ _⟩
        intro hz
        exact hs (by change η s * K s y = 0; rw [hz, zero_mul])
      have hcompact : HasCompactSupport (Function.uncurry ψ) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_univ)
          (fun q hq => ⟨Ioo_subset_Icc_self (hsupp (hsψ (subset_tsupport _ hq)).1),
            mem_univ _⟩ : Function.support (Function.uncurry ψ) ⊆ Icc 0 R ×ˢ univ)
      have hψpos (s : ℝ) (y : Torus2) : 0 ≤ ψ s y := by
        by_cases hs : s < p
        · exact mul_nonneg (hnonneg s) (torusHeatKernel_pos (sub_pos.2 hs) _).le
        · have hz := (hηlocal s hs).eq_of_nhds
          change 0 ≤ η s * K s y
          rw [hz, zero_mul]
      have h := hweak ψ hsmooth hcompact
        (hsψ.trans fun _ hq => ⟨⟨(hsupp hq.1).1,
          (hsupp hq.1).2.trans_le (min_le_left T p)⟩, hq.2⟩) hψpos
      refine le_trans (le_of_eq ?_) h
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hT.le]
      intro s _
      change g s * -deriv η s = ∫ y, v s y *
        (-deriv (fun r => ψ r y) s - flatLap (ψ s) y)
      by_cases hs : s < p
      · have hoperator (y : Torus2) :
            -deriv (fun r => ψ r y) s - flatLap (ψ s) y = K s y * -deriv η s := by
          have hd : HasDerivAt (fun r => K r y) (-flatLap (torusHeatKernel (p - s)) (y - x)) s := by
            have hchain :=
              (hasDerivAt_torusHeatKernel_eq_flatLap (sub_pos.2 hs) (y - x)).comp s
                ((hasDerivAt_id s).const_sub p)
            change HasDerivAt (fun r => K r y) (flatLap (torusHeatKernel (p - s)) (y - x) * -1) s
              at hchain
            simpa only [mul_neg, mul_one] using hchain
          have hψd := ((hη.differentiable (by simp) s).hasDerivAt.mul hd).deriv
          change deriv (fun r => ψ r y) s = _ at hψd
          rw [hψd, comparison_flatLap_const_mul_translate]
          ring
        rw [hkernel s hs, ← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun y => by
          change v s y * K s y * -deriv η s =
            v s y * (-deriv (fun r => ψ r y) s - flatLap (ψ s) y)
          rw [hoperator, mul_assoc])
      · have hzero (y : Torus2) : (fun r => ψ r y) =ᶠ[𝓝 s] fun _ => 0 := by
          filter_upwards [hηlocal s hs] with r hr
          change η r * K r y = 0
          rw [hr, zero_mul]
        have hslice : ψ s = fun _ => 0 := funext fun y => (hzero y).eq_of_nhds
        simp only [(hηlocal s hs).deriv_eq, deriv_const, neg_zero, mul_zero]
        symm
        apply integral_eq_zero_of_ae
        exact ae_of_all _ fun y => by
          change v s y * (-deriv (fun r => ψ r y) s - flatLap (ψ s) y) = 0
          rw [(hzero y).deriv_eq, deriv_const, hslice]
          simp [flatLap, torusPartial]
    have h0 : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, le_min hT.le (ht.1.trans hp.le)⟩
    have htR : t ∈ Icc 0 R := ⟨ht.1, le_min ht.2 hp.le⟩
    simpa only [g, sub_zero] using hmono h0 htR ht.1
  let A (p : ℝ) := flatHeatEvolution (Real.toNNReal (p - t)) (v t) x
  let B (p : ℝ) := flatHeatEvolution (Real.toNNReal p) (v 0) x
  have hA : Continuous A := (continuous_eval_const x).comp
    (((continuous_flatHeatEvolution (v t)).comp continuous_real_toNNReal).comp
      (continuous_id.sub continuous_const))
  have hB : Continuous B := (continuous_eval_const x).comp
    ((continuous_flatHeatEvolution (v 0)).comp continuous_real_toNNReal)
  have hcl : t ∈ closure (Ioi t) := by rw [closure_Ioi]; exact le_rfl
  have hsub : Ioi t ⊆ {p | A p ≤ B p} := fun p hp => hcompare p hp
  have h := closure_minimal hsub (isClosed_le hA hB) hcl
  change A t ≤ B t at h
  simpa only [A, B, sub_self, Real.toNNReal_zero, flatHeatEvolution_zero,
    ContinuousLinearMap.id_apply] using h

/-- Internal (#97; TeX L3470–3483). The real flat heat evolution contracts
the squared spatial energy, by the nonnegative spectral energy drop. -/
private theorem comparison_integral_sq_flatHeatEvolution_le (g : C(Torus2, ℝ))
    {t : ℝ≥0} (ht : (0 : ℝ) < t) :
    (∫ x, flatHeatEvolution t g x ^ 2) ≤ ∫ x, g x ^ 2 := by
  let gC : C(Torus2, ℂ) := ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hreal (x : Torus2) : flatHeatEvolution t gC x = (flatHeatEvolution t g x : ℂ) := by
    simp only [flatHeatEvolution_apply_pos ht, ← integral_complex_ofReal]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      change torusHeatKernel (t : ℝ) y • (g (x - y) : ℂ) =
        ((torusHeatKernel (t : ℝ) y * g (x - y) : ℝ) : ℂ)
      rw [Complex.real_smul, Complex.ofReal_mul]
  have hs := hasSum_flatHeatEvolution_energy_drop t gC
  have hdrop : 0 ≤ (2 * Real.pi) ^ 2 *
      ((∫ x, ‖gC x‖ ^ 2) - ∫ x, ‖flatHeatEvolution t gC x‖ ^ 2) := by
    rw [← hs.tsum_eq]
    apply tsum_nonneg
    intro k
    have hmode : Real.exp (- (t : ℝ) * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht.le) (by positivity))
    apply mul_nonneg _ (sq_nonneg _)
    have hexp := Real.exp_nonneg (-(t : ℝ) * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2))
    have hsq := pow_le_pow_left₀ hexp hmode 2
    simpa only [neg_mul, one_pow, sub_nonneg] using hsq
  have hinitial (x : Torus2) : ‖gC x‖ ^ 2 = g x ^ 2 := by
    change ‖(g x : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hinitial, hreal, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hdrop
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right hdrop (by positivity))

/-- Internal (#97; TeX L3470–3483). The scalar endpoint estimate for continuous
nonnegative distributional subsolutions, in terms of the initial energy and its decrease. -/
theorem exists_flatHeat_subsolution_endpoint_of_decrease :
    ∃ K : ℝ, 0 < K ∧ ∀ (T : ℝ) (f : ℝ → Torus2 → ℝ),
      0 < T → T ≤ 1 / 2 →
      ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ (univ : Set Torus2)) →
      (∀ t ∈ Icc 0 T, ∀ x, 0 ≤ f t x) →
      (∀ ψ : ℝ → Torus2 → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => ψ q.1 (torusProj q.2)) →
        HasCompactSupport (Function.uncurry ψ) →
        tsupport (Function.uncurry ψ) ⊆ Ioo 0 T ×ˢ (univ : Set Torus2) →
        (∀ t x, 0 ≤ ψ t x) →
        (∫ t in (0 : ℝ)..T, ∫ x,
          f t x * (-deriv (fun s => ψ s x) t - flatLap (ψ t) x)) ≤ 0) →
      let E₀ := ∫ x, (f 0 x) ^ 2
      let E₁ := ∫ x, (f T x) ^ 2
      Real.sqrt (∫ t in (0 : ℝ)..T, (⨆ x : Torus2, f t x) ^ 2) ≤
        K * (Real.sqrt T * Real.sqrt E₀ + Real.sqrt |Real.log T| * Real.sqrt (E₀ - E₁)) := by
  let c : ℝ := 3 / (2 * Real.pi) ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hc' : 0 < c * 104 := mul_pos hc (by norm_num)
  refine ⟨Real.sqrt (c * 104), Real.sqrt_pos.2 hc', ?_⟩
  intro T f hT hThalf hf hfpos hweak E₀ E₁
  let U : C(Icc (0 : ℝ) T × Torus2, ℝ) :=
    ⟨_, hf.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun q => ⟨q.1.prop, mem_univ _⟩)⟩
  let v := IccExtend hT.le U.curry
  have hv (t : ℝ) (ht : t ∈ Icc 0 T) : (v t : Torus2 → ℝ) = f t := by
    rw [show v t = U.curry ⟨t, ht⟩ from IccExtend_of_mem hT.le U.curry ht]
    rfl
  have hvc : Continuous v := U.curry.continuous.Icc_extend'
  let P (t : ℝ) := flatHeatEvolution (Real.toNNReal t) (v 0)
  have hPc : Continuous P := (continuous_flatHeatEvolution (v 0)).comp continuous_real_toNNReal
  have hpoint (t : ℝ) (ht : t ∈ Icc 0 T) (x : Torus2) : f t x ≤ P t x := by
    rw [← hv t ht]
    refine comparison_subsolution_le_flatHeat hT v hvc ?_ t ht x
    intro ψ hψ hcψ hsψ hpψ
    refine le_trans (le_of_eq ?_) (hweak ψ hψ hcψ hsψ hpψ)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT.le]
    intro s hs
    change (∫ y, v s y * (-deriv (fun r => ψ r y) s - flatLap (ψ s) y)) =
      ∫ y, f s y * (-deriv (fun r => ψ r y) s - flatLap (ψ s) y)
    rw [hv s hs]
  have hsup (t : ℝ) (ht : t ∈ Icc 0 T) : (⨆ x : Torus2, f t x) = ‖v t‖ := by
    rw [ContinuousMap.norm_eq_iSup_norm]
    simp_rw [Real.norm_eq_abs, congrFun (hv t ht), abs_of_nonneg (hfpos t ht _)]
  have hint : IntervalIntegrable (fun t => (⨆ x : Torus2, f t x) ^ 2) volume 0 T :=
    ((hvc.norm.continuousOn.congr hsup).pow 2).intervalIntegrable_of_Icc hT.le
  have hbound : (∫ t in (0 : ℝ)..T, (⨆ x : Torus2, f t x) ^ 2) ≤
      ∫ t in (0 : ℝ)..T, ‖P t‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on hT.le hint ((hPc.norm.pow 2).intervalIntegrable 0 T)
    intro t ht
    apply pow_le_pow_left₀ (Real.iSup_nonneg (hfpos t ht)) _ 2
    exact ciSup_le fun x => (hpoint t ht x).trans
      ((Real.le_norm_self _).trans ((P t).norm_coe_le_norm x))
  have htT := right_mem_Icc.2 hT.le
  have hterminal : E₁ ≤ ∫ x, P T x ^ 2 := by
    have hfc : Continuous (f T) := by rw [← hv T htT]; exact (v T).continuous
    exact integral_mono ((hfc.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
      (((P T).continuous.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
      (fun x => pow_le_pow_left₀ (hfpos T htT x) (hpoint T htT x) 2)
  have hinitial : (∫ x, v 0 x ^ 2) = E₀ := by rw [hv 0 (left_mem_Icc.2 hT.le)]
  have hdrop : 0 ≤ E₀ - E₁ := by
    apply sub_nonneg.2 (hterminal.trans _)
    have h := comparison_integral_sq_flatHeatEvolution_le (v 0)
      (t := Real.toNNReal T) (by rwa [Real.coe_toNNReal _ hT.le])
    simpa only [hinitial] using h
  have hinitNonneg : 0 ≤ T * E₀ := mul_nonneg hT.le (integral_nonneg fun _ => sq_nonneg _)
  have hlogNonneg : 0 ≤ |Real.log T| * (E₀ - E₁) := mul_nonneg (abs_nonneg _) hdrop
  have hsq :
      (∫ t in (0 : ℝ)..T, (⨆ x : Torus2, f t x) ^ 2) ≤
        c * 104 * (T * E₀ + |Real.log T| * (E₀ - E₁)) := calc
    _ ≤ ∫ t in (0 : ℝ)..T, ‖P t‖ ^ 2 := hbound
    _ ≤ c * (T * E₀ + 104 * |Real.log T| * (E₀ - ∫ x, P T x ^ 2)) := by
      simpa only [hinitial] using integral_sq_norm_flatHeatEvolution_le_of_energy_decrease
        (v 0) hT hThalf
    _ ≤ c * (T * E₀ + 104 * |Real.log T| * (E₀ - E₁)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left hterminal E₀)
          (by positivity))) hc.le
    _ ≤ c * 104 * (T * E₀ + |Real.log T| * (E₀ - E₁)) := by
      rw [mul_assoc c 104]
      apply mul_le_mul_of_nonneg_left _ hc.le
      linarith only [hinitNonneg]
  have hsqrt : Real.sqrt (T * E₀ + |Real.log T| * (E₀ - E₁)) ≤
      Real.sqrt (T * E₀) + Real.sqrt (|Real.log T| * (E₀ - E₁)) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith only [Real.sq_sqrt hinitNonneg, Real.sq_sqrt hlogNonneg,
      mul_nonneg (Real.sqrt_nonneg (T * E₀)) (Real.sqrt_nonneg (|Real.log T| * (E₀ - E₁)))]
  calc
    _ ≤ Real.sqrt (c * 104 * (T * E₀ + |Real.log T| * (E₀ - E₁))) := Real.sqrt_le_sqrt hsq
    _ ≤ _ := by
      rw [Real.sqrt_mul hc'.le, ← Real.sqrt_mul hT.le, ← Real.sqrt_mul (abs_nonneg _)]
      exact mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)

end DistributionalFlatHeat

end YangMillsGlobal.Proofs
