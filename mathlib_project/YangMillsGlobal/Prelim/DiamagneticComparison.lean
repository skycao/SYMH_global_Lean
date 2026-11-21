module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel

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

end YangMillsGlobal.Proofs
