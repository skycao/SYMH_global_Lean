/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Heat.BackwardKernelEquation
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.Curvature2d

/-! # The backward equation of the curvature-coupled heat kernel -/

public section

namespace YangMillsGlobal.Proofs

open Filter MeasureTheory Set
open scoped ContDiff Topology

section TimeDerivatives

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem hasDerivWithinAt_torusLift_slice {f : ℝ → Torus2 → W} {a b : ℝ}
    (hf : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) {r : ℝ} (hr : r ∈ Icc a b) (x : Torus2) :
    HasDerivWithinAt (fun t => f t x) (derivWithin (fun t => f t x) (Icc a b) r)
      (Icc a b) r := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hw : ContDiffOn ℝ 1 (fun t => f t (torusProj y)) (Icc a b) :=
    hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ ht => ⟨ht, mem_univ y⟩)
  exact (hw.differentiableOn (by simp) r hr).hasDerivWithinAt

private theorem contDiffOn_torusLift_timeDerivWithin {f : ℝ → Torus2 → W} {a b : ℝ}
    {m : ℕ∞ω} (hab : a < b)
    (hf : ContDiffOn ℝ (m + 1) (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) =>
      derivWithin (fun t => f t (torusProj q.2)) (Icc a b) q.1) (Icc a b ×ˢ univ) := by
  let lift (q : ℝ × (Fin 2 → ℝ)) := f q.1 (torusProj q.2)
  let D := Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))
  let w : ℝ × (Fin 2 → ℝ) := (1, 0)
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hdf : ContDiffOn ℝ m (fderivWithin ℝ lift D) D :=
    hf.fderivWithin hD le_rfl
  refine ((ContinuousLinearMap.apply ℝ W w).contDiff.comp_contDiffOn hdf).congr ?_
  rintro ⟨r, y⟩ hry
  have hr : r ∈ Icc a b := hry.1
  have hl : HasDerivAt (fun t : ℝ => (t, y)) w r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r y)
  have hmap : MapsTo (fun t : ℝ => (t, y)) (Icc a b) D :=
    fun _ ht => ⟨ht, mem_univ y⟩
  have hf₁ : ContDiffOn ℝ 1 lift D := hf.of_le (by simp)
  have hcomp := (hf₁.differentiableOn (by simp) (r, y) hry).hasFDerivWithinAt
    |>.comp_hasDerivWithinAt r hl.hasDerivWithinAt hmap
  exact hcomp.derivWithin (uniqueDiffOn_Icc hab r hr)

private noncomputable def integralTorusCLM : C(Torus2, ℝ) →L[ℝ] ℝ := by
  let L : C(Torus2, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ y, f y
      map_add' := by
        intro f g
        exact integral_add
          (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
          (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := by
        intro c f
        exact integral_const_mul c f }
  exact L.mkContinuous (volume.real (univ : Set Torus2)) (fun f => by
    change ‖∫ y, f y‖ ≤ _
    exact (norm_integral_le_of_norm_le_const
      (Eventually.of_forall (f.norm_coe_le_norm))).trans_eq (mul_comm _ _))

private theorem hasDerivWithinAt_integral_of_torusLift {f : ℝ → Torus2 → ℝ} {a b : ℝ}
    (hab : a < b)
    (hf : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) {r : ℝ} (hr : r ∈ Icc a b) :
    HasDerivWithinAt (fun t => ∫ y, f t y)
      (∫ y, derivWithin (fun t => f t y) (Icc a b) r) (Icc a b) r := by
  let F (q : Icc a b × Torus2) := f q.1 q.2
  let D (q : Icc a b × Torus2) := derivWithin (fun t => f t q.2) (Icc a b) q.1
  let U := (⟨F, continuous_torusLift_slab hf.continuousOn⟩ : C(Icc a b × Torus2, ℝ)).curry
  have hD : Continuous D := continuous_torusLift_slab (f := fun t y =>
    derivWithin (fun q => f q y) (Icc a b) t)
      (contDiffOn_torusLift_timeDerivWithin (m := 0) hab (by simpa using hf)).continuousOn
  let V := (⟨D, hD⟩ : C(Icc a b × Torus2, ℝ)).curry
  let V' := IccExtend hab.le V
  have hV : Continuous V' := V.continuous.Icc_extend'
  have hV' (t : ℝ) (ht : t ∈ Icc a b) (y : Torus2) :
      V' t y = derivWithin (fun q => f q y) (Icc a b) t := by
    rw [show V' = IccExtend hab.le V from rfl, IccExtend_of_mem _ _ ht]
    rfl
  let ξ : Icc a b := ⟨a, le_rfl, hab.le⟩
  have hFTC (t : ℝ) (ht : t ∈ Icc a b) :
      U ⟨t, ht⟩ = U ξ + ∫ s in a..t, V' s := by
    apply ContinuousMap.ext
    intro y
    let ev : C(Torus2, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ y
    have hcont' : ContinuousOn (fun r => f r y) (Icc a b) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact ev.continuous.comp U.continuous
    have hcont := hcont'.mono (Icc_subset_Icc_right ht.2)
    have hder (s : ℝ) (hs : s ∈ Ioo a t) : HasDerivAt (fun r => f r y) (ev (V' s)) s := by
      have hsb : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
      change HasDerivAt (fun r => f r y) (V' s y) s
      rw [hV' s (Ioo_subset_Icc_self hsb) y]
      exact (hasDerivWithinAt_torusLift_slice hf (Ioo_subset_Icc_self hsb) y).hasDerivAt
        (mem_of_superset (Ioo_mem_nhds hsb.1 hsb.2) Ioo_subset_Icc_self)
    have hA := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont hder
      ((ev.continuous.comp hV).intervalIntegrable a t)
    rw [ev.intervalIntegral_comp_comm (hV.intervalIntegrable a t)] at hA
    change f t y = f a y + ev (∫ s in a..t, V' s)
    rw [hA]
    ring
  have hd := intervalIntegral.integral_hasDerivAt_right (hV.intervalIntegrable a r)
    hV.aestronglyMeasurable.stronglyMeasurableAtFilter hV.continuousAt
  have hn := integralTorusCLM.hasFDerivAt.comp_hasDerivAt r (hd.const_add (U ξ))
  have hval : integralTorusCLM (V' r) = ∫ y, derivWithin (fun t => f t y) (Icc a b) r := by
    change (∫ y, V' r y) = _
    simp_rw [hV' r hr]
  rw [hval] at hn
  apply hn.hasDerivWithinAt.congr_of_mem ?_ hr
  intro t ht
  change (∫ y, f t y) = integralTorusCLM (U ξ + ∫ s in a..t, V' s)
  rw [← hFTC t ht]
  rfl

private theorem derivWithin_eq_of_continuous_torusSlab_rhs
    {f g : ℝ → Torus2 → W} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hg : Continuous (fun q : Icc a b × Torus2 => g q.1 q.2))
    (hd : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun t => f t x) (g r x) r)
    {r : ℝ} (hr : r ∈ Icc a b) (x : Torus2) :
    derivWithin (fun t => f t x) (Icc a b) r = g r x := by
  have hclose : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
  have hcont (H : ℝ → Torus2 → W)
      (hH : Continuous (fun p : Icc a b × Torus2 => H p.1 p.2)) :
      ContinuousOn (fun t => H t x) (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun t : Icc a b => H t x)
    exact hH.comp (continuous_id.prodMk continuous_const)
  have hSmooth := contDiffOn_torusLift_timeDerivWithin (m := 0) hab (by simpa using hf)
  have hD : Continuous (fun p : Icc a b × Torus2 =>
      derivWithin (fun r => f r p.2) (Icc a b) p.1) :=
    continuous_torusLift_slab (f := fun r y => derivWithin (fun t => f t y) (Icc a b) r)
      hSmooth.continuousOn
  have hEq : EqOn (fun r => derivWithin (fun t => f t x) (Icc a b) r)
      (fun r => g r x) (Ioo a b) := by
    intro r hr
    exact (hd r hr x).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hab r (Ioo_subset_Icc_self hr))
  exact hEq.of_subset_closure
    (hcont (fun r y => derivWithin (fun t => f t y) (Icc a b) r) hD)
    (hcont g hg) Ioo_subset_Icc_self (by rw [hclose]) hr

end TimeDerivatives

variable {n : ℕ} {𝔨 V E : Type*}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem integral_inner_covLap_comm (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {A : Torus2 → OneFormVal 𝔨} {u v : Torus2 → E}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (hv : ContDiff ℝ 2 (v ∘ torusProj)) :
    (∫ x, inner ℝ (covLap act A u x) (v x)) =
      ∫ x, inner ℝ (u x) (covLap act A v x) := by
  have hD {w : Torus2 → E} (hw : ContDiff ℝ 2 (w ∘ torusProj)) (j : Fin 2) :
      ContDiff ℝ 1 (covD act A j w ∘ torusProj) :=
    contDiff_covD_comp_torusProj act hA (by simpa only [one_add_one_eq_two] using hw) j
  have hDD {w : Torus2 → E} (hw : ContDiff ℝ 2 (w ∘ torusProj)) (j : Fin 2) :
      Continuous (covD act A j (covD act A j w)) := by
    apply continuous_of_continuous_comp_torusProj
    exact (contDiff_covD_comp_torusProj act (m := 0) (hA.of_le (by simp))
      (by simpa only [zero_add] using hD hw j) j).continuous
  have hcU := continuous_of_continuous_comp_torusProj hu.continuous
  have hcV := continuous_of_continuous_comp_torusProj hv.continuous
  have hPart (j : Fin 2) :
      (∫ x, inner ℝ (covD act A j (covD act A j u) x) (v x)) =
        ∫ x, inner ℝ (u x) (covD act A j (covD act A j v) x) := by
    rw [integral_inner_covD_eq_neg_of_skew act hskew hA (hD hu j) (hv.of_le (by simp)) j,
      integral_inner_covD_eq_neg_of_skew act hskew hA (hu.of_le (by simp)) (hD hv j) j, neg_neg]
  simp only [covLap, sum_inner, inner_sum]
  rw [integral_finsetSum _ (fun j _ =>
    ((hDD hu j).inner hcV).integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_finsetSum _ (fun j _ =>
      (hcU.inner (hDD hv j)).integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact Finset.sum_congr rfl (fun j _ => hPart j)

private theorem contDiffOn_fundamentalSol_source {L : ℝ → (Torus2 → E) → Torus2 → E}
    {T a b t : ℝ} {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsFundamentalSolOn L T p) (ha : 0 < a) (hbt : b < t) (ht : t ≤ T)
    (x : Torus2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => p q.1 (torusProj q.2) t x)
      (Icc a b ×ˢ univ) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let Q (q : ℝ × (Fin 2 → ℝ)) := (q.1, q.2, t, ξ)
  have hQ : ContDiff ℝ (⊤ : ℕ∞) Q :=
    contDiff_fst.prodMk (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_const))
  exact hp.1.comp hQ.contDiffOn (fun _ hq => ⟨ha.trans_le hq.1.1, hq.1.2.trans_lt hbt, ht⟩)

omit [FiniteDimensional ℝ E] in
private theorem curvAct_inner_comm (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    (A : Torus2 → OneFormVal 𝔨) (x : Torus2) (u v : OneFormVal E) :
    inner ℝ (curvAct S act A x u) v = inner ℝ u (curvAct S act A x v) := by
  let F := curvature S A x 0 1
  have h₀ (w : OneFormVal E) : curvAct S act A x w 0 = act F (w 1) := by
    change (∑ j, act (curvature S A x 0 j) (w j)) = _
    rw [Fin.sum_univ_two, curvature_self, map_zero, LinearMap.zero_apply, zero_add]
  have h₁ (w : OneFormVal E) : curvAct S act A x w 1 = -act F (w 0) := by
    change (∑ j, act (curvature S A x 1 j) (w j)) = _
    rw [Fin.sum_univ_two, curvature_self, curvature_swap S A x 0 1,
      map_zero, LinearMap.zero_apply, map_neg, LinearMap.neg_apply, add_zero]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, h₀, h₁, inner_neg_left, inner_neg_right]
  rw [hskew F (u 1), hskew F (u 0)]
  ring

private theorem integral_inner_covLapCurv_comm (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {A : Torus2 → OneFormVal 𝔨} {u v : Torus2 → OneFormVal E}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (hv : ContDiff ℝ 2 (v ∘ torusProj)) :
    (∫ x, inner ℝ (covLapCurv S act A u x) (v x)) =
      ∫ x, inner ℝ (u x) (covLapCurv S act A v x) := by
  have hComponent {f : Torus2 → OneFormVal E} (hf : ContDiff ℝ 2 (f ∘ torusProj)) (j : Fin 2) :
      ContDiff ℝ 2 ((fun x => f x j) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) j).contDiff.comp hf
  have hL {f : Torus2 → E} (hf : ContDiff ℝ 2 (f ∘ torusProj)) :
      Continuous (covLap act A f) := by
    apply continuous_of_continuous_comp_torusProj
    exact (contDiff_covLap_comp_torusProj act (m := 0) (by simpa only [zero_add] using hA)
      (by simpa only [zero_add, one_add_one_eq_two] using hf)).continuous
  have hLap {f : Torus2 → OneFormVal E} (hf : ContDiff ℝ 2 (f ∘ torusProj)) :
      Continuous (covLapOneForm act A f) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => E)).comp
      (continuous_pi fun j => hL (hComponent hf j))
  have hcU := continuous_of_continuous_comp_torusProj hu.continuous
  have hcV := continuous_of_continuous_comp_torusProj hv.continuous
  have hLapPair :
      (∫ x, inner ℝ (covLapOneForm act A u x) (v x)) =
        ∫ x, inner ℝ (u x) (covLapOneForm act A v x) := by
    simp only [PiLp.inner_apply]
    change (∫ x, ∑ j, inner ℝ (covLap act A (fun z => u z j) x) (v x j)) =
      ∫ x, ∑ j, inner ℝ (u x j) (covLap act A (fun z => v z j) x)
    have huc (j : Fin 2) := continuous_of_continuous_comp_torusProj (hComponent hu j).continuous
    have hvc (j : Fin 2) := continuous_of_continuous_comp_torusProj (hComponent hv j).continuous
    have h₁ (j : Fin 2) : Integrable
        (fun x => inner ℝ (covLap act A (fun z => u z j) x) (v x j)) volume :=
      ((hL (hComponent hu j)).inner (hvc j)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have h₂ (j : Fin 2) : Integrable
        (fun x => inner ℝ (u x j) (covLap act A (fun z => v z j) x)) volume :=
      ((huc j).inner (hL (hComponent hv j))).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_finsetSum _ (fun j _ => h₁ j), integral_finsetSum _ (fun j _ => h₂ j)]
    exact Finset.sum_congr rfl (fun j _ =>
      integral_inner_covLap_comm act hskew hA (hComponent hu j) (hComponent hv j))
  have hAcomp (j : Fin 2) : ContDiff ℝ 1 ((fun x => A x j) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) j).contDiff.comp hA
  have hCurv (i j : Fin 2) : Continuous (fun x => curvature S A x i j) := by
    have hB := (S.bracket.toContinuousBilinearMap.continuous.comp
      (continuous_of_continuous_comp_torusProj (hAcomp i).continuous)).clm_apply
      (continuous_of_continuous_comp_torusProj (hAcomp j).continuous)
    exact ((continuous_torusPartial (hAcomp j) i).sub
      (continuous_torusPartial (hAcomp i) j)).add hB
  have hP : Continuous (fun x => curvatureHeatPotential S act A x) := by
    change Continuous (fun x => (2 : ℝ) • curvatureHeatAction act (curvature S A x))
    exact ((curvatureHeatAction act).continuous.comp
      (continuous_pi fun i => continuous_pi (hCurv i))).const_smul (2 : ℝ)
  have hIu : Integrable (fun x => inner ℝ (curvatureHeatPotential S act A x (u x)) (v x))
      volume := ((hP.clm_apply hcU).inner hcV).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hIv : Integrable (fun x => inner ℝ (u x) (curvatureHeatPotential S act A x (v x)))
      volume := (hcU.inner (hP.clm_apply hcV)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hPot : (∫ x, inner ℝ (curvatureHeatPotential S act A x (u x)) (v x)) =
      ∫ x, inner ℝ (u x) (curvatureHeatPotential S act A x (v x)) := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by
      simp only [curvatureHeatPotential_apply, real_inner_smul_left, real_inner_smul_right,
        curvAct_inner_comm S act hskew A x])
  have hILu : Integrable (fun x => inner ℝ (covLapOneForm act A u x) (v x)) volume :=
    ((hLap hu).inner hcV).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hILv : Integrable (fun x => inner ℝ (u x) (covLapOneForm act A v x)) volume :=
    (hcU.inner (hLap hv)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [covLapCurv, ← curvatureHeatPotential_apply, inner_add_left, inner_add_right]
  rw [integral_add hILu hIu, integral_add hILv hIv, hLapPair, hPot]

private theorem contDiffOn_covLapCurv_torusLift (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔨} {u : ℝ → Torus2 → OneFormVal E} {m : ℕ∞ω}
    (hB : ContDiffOn ℝ (m + 1) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ (m + 1 + 1) (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ m
      (fun q : ℝ × (Fin 2 → ℝ) => covLapCurv S act (B q.1) (u q.1) (torusProj q.2))
      (Icc a b ×ˢ univ) := by
  let A := act.toContinuousBilinearMap
  have hdu (j : Fin 2) := contDiffOn_torusPartial_lift (f := u) hab (m := m + 1) hu j
  have hdd (j : Fin 2) := contDiffOn_torusPartial_lift
    (f := fun r => torusPartial j (u r)) hab (m := m) (hdu j) j
  have hfirst (j : Fin 2) := contDiffOn_covLapCurvFirstOrder_lift A
    (hB.of_le (by simp : m ≤ m + 1)) j
  have hzero := contDiffOn_covLapCurvZerothOrder_lift S A hab (m := m) hB
  have hsum : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) =>
      ∑ j, (torusPartial j (torusPartial j (u q.1)) (torusProj q.2) +
        covLapCurvFirstOrder A (B q.1) j (torusProj q.2)
          (torusPartial j (u q.1) (torusProj q.2)))) (Icc a b ×ˢ univ) := by
    apply ContDiffOn.sum
    intro j _
    exact (hdd j).add ((hfirst j).clm_apply ((hdu j).of_le (by simp)))
  have hm : m ≤ m + 1 + 1 := (show m ≤ m + 1 by simp).trans
    (show m + 1 ≤ m + 1 + 1 by simp)
  refine (hsum.add (hzero.clm_apply (hu.of_le hm))).congr ?_
  intro q hq
  have hBq : ContDiff ℝ 1 (B q.1 ∘ torusProj) :=
    contDiff_torusLift_slice (hB.of_le (by simp)) hq.1
  have hm₂ : (2 : ℕ∞ω) ≤ m + 1 + 1 := by
    have hm₁ : (1 : ℕ∞ω) ≤ m + 1 := by simp
    exact (show (2 : ℕ∞ω) ≤ 1 + 1 by norm_num).trans (add_le_add_left hm₁ 1)
  have hUq : ContDiff ℝ 2 (u q.1 ∘ torusProj) :=
    contDiff_torusLift_slice (hu.of_le hm₂) hq.1
  exact covLapCurv_eq_sum_torusPartial_add S A hBq hUq (torusProj q.2)

private theorem contDiff_oneForm_adjoint_apply (w : OneFormVal E) :
    ContDiff ℝ (⊤ : ℕ∞) (fun A : OneFormVal E →L[ℝ] OneFormVal E => A.adjoint w) := by
  let Adj : (OneFormVal E →L[ℝ] OneFormVal E) →L[ℝ] OneFormVal E →L[ℝ] OneFormVal E :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  change ContDiff ℝ (⊤ : ℕ∞) ((ContinuousLinearMap.apply ℝ (OneFormVal E) w) ∘ Adj)
  exact (ContinuousLinearMap.apply ℝ (OneFormVal E) w).contDiff.comp Adj.contDiff

/-- The adjoint of the curvature-coupled kernel solves the backward heat equation
for the actual one-form generator at each strictly positive source time. -/
theorem hasDerivAt_isCovHeatKernelCurv_adjoint_source
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ))
    {qk : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B qk) (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (y x : Torus2) (w : OneFormVal E) :
    HasDerivAt (fun r => (qk r y t x).adjoint w)
      (-covLapCurv S act (B s) (fun z => (qk s z t x).adjoint w) y) s := by
  let a := s / 2
  let b := (s + t) / 2
  have ha : 0 < a := half_pos hs
  have has : a < s := by dsimp [a]; linarith
  have hsb : s < b := by dsimp [b]; linarith
  have hbt : b < t := by dsimp [b]; linarith
  have hab := has.trans hsb
  have hsab : s ∈ Icc a b := ⟨has.le, hsb.le⟩
  have hssb : s ∈ Icc s b := ⟨le_rfl, hsb.le⟩
  let V (r : ℝ) (z : Torus2) := (qk r z t x).adjoint w
  let dV (z : Torus2) := derivWithin (fun r => V r z) (Icc a b) s
  let L (r : ℝ) := covLapCurv S act (B r)
  have hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => qk q.1 (torusProj q.2) t x) (Icc a b ×ˢ univ) :=
    contDiffOn_fundamentalSol_source (show IsFundamentalSolOn L T qk from hq) ha hbt ht x
  have hV : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => V q.1 (torusProj q.2)) (Icc a b ×ˢ univ) :=
    (contDiff_oneForm_adjoint_apply w).comp_contDiffOn hK
  have hVder (z : Torus2) : HasDerivAt (fun r => V r z) (dV z) s :=
    (hasDerivWithinAt_torusLift_slice (hV.of_le (by simp)) hsab z).hasDerivAt
      (mem_of_superset (Ioo_mem_nhds has hsb) Ioo_subset_Icc_self)
  have hdV : ContDiff ℝ (⊤ : ℕ∞) (dV ∘ torusProj) :=
    contDiff_torusLift_slice (f := fun r z => derivWithin (fun q => V q z) (Icc a b) r)
      (contDiffOn_torusLift_timeDerivWithin (f := V) (m := (⊤ : ℕ∞)) hab
        (by simpa using hV)) hsab
  have hVs := contDiff_torusLift_slice hV hsab
  have hBs := contDiff_torusLift_slice hB (show s ∈ Icc s T from ⟨le_rfl, hst.le.trans ht⟩)
  have hVsub : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => V q.1 (torusProj q.2)) (Icc s b ×ˢ univ) :=
    hV.mono (fun _ hq => ⟨Icc_subset_Icc_left has.le hq.1, hq.2⟩)
  have hBsub {c d : ℝ} (hsc : s ≤ c) (hdT : d ≤ T) :
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Icc c d ×ˢ univ) :=
    hB.mono (fun _ hq => ⟨Icc_subset_Icc hsc hdT hq.1, hq.2⟩)
  have hLs {f : Torus2 → OneFormVal E} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) :
      ContDiff ℝ (⊤ : ℕ∞) (L s f ∘ torusProj) := by
    have hfSlab : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × (Fin 2 → ℝ) => f (torusProj q.2)) (Icc s b ×ˢ univ) :=
      (hf.comp contDiff_snd).contDiffOn
    exact contDiff_torusLift_slice (f := fun r => L r f)
      (contDiffOn_covLapCurv_torusLift S act hsb (u := fun _ => f) (m := (⊤ : ℕ∞))
        (by simpa using hBsub le_rfl (hbt.le.trans ht)) (by simpa using hfSlab)) hssb
  let R (z : Torus2) := dV z + L s (V s) z
  have hTest (φ : Torus2 → OneFormVal E) (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ torusProj)) :
      (∫ z, inner ℝ (R z) (φ z)) = 0 := by
    obtain ⟨u, hu, hinit, _⟩ := hq.2 s ⟨hs, hst.trans_le ht⟩ φ hφ
    have hU : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2)) (Icc s b ×ˢ univ) :=
      hu.1.mono (fun _ hq => ⟨Icc_subset_Icc_right (hbt.le.trans ht) hq.1, hq.2⟩)
    have hdu (z : Torus2) : HasDerivWithinAt (fun r => u r z) (L s φ z) (Icc s b) s := by
      have hU₁ := hU.of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
      have hLc : Continuous (fun q : Icc s b × Torus2 => L q.1 (u q.1) q.2) :=
        continuous_torusLift_slab (f := fun r => L r (u r))
          (contDiffOn_covLapCurv_torusLift S act hsb (u := u) (m := 0)
            ((hBsub le_rfl (hbt.le.trans ht)).of_le (by simp))
            (hU.of_le (by simp [one_add_one_eq_two]))).continuousOn
      have hEq := derivWithin_eq_of_continuous_torusSlab_rhs hsb hU₁ hLc
        (fun r hr => hu.2 r (by rw [interior_Icc]; exact ⟨hr.1, hr.2.trans (hbt.trans_le ht)⟩))
        hssb z
      rw [hinit] at hEq
      exact (hasDerivWithinAt_torusLift_slice hU₁ hssb z).congr_deriv hEq
    let P (r : ℝ) (z : Torus2) := inner ℝ (V r z) (u r z)
    have hP : ContDiffOn ℝ 1
        (fun q : ℝ × (Fin 2 → ℝ) => P q.1 (torusProj q.2)) (Icc s b ×ˢ univ) :=
      (hVsub.of_le (by simp)).inner ℝ (hU.of_le (by simp))
    have hConst (r : ℝ) (hr : r ∈ Icc s b) : (∫ z, P r z) = inner ℝ w (u t x) := by
      have hKr : ContDiff ℝ (⊤ : ℕ∞) ((fun z => qk r z t x) ∘ torusProj) :=
        contDiff_torusLift_slice (f := fun r z => qk r z t x) hK
          (Icc_subset_Icc_left has.le hr)
      have hUr := contDiff_torusLift_slice hu.1 (Icc_subset_Icc_right (hbt.le.trans ht) hr)
      have hc : Continuous (fun z => qk r z t x (u r z)) :=
        (continuous_of_continuous_comp_torusProj hKr.continuous).clm_apply
          (continuous_of_continuous_comp_torusProj hUr.continuous)
      have hI : Integrable (fun z => qk r z t x (u r z)) volume :=
        hc.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hprop := integral_covHeatKernelCurv_apply_classical_eq S act hskew hq hr.1
        (hs.trans_le hr.1) (hr.2.trans_lt hbt) ht (hBsub hr.1 le_rfl) hu x
      simp only [P, V, ContinuousLinearMap.adjoint_inner_left]
      change (∫ z, innerSL ℝ w (qk r z t x (u r z))) = innerSL ℝ w (u t x)
      rw [(innerSL ℝ w).integral_comp_comm hI, hprop]
    have hDer := hasDerivWithinAt_integral_of_torusLift hsb hP hssb
    have hZero : HasDerivWithinAt (fun r => ∫ z, P r z) 0 (Icc s b) s :=
      (hasDerivWithinAt_const s (Icc s b) (inner ℝ w (u t x))).congr_of_mem hConst hssb
    have hsDiff := uniqueDiffOn_Icc hsb s hssb
    have hZ := (hDer.derivWithin hsDiff).symm.trans (hZero.derivWithin hsDiff)
    have hDerP (z : Torus2) :
        derivWithin (fun r => P r z) (Icc s b) s =
          inner ℝ (dV z) (φ z) + inner ℝ (V s z) (L s φ z) := by
      have h := ((hVder z).hasDerivWithinAt.inner ℝ (hdu z)).derivWithin hsDiff
      simpa only [P, hinit, add_comm] using h
    simp_rw [hDerP] at hZ
    have hcφ := continuous_of_continuous_comp_torusProj hφ.continuous
    have hcV := continuous_of_continuous_comp_torusProj hVs.continuous
    have hcD := continuous_of_continuous_comp_torusProj hdV.continuous
    have hcLφ := continuous_of_continuous_comp_torusProj (hLs hφ).continuous
    have hcLV := continuous_of_continuous_comp_torusProj (hLs hVs).continuous
    have hI₁ : Integrable (fun z => inner ℝ (dV z) (φ z)) volume :=
      (hcD.inner hcφ).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hI₂ : Integrable (fun z => inner ℝ (V s z) (L s φ z)) volume :=
      (hcV.inner hcLφ).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hI₃ : Integrable (fun z => inner ℝ (L s (V s) z) (φ z)) volume :=
      (hcLV.inner hcφ).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_add hI₁ hI₂,
      ← integral_inner_covLapCurv_comm S act hskew (hBs.of_le (by simp))
        (hVs.of_le (by simp)) (hφ.of_le (by simp))] at hZ
    simpa only [R, inner_add_left, integral_add hI₁ hI₃] using hZ
  have hR : ContDiff ℝ (⊤ : ℕ∞) (R ∘ torusProj) := hdV.add (hLs hVs)
  have hcR := continuous_of_continuous_comp_torusProj hR.continuous
  have hcSelf : Continuous (fun z => inner ℝ (R z) (R z)) := hcR.inner hcR
  have hae := (integral_eq_zero_iff_of_nonneg (fun z => real_inner_self_nonneg)
    (hcSelf.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _))).mp
      (hTest R hR)
  have hy := congrFun ((hcSelf.ae_eq_iff_eq (volume : Measure Torus2) continuous_zero).mp hae) y
  exact (hVder y).congr_deriv (eq_neg_of_add_eq_zero_left (inner_self_eq_zero.mp hy))

/-- Reversing source time turns the adjoint curvature-kernel slice into a
classical solution for the reversed connection on the entire closed slab. -/
theorem isClassicalSolOn_isCovHeatKernelCurv_adjoint_reverse
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T t σ a b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc (σ - b) T ×ˢ univ))
    {qk : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B qk)
    (hs : 0 < σ - b) (hgap : σ - a < t) (ht : t ≤ T) (x : Torus2) (w : OneFormVal E) :
    IsClassicalSolOn (fun r => covLapCurv S act (B (σ - r))) (Icc a b)
      (fun r z => (qk (σ - r) z t x).adjoint w) := by
  have hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => qk q.1 (torusProj q.2) t x)
      (Icc (σ - b) (σ - a) ×ˢ univ) :=
    contDiffOn_fundamentalSol_source
      (show IsFundamentalSolOn (fun r => covLapCurv S act (B r)) T qk from hq) hs hgap ht x
  have hQ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => (σ - p.1, p.2)) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  refine ⟨((contDiff_oneForm_adjoint_apply w).comp_contDiffOn hK).comp hQ.contDiffOn ?_, ?_⟩
  · intro q hq₁
    exact ⟨⟨sub_le_sub_left hq₁.1.2 σ, sub_le_sub_left hq₁.1.1 σ⟩, hq₁.2⟩
  · intro r hr y
    have hr' := interior_subset hr
    have hlow : σ - b ≤ σ - r := sub_le_sub_left hr'.2 σ
    have hh : σ - r < t := (sub_le_sub_left hr'.1 σ).trans_lt hgap
    have hBs : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Icc (σ - r) T ×ˢ univ) :=
      hB.mono (fun _ hq₁ => ⟨Icc_subset_Icc_left hlow hq₁.1, hq₁.2⟩)
    have hder := hasDerivAt_isCovHeatKernelCurv_adjoint_source
      S act hskew hBs hq (hs.trans_le hlow) hh ht y x w
    simpa only [neg_neg] using hder.comp_const_sub σ r

end YangMillsGlobal.Proofs
