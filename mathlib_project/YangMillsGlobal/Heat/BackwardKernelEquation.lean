/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.SpaceTimeDerivativeWord
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.Frozen.Setting.Curvature

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution

/-! # Source-time equations of the positive-time covariant heat kernels -/

public section

namespace YangMillsGlobal.Proofs

open Filter MeasureTheory Set
open scoped ContDiff Topology

variable {𝔨 E : Type*}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem integral_fundamentalSol_apply_classical_eq
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T r t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsFundamentalSolOn L T p) (hr : 0 < r) (hrt : r < t) (ht : t ≤ T)
    (hUnique : ∀ u v, IsClassicalSolOn L (Icc r T) u → IsClassicalSolOn L (Icc r T) v →
      u r = v r → EqOn u v (Icc r T))
    {u : ℝ → Torus2 → E} (hu : IsClassicalSolOn L (Icc r T) u) (x : Torus2) :
    (∫ y, p r y t x (u r y)) = u t x := by
  have hphi := contDiff_torusLift_slice hu.1 (show r ∈ Icc r T from ⟨le_rfl, hrt.le.trans ht⟩)
  obtain ⟨v, hv, hv₀, hvInt⟩ := hp.2 r ⟨hr, hrt.trans_le ht⟩ (u r) hphi
  rw [← hvInt t ⟨hrt, ht⟩ x, hUnique v u hv hu hv₀ ⟨hrt.le, ht⟩]

omit [FiniteDimensional ℝ E] in
private theorem classicalSol_restrict_left {L : ℝ → (Torus2 → E) → Torus2 → E}
    {a r T : ℝ} {u : ℝ → Torus2 → E} (har : a ≤ r)
    (hu : IsClassicalSolOn L (Icc a T) u) : IsClassicalSolOn L (Icc r T) u :=
  ⟨hu.1.mono (fun _ h => ⟨Icc_subset_Icc_left har h.1, h.2⟩),
    fun b hb => hu.2 b (interior_mono (Icc_subset_Icc_left har) hb)⟩

/-- A smooth covariant heat solution is propagated by the actual kernel from
each positive intermediate time. -/
theorem integral_covHeatKernel_apply_classical_eq
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T a r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) (har : a ≤ r) (hr : 0 < r) (hrt : r < t) (ht : t ≤ T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc r T ×ˢ univ))
    {u : ℝ → Torus2 → E} (hu : IsClassicalSolOn (fun b => covLap act (B b)) (Icc a T) u)
    (x : Torus2) :
    (∫ y, p r y t x (u r y)) = u t x :=
  integral_fundamentalSol_apply_classical_eq hp hr hrt ht
    (fun _ _ => eqOn_isClassicalSolOn_covLap act hskew (hrt.trans_le ht) hB)
    (classicalSol_restrict_left har hu) x

variable {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The curvature-coupled one-form heat kernel propagates the classical solution
from each positive intermediate time. -/
theorem integral_covHeatKernelCurv_apply_classical_eq
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T a r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (har : a ≤ r) (hr : 0 < r) (hrt : r < t) (ht : t ≤ T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc r T ×ˢ univ))
    {u : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun b => covLapCurv S act (B b)) (Icc a T) u) (x : Torus2) :
    (∫ y, q r y t x (u r y)) = u t x :=
  integral_fundamentalSol_apply_classical_eq hq hr hrt ht
    (fun _ _ => eqOn_isClassicalSolOn_covLapCurv S act hskew (hrt.trans_le ht) hB)
    (classicalSol_restrict_left har hu) x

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

private theorem contDiffOn_covD_torusLift (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔨} {u : ℝ → Torus2 → E}
    {m : ℕ∞ω}
    (hB : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ (m + 1) (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => covD act (B q.1) j (u q.1) (torusProj q.2))
      (Icc a b ×ˢ univ) := by
  have hBj : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2) j)
      (Icc a b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) j).contDiff.comp_contDiffOn hB
  have hAct := act.toContinuousBilinearMap.contDiff.comp_contDiffOn hBj
  exact (contDiffOn_torusPartial_lift (f := u) hab hu j).add
    (hAct.clm_apply (hu.of_le (by simp : m ≤ m + 1)))

private theorem continuous_covLap_torusSlab (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔨} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) :
    Continuous (fun q : Icc a b × Torus2 => covLap act (B q.1) (u q.1) q.2) := by
  have hD (j : Fin 2) :=
    contDiffOn_covD_torusLift act hab hB (u := u) (by simpa only [one_add_one_eq_two] using hu) j
  have hTerm (j : Fin 2) : Continuous (fun q : Icc a b × Torus2 =>
      covD act (B q.1) j (covD act (B q.1) j (u q.1)) q.2) := by
    apply continuous_torusLift_slab (f := fun r => covD act (B r) j (covD act (B r) j (u r)))
    exact (contDiffOn_covD_torusLift act hab (m := 0)
      (u := fun r => covD act (B r) j (u r)) (hB.of_le (by simp))
      (by simpa only [zero_add] using hD j) j).continuousOn
  exact continuous_finsetSum _ (fun j _ => hTerm j)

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

/-- At strictly positive source time the adjoint of the actual covariant heat
kernel solves the backward covariant heat equation in the source variables. -/
theorem hasDerivAt_isCovHeatKernel_adjoint_source
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (y x : Torus2) (w : E) :
    HasDerivAt (fun r => (p r y t x).adjoint w)
      (-covLap act (B s) (fun z => (p s z t x).adjoint w) y) s := by
  let a := s / 2
  let b := (s + t) / 2
  have ha : 0 < a := half_pos hs
  have has : a < s := by dsimp [a]; linarith
  have hsb : s < b := by dsimp [b]; linarith
  have hbt : b < t := by dsimp [b]; linarith
  have hab := has.trans hsb
  have hsab : s ∈ Icc a b := ⟨has.le, hsb.le⟩
  have hssb : s ∈ Icc s b := ⟨le_rfl, hsb.le⟩
  let V (r : ℝ) (z : Torus2) := (p r z t x).adjoint w
  let dV (z : Torus2) := derivWithin (fun r => V r z) (Icc a b) s
  let L (r : ℝ) := covLap act (B r)
  have hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => p q.1 (torusProj q.2) t x) (Icc a b ×ˢ univ) :=
    contDiffOn_fundamentalSol_source (show IsFundamentalSolOn L T p from hp) ha hbt ht x
  have hadj : ContDiff ℝ (⊤ : ℕ∞) (fun A : E →L[ℝ] E => A.adjoint w) := by
    let Adj : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
      ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
    change ContDiff ℝ (⊤ : ℕ∞) ((ContinuousLinearMap.apply ℝ E w) ∘ Adj)
    exact (ContinuousLinearMap.apply ℝ E w).contDiff.comp Adj.contDiff
  have hV : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => V q.1 (torusProj q.2)) (Icc a b ×ˢ univ) :=
    hadj.comp_contDiffOn hK
  have hVder (z : Torus2) : HasDerivAt (fun r => V r z) (dV z) s :=
    (hasDerivWithinAt_torusLift_slice (hV.of_le (by simp)) hsab z).hasDerivAt
      (mem_of_superset (Ioo_mem_nhds has hsb) Ioo_subset_Icc_self)
  have hdV : ContDiff ℝ (⊤ : ℕ∞) (dV ∘ torusProj) :=
    contDiff_torusLift_slice (f := fun r z => derivWithin (fun q => V q z) (Icc a b) r)
      (contDiffOn_torusLift_timeDerivWithin (f := V) (m := (⊤ : ℕ∞)) hab
        (by simpa using hV)) hsab
  have hVs := contDiff_torusLift_slice hV hsab
  have hBs := contDiff_torusLift_slice hB (show s ∈ Icc s T from ⟨le_rfl, hst.le.trans ht⟩)
  have hLs {f : Torus2 → E} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) :
      ContDiff ℝ (⊤ : ℕ∞) (L s f ∘ torusProj) :=
    contDiff_covLap_comp_torusProj act (m := (⊤ : ℕ∞))
      (by simpa using hBs) (by simpa using hf)
  have hVsub : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => V q.1 (torusProj q.2)) (Icc s b ×ˢ univ) :=
    hV.mono (fun _ hq => ⟨Icc_subset_Icc_left has.le hq.1, hq.2⟩)
  have hBsub {c d : ℝ} (hsc : s ≤ c) (hdT : d ≤ T) :
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Icc c d ×ˢ univ) :=
    hB.mono (fun _ hq => ⟨Icc_subset_Icc hsc hdT hq.1, hq.2⟩)
  let R (z : Torus2) := dV z + L s (V s) z
  have hTest (φ : Torus2 → E) (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ torusProj)) :
      (∫ z, inner ℝ (R z) (φ z)) = 0 := by
    obtain ⟨u, hu, hinit, _⟩ := hp.2 s ⟨hs, hst.trans_le ht⟩ φ hφ
    have hU : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2)) (Icc s b ×ˢ univ) :=
      hu.1.mono (fun _ hq => ⟨Icc_subset_Icc_right (hbt.le.trans ht) hq.1, hq.2⟩)
    have hdu (z : Torus2) : HasDerivWithinAt (fun r => u r z) (L s φ z) (Icc s b) s := by
      have hU₁ := hU.of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
      have hLc : Continuous (fun q : Icc s b × Torus2 => L q.1 (u q.1) q.2) :=
        continuous_covLap_torusSlab act hsb
          ((hBsub le_rfl (hbt.le.trans ht)).of_le (by simp)) (hU.of_le (by simp))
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
      have hKr : ContDiff ℝ (⊤ : ℕ∞) ((fun z => p r z t x) ∘ torusProj) :=
        contDiff_torusLift_slice (f := fun r z => p r z t x) hK
          (Icc_subset_Icc_left has.le hr)
      have hUr := contDiff_torusLift_slice hu.1 (Icc_subset_Icc_right (hbt.le.trans ht) hr)
      have hc : Continuous (fun z => p r z t x (u r z)) :=
        (continuous_of_continuous_comp_torusProj hKr.continuous).clm_apply
          (continuous_of_continuous_comp_torusProj hUr.continuous)
      have hI : Integrable (fun z => p r z t x (u r z)) volume :=
        hc.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hprop := integral_covHeatKernel_apply_classical_eq act hskew hp hr.1
        (hs.trans_le hr.1) (hr.2.trans_lt hbt) ht (hBsub hr.1 le_rfl) hu x
      simp only [P, V, ContinuousLinearMap.adjoint_inner_left]
      change (∫ z, innerSL ℝ w (p r z t x (u r z))) = innerSL ℝ w (u t x)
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
      ← integral_inner_covLap_comm act hskew (hBs.of_le (by simp))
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

section MixedKernelRows

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- TeX L1453–1465. Write kernel arguments in source-first order. -/
abbrev OperatorKernel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E

/-- TeX L4724–4729. Terminal coefficients act by composition on the left. -/
noncomputable abbrev kernelTerminalAction (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) :
    𝔤 →ₗ[ℝ] (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E) :=
  ((ContinuousLinearMap.coeLM ℝ).comp
    (ContinuousLinearMap.compL ℝ E E E).toLinearMap).comp
    ((LinearMap.toContinuousLinearMap).toLinearMap.comp act)

/-- TeX L4714–4729. Use the negative of the printed dagger on each source letter. -/
noncomputable abbrev kernelSourceAction (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) :
    𝔤 →ₗ[ℝ] (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E) :=
  ((ContinuousLinearMap.coeLM ℝ).comp
    (ContinuousLinearMap.compL ℝ E E E).flip.toLinearMap).comp
    ((LinearMap.toContinuousLinearMap).toLinearMap.comp (act.comp (-LinearMap.id)))

/-- TeX L4750–4751 and L4871–4879. Take the lift on the positive-gap domain. -/
abbrev IsPositiveGapSmooth (K : OperatorKernel E) (T : ℝ) :=
  ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) =>
      K p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2))
    {p | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ T}

/-- TeX L8434–8456. Apply the source word after the terminal word. -/
noncomputable abbrev mixedKernelRow (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (K : OperatorKernel E) (T : ℝ)
    (w : List (Option (Fin 2))) (v : List (Fin 2)) (d : ℕ)
    (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2) :=
  spaceTimeDerivativeWord (kernelSourceAction act) B T
    (fun a b => spaceTimeDerivativeWord (kernelTerminalAction act) B T (K a b) w t x)
    (List.replicate d none ++ v.map some) s y

/-- TeX L4736–4741 and L4906–4928. State a one-sided Gaussian with the interval Gronwall. -/
noncomputable abbrev mixedLagGaussianBound (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T C₀ C c s t : ℝ) (k m : ℕ) (y x : Torus2) :=
  ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) s t *
    (1 + curvNorm S B (fun r => curvature S (B r)) 0 T (max k m)) ^ (k + m) *
    ENNReal.ofReal ((min s (t - s)) ^ (-(m : ℝ) / 2) *
      (t - s) ^ (-((k : ℝ) + 2) / 2) * Real.exp (-(c * dist x y ^ 2 / (t - s))))

private theorem adjointRow_smoothLetter (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} {M : Torus2 → E →L[ℝ] E}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hM : ContDiff ℝ (⊤ : ℕ∞) (M ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (covD (kernelSourceAction act) A j M ∘ torusProj) := by
  let direction : Fin 2 → ℝ := Pi.single j 1
  let L := ContinuousLinearMap.apply ℝ (E →L[ℝ] E) direction
  have hPartial : ContDiff ℝ (⊤ : ℕ∞) (torusPartial j M ∘ torusProj) := by
    have hEq : torusPartial j M ∘ torusProj = L ∘ fderiv ℝ (M ∘ torusProj) :=
      funext fun z => torusPartial_torusProj (hM.differentiable (by simp) z) j
    rw [hEq]
    exact L.contDiff.comp (hM.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  let C : 𝔤 →L[ℝ] E →L[ℝ] E :=
    ((LinearMap.toContinuousLinearMap).toLinearMap.comp (act.comp (-LinearMap.id)))
      |>.toContinuousLinearMap
  have hAj := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hA
  have hCoeff := ((ContinuousLinearMap.compL ℝ E E E).flip.contDiff.comp
    (C.contDiff.comp hAj)).clm_apply hM
  exact hPartial.add hCoeff

omit [FiniteDimensional ℝ 𝔤] in
private theorem adjointRow_letter (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (A : Torus2 → OneFormVal 𝔤) {M : Torus2 → E →L[ℝ] E}
    (hM : ContDiff ℝ 1 (M ∘ torusProj)) (j : Fin 2) (y : Torus2) (u : E) :
    (covD (kernelSourceAction act) A j M y).adjoint u =
      covD act A j (fun z => (M z).adjoint u) y := by
  let Ad : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap
  let L := (ContinuousLinearMap.apply ℝ E u).comp Ad
  have hPartial : torusPartial j (fun z => (M z).adjoint u) y =
      (torusPartial j M y).adjoint u := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    have hd := hM.differentiable (by simp) ξ
    have h := L.hasFDerivAt.comp ξ hd.hasFDerivAt
    change HasFDerivAt ((fun z => (M z).adjoint u) ∘ torusProj) _ ξ at h
    rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hd, h.fderiv]
    rfl
  let C : E →L[ℝ] E := (act (A y j)).toContinuousLinearMap
  have hC : C.adjoint = -C := by
    ext q
    apply ext_inner_right ℝ
    intro p
    rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
    change inner ℝ q (act (A y j) p) = -inner ℝ (act (A y j) q) p
    rw [hskew, neg_neg]
  have hAction : kernelSourceAction act (A y j) (M y) = (M y).comp (-C) := by
    change (M y).comp ((act (-(A y j))).toContinuousLinearMap) = _
    simp only [map_neg, C]
  rw [covD, covD, hAction, map_add, ContinuousLinearMap.adjoint_comp, map_neg, hC,
    neg_neg, add_apply, ContinuousLinearMap.comp_apply, hPartial]
  rfl

/-- TeX L4714–4719 and L4773–4788. Use skewness and commute the continuous adjoint through each
spatial derivative before taking the operator norm. -/
theorem adjoint_mixedKernelRow_sourceWord (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {K : OperatorKernel E} {B : ℝ → Torus2 → OneFormVal 𝔤} {T s t : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ))
    (hK : IsPositiveGapSmooth K T) (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (v : List (Fin 2)) (y x : Torus2) (u : E) :
    (mixedKernelRow act B K T [] v 0 s y t x).adjoint u =
      covariantDerivativeWord act (B s) (fun z => (K s z t x).adjoint u) v y := by
  have hBs : ContDiff ℝ (⊤ : ℕ∞) (B s ∘ torusProj) :=
    contDiff_torusLift_slice hB ⟨hs, hst.le.trans ht⟩
  have hKs : ContDiff ℝ (⊤ : ℕ∞) ((fun z => K s z t x) ∘ torusProj) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    let lift (z : Fin 2 → ℝ) : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) := (s, z, t, ξ)
    have hlift : ContDiff ℝ (⊤ : ℕ∞) lift :=
      contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
    have hSlice := ContDiffOn.comp_contDiff hK hlift (fun _ => ⟨hs, hst, ht⟩)
    exact hSlice
  let row (w : List (Fin 2)) :=
    spaceTimeDerivativeWord (kernelSourceAction act) B T (fun a b => K a b t x)
      (w.map some) s
  have row_cons (j : Fin 2) (w : List (Fin 2)) :
      row (j :: w) = covD (kernelSourceAction act) (B s) j (row w) := rfl
  change (row v y).adjoint u = _
  suffices h :
      (fun z => (row v z).adjoint u) =
      covariantDerivativeWord act (B s) (fun z => (K s z t x).adjoint u) v from congrFun h y
  have smooth (w : List (Fin 2)) :
      ContDiff ℝ (⊤ : ℕ∞) (row w ∘ torusProj) := by
    induction w with
    | nil => exact hKs
    | cons j w ih =>
      rw [row_cons]
      exact adjointRow_smoothLetter act hBs ih j
  induction v with
  | nil => rfl
  | cons j w ih =>
    funext z
    rw [row_cons, covariantDerivativeWord]
    rw [adjointRow_letter act hskew (B s) ((smooth w).of_le (by simp)) j z u, ih]

/-- Internal (L4714–4719, L4773–4788): on a closed slab where the connection and the kernel
column are smooth, every source-word row is smooth, and its adjoint applied to a vector is the
covariant derivative word of the adjoint column. -/
theorem adjoint_sourceWordRow_eq_covariantDerivativeWord (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {a b T : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {k : ℝ → Torus2 → E →L[ℝ] E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hk : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => k p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (w : E) (v : List (Fin 2)) :
    let R := spaceTimeDerivativeWord (kernelSourceAction act) B T k (v.map some)
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => R p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) ∧ ∀ q ∈ Icc a b, ∀ z,
        (R q z).adjoint w =
          covariantDerivativeWord act (B q) (fun y => (k q y).adjoint w) v z := by
  let P := (ContinuousLinearMap.apply ℝ E w).comp
    (ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap)
  have hP (X : 𝔤) (M : E →L[ℝ] E) : P (kernelSourceAction act X M) = act X (P M) := by
    apply ext_inner_left ℝ
    intro z
    change inner ℝ z ((M.comp (LinearMap.toContinuousLinearMap (act (-X)))).adjoint w) = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    change inner ℝ (M (act (-X) z)) w = inner ℝ z (act X (M.adjoint w))
    rw [← ContinuousLinearMap.adjoint_inner_right, map_neg, LinearMap.neg_apply, inner_neg_left,
      hskew, neg_neg]
  induction v with
  | nil => exact ⟨hk, fun _ _ _ => rfl⟩
  | cons i v ih =>
    let R := spaceTimeDerivativeWord (kernelSourceAction act) B T k (v.map some)
    have hBi := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn hB
    let act' := (kernelSourceAction act).toContinuousBilinearMap
    have hprod := (act'.contDiff.comp_contDiffOn hBi).clm_apply ih.1
    refine ⟨(contDiffOn_torusPartial_lift (f := R) hab (m := (⊤ : ℕ∞))
      (by simpa using ih.1) i).add hprod, fun q hq z => ?_⟩
    let D := R q
    have hd := (contDiff_torusLift_slice (f := R) ih.1 hq).differentiable (by simp)
    obtain ⟨ξ, rfl⟩ := torusProj_surjective z
    have h := P.hasFDerivAt.comp ξ (hd ξ).hasFDerivAt
    change HasFDerivAt ((fun z => P (D z)) ∘ torusProj) _ ξ at h
    have hi : (fun z => P (D z)) =
        covariantDerivativeWord act (B q) (fun y => (k q y).adjoint w) v := funext (ih.2 q hq)
    change P (covD (kernelSourceAction act) (B q) i D (torusProj ξ)) =
      covD act (B q) i _ (torusProj ξ)
    rw [← hi]
    simp only [covD, map_add, hP]
    rw [torusPartial_torusProj (hd ξ), torusPartial_torusProj h.differentiableAt, h.fderiv]
    rfl

end MixedKernelRows

end YangMillsGlobal.Proofs
