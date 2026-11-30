/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Heat.CurvedKernelTerminalGaussian
public import YangMillsGlobal.Heat.CurvatureNormTransfer
public import YangMillsGlobal.Heat.IteratedCovariantKernelComparison
public import YangMillsGlobal.Heat.ParametrixCurvatureLeadingGradient
public import YangMillsGlobal.Heat.ParametrixCurvatureLeadingValue
public import YangMillsGlobal.Heat.RayTransport
public import YangMillsGlobal.Heat.MehlerModel
public import YangMillsGlobal.Heat.StationaryMehlerClosedSource
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.NhdsSet
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Heat.ScalarClosedSourceKernel
import YangMillsGlobal.Heat.StationaryMehlerNearYMProof
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.Gauge.ParameterDependence
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Closed-source transported heat kernel parametrices (R-060) -/

public section
open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs
section Ray
variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ 𝔤] in
private theorem closedSlabRayTransportRestriction
    {T s : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Icc 0 T ×ˢ univ))
    (hs : 0 ≤ s) :
    ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ) :=
  hB.continuousOn.mono (Set.prod_mono (Icc_subset_Icc_left hs) Subset.rfl)

private noncomputable def sourceRestrictedRayTransport
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Icc 0 T ×ˢ univ))
    (y δ : Fin 2 → ℝ) (t s : ℝ) : E →L[ℝ] E :=
  if hs : 0 ≤ s then
    transportAlongRay act hskew (closedSlabRayTransportRestriction hB hs)
      y (t - s) δ 1
  else 0

omit [FiniteDimensional ℝ 𝔤] in
private theorem continuousOn_sourceRayConnection
    {T t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (htT : t ≤ T)
    (hB : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc 0 T ×ˢ univ))
    (y δ : Fin 2 → ℝ) (g : ℝ → ℝ) (hg : Continuous g)
    (hgbounds : ∀ u, g u ∈ Icc 0 t) :
    ContinuousOn (fun z : ℝ × ℝ => connectionAlongRay B (g z.1) y (t - g z.1) δ z.2)
      (univ ×ˢ Icc 0 1) := by
  let ray : ℝ × ℝ → ℝ × (Fin 2 → ℝ) := fun z =>
    (g z.1 + z.2 * (t - g z.1), y + z.2 • δ)
  have hray : Continuous ray :=
    ((hg.comp continuous_fst).add
      (continuous_snd.mul (continuous_const.sub (hg.comp continuous_fst)))).prodMk
      (continuous_const.add (continuous_snd.smul continuous_const))
  have hmaps : MapsTo ray (univ ×ˢ Icc (0 : ℝ) 1) (Icc 0 T ×ˢ univ) := by
    intro z hz
    have hlag : 0 ≤ t - g z.1 := sub_nonneg.mpr (hgbounds z.1).2
    have hlow : 0 ≤ g z.1 + z.2 * (t - g z.1) :=
      add_nonneg (hgbounds z.1).1 (mul_nonneg hz.2.1 hlag)
    have hhigh : g z.1 + z.2 * (t - g z.1) ≤ t := by
      calc
        _ ≤ g z.1 + 1 * (t - g z.1) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hz.2.2 hlag)
        _ = t := by ring
    exact ⟨⟨hlow, hhigh.trans htT⟩, mem_univ _⟩
  have hBcomp : ContinuousOn
      (fun z : ℝ × ℝ => B (ray z).1 (torusProj (ray z).2)) (univ ×ˢ Icc 0 1) :=
    hB.comp hray.continuousOn hmaps
  have hcoord (j : Fin 2) : ContinuousOn
      (fun z : ℝ × ℝ => δ j • B (ray z).1 (torusProj (ray z).2) j)
      (univ ×ˢ Icc 0 1) :=
    continuousOn_const.smul
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp_continuousOn hBcomp)
  apply ((hcoord 0).add (hcoord 1)).congr
  intro z _
  simp only [connectionAlongRay, Fin.sum_univ_two, ray, Pi.add_apply]

private theorem exists_sourceRayEvolutionCoefficient
    {T t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (htT : t ≤ T)
    (hB : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc 0 T ×ˢ univ))
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (y δ : Fin 2 → ℝ) (g : ℝ → ℝ)
    (hg : Continuous g) (hgbounds : ∀ u, g u ∈ Icc 0 t) :
    ∃ C : C(ℝ × Icc (0 : ℝ) 1, (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)),
      ∀ u r, C (u, r) = ContinuousLinearMap.compL ℝ E E E
        (-act.toContinuousBilinearMap (connectionAlongRay B (g u) y (t - g u) δ r)) := by
  let J : (E →L[ℝ] E) →L[ℝ] ((E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) :=
    ContinuousLinearMap.compL ℝ E E E
  let A (z : ℝ × ℝ) : E →L[ℝ] E :=
    -act.toContinuousBilinearMap (connectionAlongRay B (g z.1) y (t - g z.1) δ z.2)
  let C (z : ℝ × ℝ) : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := J (A z)
  have hConnection := continuousOn_sourceRayConnection htT hB y δ g hg hgbounds
  have hAct : ContinuousOn A (univ ×ˢ Icc 0 1) :=
    (act.toContinuousBilinearMap.continuous.comp_continuousOn hConnection).neg
  have hC : ContinuousOn C (univ ×ˢ Icc 0 1) := J.continuous.comp_continuousOn hAct
  have hEmbed : Continuous (fun z : ℝ × Icc (0 : ℝ) 1 => (z.1, (z.2 : ℝ))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hComp : Continuous (fun z : ℝ × Icc (0 : ℝ) 1 => C (z.1, (z.2 : ℝ))) := by
    rw [← continuousOn_univ]
    exact hC.comp hEmbed.continuousOn (fun z _ => ⟨mem_univ _, z.2.2⟩)
  exact ⟨⟨_, hComp⟩, fun _ _ => rfl⟩

private theorem transportAlongRay_one_eq_linearSolution
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T s lag : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ)) (y δ : Fin 2 → ℝ) (hlag : lag ∈ Icc 0 (T - s))
    (A : C(Icc (0 : ℝ) 1, (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)))
    (hA : ∀ r, A r = ContinuousLinearMap.compL ℝ E E E
      (-act.toContinuousBilinearMap (connectionAlongRay B s y lag δ r))) :
    letI : CompleteSpace E := FiniteDimensional.complete ℝ E
    transportAlongRay act hskew hB y lag δ 1 =
      TemporalGauge.linearSolution (show (0 : ℝ) ≤ 1 from zero_le_one) A
        (ContinuousLinearMap.id ℝ E) ⟨1, zero_le_one, le_rfl⟩ := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  let V := TemporalGauge.linearSolution h01 A (ContinuousLinearMap.id ℝ E)
  let Q := TemporalGauge.extendCurve h01 V
  have hQ₀ : Q 0 = ContinuousLinearMap.id ℝ E := by
    change TemporalGauge.extendCurve h01 V 0 = _
    rw [TemporalGauge.extendCurve_of_mem h01 _ ⟨le_rfl, h01⟩]
    exact TemporalGauge.linearSolution_initial h01 A (ContinuousLinearMap.id ℝ E)
  have hQder (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt Q
        ((-act.toContinuousBilinearMap (connectionAlongRay B s y lag δ r)).comp (Q r))
        (Icc 0 1) r := by
    have h := TemporalGauge.hasDerivWithinAt_linearSolution h01 A (ContinuousLinearMap.id ℝ E) r hr
    rw [hA ⟨r, hr⟩] at h
    rw [show Q r = V ⟨r, hr⟩ from TemporalGauge.extendCurve_of_mem h01 V hr]
    exact h
  have hOne : (1 : ℝ) ∈ Icc 0 1 := ⟨h01, le_rfl⟩
  exact ((transportAlongRay_spec act hskew hB y δ hlag).2.2.2 Q hQ₀ hQder hOne).trans
    (TemporalGauge.extendCurve_of_mem h01 V hOne)

private theorem continuous_unitLinearSolutionEndpoint
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (A : ℝ → C(Icc (0 : ℝ) 1, W →L[ℝ] W)) (hA : Continuous A) (init : W) :
    Continuous (fun u => TemporalGauge.linearSolution (show (0 : ℝ) ≤ 1 from zero_le_one)
      (A u) init ⟨1, zero_le_one, le_rfl⟩) := by
  let solve (z : C(Icc (0 : ℝ) 1, W →L[ℝ] W) × W) : C(Icc (0 : ℝ) 1, W) :=
    TemporalGauge.linearSolution (show (0 : ℝ) ≤ 1 from zero_le_one) z.1 z.2
  have hSolver : Continuous solve :=
    (TemporalGauge.contDiff_linearSolution (m := 1) zero_le_one).continuous
  let inputs (u : ℝ) : C(Icc (0 : ℝ) 1, W →L[ℝ] W) × W := (A u, init)
  have hInputs : Continuous inputs := hA.prodMk continuous_const
  have hNested : Continuous (solve ∘ inputs) := hSolver.comp hInputs
  let endpoint (v : C(Icc (0 : ℝ) 1, W)) := v ⟨1, zero_le_one, le_rfl⟩
  have hEndpoint : Continuous endpoint := continuous_eval_const _
  change Continuous (endpoint ∘ (solve ∘ inputs))
  exact hEndpoint.comp hNested

private theorem tendsto_nhdsGT_of_clamped_eq
    {W : Type*} [TopologicalSpace W] {f F : ℝ → W} {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hF : Continuous F) (hfg : ∀ u, f (g u) = F u)
    (hg : ∀ u ∈ Icc (0 : ℝ) a, g u = u) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
  have h0 : f 0 = F 0 := by simpa only [hg 0 ⟨le_rfl, ha.le⟩] using hfg 0
  rw [h0]
  refine ((hF.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ha] with u hu
  have h := hfg u
  rw [hg u (Ioo_subset_Icc_self hu)] at h
  exact h.symm

/-- Internal right source-time limit for actual ray transport. The parameter clamp keeps the
ODE coefficient on one fixed compact unit interval, so the limit follows from the existing
parameterized linear ODE API and uniqueness of `transportAlongRay`. -/
private theorem tendsto_transportAlongRay_sourceZero_of_closedSmooth_internal
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Icc 0 T ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (y δ : Fin 2 → ℝ) :
    Tendsto (sourceRestrictedRayTransport act hskew hB y δ t)
      (𝓝[>] (0 : ℝ))
      (𝓝 (transportAlongRay act hskew hB.continuousOn y t δ 1)) := by
  let a := t / 2
  have ha : 0 < a := half_pos ht
  let g (u : ℝ) : ℝ := projIcc 0 a ha.le u
  have hg : Continuous g := continuous_subtype_val.comp continuous_projIcc
  have hgbounds (u : ℝ) : 0 ≤ g u ∧ g u ≤ a := (projIcc 0 a ha.le u).2
  have hgf {u : ℝ} (hu : u ∈ Icc 0 a) : g u = u := by
    dsimp only [g]
    rw [projIcc_of_mem _ hu]
  obtain ⟨curves, hCurves⟩ := exists_sourceRayEvolutionCoefficient
    htT hB.continuousOn act y δ g hg
    (fun u => ⟨(hgbounds u).1, (hgbounds u).2.trans (half_le_self ht.le)⟩)
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let h01 : (0 : ℝ) ≤ 1 := zero_le_one
  let Φ (u : ℝ) : E →L[ℝ] E :=
    TemporalGauge.linearSolution h01 (curves.curry u) (ContinuousLinearMap.id ℝ E)
      ⟨1, zero_le_one, le_rfl⟩
  have hΦ : Continuous Φ := continuous_unitLinearSolutionEndpoint curves.curry
    curves.curry.continuous (ContinuousLinearMap.id ℝ E)
  have hEnd (u : ℝ) :
      sourceRestrictedRayTransport act hskew hB y δ t (g u) = Φ u := by
    rw [sourceRestrictedRayTransport, dite_eq_left (hgbounds u).1]
    have hlag : t - g u ∈ Icc (0 : ℝ) (T - g u) :=
      ⟨sub_nonneg.mpr ((hgbounds u).2.trans (half_le_self ht.le)), sub_le_sub_right htT _⟩
    exact transportAlongRay_one_eq_linearSolution act hskew
      (closedSlabRayTransportRestriction hB (hgbounds u).1) y δ hlag (curves.curry u) (hCurves u)
  have hlim := tendsto_nhdsGT_of_clamped_eq ha hΦ hEnd (fun _ hu => hgf hu)
  have h0 : sourceRestrictedRayTransport act hskew hB y δ t 0 =
      transportAlongRay act hskew hB.continuousOn y t δ 1 := by
    rw [sourceRestrictedRayTransport, dite_eq_left (le_refl 0), sub_zero]
  rw [h0] at hlim
  exact hlim

end Ray

section TerminalGradient

private theorem tendsto_torusPartial_closedSource_internal
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : ℝ} (ha : 0 < a) {F : ℝ → Torus2 → W}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => F p.1 (torusProj p.2))
      (Icc 0 a ×ˢ univ))
    (j : Fin 2) (x : Torus2) :
    Tendsto (fun r => torusPartial j (F r) x) (𝓝[>] 0)
      (𝓝 (torusPartial j (F 0) x)) := by
  let D : Set (ℝ × (Fin 2 → ℝ)) := Icc 0 a ×ˢ univ
  have hD : UniqueDiffOn ℝ D := UniqueDiffOn.prod (uniqueDiffOn_Icc ha) uniqueDiffOn_univ
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hdf : ContinuousOn
      (fun p : (ℝ × (Fin 2 → ℝ)) × (ℝ × (Fin 2 → ℝ)) =>
        fderivWithin ℝ (fun z => F z.1 (torusProj z.2)) D p.1 p.2)
      (D ×ˢ univ) :=
    hF.continuousOn_fderivWithin_apply hD (by simp)
  let d : ℝ × (Fin 2 → ℝ) := (0, Pi.single j 1)
  have hpartCont : ContinuousOn
      (fun p : ℝ × (Fin 2 → ℝ) =>
        fderivWithin ℝ (fun z => F z.1 (torusProj z.2)) D p d) D := by
    exact hdf.comp (continuous_id.prodMk (continuous_const (y := d))).continuousOn
      (fun _ hp => ⟨hp, mem_univ _⟩)
  have hfilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 a] 0 := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT ha]
    exact nhdsWithin_mono _ Ioc_subset_Icc_self
  have hpair : Tendsto (fun r : ℝ => (r, ξ)) (𝓝[>] 0) (𝓝[D] (0, ξ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · exact (continuous_id.prodMk (continuous_const (y := ξ))).continuousAt.tendsto
        |>.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    · filter_upwards [Ioc_mem_nhdsGT ha] with r hr
      exact ⟨⟨hr.1.le, hr.2⟩, mem_univ _⟩
  have hpartLim : Tendsto
      (fun r => fderivWithin ℝ (fun z => F z.1 (torusProj z.2)) D (r, ξ) d)
      (𝓝[>] 0)
      (𝓝 (fderivWithin ℝ (fun z => F z.1 (torusProj z.2)) D (0, ξ) d)) := by
    exact (hpartCont (0, ξ) ⟨⟨le_rfl, ha.le⟩, mem_univ _⟩).tendsto.comp hpair
  have hsection (r : ℝ) (hr : r ∈ Icc 0 a) :
      ContDiff ℝ (⊤ : ℕ∞) (fun z => F r (torusProj z)) := by
    rw [← contDiffOn_univ]
    exact hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨hr, mem_univ _⟩)
  have hcompDeriv (r : ℝ) (hr : r ∈ Icc 0 a) :
      fderiv ℝ (fun z => F r (torusProj z)) ξ (Pi.single j 1) =
        fderivWithin ℝ (fun z => F z.1 (torusProj z.2)) D
          (r, ξ) (0, Pi.single j 1) := by
    rw [← fderivWithin_univ]
    have hFdiff : DifferentiableWithinAt ℝ
        (fun z : ℝ × (Fin 2 → ℝ) => F z.1 (torusProj z.2)) D (r, ξ) :=
      (hF.differentiableOn (by simp)) (r, ξ) ⟨hr, mem_univ _⟩
    have hmapdiff : DifferentiableWithinAt ℝ
        (fun z : Fin 2 → ℝ => (r, z)) univ ξ := by fun_prop
    have hmap : MapsTo (fun z : Fin 2 → ℝ => (r, z)) univ D :=
      fun _ _ => ⟨hr, mem_univ _⟩
    have hchain := fderivWithin_comp (g := fun z : ℝ × (Fin 2 → ℝ) =>
        F z.1 (torusProj z.2)) (f := fun z : Fin 2 → ℝ => (r, z))
      (t := D) (x := ξ) hFdiff hmapdiff hmap uniqueDiffWithinAt_univ
    let M : (Fin 2 → ℝ) →L[ℝ] ℝ × (Fin 2 → ℝ) :=
      ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ (Fin 2 → ℝ))
    have hM : HasFDerivAt (fun z : Fin 2 → ℝ => (r, z)) M ξ :=
      (hasFDerivAt_const r ξ).prodMk (hasFDerivAt_id ξ)
    have hmapderiv := hM.hasFDerivWithinAt.fderivWithin (uniqueDiffWithinAt_univ (𝕜 := ℝ))
    change fderivWithin ℝ ((fun z : ℝ × (Fin 2 → ℝ) => F z.1 (torusProj z.2)) ∘
      (fun z : Fin 2 → ℝ => (r, z))) univ ξ (Pi.single j 1) = _
    rw [hchain, hmapderiv]
    rfl
  have hpartialEq (r : ℝ) (hr : r ∈ Icc 0 a) :
      torusPartial j (F r) (torusProj ξ) =
        fderivWithin ℝ (fun z => F z.1 (torusProj z.2)) D
          (r, ξ) (0, Pi.single j 1) := by
    rw [torusPartial_torusProj ((hsection r hr).differentiable (by simp) ξ) j]
    exact hcompDeriv r hr
  rw [hpartialEq 0 ⟨le_rfl, ha.le⟩]
  refine hpartLim.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT ha] with r hr
  exact (hpartialEq r ⟨hr.1.le, hr.2⟩).symm

private theorem tendsto_flatKernel_terminalGradient_closedSource_internal
    {t : ℝ} (ht : 0 < t) (j : Fin 2) (x : Torus2) :
    Tendsto (fun s => torusPartial j (torusHeatKernel (t - s)) x) (𝓝[>] 0)
      (𝓝 (torusPartial j (torusHeatKernel t) x)) := by
  have ht₂ : 0 < t / 2 := half_pos ht
  have hLag : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => torusHeatKernel (t - p.1) (torusProj p.2))
      (Icc 0 (t / 2) ×ˢ univ) := by
    have hMap : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => (t - p.1, p.2)) :=
      (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
    exact contDiffOn_torusHeatKernel_lift.comp hMap.contDiffOn (fun p hp =>
      ⟨sub_pos.mpr (lt_of_le_of_lt hp.1.2 (half_lt_self ht)), mem_univ _⟩)
  simpa only [sub_zero] using tendsto_torusPartial_closedSource_internal
    (F := fun s => torusHeatKernel (t - s)) ht₂ hLag j x

private theorem tendsto_flatKernel_closedSource_internal
    {t : ℝ} (ht : 0 < t) (x : Torus2) :
    Tendsto (fun s => torusHeatKernel (t - s) x) (𝓝[>] 0) (𝓝 (torusHeatKernel t x)) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hLag : Continuous (fun s : ℝ => t - s) := continuous_const.sub continuous_id
  have hLag₀ : Tendsto (fun s : ℝ => t - s) (𝓝[>] 0) (𝓝 t) := by
    simpa only [sub_zero] using (hLag.tendsto 0).mono_left nhdsWithin_le_nhds
  have hOn : ContinuousOn (fun u : ℝ => torusHeatKernel u (torusProj ξ)) (Ioi 0) :=
    contDiffOn_torusHeatKernel_lift.continuousOn.comp
      (continuous_id.prodMk (continuous_const (y := ξ))).continuousOn
      (fun _ hu => ⟨hu, mem_univ _⟩)
  exact ((hOn t ht).continuousAt (Ioi_mem_nhds ht)).tendsto.comp hLag₀

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The terminal covariant derivative of the curvature kernel converges in
operator norm to the derivative of the actual source-zero trace. -/
private theorem tendsto_curvatureKernelTimeZeroTrace_terminalGradient_of_skewAction
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) {t : ℝ} (ht : t ∈ Ioc 0 T)
    (y x : Torus2) (j : Fin 2) :
    Tendsto (fun r => covariantDerivativeKernelWord (oneFormAct act) (B t)
      (q r y t) [j] x) (𝓝[>] 0)
      (𝓝 (covariantDerivativeKernelWord (oneFormAct act) (B t)
        (curvatureKernelTimeZeroTrace q t y) [j] x)) := by
  have ht₂ : 0 < t / 2 := half_pos ht.1
  obtain ⟨K, hK, hKq⟩ := exists_curvatureKernel_closed_source_joint S act hskew
    ht₂ (half_lt_self ht.1) ht.2
    (hB.1.mono (prod_mono (Icc_subset_Icc_right ht.2) Subset.rfl)) hq
  have hKslice : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => K p.1 y (torusProj p.2)) (Icc 0 (t / 2) ×ˢ univ) := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    have hMap : MapsTo (fun p : ℝ × (Fin 2 → ℝ) => (p.1, η, p.2))
        (Icc 0 (t / 2) ×ˢ univ) (Icc 0 (t / 2) ×ˢ univ) :=
      fun _ hp => ⟨hp.1, mem_univ _⟩
    exact hK.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn hMap
  have hPart := tendsto_torusPartial_closedSource_internal (F := fun r => K r y)
    ht₂ hKslice j x
  have hVal (z : Torus2) : Tendsto (fun r => K r y z) (𝓝[>] 0) (𝓝 (K 0 y z)) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective z
    have hSlice : ContinuousOn (fun r => K r y (torusProj ξ)) (Icc 0 (t / 2)) :=
      hKslice.continuousOn.comp (continuous_id.prodMk (continuous_const (y := ξ))).continuousOn
        (fun _ hr => ⟨hr, mem_univ _⟩)
    refine (hSlice 0 ⟨le_rfl, ht₂.le⟩).mono_left ?_
    rw [← nhdsWithin_Ioc_eq_nhdsGT ht₂]
    exact nhdsWithin_mono _ Ioc_subset_Icc_self
  have h0 : curvatureKernelTimeZeroTrace q t y = K 0 y := by
    funext z
    refine tendsto_nhds_unique (tendsto_curvatureKernelTimeZeroTrace_of_skewAction
      S act hskew hB hq ht y z) ((hVal z).congr' ?_)
    filter_upwards [Ioc_mem_nhdsGT ht₂] with r hr
    exact hKq r hr y z
  let R := kernelConnection (oneFormAct act) (B t) j x
  let L : (OneFormVal E →L[ℝ] OneFormVal E) →L[ℝ]
      (OneFormVal E →L[ℝ] OneFormVal E) :=
    ContinuousLinearMap.compL ℝ (OneFormVal E) (OneFormVal E) (OneFormVal E) R
  have hAdd : Tendsto (fun r => torusPartial j (K r y) x + L (K r y x))
      (𝓝[>] 0) (𝓝 (torusPartial j (K 0 y) x + L (K 0 y x))) :=
    hPart.add ((L.continuous.tendsto _).comp (hVal x))
  have hRow : Tendsto (fun r =>
      covariantDerivativeKernelWord (oneFormAct act) (B t) (K r y) [j] x)
      (𝓝[>] 0) (𝓝 (covariantDerivativeKernelWord (oneFormAct act) (B t) (K 0 y) [j] x)) := by
    simpa only [L, R, covariantDerivativeKernelWord, covDTerminalKernel,
      ContinuousLinearMap.compL_apply] using hAdd
  rw [h0]
  refine hRow.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (half_pos ht.1)] with r hr
  have hrow : q r y t = K r y := funext fun z => (hKq r hr y z).symm
  rw [hrow]

end TerminalGradient

section RightHandSide

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable def alphaZeroDivSup
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) (r : ℝ) : ℝ :=
  ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖

private noncomputable def alphaZeroCurvatureSup
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) (r : ℝ) : ℝ :=
  ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖

private noncomputable def alphaZeroDivIntegral
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) (s t : ℝ) : ℝ :=
  ∫ r in s..t, alphaZeroDivSup S B r

private noncomputable def alphaZeroCurvatureSquareIntegral
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) (s t : ℝ) : ℝ :=
  ∫ r in s..t, (alphaZeroCurvatureSup S B r) ^ 2

private noncomputable def alphaZeroNumerator
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (L T s t : ℝ) : ℝ :=
  L * (T⁻¹ * (t - s)) +
    (alphaZeroDivIntegral S B s t +
      Real.sqrt (alphaZeroCurvatureSquareIntegral S B s t)) * Real.sqrt (t - s)

private theorem continuousOn_torus_iSup_of_jointContinuous
    {a b : ℝ} {f : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun p : Icc a b × Torus2 => f p.1 p.2)) :
    ContinuousOn (fun r => ⨆ z : Torus2, f r z) (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun r : Icc a b => sSup (range (fun z : Torus2 => f r z)))
  simpa only [image_univ] using
    (isCompact_univ : IsCompact (univ : Set Torus2)).continuous_sSup
      (f := fun (r : Icc a b) z => f r.1 z) hf

/-- Internal α=0 endpoint comparison for the RHS of the first terminal-gradient estimate.
The exact numerator is the source's `L (T⁻¹ (t-s)) + (A_s+V_s)√(t-s)`, with
`A_s = ∫_s^t sup_z ‖covDivCurvature‖` and
`V_s = sqrt(∫_s^t (sup_z ‖F_{01}‖)^2)`. The terminal Gaussian remains at lag t-s. -/
private theorem alphaZeroNumerator_le_sourceZero_internal
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {L s t : ℝ} (hL : 1 ≤ L) (hs : 0 < s) (hst : s < t) (htT : t ≤ T) :
    alphaZeroNumerator S B L T s t ≤ alphaZeroNumerator S B L T 0 t := by
  let d : ℝ → ℝ := alphaZeroDivSup S B
  let f : ℝ → ℝ := alphaZeroCurvatureSup S B
  let A (r : ℝ) := alphaZeroDivIntegral S B r t
  let V (r : ℝ) := Real.sqrt (alphaZeroCurvatureSquareIntegral S B r t)
  let N (r : ℝ) := L * (T⁻¹ * (t - r)) + (A r + V r) * Real.sqrt (t - r)
  change N s ≤ N 0
  have ht : 0 < t := hs.trans hst
  have henergy := hB.continuous_energy_densities S hT
  have hdivJoint : Continuous
      (fun p : Icc 0 T × Torus2 => ‖covDivCurvature S (B p.1) p.2‖) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using henergy.2.sqrt
  have hcurvJoint : Continuous
      (fun p : Icc 0 T × Torus2 => ‖curvature S (B p.1) p.2 0 1‖) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using henergy.1.sqrt
  have hdivCont : ContinuousOn d (Icc 0 T) :=
    continuousOn_torus_iSup_of_jointContinuous hdivJoint
  have hcurvCont : ContinuousOn f (Icc 0 T) :=
    continuousOn_torus_iSup_of_jointContinuous hcurvJoint
  have hdivOn : ContinuousOn d (Icc 0 t) :=
    hdivCont.mono (Icc_subset_Icc_right htT)
  have hcurvOn : ContinuousOn f (Icc 0 t) :=
    hcurvCont.mono (Icc_subset_Icc_right htT)
  have hdivEarly : IntervalIntegrable d volume 0 s :=
    (hdivOn.mono (Icc_subset_Icc_right hst.le)).intervalIntegrable_of_Icc hs.le
  have hdivLate : IntervalIntegrable d volume s t :=
    (hdivOn.mono (Icc_subset_Icc_left hs.le)).intervalIntegrable_of_Icc hst.le
  have hdivSplit := intervalIntegral.integral_add_adjacent_intervals hdivEarly hdivLate
  have hdNonneg (r : ℝ) : 0 ≤ d r := Real.iSup_nonneg fun z => norm_nonneg _
  have hdivEarlyNonneg : 0 ≤ ∫ r in (0 : ℝ)..s, d r :=
    intervalIntegral.integral_nonneg hs.le (fun r _ => hdNonneg r)
  have hA : A s ≤ A 0 := by
    dsimp [A, alphaZeroDivIntegral]
    calc
      _ ≤ (∫ r in (0 : ℝ)..s, d r) + (∫ r in s..t, d r) :=
        le_add_of_nonneg_left hdivEarlyNonneg
      _ = ∫ r in (0 : ℝ)..t, d r := by simpa only using hdivSplit
  have hcurvSqOn : ContinuousOn (fun r => f r ^ 2) (Icc 0 t) := hcurvOn.pow 2
  have hcurvSqEarly : IntervalIntegrable (fun r => f r ^ 2) volume 0 s :=
    (hcurvSqOn.mono (Icc_subset_Icc_right hst.le)).intervalIntegrable_of_Icc hs.le
  have hcurvSqLate : IntervalIntegrable (fun r => f r ^ 2) volume s t :=
    (hcurvSqOn.mono (Icc_subset_Icc_left hs.le)).intervalIntegrable_of_Icc hst.le
  have hcurvSqSplit := intervalIntegral.integral_add_adjacent_intervals
    hcurvSqEarly hcurvSqLate
  have hcurvSqEarlyNonneg : 0 ≤ ∫ r in (0 : ℝ)..s, f r ^ 2 :=
    intervalIntegral.integral_nonneg hs.le (fun r _ => sq_nonneg _)
  have hcurvSq :
      alphaZeroCurvatureSquareIntegral S B s t ≤
        alphaZeroCurvatureSquareIntegral S B 0 t := by
    dsimp [alphaZeroCurvatureSquareIntegral]
    calc
      _ ≤ (∫ r in (0 : ℝ)..s, f r ^ 2) + (∫ r in s..t, f r ^ 2) :=
        le_add_of_nonneg_left hcurvSqEarlyNonneg
      _ = ∫ r in (0 : ℝ)..t, f r ^ 2 := by simpa only using hcurvSqSplit
  have hV : V s ≤ V 0 := Real.sqrt_le_sqrt hcurvSq
  have hN : N s ≤ N 0 := by
    dsimp [N, A, V]
    have hlag : t - s ≤ t := by linarith
    have hL₀ : 0 ≤ L := zero_le_one.trans hL
    have hTinv : 0 ≤ T⁻¹ := inv_nonneg.mpr hT.le
    have hlinear : L * (T⁻¹ * (t - s)) ≤ L * (T⁻¹ * t) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlag hTinv) hL₀
    have hAV : A s + V s ≤ A 0 + V 0 := add_le_add hA hV
    have hAV₀ : 0 ≤ A 0 + V 0 := by
      dsimp [A, V, alphaZeroDivIntegral]
      have hA₀ : 0 ≤ ∫ r in (0 : ℝ)..t, d r :=
        intervalIntegral.integral_nonneg ht.le (fun r _ => hdNonneg r)
      positivity
    have hsqrt : Real.sqrt (t - s) ≤ Real.sqrt t := Real.sqrt_le_sqrt hlag
    have hrootTerm : (A s + V s) * Real.sqrt (t - s) ≤
        (A 0 + V 0) * Real.sqrt t := by
      calc
        _ ≤ (A 0 + V 0) * Real.sqrt (t - s) :=
          mul_le_mul_of_nonneg_right hAV (Real.sqrt_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hsqrt hAV₀
    simpa only [sub_zero] using add_le_add hlinear hrootTerm
  simpa only [N, A, V, alphaZeroNumerator, sub_zero] using hN

private theorem alphaZero_curvatureParametrix_rhs_le_sourceZero_internal
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {C₀ C L s t : ℝ} (hC₀ : 0 ≤ C₀) (hL : 1 ≤ L)
    (hs : 0 < s) (hst : s < t) (htT : t ≤ T)
    (gaussian : ℝ≥0∞) :
    ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) s t *
        (ENNReal.ofReal (alphaZeroNumerator S B L T s t) *
          (1 + curvNorm S B (fun r => curvature S (B r)) s t 0) +
          curvNorm S B (fun r => curvature S (B r)) s t 1) *
        gaussian ≤
      ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 t *
        (ENNReal.ofReal (alphaZeroNumerator S B L T 0 t) *
          (1 + curvNorm S B (fun r => curvature S (B r)) 0 t 0) +
          curvNorm S B (fun r => curvature S (B r)) 0 t 1) *
        gaussian := by
  let F : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤 := fun r => curvature S (B r)
  let N (r : ℝ) := alphaZeroNumerator S B L T r t
  have hN := alphaZeroNumerator_le_sourceZero_internal S hT hB hL hs hst htT
  have hGr : gronwallFactor C₀ F s t ≤ gronwallFactor C₀ F 0 t :=
    gronwallFactor_mono_interval hC₀ F hs.le le_rfl
  have hCurv0 : curvNorm S B F s t 0 ≤ curvNorm S B F 0 t 0 :=
    curvNorm_mono_interval S B F hs.le le_rfl 0
  have hCurv1 : curvNorm S B F s t 1 ≤ curvNorm S B F 0 t 1 :=
    curvNorm_mono_interval S B F hs.le le_rfl 1
  have hinner :
      ENNReal.ofReal (N s) * (1 + curvNorm S B F s t 0) + curvNorm S B F s t 1 ≤
        ENNReal.ofReal (N 0) * (1 + curvNorm S B F 0 t 0) + curvNorm S B F 0 t 1 := by
    exact add_le_add
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hN)
        (add_le_add_right hCurv0 1)) hCurv1
  have hpre :
      ENNReal.ofReal C * gronwallFactor C₀ F s t *
          (ENNReal.ofReal (N s) * (1 + curvNorm S B F s t 0) +
            curvNorm S B F s t 1) ≤
        ENNReal.ofReal C * gronwallFactor C₀ F 0 t *
          (ENNReal.ofReal (N 0) * (1 + curvNorm S B F 0 t 0) +
            curvNorm S B F 0 t 1) := by
    calc
      _ ≤ (ENNReal.ofReal C * gronwallFactor C₀ F 0 t) *
          (ENNReal.ofReal (N s) * (1 + curvNorm S B F s t 0) +
            curvNorm S B F s t 1) :=
        mul_le_mul' (mul_le_mul' le_rfl hGr) le_rfl
      _ ≤ _ := mul_le_mul' le_rfl hinner
  exact mul_le_mul' hpre le_rfl

end RightHandSide

section Endpoint

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem le_sourceZero_curvatureParametrix_of_tendsto
    (S : YMHSetting n 𝔤 V) {T t : ℝ} (ht : t ∈ Ioc 0 T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {C₀ C L e : ℝ} (hC₀ : 0 ≤ C₀) (hL : 1 ≤ L)
    {d : ℝ → ℝ} (hd : ContinuousAt d t) (hdpos : 0 < d t)
    {f : ℝ → ℝ≥0∞} {f₀ : ℝ≥0∞} (hf : Tendsto f (𝓝[>] 0) (𝓝 f₀))
    (hEst : ∀ᶠ s : ℝ in 𝓝[>] 0,
      f s ≤ ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) s t *
        (ENNReal.ofReal (alphaZeroNumerator S B L T s t) *
          (1 + curvNorm S B (fun r => curvature S (B r)) s t 0) +
          curvNorm S B (fun r => curvature S (B r)) s t 1) *
        ENNReal.ofReal (Real.exp (-(e / (t - s))) / d (t - s))) :
    f₀ ≤ ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 t *
        (ENNReal.ofReal (alphaZeroNumerator S B L T 0 t) *
          (1 + curvNorm S B (fun r => curvature S (B r)) 0 t 0) +
          curvNorm S B (fun r => curvature S (B r)) 0 t 1) *
        ENNReal.ofReal (Real.exp (-(e / t)) / d t) := by
  let g (u : ℝ) := ENNReal.ofReal (Real.exp (-(e / u)) / d u)
  have hLag : Tendsto (fun s : ℝ => t - s) (𝓝[>] 0) (𝓝 t) := by
    have hc : Continuous (fun s : ℝ => t - s) := continuous_const.sub continuous_id
    simpa only [sub_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hArg : ContinuousAt (fun u : ℝ => -(e / u)) t :=
    ((continuousAt_const (y := e)).div continuousAt_id ht.1.ne').neg
  have hExp : ContinuousAt (fun u : ℝ => Real.exp (-(e / u))) t :=
    Real.continuous_exp.continuousAt.comp hArg
  have hGauss : ContinuousAt g t :=
    ENNReal.continuous_ofReal.continuousAt.comp (hExp.div hd hdpos.ne')
  have hGaussPos : g t ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) hdpos))
  refine le_of_tendsto_of_tendsto hf
    (ENNReal.Tendsto.const_mul (hGauss.tendsto.comp hLag) (Or.inl hGaussPos)) ?_
  filter_upwards [hEst, Ioc_mem_nhdsGT (half_pos ht.1)] with s hs hsI
  exact hs.trans (alphaZero_curvatureParametrix_rhs_le_sourceZero_internal
    S (ht.1.trans_le ht.2) hB hC₀ hL hsI.1
    (hsI.2.trans_lt (half_lt_self ht.1)) ht.2 (g (t - s)))

private noncomputable def sourceRestrictedLocalizedRayTransport
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {S : YMHSetting n 𝔤 V} {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    (ψ : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ) (t : ℝ) (x : Torus2) (s : ℝ) :
    E →L[ℝ] E :=
  ψ (centredCellLift y x - y) •
    sourceRestrictedRayTransport act hSkew hB.1 y (centredCellLift y x - y) t s

private theorem tendsto_sourceRestrictedLocalizedRayTransport
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {S : YMHSetting n 𝔤 V} {T t : ℝ} (ht : t ∈ Ioc 0 T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    (ψ : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ) (x : Torus2) :
    Tendsto (sourceRestrictedLocalizedRayTransport act hSkew hB ψ y t x) (𝓝[>] 0)
      (𝓝 (localizedRayTransportOperator act hSkew hB.1.continuousOn ψ y t x)) := by
  exact tendsto_const_nhds.smul (tendsto_transportAlongRay_sourceZero_of_closedSmooth_internal
    act hSkew hB.1 ht.1 ht.2 y (centredCellLift y x - y))

private theorem exists_eventually_norm_curvatureParametrix_terminalGradient_sourceZero_le_internal
    {r : ℝ} (hr : 0 < r) {χ : (Fin 2 → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hNear : ∀ z, ‖z‖ < r → χ z = 1) (hχ₁ : ∀ z, |χ z| ≤ 1)
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap
        (S.bracket.toContinuousBilinearMap X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ C₀ : ℝ in atTop, ∃ C : ℝ, 0 < C ∧
      ∀ {t T : ℝ} (_ht : t ∈ Ioc (0 : ℝ) T) (_hT : T ≤ 1)
        {L : ℝ} (_hL : 1 ≤ L) {B : ℝ → Torus2 → OneFormVal 𝔤}
        (hB : IsYMFlowOn S (Icc 0 T) B)
        (_hNorm : (ENNReal.ofReal (T ^ (1 / 2 : ℝ)) *
          curvNorm S B (fun u x i j => u ^ (-(1 : ℝ) / 2) • curvature S (B u) x i j)
            0 T 1) ^ 2 ≤ ENNReal.ofReal L)
        {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
        (_hp : IsCovHeatKernel act T B p)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
        (_hq : IsCovHeatKernelCurv S act T B q)
        (y : Fin 2 → ℝ) {ψ : (Fin 2 → ℝ) → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
        {ρ : ℝ} (_hρ : ρ < Real.pi)
        (_hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
        (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1) (j : Fin 2) (x : Torus2),
        let R := localizedRayTransportOperator act hSkew hB.1.continuousOn ψ y t x
        let k := torusPartial j (torusHeatKernel t) (x - torusProj y) * χ (centredCellLift y x - y)
        let F := fun u => curvature S (B u)
        let A := ∫ r in (0 : ℝ)..t, ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
        let W := Real.sqrt (∫ r in (0 : ℝ)..t, (⨆ z : Torus2, ‖F r z 0 1‖) ^ 2)
        let N := L * (T⁻¹ * t) + (A + W) * Real.sqrt t
        ENNReal.ofReal ‖covariantDerivativeKernelWord (oneFormAct act) (B t)
            (curvatureKernelTimeZeroTrace q t (torusProj y)) [j] x - k • oneFormHeatKernel R‖ ≤
          ENNReal.ofReal C * gronwallFactor C₀ F 0 t *
            (ENNReal.ofReal N * (1 + curvNorm S B F 0 t 0) + curvNorm S B F 0 t 1) *
            ENNReal.ofReal
              (Real.exp (-(c * dist x (torusProj y) ^ 2 / t)) / (t * Real.sqrt t)) := by
  obtain ⟨c, hc, hEst⟩ :=
    exists_eventually_norm_curvatureParametrix_terminalGradient_le_of_skewAction
      hr hχs hχ hNear hχ₁ S act hSkew hBracket
  refine ⟨c, hc, ?_⟩
  filter_upwards [hEst, eventually_ge_atTop (0 : ℝ)] with C₀ hEst hC₀
  obtain ⟨C, hC, hEst⟩ := hEst
  refine ⟨C, hC, ?_⟩
  intro t T ht hT L hL B hB hNorm p hp q hq y ψ hψ ρ hρ hψρ hψχ j x R₀ k₀ F A W N
  let U (s : ℝ) := covariantDerivativeKernelWord (oneFormAct act) (B t) (q s (torusProj y) t) [j] x
  let k (s : ℝ) := torusPartial j (torusHeatKernel (t - s)) (x - torusProj y) *
    χ (centredCellLift y x - y)
  let R := sourceRestrictedLocalizedRayTransport act hSkew hB ψ y t x
  let f (s : ℝ) := ENNReal.ofReal ‖U s - k s • oneFormHeatKernel (R s)‖
  have hU := tendsto_curvatureKernelTimeZeroTrace_terminalGradient_of_skewAction
    S act hSkew hB hq ht (torusProj y) x j
  have hR := tendsto_sourceRestrictedLocalizedRayTransport act hSkew ht hB ψ y x
  have hk : Tendsto k (𝓝[>] 0) (𝓝 k₀) :=
    (tendsto_flatKernel_terminalGradient_closedSource_internal ht.1 j _).mul tendsto_const_nhds
  have hf := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((hU.sub (hk.smul (oneFormHeatKernel.continuous.continuousAt.tendsto.comp hR))).norm)
  have hd : ContinuousAt (fun u : ℝ => u * Real.sqrt u) t :=
    continuousAt_id.mul continuousAt_id.sqrt
  have hN : N = alphaZeroNumerator S B L T 0 t := by
    simp only [N, A, W, F, alphaZeroNumerator, alphaZeroDivIntegral, alphaZeroDivSup,
      alphaZeroCurvatureSquareIntegral, alphaZeroCurvatureSup, sub_zero]
  rw [hN]
  refine le_sourceZero_curvatureParametrix_of_tendsto S ht hB (C := C)
    (e := c * dist x (torusProj y) ^ 2) hC₀ hL hd
    (mul_pos ht.1 (Real.sqrt_pos.2 ht.1)) (f := f) hf ?_
  have hBpos : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (prod_mono_left Ioc_subset_Icc_self),
      fun u hu => hB.2 u (interior_mono Ioc_subset_Icc_self hu)⟩
  have hα : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  filter_upwards [Ioc_mem_nhdsGT (half_pos ht.1)] with s hs
  have hst : s < t := hs.2.trans_lt (half_lt_self ht.1)
  have hNorm' : (ENNReal.ofReal (T ^ ((1 - (0 : ℝ)) / 2)) *
    curvNorm S B (fun u x i j => u ^ (-(1 - (0 : ℝ)) / 2) • curvature S (B u) x i j)
      0 T 1) ^ 2 ≤ ENNReal.ofReal L := by simpa only [sub_zero] using hNorm
  have hsEst := hEst hs.1 hst ht.2 hT hα hL hBpos hNorm' hp hq y hψ hρ hψρ hψχ j x
  simpa only [f, U, k, R, sourceRestrictedLocalizedRayTransport, sourceRestrictedRayTransport,
    dite_eq_left hs.1.le, localizedRayTransportOperator, alphaZeroNumerator, alphaZeroDivIntegral,
    alphaZeroCurvatureSquareIntegral, alphaZeroDivSup, alphaZeroCurvatureSup, sub_zero, neg_zero,
    Real.rpow_zero, Real.rpow_one, mul_one] using hsEst

private theorem exists_eventually_norm_curvatureParametrix_terminalValue_sourceZero_le_internal
    {r : ℝ} (hr : 0 < r) {χ : (Fin 2 → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hNear : ∀ z, ‖z‖ < r → χ z = 1) (hχ₁ : ∀ z, |χ z| ≤ 1)
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap
        (S.bracket.toContinuousBilinearMap X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ C₀ : ℝ in atTop, ∃ C : ℝ, 0 < C ∧
      ∀ {t T : ℝ} (_ht : t ∈ Ioc (0 : ℝ) T) (_hT : T ≤ 1)
        {L : ℝ} (_hL : 1 ≤ L) {B : ℝ → Torus2 → OneFormVal 𝔤}
        (hB : IsYMFlowOn S (Icc 0 T) B)
        (_hNorm : (ENNReal.ofReal (T ^ (1 / 2 : ℝ)) *
          curvNorm S B (fun u x i j => u ^ (-(1 : ℝ) / 2) • curvature S (B u) x i j)
            0 T 1) ^ 2 ≤ ENNReal.ofReal L)
        {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
        (_hp : IsCovHeatKernel act T B p)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
        (_hq : IsCovHeatKernelCurv S act T B q)
        (y : Fin 2 → ℝ) {ψ : (Fin 2 → ℝ) → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
        {ρ : ℝ} (_hρ : ρ < Real.pi)
        (_hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
        (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1) (x : Torus2),
        let R := localizedRayTransportOperator act hSkew hB.1.continuousOn ψ y t x
        let k := torusHeatKernel t (x - torusProj y) * χ (centredCellLift y x - y)
        let F := fun u => curvature S (B u)
        let A := ∫ r in (0 : ℝ)..t, ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
        let W := Real.sqrt (∫ r in (0 : ℝ)..t, (⨆ z : Torus2, ‖F r z 0 1‖) ^ 2)
        let N := L * (T⁻¹ * t) + (A + W) * Real.sqrt t
        ENNReal.ofReal ‖curvatureKernelTimeZeroTrace q t (torusProj y) x -
          k • oneFormHeatKernel R‖ ≤
          ENNReal.ofReal C * gronwallFactor C₀ F 0 t *
            (ENNReal.ofReal N * (1 + curvNorm S B F 0 t 0) + curvNorm S B F 0 t 1) *
            ENNReal.ofReal (Real.exp (-(c * dist x (torusProj y) ^ 2 / t)) / t) := by
  obtain ⟨c, hc, hEst⟩ := exists_eventually_norm_curvatureParametrix_terminalValue_le_of_skewAction
    hr hχs hχ hNear hχ₁ S act hSkew hBracket
  refine ⟨c, hc, ?_⟩
  filter_upwards [hEst, eventually_ge_atTop (0 : ℝ)] with C₀ hEst hC₀
  obtain ⟨C, hC, hEst⟩ := hEst
  refine ⟨C, hC, ?_⟩
  intro t T ht hT L hL B hB hNorm p hp q hq y ψ hψ ρ hρ hψρ hψχ x R₀ k₀ F A W N
  let U (s : ℝ) := q s (torusProj y) t x
  let k (s : ℝ) := torusHeatKernel (t - s) (x - torusProj y) *
    χ (centredCellLift y x - y)
  let R := sourceRestrictedLocalizedRayTransport act hSkew hB ψ y t x
  let f (s : ℝ) := ENNReal.ofReal ‖U s - k s • oneFormHeatKernel (R s)‖
  have hU := tendsto_curvatureKernelTimeZeroTrace_of_skewAction
    S act hSkew hB hq ht (torusProj y) x
  have hR := tendsto_sourceRestrictedLocalizedRayTransport act hSkew ht hB ψ y x
  have hk : Tendsto k (𝓝[>] 0) (𝓝 k₀) :=
    (tendsto_flatKernel_closedSource_internal ht.1 _).mul tendsto_const_nhds
  have hOp : Tendsto (fun s => U s - k s • oneFormHeatKernel (R s)) (𝓝[>] 0)
      (𝓝 (curvatureKernelTimeZeroTrace q t (torusProj y) x - k₀ • oneFormHeatKernel R₀)) :=
    hU.sub (hk.smul (oneFormHeatKernel.continuous.continuousAt.tendsto.comp hR))
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (ENNReal.ofReal
      ‖curvatureKernelTimeZeroTrace q t (torusProj y) x - k₀ • oneFormHeatKernel R₀‖)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hOp.norm
  have hN : N = alphaZeroNumerator S B L T 0 t := by
    simp only [N, A, W, F, alphaZeroNumerator, alphaZeroDivIntegral, alphaZeroDivSup,
      alphaZeroCurvatureSquareIntegral, alphaZeroCurvatureSup, sub_zero]
  rw [hN]
  refine le_sourceZero_curvatureParametrix_of_tendsto S ht hB (C := C)
    (e := c * dist x (torusProj y) ^ 2) hC₀ hL (d := id)
    continuousAt_id ht.1 (f := f) hf ?_
  have hBpos : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (prod_mono_left Ioc_subset_Icc_self),
      fun u hu => hB.2 u (interior_mono Ioc_subset_Icc_self hu)⟩
  have hα : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  filter_upwards [Ioc_mem_nhdsGT (half_pos ht.1)] with s hs
  have hst : s < t := hs.2.trans_lt (half_lt_self ht.1)
  have hNorm' : (ENNReal.ofReal (T ^ ((1 - (0 : ℝ)) / 2)) *
    curvNorm S B (fun u x i j => u ^ (-(1 - (0 : ℝ)) / 2) • curvature S (B u) x i j)
      0 T 1) ^ 2 ≤ ENNReal.ofReal L := by simpa only [sub_zero] using hNorm
  have hsEst := hEst hs.1 hst ht.2 hT hα hL hBpos hNorm' hp hq y hψ hρ hψρ hψχ x
  simpa only [f, U, k, R, sourceRestrictedLocalizedRayTransport, sourceRestrictedRayTransport,
    dite_eq_left hs.1.le, localizedRayTransportOperator, alphaZeroNumerator, alphaZeroDivIntegral,
    alphaZeroCurvatureSquareIntegral, alphaZeroDivSup, alphaZeroCurvatureSup, sub_zero, neg_zero,
    Real.rpow_zero, Real.rpow_one, mul_one, id_eq] using hsEst

/-- Internal finite α=0 source-zero scalar-value estimate. The closed-source extension is the
actual limit `K 0`; the numerator is exactly the `α=0` specialization of TeX L5168. -/
private theorem exists_norm_covHeatKernel_sub_localizedRayParametrix_sourceZero_le_internal
    {c : ℝ} (hc : 0 < c) {χ : (Fin 2 → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1)
    (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
        (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
        (_hBracket : ∀ X Y, act.toContinuousBilinearMap
          (S.bracket.toContinuousBilinearMap X Y) =
            (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
              (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
        {t T : ℝ} (_ht : t ∈ Ioc (0 : ℝ) T) (_hT : T ≤ 1)
        {L : ℝ} (_hL : 1 ≤ L) {B : ℝ → Torus2 → OneFormVal 𝔤}
        (hB : IsYMFlowOn S (Icc 0 T) B)
        (_hNorm : (ENNReal.ofReal (T ^ (1 / 2 : ℝ)) *
          curvNorm S B (fun u x i j => u ^ (-(1 : ℝ) / 2) • curvature S (B u) x i j)
            0 T 1) ^ 2 ≤ ENNReal.ofReal L)
        {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
        (_hp : IsCovHeatKernel act T B p),
        ∃ K : ℝ → Torus2 → Torus2 → E →L[ℝ] E,
          ContDiffOn ℝ (⊤ : ℕ∞)
            (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
              K q.1 (torusProj q.2.1) (torusProj q.2.2))
            (Icc 0 (t / 2) ×ˢ univ) ∧
          (∀ s ∈ Ioc 0 (t / 2), ∀ y x, K s y x = p s y t x) ∧
          ∀ (y : Fin 2 → ℝ) {ψ : (Fin 2 → ℝ) → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
            {ρ : ℝ} (_hρ : ρ < Real.pi)
            (_hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
            (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1) (x : Torus2),
            let R := localizedRayTransportOperator act hSkew hB.1.continuousOn ψ y t x
            let k := torusHeatKernel t (x - torusProj y) * χ (centredCellLift y x - y)
            let F := fun u => curvature S (B u)
            let A := ∫ r in (0 : ℝ)..t, ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
            let W := Real.sqrt (∫ r in (0 : ℝ)..t,
              (⨆ z : Torus2, ‖F r z 0 1‖) ^ 2)
            let N := L * (T⁻¹ * t) + (A + W) * Real.sqrt t
            ‖K 0 (torusProj y) x - k • R‖ ≤
              C * (1 + ‖act.toContinuousBilinearMap‖) ^ 2 *
                Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * t)) * (N / t) := by
  obtain ⟨C, hC, hApprox⟩ :=
    exists_norm_covHeatKernel_sub_localizedRayParametrix_le_strongerCurvNorm (E := E)
      hc hχs hχ hNear hχ₁ S
  refine ⟨C, hC, ?_⟩
  intro act hSkew hBracket t T ht hT L hL B hB hNorm p hp
  let a := t / 2
  have ha : 0 < a := half_pos ht.1
  have hab : a < t := half_lt_self ht.1
  have ht0 : 0 < T := lt_of_lt_of_le ht.1 ht.2
  have hBclosed : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Icc 0 t ×ˢ univ) :=
    hB.1.mono (Set.prod_mono (Icc_subset_Icc_right ht.2) Subset.rfl)
  have hBpos : IsYMFlowOn S (Ioc 0 T) B := by
    refine ⟨hB.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl), ?_⟩
    intro u hu z
    exact hB.2 u (by rw [interior_Icc]; rwa [interior_Ioc] at hu) z
  obtain ⟨K, hK, hKp, _hKbound⟩ :=
    exists_covHeatKernel_closed_source_joint act hSkew ha hab ht.2 hBclosed hp
  refine ⟨K, hK, hKp, ?_⟩
  intro y ψ hψ ρ hρ hψρ hψχ x R₀ k₀ F A W N
  let P (s : ℝ) := p s (torusProj y) t x
  let k (s : ℝ) := torusHeatKernel (t - s) (x - torusProj y) *
    χ (centredCellLift y x - y)
  let R (s : ℝ) := sourceRestrictedLocalizedRayTransport act hSkew hB ψ y t x s
  have hP : Tendsto P (𝓝[>] 0) (𝓝 (K 0 (torusProj y) x)) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have hKcont : ContinuousOn
        (fun s => K s (torusProj y) (torusProj ξ)) (Icc 0 a) :=
      hK.continuousOn.comp
        (continuous_id.prodMk (continuous_const (y := (y, ξ)))).continuousOn
        (fun _ hs => ⟨hs, mem_univ _⟩)
    have hFilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 a] 0 := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT ha]
      exact nhdsWithin_mono _ Ioc_subset_Icc_self
    have hKlim : Tendsto (fun s => K s (torusProj y) (torusProj ξ))
        (𝓝[>] 0) (𝓝 (K 0 (torusProj y) (torusProj ξ))) :=
      (hKcont 0 ⟨le_rfl, ha.le⟩).tendsto.mono_left hFilter
    refine hKlim.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT ha] with s hs
    exact hKp s hs _ _
  have hk : Tendsto k (𝓝[>] 0) (𝓝 k₀) :=
    (tendsto_flatKernel_closedSource_internal ht.1 (x - torusProj y)).mul
      tendsto_const_nhds
  have hR : Tendsto R (𝓝[>] 0) (𝓝 R₀) :=
    tendsto_sourceRestrictedLocalizedRayTransport act hSkew ht hB ψ y x
  have hDiff : Tendsto (fun s => P s - k s • R s) (𝓝[>] 0)
      (𝓝 (K 0 (torusProj y) x - k₀ • R₀)) := hP.sub (hk.smul hR)
  have hNormLimit : Tendsto (fun s => ‖P s - k s • R s‖) (𝓝[>] 0)
      (𝓝 ‖K 0 (torusProj y) x - k₀ • R₀‖) := hDiff.norm
  have hLag : Tendsto (fun s : ℝ => t - s) (𝓝[>] 0) (𝓝 t) := by
    have hCont : Continuous (fun s : ℝ => t - s) := continuous_const.sub continuous_id
    simpa only [sub_zero] using
      (hCont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hG : ContinuousAt (fun u : ℝ =>
      C * (1 + ‖act.toContinuousBilinearMap‖) ^ 2 *
        Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * u)) * (N / u)) t := by
    have hDen : ContinuousAt (fun u : ℝ => (64 : ℝ) * u) t :=
      continuousAt_const.mul continuousAt_id
    have hDenNe : (64 : ℝ) * t ≠ 0 := (mul_pos (by norm_num) ht.1).ne'
    have hArg : ContinuousAt
        (fun u : ℝ => -‖x - torusProj y‖ ^ 2 / ((64 : ℝ) * u)) t :=
      (continuousAt_const (y := -‖x - torusProj y‖ ^ 2)).div hDen hDenNe
    have hExp : ContinuousAt
        (fun u : ℝ => Real.exp (-‖x - torusProj y‖ ^ 2 / ((64 : ℝ) * u))) t :=
      Real.continuous_exp.continuousAt.comp hArg
    have hNdiv : ContinuousAt (fun u : ℝ => N / u) t :=
      (continuousAt_const (y := N)).div continuousAt_id ht.1.ne'
    change ContinuousAt (fun u : ℝ =>
      (C * (1 + ‖act.toContinuousBilinearMap‖) ^ 2) *
        Real.exp (-‖x - torusProj y‖ ^ 2 / ((64 : ℝ) * u)) * (N / u)) t
    exact (continuousAt_const.mul hExp).mul hNdiv
  have hRhs : Tendsto (fun s =>
      C * (1 + ‖act.toContinuousBilinearMap‖) ^ 2 *
        Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * (t - s))) *
          (N / (t - s))) (𝓝[>] 0)
      (𝓝 (C * (1 + ‖act.toContinuousBilinearMap‖) ^ 2 *
        Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * t)) * (N / t))) := by
    simpa only [Function.comp_def] using hG.tendsto.comp hLag
  refine le_of_tendsto_of_tendsto hNormLimit hRhs ?_
  filter_upwards [Ioc_mem_nhdsGT ha] with s hs
  have hst : s < t := hs.2.trans_lt hab
  have hτ : 0 < t - s := sub_pos.mpr hst
  have hN := alphaZeroNumerator_le_sourceZero_internal S ht0 hB hL hs.1 hst ht.2
  have hN₀ : alphaZeroNumerator S B L T 0 t = N := by
    simp only [N, A, W, F, alphaZeroNumerator, alphaZeroDivIntegral,
      alphaZeroCurvatureSquareIntegral, alphaZeroDivSup, alphaZeroCurvatureSup, sub_zero]
  have hNratio : alphaZeroNumerator S B L T s t / (t - s) ≤ N / (t - s) := by
    rw [← hN₀]
    exact div_le_div_of_nonneg_right hN hτ.le
  have hPos := hApprox act hSkew hBracket hs.1 hst ht.2 hT
    (by exact ⟨le_rfl, zero_le_one⟩) hL hBpos
    (by simpa only [sub_zero] using hNorm) hp y hψ hρ hψρ hψχ x
  have hPos' : ‖P s - k s • R s‖ ≤
      C * (1 + ‖act.toContinuousBilinearMap‖) ^ 2 *
        Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * (t - s))) *
          (alphaZeroNumerator S B L T s t / (t - s)) := by
    simpa only [P, k, R, sourceRestrictedLocalizedRayTransport,
      sourceRestrictedRayTransport, dite_eq_left hs.1.le, localizedRayTransportOperator,
      alphaZeroNumerator, alphaZeroDivIntegral, alphaZeroCurvatureSquareIntegral,
      alphaZeroDivSup, alphaZeroCurvatureSup, sub_zero, neg_zero, Real.rpow_zero,
      Real.rpow_one, mul_one] using hPos
  calc
    _ ≤ C * (1 + ‖act.toContinuousBilinearMap‖) ^ 2 *
        Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * (t - s))) *
          (alphaZeroNumerator S B L T s t / (t - s)) := hPos'
    _ ≤ C * (1 + ‖act.toContinuousBilinearMap‖) ^ 2 *
        Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * (t - s))) * (N / (t - s)) := by
      apply mul_le_mul_of_nonneg_left hNratio
      positivity

private theorem exists_norm_covD_covHeatKernel_sub_leading_sourceZero_le_internal
    {c : ℝ} (hc : 0 < c) {χ : (Fin 2 → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1)
    (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
        (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
        (_hBracket : ∀ X Y, act.toContinuousBilinearMap
          (S.bracket.toContinuousBilinearMap X Y) =
            (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
              (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
        {t T : ℝ} (_ht : t ∈ Ioc (0 : ℝ) T) (_hT : T ≤ 1)
        {L : ℝ} (_hL : 1 ≤ L) {B : ℝ → Torus2 → OneFormVal 𝔤}
        (hB : IsYMFlowOn S (Icc 0 T) B)
        (_hNorm : (ENNReal.ofReal (T ^ (1 / 2 : ℝ)) *
          curvNorm S B (fun u x i j => u ^ (-(1 : ℝ) / 2) • curvature S (B u) x i j)
            0 T 1) ^ 2 ≤ ENNReal.ofReal L)
        {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
        (_hp : IsCovHeatKernel act T B p)
        (K : ℝ → Torus2 → Torus2 → E →L[ℝ] E)
        (_hK : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
            K q.1 (torusProj q.2.1) (torusProj q.2.2))
          (Icc 0 (t / 2) ×ˢ univ))
        (_hKp : ∀ s ∈ Ioc 0 (t / 2), ∀ y x, K s y x = p s y t x),
        ∀ (y : Fin 2 → ℝ) (e : E) {ψ : (Fin 2 → ℝ) → ℝ}
            (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {ρ : ℝ} (_hρ : ρ < Real.pi)
            (_hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
            (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1) (j : Fin 2) (x : Torus2),
            let Vf := localizedRayTransportField act hSkew hB.1.continuousOn ψ y t e
            let k := torusPartial j (torusHeatKernel t) (x - torusProj y) *
              χ (centredCellLift y x - y)
            let F := fun u => curvature S (B u)
            let A := ∫ r in (0 : ℝ)..t, ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
            let W := Real.sqrt (∫ r in (0 : ℝ)..t,
              (⨆ z : Torus2, ‖F r z 0 1‖) ^ 2)
            let N := L * (T⁻¹ * t) + (A + W) * Real.sqrt t
            let M := (curvNorm S B F 0 t 0).toReal
            ‖covD act (B t) j (fun z => K 0 (torusProj y) z e) x - k • Vf x‖ ≤
              C * (1 + ‖act.toContinuousBilinearMap‖) ^ 3 * (1 + M) * ‖e‖ *
                Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * t)) * (N / (t * Real.sqrt t)) := by
  obtain ⟨C, hC, hApprox⟩ :=
    exists_norm_covD_isCovHeatKernel_sub_leading_le_strongerCurvNorm (E := E)
      hc hχs hχ hNear hχ₁ S
  refine ⟨C, hC, ?_⟩
  intro act hSkew hBracket t T ht hT L hL B hB hNorm p hp
  let a := t / 2
  have ha : 0 < a := half_pos ht.1
  have hab : a < t := half_lt_self ht.1
  have ht0 : 0 < T := lt_of_lt_of_le ht.1 ht.2
  have hBpos : IsYMFlowOn S (Ioc 0 T) B := by
    refine ⟨hB.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl), ?_⟩
    intro u hu z
    exact hB.2 u (by rw [interior_Icc]; rwa [interior_Ioc] at hu) z
  intro K hK hKp y e ψ hψ ρ hρ hψρ hψχ j x Vf k F A W N M
  let G (u : ℝ) := curvature S (B u)
  let N₀ := N
  let M₀ := M
  have hBt : IsYMFlowOn S (Icc 0 t) B := by
    refine ⟨hB.1.mono (Set.prod_mono (Icc_subset_Icc_right ht.2) Subset.rfl), ?_⟩
    intro u hu z
    exact hB.2 u (interior_mono (Icc_subset_Icc_right ht.2) hu) z
  -- Establish finiteness before using monotonicity of toReal.  Smoothness on
  -- the closed slab gives finite curvNorm at order 2; order monotonicity gives
  -- the required order-0 source factor.
  have hM₂ : curvNorm S B G 0 t 2 ≠ ⊤ :=
    curvNorm_ne_top_of_isYMFlowOn S ht.1 hBt
  have hMzeroTop : curvNorm S B G 0 t 0 ≠ ⊤ :=
    ne_top_of_le_ne_top hM₂
      (curvNorm_mono_k S B G 0 t (by norm_num : (0 : ℕ) ≤ 2))
  have hMsource (s : ℝ) (hs : 0 < s) :
      (curvNorm S B G s t 0).toReal ≤ M₀ := by
    have hMle : curvNorm S B G s t 0 ≤ curvNorm S B G 0 t 0 :=
      curvNorm_mono_interval S B G hs.le le_rfl 0
    exact ENNReal.toReal_mono hMzeroTop hMle
  have hNorm' : (ENNReal.ofReal (T ^ ((1 - (0 : ℝ)) / 2)) *
      curvNorm S B (fun u x i j => u ^ (-(1 - (0 : ℝ)) / 2) • curvature S (B u) x i j)
        0 T 1) ^ 2 ≤ ENNReal.ofReal L := by
    simpa only [sub_zero] using hNorm
  have hα : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  let P (s : ℝ) := covD act (B t) j (fun z => p s (torusProj y) t z e) x
  let U (s : ℝ) := covD act (B t) j (fun z => K s (torusProj y) z e) x
  let kₛ (s : ℝ) := torusPartial j (torusHeatKernel (t - s)) (x - torusProj y) *
    χ (centredCellLift y x - y)
  let R (s : ℝ) := (sourceRestrictedLocalizedRayTransport act hSkew hB ψ y t x s) e
  let D (u : ℝ) := u * Real.sqrt u
  let Cₑ := C * (1 + ‖act.toContinuousBilinearMap‖) ^ 3 * (1 + M₀) * ‖e‖
  let g (s : ℝ) := Cₑ * Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * (t - s))) *
    (N₀ / D (t - s))
  have hKslice : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj y) (torusProj q.2))
      (Icc 0 a ×ˢ univ) := by
    have hMap : MapsTo (fun q : ℝ × (Fin 2 → ℝ) => (q.1, y, q.2))
        (Icc 0 a ×ˢ univ) (Icc 0 a ×ˢ univ) := fun _ hq => ⟨hq.1, mem_univ _⟩
    exact hK.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn hMap
  let eval : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E e
  have hKvec : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj y) (torusProj q.2) e)
      (Icc 0 a ×ˢ univ) := by
    change ContDiffOn ℝ (⊤ : ℕ∞) (eval ∘ fun q : ℝ × (Fin 2 → ℝ) =>
      K q.1 (torusProj y) (torusProj q.2)) (Icc 0 a ×ˢ univ)
    exact eval.contDiff.comp_contDiffOn hKslice
  have hPart := tendsto_torusPartial_closedSource_internal
    (F := fun s z => K s (torusProj y) z e) ha hKvec j x
  have hVal : Tendsto (fun s => K s (torusProj y) x e) (𝓝[>] 0)
      (𝓝 (K 0 (torusProj y) x e)) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have hSlice : ContinuousOn (fun s => K s (torusProj y) (torusProj ξ) e) (Icc 0 a) :=
      hKvec.continuousOn.comp
        (continuous_id.prodMk (continuous_const (y := ξ))).continuousOn
        (fun _ hs => ⟨hs, mem_univ _⟩)
    have hFilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 a] 0 := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT ha]
      exact nhdsWithin_mono _ Ioc_subset_Icc_self
    exact (hSlice 0 ⟨le_rfl, ha.le⟩).tendsto.mono_left hFilter
  have hU : Tendsto U (𝓝[>] 0)
      (𝓝 (covD act (B t) j (fun z => K 0 (torusProj y) z e) x)) := by
    change Tendsto (fun s => torusPartial j (fun z => K s (torusProj y) z e) x +
      act (B t x j) (K s (torusProj y) x e)) (𝓝[>] 0)
      (𝓝 (torusPartial j (fun z => K 0 (torusProj y) z e) x +
        act (B t x j) (K 0 (torusProj y) x e)))
    let L := act.toContinuousBilinearMap (B t x j)
    have hConn := (L.continuous.tendsto (K 0 (torusProj y) x e)).comp hVal
    simpa only [L, LinearMap.toContinuousBilinearMap_apply, Function.comp_def] using hPart.add hConn
  have hU' : Tendsto P (𝓝[>] 0)
      (𝓝 (covD act (B t) j (fun z => K 0 (torusProj y) z e) x)) := by
    apply hU.congr'
    filter_upwards [Ioc_mem_nhdsGT ha] with s hs
    have hfield : (fun z => p s (torusProj y) t z e) =
        (fun z => K s (torusProj y) z e) := by
      funext z
      exact congrArg (fun Q : E →L[ℝ] E => Q e) (hKp s hs (torusProj y) z).symm
    exact congrArg (fun f : Torus2 → E => covD act (B t) j f x) hfield.symm
  have hk : Tendsto kₛ (𝓝[>] 0)
      (𝓝 (torusPartial j (torusHeatKernel t) (x - torusProj y) *
        χ (centredCellLift y x - y))) := by
    exact (tendsto_flatKernel_terminalGradient_closedSource_internal ht.1 j
      (x - torusProj y)).mul tendsto_const_nhds
  have hRayOp := tendsto_sourceRestrictedLocalizedRayTransport act hSkew ht hB ψ y x
  have hR : Tendsto R (𝓝[>] 0)
      (𝓝 (localizedRayTransportField act hSkew hB.1.continuousOn ψ y t e x)) := by
    simpa only [R, eval, localizedRayTransportOperator, localizedRayTransportField,
      ContinuousLinearMap.apply_apply, smul_apply, Function.comp_def] using
      (eval.continuous.continuousAt.tendsto.comp hRayOp)
  have hDiff : Tendsto (fun s => P s - kₛ s • R s) (𝓝[>] 0)
      (𝓝 (covD act (B t) j (fun z => K 0 (torusProj y) z e) x -
        (torusPartial j (torusHeatKernel t) (x - torusProj y) *
          χ (centredCellLift y x - y)) •
            localizedRayTransportField act hSkew hB.1.continuousOn ψ y t e x)) :=
    hU'.sub (hk.smul hR)
  have hNormLim := hDiff.norm
  have hLag : Tendsto (fun s : ℝ => t - s) (𝓝[>] 0) (𝓝 t) := by
    have hcont : Continuous (fun s : ℝ => t - s) := continuous_const.sub continuous_id
    simpa only [sub_zero] using (hcont.tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hDen : ContinuousAt D t := continuousAt_id.mul continuousAt_id.sqrt
  have hDenPos : 0 < D t := mul_pos ht.1 (Real.sqrt_pos.2 ht.1)
  have hArg : ContinuousAt (fun u : ℝ => -‖x - torusProj y‖ ^ 2 / ((64 : ℝ) * u)) t := by
    have h64 : ContinuousAt (fun u : ℝ => (64 : ℝ) * u) t := continuousAt_const.mul continuousAt_id
    have h64ne : (64 : ℝ) * t ≠ 0 := (mul_pos (by norm_num) ht.1).ne'
    exact (continuousAt_const (y := -‖x - torusProj y‖ ^ 2)).div h64 h64ne
  have hExp : ContinuousAt (fun u : ℝ =>
      Real.exp (-‖x - torusProj y‖ ^ 2 / ((64 : ℝ) * u))) t :=
    Real.continuous_exp.continuousAt.comp hArg
  have hRatio : ContinuousAt (fun u : ℝ => N₀ / D u) t :=
    (continuousAt_const (y := N₀)).div hDen hDenPos.ne'
  have hG : ContinuousAt (fun u : ℝ =>
      Cₑ * Real.exp (-‖x - torusProj y‖ ^ 2 / ((64 : ℝ) * u)) * (N₀ / D u)) t :=
    (continuousAt_const.mul hExp).mul hRatio
  have hRhs : Tendsto g (𝓝[>] 0)
      (𝓝 (Cₑ * Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * t)) * (N₀ / (t * Real.sqrt t)))) := by
    simpa only [g, D, Function.comp_def] using hG.tendsto.comp hLag
  refine le_of_tendsto_of_tendsto hNormLim hRhs ?_
  filter_upwards [Ioc_mem_nhdsGT ha] with s hs
  have hst : s < t := hs.2.trans_lt hab
  have hτ : 0 < t - s := sub_pos.mpr hst
  have hD : 0 < D (t - s) := mul_pos hτ (Real.sqrt_pos.2 hτ)
  have hNsource := alphaZeroNumerator_le_sourceZero_internal
    S ht0 hB hL hs.1 hst ht.2
  have hN₀ : alphaZeroNumerator S B L T 0 t = N₀ := by
    simp only [N₀, N, A, W, F, alphaZeroNumerator, alphaZeroDivIntegral,
      alphaZeroDivSup, alphaZeroCurvatureSquareIntegral, alphaZeroCurvatureSup, sub_zero]
  have hNratio : alphaZeroNumerator S B L T s t / D (t - s) ≤ N₀ / D (t - s) := by
    rw [← hN₀]
    exact div_le_div_of_nonneg_right hNsource hD.le
  have hA_nonneg : 0 ≤ alphaZeroDivIntegral S B s t := by
    dsimp [alphaZeroDivIntegral, alphaZeroDivSup]
    exact intervalIntegral.integral_nonneg_of_forall hst.le
      (fun r => Real.iSup_nonneg fun z => norm_nonneg _)
  have hNsource_nonneg : 0 ≤ alphaZeroNumerator S B L T s t := by
    unfold alphaZeroNumerator
    exact add_nonneg
      (mul_nonneg (zero_le_one.trans hL)
        (mul_nonneg (inv_nonneg.mpr ht0.le) hτ.le))
      (mul_nonneg (add_nonneg hA_nonneg (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hMratio : 1 + (curvNorm S B G s t 0).toReal ≤ 1 + M₀ :=
    add_le_add_right (hMsource s hs.1) 1
  have hPos := hApprox act hSkew hBracket hs.1 hst ht.2 hT
    (by exact ⟨le_rfl, zero_le_one⟩) hL hBpos hNorm' hp y e hψ hρ hψρ hψχ j x
  have hPos' : ‖P s - kₛ s • R s‖ ≤
      C * (1 + ‖act.toContinuousBilinearMap‖) ^ 3 *
        (1 + (curvNorm S B G s t 0).toReal) * ‖e‖ *
          Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * (t - s))) *
            (alphaZeroNumerator S B L T s t / D (t - s)) := by
    simpa only [P, U, kₛ, R, G, sourceRestrictedLocalizedRayTransport,
      sourceRestrictedRayTransport, dite_eq_left hs.1.le, localizedRayTransportField,
      localizedRayTransportOperator, smul_apply,
      alphaZeroNumerator, alphaZeroDivIntegral, alphaZeroCurvatureSquareIntegral,
      alphaZeroDivSup, alphaZeroCurvatureSup, sub_zero, neg_zero, Real.rpow_zero,
      Real.rpow_one, mul_one, D, mul_assoc] using hPos
  have hCoeff :
      C * (1 + ‖act.toContinuousBilinearMap‖) ^ 3 *
        (1 + (curvNorm S B G s t 0).toReal) * ‖e‖ *
          Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * (t - s))) ≤
      Cₑ * Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * (t - s))) := by
    dsimp [Cₑ]
    calc
      _ = (C * (1 + ‖act.toContinuousBilinearMap‖) ^ 3) *
          (1 + (curvNorm S B G s t 0).toReal) *
            (‖e‖ * Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * (t - s)))) := by ring
      _ ≤ (C * (1 + ‖act.toContinuousBilinearMap‖) ^ 3) * (1 + M₀) *
          (‖e‖ * Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * (t - s)))) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hMratio (by positivity))
          (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      _ = (C * (1 + ‖act.toContinuousBilinearMap‖) ^ 3) *
          (1 + M₀) * ‖e‖ * Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * (t - s))) := by ring
      _ = _ := by rfl
  calc
    _ ≤ C * (1 + ‖act.toContinuousBilinearMap‖) ^ 3 *
        (1 + (curvNorm S B G s t 0).toReal) * ‖e‖ *
          Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * (t - s))) *
            (alphaZeroNumerator S B L T s t / D (t - s)) := hPos'
    _ ≤ Cₑ * Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * (t - s))) *
          (alphaZeroNumerator S B L T s t / D (t - s)) :=
      mul_le_mul_of_nonneg_right hCoeff (div_nonneg hNsource_nonneg hD.le)
    _ ≤ Cₑ * Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * (t - s))) *
          (N₀ / D (t - s)) := by
      exact mul_le_mul_of_nonneg_left hNratio (by positivity)
    _ = g s := rfl

private theorem smul_map_localizedRayTransportOperator_eq
    {𝔤 E F : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommMonoid F] [Module ℝ F]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    {ψ χ : (Fin 2 → ℝ) → ℝ}
    (hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1)
    (a lag : ℝ) (y : Fin 2 → ℝ) (x : Torus2) (f : (E →L[ℝ] E) → F) :
    let δ := centredCellLift y x - y
    (a * χ δ) • f (localizedRayTransportOperator act hSkew hB ψ y lag x) =
      (a * χ δ) • f (transportAlongRay act hSkew hB y lag δ 1) := by
  intro δ
  by_cases hχδ : χ δ = 0
  · simp only [hχδ, mul_zero, zero_smul]
  · have hd : δ ∈ tsupport χ := subset_tsupport χ hχδ
    have hψδ : ψ δ = 1 := (hψχ.filter_mono (nhds_le_nhdsSet hd)).self_of_nhds
    change (a * χ δ) • f (ψ δ • transportAlongRay act hSkew hB y lag δ 1) =
      (a * χ δ) • f (transportAlongRay act hSkew hB y lag δ 1)
    rw [hψδ, one_smul]

/-- The scalar value and terminal-gradient bounds at `s = 0`, `α = 0`, with the
fixed manuscript cutoff. The auxiliary transport cutoff is selected internally;
the two bounds use actual ray transport. -/
theorem exists_closedSourceKernel_scalar_parametrix_alphaZero_internal
    {χ : (Fin 2 → ℝ) → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : tsupport χ ⊆ {z | planeSq z ≤ (1 / 10 : ℝ) ^ 2})
    (hχ₁ : ∀ z, planeSq z ≤ (1 / 20 : ℝ) ^ 2 → χ z = 1)
    (hχabs : ∀ z, |χ z| ≤ 1) (S : YMHSetting n 𝔤 V) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
        (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
        (_hBracket : ∀ X Y, act.toContinuousBilinearMap
          (S.bracket.toContinuousBilinearMap X Y) =
            (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
              (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
        {t T : ℝ} (_ht : t ∈ Ioc (0 : ℝ) T) (_hT : T ≤ 1)
        {L : ℝ} (_hL : 1 ≤ L) {B : ℝ → Torus2 → OneFormVal 𝔤}
        (hB : IsYMFlowOn S (Icc 0 T) B)
        (_hNorm : (ENNReal.ofReal (T ^ (1 / 2 : ℝ)) *
          curvNorm S B (fun u x i j => u ^ (-(1 : ℝ) / 2) • curvature S (B u) x i j)
            0 T 1) ^ 2 ≤ ENNReal.ofReal L)
        {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
        (_hp : IsCovHeatKernel act T B p),
        ∃ K : ℝ → Torus2 → Torus2 → E →L[ℝ] E,
          ContDiffOn ℝ (⊤ : ℕ∞)
            (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
              K q.1 (torusProj q.2.1) (torusProj q.2.2))
            (Icc 0 (t / 2) ×ˢ univ) ∧
          (∀ s ∈ Ioc 0 (t / 2), ∀ y x, K s y x = p s y t x) ∧
          (∀ y x,
            let δ := centredCellLift y x - y
            let F := fun u => curvature S (B u)
            let A := ∫ r in (0 : ℝ)..t, ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
            let W := Real.sqrt (∫ r in (0 : ℝ)..t,
              (⨆ z : Torus2, ‖F r z 0 1‖) ^ 2)
            let N := L * (T⁻¹ * t) + (A + W) * Real.sqrt t
            ‖K 0 (torusProj y) x -
              (torusHeatKernel t (x - torusProj y) * χ δ) •
                transportAlongRay act hSkew hB.1.continuousOn y t δ 1‖ ≤
              C₀ * (1 + ‖act.toContinuousBilinearMap‖) ^ 2 *
                Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * t)) * (N / t)) ∧
          (∀ y (j : Fin 2) x,
            let δ := centredCellLift y x - y
            let k := torusPartial j (torusHeatKernel t) (x - torusProj y) * χ δ
            let F := fun u => curvature S (B u)
            let A := ∫ r in (0 : ℝ)..t, ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
            let W := Real.sqrt (∫ r in (0 : ℝ)..t,
              (⨆ z : Torus2, ‖F r z 0 1‖) ^ 2)
            let N := L * (T⁻¹ * t) + (A + W) * Real.sqrt t
            let M := (curvNorm S B F 0 t 0).toReal
            ‖covariantDerivativeKernelWord act (B t) (K 0 (torusProj y)) [j] x -
              k • transportAlongRay act hSkew hB.1.continuousOn y t δ 1‖ ≤
              C₁ * (1 + ‖act.toContinuousBilinearMap‖) ^ 3 * (1 + M) *
                Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * t)) *
                  (N / (t * Real.sqrt t))) := by
  obtain ⟨hSupp, hNear, ψ, _Mcut, _hMcut, hψ, hψs, hPlat, _hCutBounds⟩ :=
    exists_stationaryMehler_nestedCutoff hχ hχs hχ₁
  have hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1 :=
    (eventually_nhdsSet_iff_forall).2 hPlat
  have hρ : (1 / 4 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨C₀, hC₀, hValue⟩ :=
    exists_norm_covHeatKernel_sub_localizedRayParametrix_sourceZero_le_internal
      (E := E) (c := (1 / 40 : ℝ)) (by norm_num) hχ hSupp hNear hχabs S
  obtain ⟨C₁, hC₁, hGradient⟩ :=
    exists_norm_covD_covHeatKernel_sub_leading_sourceZero_le_internal
      (E := E) (c := (1 / 40 : ℝ)) (by norm_num) hχ hSupp hNear hχabs S
  refine ⟨C₀, C₁, hC₀, hC₁, ?_⟩
  intro act hSkew hBracket t T ht hT L hL B hB hNorm p hp
  obtain ⟨K, hK, hKp, hValue⟩ := hValue act hSkew hBracket ht hT hL hB hNorm hp
  refine ⟨K, hK, hKp, ?_, ?_⟩
  · intro y x
    have h := hValue y (ψ := ψ) hψ (ρ := (1 / 4 : ℝ)) hρ hψs hψχ x
    have hCut := smul_map_localizedRayTransportOperator_eq
      act hSkew hB.1.continuousOn hψχ
      (torusHeatKernel t (x - torusProj y)) t y x id
    simp only [id_eq] at hCut
    change ‖K 0 (torusProj y) x -
      (torusHeatKernel t (x - torusProj y) * χ (centredCellLift y x - y)) •
        localizedRayTransportOperator act hSkew hB.1.continuousOn ψ y t x‖ ≤ _ at h
    rw [hCut] at h
    exact h
  · intro y j x
    let P : Torus2 → E →L[ℝ] E := fun z => K 0 (torusProj y) z
    let R : E →L[ℝ] E :=
      transportAlongRay act hSkew hB.1.continuousOn y t (centredCellLift y x - y) 1
    let k := torusPartial j (torusHeatKernel t) (x - torusProj y) *
      χ (centredCellLift y x - y)
    let F := fun u => curvature S (B u)
    let A := ∫ r in (0 : ℝ)..t, ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
    let W := Real.sqrt (∫ r in (0 : ℝ)..t,
      (⨆ z : Torus2, ‖F r z 0 1‖) ^ 2)
    let N := L * (T⁻¹ * t) + (A + W) * Real.sqrt t
    let M := C₁ * (1 + ‖act.toContinuousBilinearMap‖) ^ 3 *
      (1 + (curvNorm S B F 0 t 0).toReal) *
        Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * t)) *
          (N / (t * Real.sqrt t))
    have hP : ContDiff ℝ 1 (P ∘ torusProj) :=
      (hK.comp_contDiff (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
        (fun _ => ⟨⟨le_rfl, (half_pos ht.1).le⟩, mem_univ _⟩)).of_le (by simp)
    have hA : 0 ≤ A :=
      intervalIntegral.integral_nonneg_of_forall ht.1.le
        (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _)
    have hN : 0 ≤ N := by
      exact add_nonneg
        (mul_nonneg (zero_le_one.trans hL)
          (mul_nonneg (inv_nonneg.mpr (ht.1.trans_le ht.2).le) ht.1.le))
        (mul_nonneg (add_nonneg hA (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    have hM : 0 ≤ M := by
      dsimp only [M]
      apply mul_nonneg
      · have hF : 0 ≤ (curvNorm S B F 0 t 0).toReal := ENNReal.toReal_nonneg
        positivity
      · exact div_nonneg hN (mul_nonneg ht.1.le (Real.sqrt_nonneg _))
    apply ContinuousLinearMap.opNorm_le_bound _ hM
    intro e
    have hWord : covariantDerivativeKernelWord act (B t) P [j] x e =
        covD act (B t) j (fun z => P z e) x := by
      change covDTerminalKernel (kernelConnection act (B t) j) j P x e = _
      rw [covDTerminalKernel_apply _ hP]
      rfl
    rw [sub_apply, smul_apply, hWord]
    have h := hGradient act hSkew hBracket ht hT hL hB hNorm hp K hK hKp
        y e (ψ := ψ) hψ (ρ := (1 / 4 : ℝ)) hρ hψs hψχ j x
    have hCut := smul_map_localizedRayTransportOperator_eq
      act hSkew hB.1.continuousOn hψχ
      (torusPartial j (torusHeatKernel t) (x - torusProj y)) t y x (fun Q => Q e)
    change ‖covD act (B t) j (fun z => P z e) x - k •
      localizedRayTransportOperator act hSkew hB.1.continuousOn ψ y t x e‖ ≤ _ at h
    rw [hCut] at h
    refine h.trans_eq ?_
    dsimp only [M, N, A, W, F]
    ring

/-- The finite curvature value and first-gradient endpoint estimates with the
fixed manuscript cutoff and one common pointwise-curvature constant. -/
theorem exists_closedSourceKernel_curvature_parametrix_alphaZero_internal
    {χ : (Fin 2 → ℝ) → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : tsupport χ ⊆ {z | planeSq z ≤ (1 / 10 : ℝ) ^ 2})
    (hχ₁ : ∀ z, planeSq z ≤ (1 / 20 : ℝ) ^ 2 → χ z = 1)
    (hχabs : ∀ z, |χ z| ≤ 1) (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap
        (S.bracket.toContinuousBilinearMap X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X)) :
    ∃ cV cG : ℝ, 0 < cV ∧ 0 < cG ∧
      ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧
        (∃ cq : ℝ, 0 < cq ∧ ∀ k : ℕ,
          ∃ C : ℝ, 0 < C ∧ ∀ {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
            IsYMFlowOn S (Ioc 0 T) B →
            ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
              IsCovHeatKernelCurv S act T B q →
            0 < s → s < t → t ≤ T → t - s ≤ 1 →
            ∀ (y x : Torus2) (w : List (Fin 2)), w.length = k →
              let F := fun r => curvature S (B r)
              let M := curvNorm S B F s t k
              let W := ENNReal.ofReal C * gronwallFactor C₀ F s t
              let g := ENNReal.ofReal ((t - s) ^ (-((k : ℝ) + 2) / 2) *
                Real.exp (-cq * (dist x y) ^ 2 / (t - s)))
              ENNReal.ofReal ‖spaceTimeDerivativeWord
                  (((ContinuousLinearMap.coeLM ℝ).comp
                    (ContinuousLinearMap.compL ℝ (OneFormVal E) (OneFormVal E)
                      (OneFormVal E)).toLinearMap).comp
                    ((LinearMap.toContinuousLinearMap).toLinearMap.comp (oneFormAct act))) B T
                  (q s y) (w.map some) t x‖ ≤
                W * (1 + M ^ k) * g) ∧
        ∃ CV CG : ℝ, 0 < CV ∧ 0 < CG ∧
          ∀ {t T : ℝ} (_ht : t ∈ Ioc (0 : ℝ) T) (_hT : T ≤ 1)
            {L : ℝ} (_hL : 1 ≤ L) {B : ℝ → Torus2 → OneFormVal 𝔤}
            (hB : IsYMFlowOn S (Icc 0 T) B)
            (_hNorm : (ENNReal.ofReal (T ^ (1 / 2 : ℝ)) *
              curvNorm S B (fun u x i j => u ^ (-(1 : ℝ) / 2) • curvature S (B u) x i j)
                0 T 1) ^ 2 ≤ ENNReal.ofReal L)
            {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
            (_hp : IsCovHeatKernel act T B p)
            {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
            (_hq : IsCovHeatKernelCurv S act T B q),
            let F := fun u => curvature S (B u)
            let A := ∫ r in (0 : ℝ)..t, ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
            let W := Real.sqrt (∫ r in (0 : ℝ)..t,
              (⨆ z : Torus2, ‖F r z 0 1‖) ^ 2)
            let N := L * (T⁻¹ * t) + (A + W) * Real.sqrt t
            (∀ y x,
              let δ := centredCellLift y x - y
              ENNReal.ofReal ‖curvatureKernelTimeZeroTrace q t (torusProj y) x -
                (torusHeatKernel t (x - torusProj y) * χ δ) •
                  oneFormHeatKernel
                    (transportAlongRay act hSkew hB.1.continuousOn y t δ 1)‖ ≤
                ENNReal.ofReal CV * gronwallFactor C₀ F 0 t *
                  (ENNReal.ofReal N * (1 + curvNorm S B F 0 t 0) +
                    curvNorm S B F 0 t 1) *
                  ENNReal.ofReal
                    (Real.exp (-(cV * dist x (torusProj y) ^ 2 / t)) / t)) ∧
            (∀ y (j : Fin 2) x,
              let δ := centredCellLift y x - y
              let k := torusPartial j (torusHeatKernel t) (x - torusProj y) * χ δ
              ENNReal.ofReal ‖covariantDerivativeKernelWord (oneFormAct act) (B t)
                (curvatureKernelTimeZeroTrace q t (torusProj y)) [j] x -
                  k • oneFormHeatKernel
                    (transportAlongRay act hSkew hB.1.continuousOn y t δ 1)‖ ≤
                ENNReal.ofReal CG * gronwallFactor C₀ F 0 t *
                  (ENNReal.ofReal N * (1 + curvNorm S B F 0 t 0) +
                    curvNorm S B F 0 t 1) *
                  ENNReal.ofReal
                    (Real.exp (-(cG * dist x (torusProj y) ^ 2 / t)) /
                      (t * Real.sqrt t))) := by
  obtain ⟨hSupp, hNear, ψ, _Mcut, _hMcut, hψ, hψs, hPlat, _hCutBounds⟩ :=
    exists_stationaryMehler_nestedCutoff hχ hχs hχ₁
  have hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1 :=
    (eventually_nhdsSet_iff_forall).2 hPlat
  have hρ : (1 / 4 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨cV, hcV, hValue⟩ :=
    exists_eventually_norm_curvatureParametrix_terminalValue_sourceZero_le_internal
      (E := E) (r := (1 / 40 : ℝ)) (by norm_num) hχ hSupp hNear hχabs S act hSkew hBracket
  obtain ⟨cG, hcG, hGradient⟩ :=
    exists_eventually_norm_curvatureParametrix_terminalGradient_sourceZero_le_internal
      (E := E) (r := (1 / 40 : ℝ)) (by norm_num) hχ hSupp hNear hχabs S act hSkew hBracket
  have hLie (X Y : 𝔤) (v : E) :
      act (S.bracket X Y) v = act X (act Y v) - act Y (act X v) := by
    have h := congrArg (fun f : E →L[ℝ] E => f v) (hBracket X Y)
    simpa using h
  have hCurvProp := curved_kernel_terminal_gaussian_posSource S act hLie hSkew
  refine ⟨cV, cG, hcV, hcG, ?_⟩
  filter_upwards [hCurvProp, hValue, hGradient] with C₀ hCurvProp hValue hGradient
  rcases hCurvProp with ⟨hC₀, hCurvKernelBounds⟩
  obtain ⟨CV, hCV, hValue⟩ := hValue
  obtain ⟨CG, hCG, hGradient⟩ := hGradient
  refine ⟨hC₀, hCurvKernelBounds, CV, CG, hCV, hCG, ?_⟩
  intro t T ht hT L hL B hB hNorm p hp q hq
  constructor
  · intro y x
    have h := hValue ht hT hL hB hNorm hp hq y
      (ψ := ψ) hψ (ρ := (1 / 4 : ℝ)) hρ hψs hψχ x
    have hCut := smul_map_localizedRayTransportOperator_eq
      act hSkew hB.1.continuousOn hψχ
      (torusHeatKernel t (x - torusProj y)) t y x
      (oneFormHeatKernel (E := E))
    change ENNReal.ofReal ‖curvatureKernelTimeZeroTrace q t (torusProj y) x -
      (torusHeatKernel t (x - torusProj y) * χ (centredCellLift y x - y)) •
        oneFormHeatKernel
          (localizedRayTransportOperator act hSkew hB.1.continuousOn ψ y t x)‖ ≤ _ at h
    rw [hCut] at h
    exact h
  · intro y j x
    have h := hGradient ht hT hL hB hNorm hp (q := q) hq y
      (ψ := ψ) hψ (ρ := (1 / 4 : ℝ)) hρ hψs hψχ j x
    have hCut := smul_map_localizedRayTransportOperator_eq
      act hSkew hB.1.continuousOn hψχ
      (torusPartial j (torusHeatKernel t) (x - torusProj y)) t y x
      (oneFormHeatKernel (E := E))
    change ENNReal.ofReal ‖covariantDerivativeKernelWord (oneFormAct act) (B t)
      (curvatureKernelTimeZeroTrace q t (torusProj y)) [j] x -
        (torusPartial j (torusHeatKernel t) (x - torusProj y) *
          χ (centredCellLift y x - y)) •
            oneFormHeatKernel
              (localizedRayTransportOperator act hSkew hB.1.continuousOn ψ y t x)‖ ≤ _ at h
    rw [hCut] at h
    exact h

end Endpoint

end YangMillsGlobal.Proofs

end
