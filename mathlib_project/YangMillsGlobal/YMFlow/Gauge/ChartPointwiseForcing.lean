/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.Gauge.ChartCovariance
public import YangMillsGlobal.YMFlow.FlatHeat.TorusJet
public import YangMillsGlobal.YMFlow.RoughBackgroundRegularity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.FinCases
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.RoughBackgroundPositiveRegularity

/-! # Pointwise smooth dependence of exponential-chart forcing -/

public section

open Set
open scoped ContDiff

namespace YangMillsGlobal.YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- A background value and divergence together with the chart's value and spatial differential. -/
abbrev ChartJetPoint (𝔤 : Type*) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] :=
  (OneFormVal 𝔤 × 𝔤) × (𝔤 × ((Fin 2 → ℝ) →L[ℝ] 𝔤))

noncomputable local instance chartPointwiseDirectionGroup :
    NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance chartPointwiseDirectionSpace :
    NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] 𝔤) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

/-- The exponential-chart nonlinear forcing on one point of the background and chart jets. -/
@[expose] noncomputable def gaugeExpChartPointwiseForce (z : ChartJetPoint 𝔤) : 𝔤 :=
  (S.gaugeExpRightLogDifferential z.2.1).inverse
      (∑ j, fderiv ℝ S.gaugeExpRightLogDifferential z.2.1
        (z.2.2 (Pi.single j 1)) (z.2.2 (Pi.single j 1))) -
    (S.gaugeExpRightLogDifferential z.2.1).inverse
      ((∑ j, fderiv ℝ S.gaugeExpAdjoint z.2.1 (z.2.2 (Pi.single j 1)) (z.1.1 j)) +
        S.gaugeExpAdjoint z.2.1 z.1.2)

theorem gaugeExpChartPointwiseForce_eq (J : torusC1Submodule 𝔤)
    (B : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    S.gaugeExpChartPointwiseForce ((B x, divFlat B x), (J.1.1 x, J.1.2 x)) =
      S.gaugeExpChartForcing J.1.1 B x := by
  simp only [gaugeExpChartPointwiseForce, gaugeExpChartForcing,
    torusPartial_eq_torusC1Submodule_snd]

theorem isOpen_gaugeExpChartPointwiseForce_domain :
    IsOpen {z : ChartJetPoint 𝔤 | (S.gaugeExpRightLogDifferential z.2.1).IsInvertible} :=
  (ContinuousLinearMap.isOpen_setOfPred_isInvertible (𝕜 := ℝ) (E := 𝔤)).preimage
    (S.contDiff_gaugeExpRightLogDifferential.continuous.comp (continuous_fst.comp continuous_snd))

theorem contDiffOn_gaugeExpChartPointwiseForce :
    ContDiffOn ℝ (⊤ : ℕ∞) S.gaugeExpChartPointwiseForce
      {z : ChartJetPoint 𝔤 | (S.gaugeExpRightLogDifferential z.2.1).IsInvertible} := by
  let X := ChartJetPoint 𝔤
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun z : X => z.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hp (j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : X => z.2.2 (Pi.single j 1)) := by
    let L : ((Fin 2 → ℝ) →L[ℝ] 𝔤) →L[ℝ] 𝔤 :=
      ContinuousLinearMap.apply ℝ 𝔤 (Pi.single j (1 : ℝ))
    have hd : ContDiff ℝ (⊤ : ℕ∞) (fun z : X => z.2.2) :=
      contDiff_snd.comp contDiff_snd
    exact L.contDiff.comp hd
  have hB (j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun z : X => z.1.1 j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp
      (contDiff_fst.comp contDiff_fst)
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun z : X => z.1.2) :=
    contDiff_snd.comp contDiff_fst
  have hInv : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : X => (S.gaugeExpRightLogDifferential z.2.1).inverse)
      {z : X | (S.gaugeExpRightLogDifferential z.2.1).IsInvertible} :=
    S.contDiffOn_gaugeExpRightLogDifferential_inverse.comp hu.contDiffOn (fun _ hz => hz)
  have hK₀ : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ S.gaugeExpRightLogDifferential) :=
    S.contDiff_gaugeExpRightLogDifferential.fderiv_right (by simp)
  have hE₀ : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ S.gaugeExpAdjoint) :=
    S.contDiff_gaugeExpAdjoint.fderiv_right (by simp)
  have hK := hK₀.comp hu
  have hE := hE₀.comp hu
  have hQ (j : Fin 2) := (hK.clm_apply (hp j)).clm_apply (hp j)
  have hA (j : Fin 2) := (hE.clm_apply (hp j)).clm_apply (hB j)
  have hDiv := (S.contDiff_gaugeExpAdjoint.comp hu).clm_apply hd
  unfold gaugeExpChartPointwiseForce
  simp only [Fin.sum_univ_two]
  exact (hInv.clm_apply ((hQ 0).add (hQ 1)).contDiffOn).sub
    (hInv.clm_apply (((hA 0).add (hA 1)).add hDiv).contDiffOn)

end YangMillsGlobal.YMHSetting

/-! ## Differentiated chart forcing -/

open Set

namespace YangMillsGlobal

variable {P E F : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Composition with a map that is C¹ on an open set preserves continuous
spatial first jets along paths with values in that set. -/
theorem exists_composedTorusJet_of_contDiffOn_open {g : E → F} {U : Set E}
    (hU : IsOpen U) (hg : ContDiffOn ℝ 1 g U)
    (J : C(P, torusC1Submodule E)) (hIn : ∀ t x, (J t).1.1 x ∈ U) :
    ∃ G : C(P, torusC1Submodule F),
      (∀ t x, (G t).1.1 x = g ((J t).1.1 x)) ∧
      ∀ t x, (G t).1.2 x = (fderiv ℝ g ((J t).1.1 x)).comp ((J t).1.2 x) := by
  have hSpatial (t : P) : ContDiff ℝ 1 ((fun x => g ((J t).1.1 x)) ∘ torusProj) :=
    hg.comp_contDiff (contDiff_torusC1Value (J t)) (fun y => hIn t (torusProj y))
  let G (t : P) := torusFirstJet (fun x => g ((J t).1.1 x)) (hSpatial t)
  have hD (t : P) (x : Torus2) :
      (G t).1.2 x = (fderiv ℝ g ((J t).1.1 x)).comp ((J t).1.2 x) := by
    obtain ⟨z, rfl⟩ := torusProj_surjective x
    have hd := (hg.contDiffAt (hU.mem_nhds (hIn t (torusProj z)))).differentiableAt one_ne_zero
    exact ((G t).2 z).unique (hd.hasFDerivAt.comp z ((J t).2 z))
  let v (p : P × Torus2) := (J p.1).1.1 p.2
  let d (p : P × Torus2) := (J p.1).1.2 p.2
  have hValue : Continuous v :=
    ((continuous_fst.comp (continuous_subtype_val.comp J.continuous)).comp continuous_fst).eval
      continuous_snd
  have hDerivative : Continuous d :=
    ((continuous_snd.comp (continuous_subtype_val.comp J.continuous)).comp continuous_fst).eval
      continuous_snd
  have hGValue : Continuous (fun p : P × Torus2 => (G p.1).1.1 p.2) :=
    continuousOn_univ.mp (hg.continuousOn.comp hValue.continuousOn (fun p _ => hIn p.1 p.2))
  have hDg : Continuous (fun p : P × Torus2 => fderiv ℝ g (v p)) :=
    continuousOn_univ.mp ((hg.continuousOn_fderiv_of_isOpen hU le_rfl).comp
      hValue.continuousOn (fun p _ => hIn p.1 p.2))
  have hGDerivative : Continuous (fun p : P × Torus2 => (G p.1).1.2 p.2) :=
    (hDg.clm_comp hDerivative).congr fun p => (hD p.1 p.2).symm
  have hG : Continuous G := by
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    exact (ContinuousMap.continuous_of_continuous_uncurry (fun t => (G t).1.1) hGValue).prodMk
      (ContinuousMap.continuous_of_continuous_uncurry (fun t => (G t).1.2) hGDerivative)
  exact ⟨⟨G, hG⟩, fun _ _ => rfl, hD⟩


end YangMillsGlobal

open Set

namespace YangMillsGlobal

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable local instance chartGradientLinearNorm :
    NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance chartGradientLinearSpace :
    NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

private noncomputable def chartGradientCoord (j : Fin 2) :
    E →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] E) :=
  (ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) E) (ContinuousLinearMap.proj j)

private theorem chartGradientCoord_sum (A : (Fin 2 → ℝ) →L[ℝ] E) :
    (∑ j : Fin 2, chartGradientCoord j (A (Pi.single j 1))) = A := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : ∑ j : Fin 2, v j • Pi.single j (1 : ℝ) = v := by
    ext k
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  calc
    _ = ∑ j : Fin 2, A (v j • Pi.single j 1) := by
      rw [sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      change v j • A (Pi.single j 1) = A (v j • Pi.single j 1)
      rw [map_smul]
    _ = _ := by rw [← map_sum, hv]

/-- The full spatial derivative has a continuous first-jet graph once
its two coordinate derivatives have continuous first-jet paths. Its
coordinate derivative is the actual gradient of the corresponding partial. -/
theorem exists_torusGradientFirstJetPath
    (J : C(P, torusC1Submodule E)) (W : Fin 2 → C(P, torusC1Submodule E))
    (hW : ∀ i t, (W i t).1.1 = torusFirstJetPartialCLM i (J t)) :
    ∃ D : C(P, torusC1Submodule ((Fin 2 → ℝ) →L[ℝ] E)),
      (∀ t x, (D t).1.1 x = (J t).1.2 x) ∧
      ∀ i t x, (D t).1.2 x (Pi.single i 1) = (W i t).1.2 x := by
  let v (p : P × Torus2) := ∑ j : Fin 2, chartGradientCoord j ((W j p.1).1.1 p.2)
  let D (p : P × Torus2) := ∑ j : Fin 2, (chartGradientCoord j).comp ((W j p.1).1.2 p.2)
  have hv : Continuous v := by
    apply continuous_finsetSum
    intro j _
    exact (chartGradientCoord j).continuous.comp
      (((continuous_fst.comp (continuous_subtype_val.comp (W j).continuous)).comp
        continuous_fst).eval continuous_snd)
  have hD : Continuous D := by
    apply continuous_finsetSum
    intro j _
    exact continuous_const.clm_comp
      (((continuous_snd.comp (continuous_subtype_val.comp (W j).continuous)).comp
        continuous_fst).eval continuous_snd)
  let v' (t : P) : C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) :=
    ⟨fun x => v (t, x), hv.comp (continuous_const.prodMk continuous_id)⟩
  let D' (t : P) : C(Torus2, (Fin 2 → ℝ) →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] E)) :=
    ⟨fun x => D (t, x), hD.comp (continuous_const.prodMk continuous_id)⟩
  let G (t : P) : torusC1Submodule ((Fin 2 → ℝ) →L[ℝ] E) :=
    ⟨(v' t, D' t), fun y => by
      change HasFDerivAt (fun z => v (t, torusProj z)) (D (t, torusProj y)) y
      have h (j : Fin 2) := (chartGradientCoord j).hasFDerivAt.comp y ((W j t).2 y)
      simpa only [v, D, Function.comp_apply, Fin.sum_univ_two, Pi.add_def] using
        (h 0).add (h 1)⟩
  have hG : Continuous G := by
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    exact (ContinuousMap.continuous_of_continuous_uncurry v' hv).prodMk
      (ContinuousMap.continuous_of_continuous_uncurry D' hD)
  refine ⟨⟨G, hG⟩, fun t x => ?_, fun i t x => ?_⟩
  · change (∑ j : Fin 2, chartGradientCoord j ((W j t).1.1 x)) = (J t).1.2 x
    simp only [hW, torusFirstJetPartialCLM_apply, torusPartial_eq_torusC1Submodule_snd]
    exact chartGradientCoord_sum ((J t).1.2 x)
  · have hMix (j : Fin 2) : (W j t).1.2 x (Pi.single i 1) = (W i t).1.2 x (Pi.single j 1) := by
      have hU₂ := contDiff_two_of_torusFirstJet_partials (J t) (fun k => W k t) (fun k => hW k t)
      have heq (k : Fin 2) : ((W k t).1.1 : Torus2 → E) = torusPartial k (J t).1.1 :=
        funext fun y => by rw [hW, torusFirstJetPartialCLM_apply]
      simpa only [← torusPartial_eq_torusC1Submodule_snd, heq] using
        torusPartial_commute_lift hU₂ i j x
    change (∑ j : Fin 2, (chartGradientCoord j).comp ((W j t).1.2 x)) (Pi.single i 1) =
      (W i t).1.2 x
    simp only [sum_apply, ContinuousLinearMap.comp_apply, hMix]
    exact chartGradientCoord_sum ((W i t).1.2 x)


end YangMillsGlobal

namespace YangMillsGlobal

open Set
open scoped ContDiff

section

variable {P X Y : Type*} [TopologicalSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Pair two continuous paths of spatial first jets. -/
theorem exists_torusPairJetPath (A : C(P, torusC1Submodule X)) (B : C(P, torusC1Submodule Y)) :
    ∃ Z : C(P, torusC1Submodule (X × Y)),
      (∀ t x, (Z t).1.1 x = ((A t).1.1 x, (B t).1.1 x)) ∧
      ∀ t x, (Z t).1.2 x = ((A t).1.2 x).prod ((B t).1.2 x) := by
  let v (t : P) : C(Torus2, X × Y) := (A t).1.1.prodMk (B t).1.1
  let L := ContinuousLinearMap.prodL (𝕜 := ℝ) (S := ℝ) (E := Fin 2 → ℝ) (F := X) (G := Y)
  let d (t : P) : C(Torus2, (Fin 2 → ℝ) →L[ℝ] (X × Y)) :=
    ⟨fun x => ((A t).1.2 x).prod ((B t).1.2 x),
      L.continuous.comp ((A t).1.2.continuous.prodMk (B t).1.2.continuous)⟩
  let z (t : P) : torusC1Submodule (X × Y) :=
    ⟨(v t, d t), fun y => ((A t).2 y).prodMk ((B t).2 y)⟩
  have hvA : Continuous (fun p : P × Torus2 => (A p.1).1.1 p.2) :=
    ((continuous_fst.comp (continuous_subtype_val.comp A.continuous)).comp continuous_fst).eval
      continuous_snd
  have hvB : Continuous (fun p : P × Torus2 => (B p.1).1.1 p.2) :=
    ((continuous_fst.comp (continuous_subtype_val.comp B.continuous)).comp continuous_fst).eval
      continuous_snd
  have hdA : Continuous (fun p : P × Torus2 => (A p.1).1.2 p.2) :=
    ((continuous_snd.comp (continuous_subtype_val.comp A.continuous)).comp continuous_fst).eval
      continuous_snd
  have hdB : Continuous (fun p : P × Torus2 => (B p.1).1.2 p.2) :=
    ((continuous_snd.comp (continuous_subtype_val.comp B.continuous)).comp continuous_fst).eval
      continuous_snd
  have hz : Continuous z := by
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    exact (ContinuousMap.continuous_of_continuous_uncurry v (hvA.prodMk hvB)).prodMk
      (ContinuousMap.continuous_of_continuous_uncurry d (L.continuous.comp (hdA.prodMk hdB)))
  exact ⟨⟨z, hz⟩, fun _ _ => rfl, fun _ _ => rfl⟩

end

section

variable {I P E : Type*} [TopologicalSpace I]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable local instance differentiatedForceGradGroup :
    NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance differentiatedForceGradSpace :
    NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

local notation "Jet" => (E × ((Fin 2 → ℝ) →L[ℝ] E))
local notation "Point" => (P × Jet)

noncomputable local instance differentiatedForceJetGroup : NormedAddCommGroup Jet :=
  inferInstance

noncomputable local instance differentiatedForceJetSpace : NormedSpace ℝ Jet :=
  inferInstance

noncomputable local instance differentiatedForcePointGroup : NormedAddCommGroup Point :=
  inferInstance

noncomputable local instance differentiatedForcePointSpace : NormedSpace ℝ Point :=
  inferInstance

noncomputable local instance differentiatedForceBackgroundGroup :
    NormedAddCommGroup (Point × P) :=
  inferInstance

noncomputable local instance differentiatedForceBackgroundSpace :
    NormedSpace ℝ (Point × P) :=
  inferInstance

private theorem exists_chartStateJetPath
    (Bg : C(I, torusC1Submodule P))
    (J : C(I, torusC1Submodule E)) (W : Fin 2 → C(I, torusC1Submodule E))
    (hW : ∀ i t, (W i t).1.1 = torusFirstJetPartialCLM i (J t)) :
    ∃ Z : C(I, torusC1Submodule Point),
      (∀ t x, (Z t).1.1 x = ((Bg t).1.1 x, (J t).1.1 x, (J t).1.2 x)) ∧
      ∀ (i : Fin 2) t x, (Z t).1.2 x (Pi.single i 1) =
        (torusFirstJetPartialCLM i (Bg t) x, (W i t).1.1 x, (W i t).1.2 x) := by
  obtain ⟨D, hD, hDPart⟩ := exists_torusGradientFirstJetPath J W hW
  obtain ⟨Jd, hJd, hJdD⟩ := exists_torusPairJetPath J D
  obtain ⟨Z, hZ, hZD⟩ := exists_torusPairJetPath Bg Jd
  refine ⟨Z, fun t x => ?_, fun i t x => ?_⟩
  · rw [hZ, hJd, hD]
  · rw [hZD, hJdD]
    simp only [ContinuousLinearMap.prod_apply, hDPart, hW,
      torusFirstJetPartialCLM_apply, torusPartial_eq_torusC1Submodule_snd]

private theorem chartDifferentiatedPointwiseSmooth {Ψ : Point → E} {U : Set Point}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ 2 Ψ U) :
    ContDiffOn ℝ 1 (fun q : (Point × P) × Jet => fderiv ℝ Ψ q.1.1 (q.1.2, q.2))
      {q | q.1.1 ∈ U} := by
  have hProj : ContDiff ℝ 1 (fun q : (Point × P) × Jet => q.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hArg : ContDiff ℝ 1 (fun q : (Point × P) × Jet => (q.1.2, q.2)) :=
    (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  have h' : ContDiffOn ℝ 1 (fderiv ℝ Ψ) U := hΨ.fderiv_of_isOpen hU (by norm_num)
  exact (h'.comp hProj.contDiffOn (fun _ h => h)).clm_apply hArg.contDiffOn

/-- The once-differentiated force is again a smooth first-jet nonlinearity.
Its background consists of the original pointwise state and the
coordinate derivative of the original background. -/
theorem exists_differentiatedTorusJetForcing_withBackground
    {Ψ : Point → E} {U : Set Point} (hU : IsOpen U) (hΨ : ContDiffOn ℝ 2 Ψ U)
    (Bg : C(I, torusC1Submodule P)) (BgPart : Fin 2 → C(I, torusC1Submodule P))
    (hBgPart : ∀ i t, (BgPart i t).1.1 = torusFirstJetPartialCLM i (Bg t))
    (J : C(I, torusC1Submodule E)) (W : Fin 2 → C(I, torusC1Submodule E))
    (hW : ∀ i t, (W i t).1.1 = torusFirstJetPartialCLM i (J t))
    (hin : ∀ t x, ((Bg t).1.1 x, (J t).1.1 x, (J t).1.2 x) ∈ U) :
    ∃ F : C(I, torusC1Submodule E), ∃ Dbg : Fin 2 → C(I, torusC1Submodule (Point × P)),
      let Ω : Set ((Point × P) × Jet) := {q | q.1.1 ∈ U}
      let Φ (q : (Point × P) × Jet) := fderiv ℝ Ψ q.1.1 (q.1.2, q.2)
      IsOpen Ω ∧ ContDiffOn ℝ 1 Φ Ω ∧
        (∀ t x, (F t).1.1 x = Ψ ((Bg t).1.1 x, (J t).1.1 x, (J t).1.2 x)) ∧
        (∀ i t x, ((Dbg i t).1.1 x, (W i t).1.1 x, (W i t).1.2 x) ∈ Ω) ∧
        (∀ i t x, torusFirstJetPartialCLM i (F t) x =
          Φ ((Dbg i t).1.1 x, (W i t).1.1 x, (W i t).1.2 x)) ∧
        ∀ i t x, (Dbg i t).1.1 x =
          (((Bg t).1.1 x, (J t).1.1 x, (J t).1.2 x), (BgPart i t).1.1 x) := by
  obtain ⟨Z, hv, hZD⟩ := exists_chartStateJetPath Bg J W hW
  have hZin (t : I) (x : Torus2) : (Z t).1.1 x ∈ U := by rw [hv]; exact hin t x
  obtain ⟨F, hF, hFD⟩ := exists_composedTorusJet_of_contDiffOn_open hU
    (hΨ.of_le (by norm_num)) Z hZin
  have hBg' (i : Fin 2) := exists_torusPairJetPath Z (BgPart i)
  choose Dbg hDbg _ using hBg'
  let Ω : Set ((Point × P) × Jet) := {q | q.1.1 ∈ U}
  let Φ (q : (Point × P) × Jet) := fderiv ℝ Ψ q.1.1 (q.1.2, q.2)
  have hProj : Continuous (fun q : (Point × P) × Jet => q.1.1) :=
    continuous_fst.comp continuous_fst
  refine ⟨F, Dbg, hU.preimage hProj, chartDifferentiatedPointwiseSmooth hU hΨ,
    fun t x => (hF t x).trans (congrArg Ψ (hv t x)), ?_, ?_, ?_⟩
  · intro i t x
    change ((Dbg i t).1.1 x).1 ∈ U
    rw [hDbg]
    exact hZin t x
  · intro i t x
    have hArg : (Z t).1.2 x (Pi.single i 1) =
        ((BgPart i t).1.1 x, (W i t).1.1 x, (W i t).1.2 x) := by
      rw [hZD, hBgPart]
    have hBase : ((Dbg i t).1.1 x).1 = (Z t).1.1 x := by rw [hDbg]
    have hBgDir : ((Dbg i t).1.1 x).2 = (BgPart i t).1.1 x := by rw [hDbg]
    rw [torusFirstJetPartialCLM_apply, torusPartial_eq_torusC1Submodule_snd, hFD,
      ContinuousLinearMap.comp_apply, hArg]
    change fderiv ℝ Ψ ((Z t).1.1 x) ((BgPart i t).1.1 x, (W i t).1.1 x, (W i t).1.2 x) =
      fderiv ℝ Ψ ((Dbg i t).1.1 x).1 (((Dbg i t).1.1 x).2, (W i t).1.1 x, (W i t).1.2 x)
    rw [hBase, hBgDir]
  · intro i t x
    rw [hDbg, hv]

/-- The once-differentiated force is again a smooth first-jet nonlinearity.
Its background consists of the original pointwise state and the
coordinate derivative of the original background. -/
theorem exists_differentiatedTorusJetForcing
    {Ψ : Point → E} {U : Set Point} (hU : IsOpen U) (hΨ : ContDiffOn ℝ 2 Ψ U)
    (Bg : C(I, torusC1Submodule P)) (BgPart : Fin 2 → C(I, torusC1Submodule P))
    (hBgPart : ∀ i t, (BgPart i t).1.1 = torusFirstJetPartialCLM i (Bg t))
    (J : C(I, torusC1Submodule E)) (W : Fin 2 → C(I, torusC1Submodule E))
    (hW : ∀ i t, (W i t).1.1 = torusFirstJetPartialCLM i (J t))
    (hin : ∀ t x, ((Bg t).1.1 x, (J t).1.1 x, (J t).1.2 x) ∈ U) :
    ∃ F : C(I, torusC1Submodule E), ∃ Dbg : Fin 2 → C(I, torusC1Submodule (Point × P)),
      let Ω : Set ((Point × P) × Jet) := {q | q.1.1 ∈ U}
      let Φ (q : (Point × P) × Jet) := fderiv ℝ Ψ q.1.1 (q.1.2, q.2)
      IsOpen Ω ∧ ContDiffOn ℝ 1 Φ Ω ∧
        (∀ t x, (F t).1.1 x = Ψ ((Bg t).1.1 x, (J t).1.1 x, (J t).1.2 x)) ∧
        (∀ i t x, ((Dbg i t).1.1 x, (W i t).1.1 x, (W i t).1.2 x) ∈ Ω) ∧
        ∀ i t x, torusFirstJetPartialCLM i (F t) x =
          Φ ((Dbg i t).1.1 x, (W i t).1.1 x, (W i t).1.2 x) := by
  obtain ⟨F, Dbg, hΩ, hΦ, hF, hDmem, hDF, -⟩ :=
    exists_differentiatedTorusJetForcing_withBackground hU hΨ Bg BgPart hBgPart J W hW hin
  exact ⟨F, Dbg, hΩ, hΦ, hF, hDmem, hDF⟩

end

end YangMillsGlobal
