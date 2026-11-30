/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundPositiveRegularity
public import YangMillsGlobal.YMFlow.RoughBackgroundWeightedForce

import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeKernel
import YangMillsGlobal.Heat.PositiveTimeEvolution
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! # Continuous spatial first jets of the actual nonlinear force -/

public section

open Set
open scoped ContDiff

namespace YangMillsGlobal

section ContinuousGraphComposition

variable {P X Y Z : Type*} [TopologicalSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem continuousGraphValues (U : C(P, torusC1Submodule X)) :
    Continuous (fun p : P × Torus2 => (U p.1).1.1 p.2) :=
  ((continuous_fst.comp continuous_subtype_val).comp (U.continuous.comp continuous_fst)).eval
    continuous_snd

private theorem continuousGraphDerivatives (U : C(P, torusC1Submodule X)) :
    Continuous (fun p : P × Torus2 => (U p.1).1.2 p.2) :=
  ((continuous_snd.comp continuous_subtype_val).comp (U.continuous.comp continuous_fst)).eval
    continuous_snd

private noncomputable def pairGraphPath (U : C(P, torusC1Submodule X))
    (V : C(P, torusC1Submodule Y)) : C(P, torusC1Submodule (X × Y)) := by
  let f (t : P) : C(Torus2, X × Y) := (U t).1.1.prodMk (V t).1.1
  let L := ContinuousLinearMap.prodL (𝕜 := ℝ) (S := ℝ) (E := Fin 2 → ℝ) (F := X) (G := Y)
  let d (t : P) : C(Torus2, (Fin 2 → ℝ) →L[ℝ] (X × Y)) :=
    ⟨fun x => ((U t).1.2 x).prod ((V t).1.2 x),
      L.continuous.comp ((U t).1.2.continuous.prodMk (V t).1.2.continuous)⟩
  refine ⟨fun t => ⟨(f t, d t), fun y => ((U t).2 y).prodMk ((V t).2 y)⟩, ?_⟩
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  exact (ContinuousMap.continuous_of_continuous_uncurry f
    ((continuousGraphValues U).prodMk (continuousGraphValues V))).prodMk
    (ContinuousMap.continuous_of_continuous_uncurry d (L.continuous.comp
      ((continuousGraphDerivatives U).prodMk (continuousGraphDerivatives V))))

private theorem exists_composedGraphPath (F : X → Z) (hF : ContDiff ℝ 1 F)
    (U : C(P, torusC1Submodule X)) :
    ∃ W : C(P, torusC1Submodule Z), ∀ t x, (W t).1.1 x = F ((U t).1.1 x) := by
  let f (t : P) : C(Torus2, Z) := ⟨fun x => F ((U t).1.1 x),
    hF.continuous.comp (U t).1.1.continuous⟩
  have hDF : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  let d (t : P) : C(Torus2, (Fin 2 → ℝ) →L[ℝ] Z) :=
    ⟨fun x => (fderiv ℝ F ((U t).1.1 x)).comp ((U t).1.2 x),
      (hDF.comp (U t).1.1.continuous).clm_comp (U t).1.2.continuous⟩
  refine ⟨⟨fun t => ⟨(f t, d t), ?_⟩, ?_⟩, fun _ _ => rfl⟩
  · intro y
    exact ((hF.differentiable (by simp)) ((U t).1.1 (torusProj y))).hasFDerivAt.comp y ((U t).2 y)
  · apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    exact (ContinuousMap.continuous_of_continuous_uncurry f
      (hF.continuous.comp (continuousGraphValues U))).prodMk
      (ContinuousMap.continuous_of_continuous_uncurry d
        ((hDF.comp (continuousGraphValues U)).clm_comp (continuousGraphDerivatives U)))

end ContinuousGraphComposition

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private abbrev BackgroundForceJetInput (𝔤 : Type*) [NormedAddCommGroup 𝔤]
    [InnerProductSpace ℝ 𝔤] :=
  OneFormVal 𝔤 × (OneFormVal 𝔤 × (OneFormVal 𝔤 × OneFormVal 𝔤))

private def backgroundForceJetValue (S : YMHSetting n 𝔤 V)
    (p : BackgroundForceJetInput 𝔤) : OneFormVal 𝔤 :=
  let U := p.2.1
  let D (j i : Fin 2) := (if j = 0 then p.2.2.1 i else p.2.2.2 i) +
    S.bracket (p.1 j) (U i)
  WithLp.toLp 2 fun i => ∑ j, ((2 : ℝ) • S.bracket (U j) (D j i) -
    S.bracket (U j) (D i j) + S.bracket (U j) (S.bracket (U j) (U i)))

private theorem contDiff_backgroundForceJetValue (S : YMHSetting n 𝔤 V) :
    ContDiff ℝ 1 (backgroundForceJetValue S) := by
  let pr (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  let U (i : Fin 2) (p : BackgroundForceJetInput 𝔤) := p.2.1 i
  let D (j i : Fin 2) (p : BackgroundForceJetInput 𝔤) :=
    (if j = 0 then p.2.2.1 i else p.2.2.2 i) + S.bracket (p.1 j) (U i p)
  have hU (i : Fin 2) : ContDiff ℝ 1 (U i) :=
    (pr i).contDiff.comp (contDiff_fst.comp contDiff_snd)
  have hBr {f g : BackgroundForceJetInput 𝔤 → 𝔤}
      (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
      ContDiff ℝ 1 (fun p => S.bracket (f p) (g p)) :=
    (S.bracket.toContinuousBilinearMap.contDiff.comp hf).clm_apply hg
  have hD (j i : Fin 2) : ContDiff ℝ 1 (D j i) := by
    apply ContDiff.add _ (hBr ((pr j).contDiff.comp contDiff_fst) (hU i))
    change ContDiff ℝ 1 (fun p : BackgroundForceJetInput 𝔤 =>
      if j = 0 then p.2.2.1 i else p.2.2.2 i)
    by_cases hj : j = 0
    · simp only [ite_eq_left hj]
      exact (pr i).contDiff.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
    · simp only [ite_eq_right hj]
      exact (pr i).contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  apply contDiff_piLp'
  intro i
  change ContDiff ℝ 1 (fun p => ∑ j : Fin 2, ((2 : ℝ) • S.bracket (U j p) (D j i p) -
    S.bracket (U j p) (D i j p) + S.bracket (U j p) (S.bracket (U j p) (U i p))))
  exact ContDiff.sum fun j _ => (((hBr (hU j) (hD j i)).const_smul (2 : ℝ)).sub
    (hBr (hU j) (hD i j))).add (hBr (hU j) (hBr (hU j) (hU i)))

omit [FiniteDimensional ℝ 𝔤] in
private theorem torusPartial_backgroundComponent (f : torusC1Submodule (OneFormVal 𝔤))
    (j i : Fin 2) (x : Torus2) :
    torusPartial j (fun y => f.1.1 y i) x = torusFirstJetPartialCLM j f x i := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have h := L.hasFDerivAt.comp y (f.2 y)
  change HasFDerivAt ((fun z => f.1.1 z i) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, h.fderiv, torusFirstJetPartialCLM_apply,
    torusPartial_eq_torusC1Submodule_snd]
  rfl

/-- A continuous first-jet path for the actual force uses continuous first
jets of the background, the perturbation and its two ordinary partials. -/
theorem exists_backgroundDeturckForceGraph {P : Type*} [TopologicalSpace P]
    (S : YMHSetting n 𝔤 V) (B U : C(P, torusC1Submodule (OneFormVal 𝔤)))
    (W : Fin 2 → C(P, torusC1Submodule (OneFormVal 𝔤)))
    (hW : ∀ j t, (W j t).1.1 = torusFirstJetPartialCLM j (U t)) :
    ∃ G : C(P, torusC1Submodule (OneFormVal 𝔤)), ∀ t x, (G t).1.1 x =
      backgroundDeturckForce S (B t).1.1 (U t).1.1 x := by
  let J := pairGraphPath B (pairGraphPath U (pairGraphPath (W 0) (W 1)))
  obtain ⟨G, hG⟩ := exists_composedGraphPath (backgroundForceJetValue S)
    (contDiff_backgroundForceJetValue S) J
  refine ⟨G, fun t x => ?_⟩
  rw [hG]
  change backgroundForceJetValue S ((B t).1.1 x, (U t).1.1 x, (W 0 t).1.1 x, (W 1 t).1.1 x) = _
  have hD (j i : Fin 2) : (if j = 0 then (W 0 t).1.1 x i else (W 1 t).1.1 x i) +
      S.bracket ((B t).1.1 x j) ((U t).1.1 x i) =
      covD S.bracket (B t).1.1 j (fun y => (U t).1.1 y i) x := by
    rw [covD, torusPartial_backgroundComponent, hW 0, hW 1]
    fin_cases j <;> rfl
  simp only [backgroundForceJetValue, backgroundDeturckForce, hD]

private theorem norm_torusJetValue_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : torusC1Submodule F) (x : Torus2) : ‖J.1.1 x‖ ≤ ‖J‖ :=
  (J.1.1.norm_coe_le_norm x).trans (le_max_left _ _)

private theorem norm_covD_backgroundJet_le (S : YMHSetting n 𝔤 V)
    (B : Torus2 → OneFormVal 𝔤) (J : torusC1Submodule (OneFormVal 𝔤))
    (j i : Fin 2) (x : Torus2) :
    ‖covD S.bracket B j (fun y => J.1.1 y i) x‖ ≤
      (1 + ‖S.bracket.toContinuousBilinearMap‖ * ‖B x‖) * ‖J‖ := by
  rw [covD, torusPartial_backgroundComponent, torusFirstJetPartialCLM_apply,
    torusPartial_eq_torusC1Submodule_snd]
  let e : Fin 2 → ℝ := Pi.single j 1
  have he : ‖e‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    by_cases hk : k = j <;> simp [e, hk]
  have hd : ‖J.1.2 x e i‖ ≤ ‖J‖ := calc
    _ ≤ ‖J.1.2 x e‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖J.1.2 x‖ * ‖e‖ := (J.1.2 x).le_opNorm e
    _ ≤ ‖J.1.2 x‖ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he (norm_nonneg (J.1.2 x))
    _ ≤ ‖J‖ := (J.1.2.norm_coe_le_norm x).trans (le_max_right _ _)
  have hBr : ‖S.bracket (B x j) (J.1.1 x i)‖ ≤
      (‖S.bracket.toContinuousBilinearMap‖ * ‖B x‖) * ‖J‖ :=
    (S.bracket.toContinuousBilinearMap.le_opNorm₂ (B x j) (J.1.1 x i)).trans <|
      mul_le_mul (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (B x) j)
        (ContinuousLinearMap.opNorm_nonneg _))
        ((PiLp.norm_apply_le (J.1.1 x) i).trans (norm_torusJetValue_le J x))
        (norm_nonneg _) (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (norm_nonneg _))
  refine (norm_add_le _ _).trans ((add_le_add hd hBr).trans ?_)
  rw [add_mul, one_mul]

/-- Graph-norm approximation controls each actual covariant spatial
derivative without assuming the approximating force solves an equation. -/
theorem norm_covD_sub_backgroundJet_le (S : YMHSetting n 𝔤 V)
    (B : Torus2 → OneFormVal 𝔤) (J K : torusC1Submodule (OneFormVal 𝔤))
    (j i : Fin 2) (x : Torus2) :
    ‖covD S.bracket B j (fun y => J.1.1 y i) x -
      covD S.bracket B j (fun y => K.1.1 y i) x‖ ≤
      (1 + ‖S.bracket.toContinuousBilinearMap‖ * ‖B x‖) * ‖J - K‖ := by
  have hJ : ContDiff ℝ 1 ((fun y => J.1.1 y i) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp (contDiff_torusC1Value J)
  have hK : ContDiff ℝ 1 ((fun y => K.1.1 y i) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp (contDiff_torusC1Value K)
  rw [← Pi.sub_apply, ← covD_sub_of_contDiff S.bracket B hJ hK j]
  have heq : (fun y => J.1.1 y i - K.1.1 y i) = fun y => (J - K).1.1 y i := by
    funext y
    rfl
  rw [show (fun y => J.1.1 y i) - (fun y => K.1.1 y i) = _ from heq]
  exact norm_covD_backgroundJet_le S B (J - K) j i x

/-- The two force sup-norm paths used by N₂ are continuous when the actual
force is continuous in the periodic first-jet graph. No second time
derivatives of the perturbation are required. -/
theorem continuous_backgroundDeturckForceNorm_of_graph {P : Type*} [TopologicalSpace P]
    (S : YMHSetting n 𝔤 V) (B : C(P, C(Torus2, OneFormVal 𝔤)))
    (u : P → Torus2 → OneFormVal 𝔤) (G : C(P, torusC1Submodule (OneFormVal 𝔤)))
    (hG : ∀ t x, (G t).1.1 x = backgroundDeturckForce S (B t) (u t) x) :
    Continuous (fun t : P => ⨆ x : Torus2, ‖backgroundDeturckForce S (B t) (u t) x‖) ∧
      Continuous (fun t : P => ⨆ x : Torus2, ‖backgroundDeturckForceGradient S (B t) (u t) x‖) := by
  let g (t : P) := (G t).1.1
  have hg : Continuous g := (continuous_fst.comp continuous_subtype_val).comp G.continuous
  have hEq (t : P) : (g t : Torus2 → OneFormVal 𝔤) = backgroundDeturckForce S (B t) (u t) :=
    funext (hG t)
  refine ⟨hg.norm.congr ?_, ?_⟩
  · intro t
    rw [(g t).norm_eq_iSup_norm, hEq t]
  let w (p : P × Torus2) : OneFormVal (OneFormVal 𝔤) :=
    WithLp.toLp 2 fun j => covDOneForm S.bracket (B p.1) j (g p.1) p.2
  have hC : Continuous w := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro j
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    let E : OneFormVal 𝔤 →L[ℝ] 𝔤 := PiLp.proj 2 (fun _ : Fin 2 => 𝔤) i
    let F : OneFormVal 𝔤 →L[ℝ] 𝔤 := PiLp.proj 2 (fun _ : Fin 2 => 𝔤) j
    have hU : Continuous (fun p : P × Torus2 => (g p.1) p.2) :=
      (hg.comp continuous_fst).eval continuous_snd
    have hB : Continuous (fun p : P × Torus2 => (B p.1) p.2) :=
      (B.continuous.comp continuous_fst).eval continuous_snd
    have hP : Continuous (fun p : P × Torus2 => torusFirstJetPartialCLM j (G p.1) p.2) :=
      ((torusFirstJetPartialCLM j).continuous.comp (G.continuous.comp continuous_fst)).eval
        continuous_snd
    change Continuous (fun p : P × Torus2 => covD S.bracket (B p.1) j (fun y => (g p.1) y i) p.2)
    apply ((E.continuous.comp hP).add
      ((S.bracket.toContinuousBilinearMap.continuous.comp (F.continuous.comp hB)).clm_apply
        (E.continuous.comp hU))).congr
    intro p
    change torusFirstJetPartialCLM j (G p.1) p.2 i +
      S.bracket (B p.1 p.2 j) ((G p.1).1.1 p.2 i) =
      torusPartial j (fun y => (G p.1).1.1 y i) p.2 +
        S.bracket (B p.1 p.2 j) ((G p.1).1.1 p.2 i)
    rw [torusPartial_backgroundComponent]
  let K := (⟨w, hC⟩ : C(P × Torus2, OneFormVal (OneFormVal 𝔤))).curry
  apply K.continuous.norm.congr
  intro t
  rw [(K t).norm_eq_iSup_norm]
  apply congrArg iSup
  funext x
  change ‖w (t, x)‖ = _
  rw [show w (t, x) = backgroundDeturckForceGradient S (B t) (u t) x by
    simp only [w, backgroundDeturckForceGradient, hEq]]

/-- The constructed rough mild path has a continuous periodic first-jet
lift of its actual nonlinear force at all positive times. This also gives
continuity of the two force norm paths that occur in N₂. -/
theorem exists_roughMildBackgroundForceGraph_positive (S : YMHSetting n 𝔤 V)
    {κ m T T₀ : ℝ} (hκ : 0 < κ) (hT : 0 < T) (hTT : T ≤ T₀) (hT₁ : T ≤ 1) (hm : m < 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T₀) B)
    {u₀ : TestDual (OneFormVal 𝔤)} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (f : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)))
    (J : Icc (0 : ℝ) T → torusC1Submodule (OneFormVal 𝔤))
    (hJc : Continuous (fun t : Ioc (0 : ℝ) T => J ⟨t, t.property.1.le, t.property.2⟩))
    (hJ : ∀ (t : Ioc (0 : ℝ) T) (x : Torus2),
      (J ⟨t, t.property.1.le, t.property.2⟩).1.1 x =
        heatFlow t u₀ x + (roughFlatJetDuhamel hT.le m f t).1.1 x)
    (hF : ∀ s ∈ Ioc 0 T, ∀ x, roughHeatUnweight hT.le m f s x =
      backgroundFlatForcing S (B s) (J (projIcc 0 T hT.le s)).1.1 x) :
    let u (s : ℝ) := (J (projIcc 0 T hT.le s)).1.1
    ∃ G : C(Ioc 0 T, torusC1Submodule (OneFormVal 𝔤)),
      (∀ (t : Ioc (0 : ℝ) T) (x : Torus2),
        (G t).1.1 x = backgroundDeturckForce S (B t) (u t) x) ∧
      ∀ i : Fin 2, Continuous (fun t : Ioc (0 : ℝ) T =>
        backgroundDeturckForceSpatialNorm S B (fun s => u s) i t) := by
  let E := OneFormVal 𝔤
  let I := Ioc (0 : ℝ) T
  let j (s : ℝ) := J (projIcc 0 T hT.le s)
  let u (s : ℝ) := (j s).1.1
  obtain ⟨A, Q, hA, hQ, hAQ⟩ :=
    exists_backgroundDriftPotentialFirstJets S hT.le (hT.trans_le hTT) hTT hB J hJc
  have hDrift (s : ℝ) (hs : s ∈ Ioc 0 T) :
      roughHeatUnweight hT.le m f s =
        (∑ k, torusFieldApply (A k s).1.1 (torusFirstJetPartialCLM k (j s))) + (Q s).1.1 := by
    apply ContinuousMap.ext
    intro x
    rw [hF s hs x, backgroundFlatForcing_eq_drift_add_potential, ContinuousMap.add_apply,
      ContinuousMap.sum_apply, (hAQ s hs x).2]
    apply congrArg (fun y : E => y + backgroundPotentialField S (B s) (u s) x)
    apply Finset.sum_congr rfl
    intro k _
    change backgroundDriftField S (B s) (u s) k x (torusPartial k (u s) x) =
      (A k s).1.1 x (torusFirstJetPartialCLM k (j s) x)
    rw [(hAQ s hs x).1 k, torusFirstJetPartialCLM_apply]
  obtain ⟨W, hW⟩ :=
    exists_roughMildFirstJetPartials_positive hκ hT.le hT₁ hm hu₀ f J hJc hJ A Q hA hQ hDrift
  let ι : C(I, Icc (0 : ℝ) T) := ⟨fun s => ⟨s, s.property.1.le, s.property.2⟩,
    continuous_subtype_val.subtype_mk _⟩
  let U : C(I, torusC1Submodule E) := ⟨fun s => j s, hJc.congr fun s =>
    congrArg J ((projIcc_of_mem hT.le (Ioc_subset_Icc_self s.property)).symm)⟩
  have hB₁ : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 T ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono (Set.prod_mono (Icc_subset_Icc_right hTT) Subset.rfl)
  let B₁ := (torusC1SlabOfContDiffOn hT hB₁).comp ι
  have hBV (s : I) : ((B₁ s).1.1 : Torus2 → E) = B s :=
    funext (torusC1SlabOfContDiffOn_apply hT hB₁ (ι s))
  have hUV (s : I) : (U s).1.1 = u s := rfl
  obtain ⟨G, hG⟩ := exists_backgroundDeturckForceGraph S B₁ U W hW
  have hForce (s : I) (x : Torus2) : (G s).1.1 x = backgroundDeturckForce S (B s) (u s) x := by
    simpa only [hBV, hUV] using hG s x
  refine ⟨G, hForce, fun i => ?_⟩
  let B' : C(I, C(Torus2, E)) := ⟨fun s => (B₁ s).1.1,
    (continuous_fst.comp continuous_subtype_val).comp B₁.continuous⟩
  have hB'V (s : I) : (B' s : Torus2 → E) = B s := by
    change ((B₁ s).1.1 : Torus2 → E) = B s
    exact hBV s
  have h := continuous_backgroundDeturckForceNorm_of_graph S B' (fun s => u s) G
    (fun s x => by rw [hB'V s]; exact hForce s x)
  by_cases hi : i = 0
  · apply h.1.congr
    intro s
    change (⨆ x : Torus2, ‖backgroundDeturckForce S (B' s) (u s) x‖) =
      backgroundDeturckForceSpatialNorm S B (fun r => u r) i s
    rw [hB'V s, backgroundDeturckForceSpatialNorm, ite_eq_left hi]
  · apply h.2.congr
    intro s
    change (⨆ x : Torus2, ‖backgroundDeturckForceGradient S (B' s) (u s) x‖) =
      backgroundDeturckForceSpatialNorm S B (fun r => u r) i s
    rw [hB'V s, backgroundDeturckForceSpatialNorm, ite_eq_right hi]

end YangMillsGlobal

end
