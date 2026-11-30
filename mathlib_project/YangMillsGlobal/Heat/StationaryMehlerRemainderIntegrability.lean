/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerRemainderRepresentation

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import YangMillsGlobal.Heat.ActualRayCurvatureNorm
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.StationaryMehlerTerminalTrace

/-! # Time integrability of the localized Mehler forcing pairing

The residual is continuous and supported by the original cutoff. For times
bounded away from zero, the spatial mass of the phased kernel controls its
pairing uniformly up to the terminal time. -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal

private theorem contDiffOn_planePartialV_uncurry
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {u : ℝ → (Fin 2 → ℝ) → F} {m : ℕ∞ω}
    (hu : ContDiffOn ℝ (m + 1) (Function.uncurry u) (Ioo a b ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ m (fun p : ℝ × (Fin 2 → ℝ) => planePartialV j (u p.1) p.2)
      (Ioo a b ×ˢ univ) := by
  have ho : IsOpen (Ioo a b ×ˢ (univ : Set (Fin 2 → ℝ))) := isOpen_Ioo.prod isOpen_univ
  have hF := (hu.fderiv_of_isOpen ho le_rfl).clm_apply
    (contDiffOn_const (c := ((0 : ℝ), (Pi.single j 1 : Fin 2 → ℝ))))
  refine hF.congr ?_
  intro p hp
  have hd := (hu.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
  have hs := hd.hasFDerivAt.comp p.2
    ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
  change HasFDerivAt (u p.1) _ p.2 at hs
  rw [planePartialV_eq_fderiv hs.differentiableAt j, hs.fderiv]
  rfl

private theorem continuousOn_stationaryPhasedOpV_uncurry
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (X : E →ₗ[ℝ] E) {a b : ℝ} {u : ℝ → (Fin 2 → ℝ) → OneFormVal E}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Ioo a b ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => stationaryPhasedOpV X (u p.1) p.2)
      (Ioo a b ×ˢ univ) := by
  have hP (j : Fin 2) : ContDiffOn ℝ 1
      (fun p : ℝ × (Fin 2 → ℝ) => planePartialV j (u p.1) p.2) (Ioo a b ×ˢ univ) :=
    contDiffOn_planePartialV_uncurry (m := 1) (by simpa only [one_add_one_eq_two] using hu) j
  have hPP (j : Fin 2) : ContinuousOn
      (fun p : ℝ × (Fin 2 → ℝ) => planePartialV j (planePartialV j (u p.1)) p.2)
      (Ioo a b ×ˢ univ) := by
    have hFirst : ContDiffOn ℝ ((0 : ℕ∞ω) + 1)
        (Function.uncurry fun t z => planePartialV j (u t) z) (Ioo a b ×ˢ univ) := by
      rw [zero_add]
      change ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => planePartialV j (u p.1) p.2)
        (Ioo a b ×ˢ univ)
      exact hP j
    exact (contDiffOn_planePartialV_uncurry hFirst j).continuousOn
  have hLap : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => planeLapV (u p.1) p.2)
      (Ioo a b ×ˢ univ) := by
    unfold planeLapV
    exact continuousOn_finsetSum _ fun j _ => hPP j
  have hAng : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => planeAngularV (u p.1) p.2)
      (Ioo a b ×ˢ univ) := by
    have hcoord (i : Fin 2) : Continuous (fun p : ℝ × (Fin 2 → ℝ) => p.2 i) :=
      (continuous_apply i).comp continuous_snd
    refine (((hcoord 1).neg.continuousOn.smul (hP 0).continuousOn).add
      ((hcoord 0).continuousOn.smul (hP 1).continuousOn)).congr ?_
    intro p hp
    have hs : ContDiff ℝ 2 (u p.1) :=
      hu.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun z => ⟨hp.1, mem_univ z⟩)
    exact planeAngularV_eq_partials ((hs.differentiable (by norm_num)) p.2)
  have hRot : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => rotBlock X (u p.1 p.2))
      (Ioo a b ×ˢ univ) := by
    simpa only [Function.comp_def, Function.uncurry, rotBlockLin_apply] using
      (rotBlockLin X).continuous_of_finiteDimensional.comp_continuousOn hu.continuousOn
  have hSquare : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => diagBlock (X ∘ₗ X) (u p.1 p.2))
      (Ioo a b ×ˢ univ) := by
    simpa only [Function.comp_def, Function.uncurry, diagBlockCLM_apply] using
      (diagBlockCLM (X ∘ₗ X)).continuous.comp_continuousOn hu.continuousOn
  have hDiag : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      diagBlock X (planeAngularV (u p.1) p.2)) (Ioo a b ×ˢ univ) := by
    simpa only [Function.comp_def, diagBlockCLM_apply] using
      (diagBlockCLM X).continuous.comp_continuousOn hAng
  unfold stationaryPhasedOpV
  exact ((hLap.add ((continuous_const (y := (2 : ℝ))).continuousOn.smul hRot)).add
    (((continuous_planeSq.comp continuous_snd).div_const 4).continuousOn.smul hSquare)).add hDiag

private theorem tsupport_planePartialV_subset
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin 2 → ℝ) → F} (hf : Differentiable ℝ f) (j : Fin 2) :
    tsupport (planePartialV j f) ⊆ tsupport f := by
  rw [show planePartialV j f = fun z => fderiv ℝ f z (Pi.single j 1) from
    funext fun z => planePartialV_eq_fderiv (hf z) j]
  exact tsupport_fderiv_apply_subset ℝ (Pi.single j 1)

private theorem stationaryPhasedOpV_eq_zero_of_notMem_tsupport
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (X : E →ₗ[ℝ] E) {f : (Fin 2 → ℝ) → OneFormVal E} (hf : ContDiff ℝ 2 f)
    {z : Fin 2 → ℝ} (hz : z ∉ tsupport f) : stationaryPhasedOpV X f z = 0 := by
  have hD := hf.differentiable (by norm_num)
  have hP (j : Fin 2) : planePartialV j f z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (tsupport_planePartialV_subset hD j h))
  have hPP (j : Fin 2) : planePartialV j (planePartialV j f) z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (tsupport_planePartialV_subset hD j
      (tsupport_planePartialV_subset ((contDiff_planePartialV hf j).differentiable (by simp))
        j h)))
  simp only [stationaryPhasedOpV, planeLapV, hPP, Finset.sum_const_zero,
    planeAngularV_eq_partials (hD z), hP, image_eq_zero_of_notMem_tsupport hz, smul_zero,
    zero_add, ← rotBlockLin_apply, ← diagBlockCLM_apply, map_zero]

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section SkewResidual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The time-zero residual of a skew action is the localized transport defect
plus the cutoff commutator in TeX L5714–5722. -/
theorem deriv_localizedMehlerTimeZeroRemainderSkew_sub_stationaryPhasedOpV
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (ht : t ∈ Ioo 0 T) (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (y : Fin 2 → ℝ) (e : OneFormVal E)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    (hχ : ContDiff ℝ 2 χ) (x : Fin 2 → ℝ)
    (hplateau : ∀ z ∈ tsupport χ,
      ∀ᶠ z' in 𝓝 (torusProj (y + z)), ψ (centredCellLift y z' - y) = 1) :
    let _ : CompleteSpace (OneFormVal E) := FiniteDimensional.complete ℝ (OneFormVal E)
    let D := oneFormDiagonalAction act
    let P (r : ℝ) (z : Torus2) := localizedRayTransportOperator D
      (oneFormDiagonalAction_inner_skew act hskew)
        hB.1.continuousOn ψ y r z
    let Q (z : Torus2) := Proofs.curvatureKernelTimeZeroTrace q t (torusProj y) z e
    let v (z : Fin 2 → ℝ) := (P t (torusProj (y + z))).adjoint (Q (torusProj (y + z)))
    let θ := torusProj (y + x)
    let F := curvature S (B 0) (torusProj y) 0 1
    let X := act F
    let d (z : Fin 2 → ℝ) := v z - stationaryMehlerF X (hskew F) t z e
    let u := localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ
    let G : OneFormVal E :=
      -(P t θ).adjoint ((deriv (fun r => P r θ) t - covLap (leftOperatorAct D) (B t) (P t) θ)
        (v x))
      + (2 : ℝ) • (∑ j : Fin 2, (P t θ).adjoint
        (covD (leftOperatorAct D) (B t) j (P t) θ (planePartialV j v x)))
      + (2 : ℝ) • (P t θ).adjoint (curvAct S act (B t) θ (Q θ))
      - ((2 : ℝ) • rotBlock X (v x) + (planeSq x / 4) • diagBlock (X ∘ₗ X) (v x)
        + diagBlock X (planeAngularV v x))
    deriv (fun r => u r x) t - stationaryPhasedOpV X (u t) x =
      χ x • G - ∑ j : Fin 2, (2 * planePartial j χ x) • planePartialV j d x
        - planeLap χ x • d x - planeAngularV χ x • diagBlock X (d x) := by
  intro _ D P Q v θ F X d u G
  have hDeriv : deriv (fun r => u r x) t =
      stationaryPhasedOpV X (u t) x + χ x • G
        - ∑ j : Fin 2, (2 * planePartial j χ x) • planePartialV j d x
        - planeLap χ x • d x - planeAngularV χ x • diagBlock X (d x) :=
    (cutoff_sub_stationaryMehlerF_hasDerivAt_timeZeroTransportConjugated_of_skewAction
      S act hskew ht hB hq y e hψ hρ hψρ hχ x hplateau).deriv
  rw [hDeriv]
  abel

end SkewResidual

/-- The residual used in the Duhamel formula is the localized transport defect
plus the cutoff commutator in TeX L5714–5722. -/
theorem deriv_localizedMehlerTimeZeroRemainder_sub_stationaryPhasedOpV
    (S : YMHSetting n 𝔤 V) {T t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (ht : t ∈ Ioo 0 T) (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (y : Fin 2 → ℝ) (e : OneFormVal 𝔤)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    (hχ : ContDiff ℝ 2 χ) (x : Fin 2 → ℝ)
    (hplateau : ∀ z ∈ tsupport χ,
      ∀ᶠ z' in 𝓝 (torusProj (y + z)), ψ (centredCellLift y z' - y) = 1) :
    let _ : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
    let D := oneFormDiagonalAction S.bracket
    let P (r : ℝ) (z : Torus2) := localizedRayTransportOperator D
      (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left)
        hB.1.continuousOn ψ y r z
    let Q (z : Torus2) := Proofs.curvatureKernelTimeZeroTrace q t (torusProj y) z e
    let v (z : Fin 2 → ℝ) := (P t (torusProj (y + z))).adjoint (Q (torusProj (y + z)))
    let θ := torusProj (y + x)
    let F := curvature S (B 0) (torusProj y) 0 1
    let X := S.bracket F
    let d (z : Fin 2 → ℝ) := v z - stationaryMehlerF X (S.inner_bracket_left F) t z e
    let u := localizedMehlerTimeZeroRemainder S hB q y e ψ χ
    let G : OneFormVal 𝔤 :=
      -(P t θ).adjoint ((deriv (fun r => P r θ) t - covLap (leftOperatorAct D) (B t) (P t) θ)
        (v x))
      + (2 : ℝ) • (∑ j : Fin 2, (P t θ).adjoint
        (covD (leftOperatorAct D) (B t) j (P t) θ (planePartialV j v x)))
      + (2 : ℝ) • (P t θ).adjoint (curvAct S S.bracket (B t) θ (Q θ))
      - ((2 : ℝ) • rotBlock X (v x) + (planeSq x / 4) • diagBlock (X ∘ₗ X) (v x)
        + diagBlock X (planeAngularV v x))
    deriv (fun r => u r x) t - stationaryPhasedOpV X (u t) x =
      χ x • G - ∑ j : Fin 2, (2 * planePartial j χ x) • planePartialV j d x
        - planeLap χ x • d x - planeAngularV χ x • diagBlock X (d x) := by
  exact deriv_localizedMehlerTimeZeroRemainderSkew_sub_stationaryPhasedOpV
    S S.bracket S.inner_bracket_left ht hB hq y e hψ hρ hψρ hχ x hplateau

/-- The smooth closed slab gives uniform bounds on interior time derivatives
of the connection and on all spatial curvature components. -/
theorem exists_uniform_timeDerivative_and_curvature_bounds
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) :
    ∃ A F : ℝ, 0 ≤ A ∧ 0 ≤ F ∧
      (∀ t ∈ Ioo 0 T, ∀ x j, ‖deriv (fun r => B r x) t j‖ ≤ A) ∧
      (∀ t ∈ Icc 0 T, ∀ x i j, ‖curvature S (B t) x i j‖ ≤ F) := by
  let U : Set (ℝ × (Fin 2 → ℝ)) := Icc 0 T ×ˢ univ
  let K : Set (ℝ × (Fin 2 → ℝ)) := Icc 0 T ×ˢ Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi)
  let f (q : ℝ × (Fin 2 → ℝ)) := B q.1 (torusProj q.2)
  let h (q : ℝ × (Fin 2 → ℝ)) (i j : Fin 2) := curvature S (B q.1) (torusProj q.2) i j
  have hU : UniqueDiffOn ℝ U := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKU : K ⊆ U := prod_mono Subset.rfl (subset_univ _)
  have hLift (t : ℝ) (ht : t ∈ Icc 0 T) (x : Torus2) : (t, centredCellLift 0 x) ∈ K := by
    refine ⟨ht, ?_⟩
    have hmem (i : Fin 2) :
        centredCellLift 0 x i ∈ Ico (0 - Real.pi) (0 - Real.pi + 2 * Real.pi) :=
      (AddCircle.equivIco (2 * Real.pi) (0 - Real.pi) (x i)).property
    constructor
    · intro i
      simpa only [zero_sub] using (hmem i).1
    · intro i
      change centredCellLift 0 x i ≤ Real.pi
      linarith [(hmem i).2]
  have hD : ContinuousOn (fderivWithin ℝ f U) U :=
    hB.1.continuousOn_fderivWithin hU (by simp)
  have hF : ContinuousOn h U := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (Proofs.contDiffOn_curvature_torusLift S hT (m := 1)
      (hB.1.of_le (by simp)) i j).continuousOn
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (hD.mono hKU)
  obtain ⟨F, hF⟩ := hK.exists_bound_of_continuousOn (hF.mono hKU)
  refine ⟨max A 0, max F 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro t ht x j
    let z := centredCellLift 0 x
    have hz : torusProj z = x := torusProj_centredCellLift 0 x
    have hNear : U ∈ 𝓝 (t, z) :=
      mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ z⟩)
        (prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hfd : HasFDerivAt f (fderivWithin ℝ f U (t, z)) (t, z) :=
      ((hB.1.differentiableOn (by simp)) (t, z) ⟨Ioo_subset_Icc_self ht, mem_univ z⟩)
        |>.hasFDerivWithinAt
        |>.hasFDerivAt hNear
    have hd : HasDerivAt (fun r => B r x) (fderivWithin ℝ f U (t, z) (1, 0)) t := by
      rw [← hz]
      have hline : HasDerivAt (fun r => (r, z)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
      exact hfd.comp_hasDerivAt t hline
    rw [hd.deriv]
    exact (PiLp.norm_apply_le _ j).trans
      (((fderivWithin ℝ f U (t, z)).le_opNorm (1, 0)).trans
        (by simpa using (hA (t, z) (hLift t (Ioo_subset_Icc_self ht) x)).trans (le_max_left A 0)))
  · intro t ht x i j
    have hz := torusProj_centredCellLift 0 x
    rw [← hz]
    exact (norm_le_pi_norm (h (t, centredCellLift 0 x) i) j).trans
      ((norm_le_pi_norm (h (t, centredCellLift 0 x)) i).trans
        ((hF (t, centredCellLift 0 x) (hLift t ht x)).trans (le_max_left F 0)))

/-- The terminal-time derivative and the covariant spatial derivatives of the
localized transport are uniformly bounded on the cutoff plateau of a smooth
Yang–Mills slab, including as the positive lag tends to zero. -/
theorem exists_uniform_localizedRayTransport_derivative_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) (y : Fin 2 → ℝ)
    {ψ : (Fin 2 → ℝ) → ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo 0 T, ∀ δ : Fin 2 → ℝ,
      (∀ i, |δ i| < Real.pi) → (∀ᶠ z in 𝓝 δ, ψ z = 1) →
      let x := torusProj (y + δ)
      let P (r : ℝ) := localizedRayTransportOperator act hSkew hB.1.continuousOn ψ y r
      ‖deriv (fun r => P r x) t‖ ≤ C ∧
        (∀ j (e : E), ‖covD act (B t) j (fun z => P t z e) x‖ ≤ C * ‖e‖) ∧
        (∀ e : E, ‖covLap act (B t) (fun z => P t z e) x‖ ≤ C * ‖e‖) := by
  obtain ⟨A, F, hA, hF, hAmajorant, hFmajorant⟩ :=
    exists_uniform_timeDerivative_and_curvature_bounds S hT hB
  let L := ‖act.toContinuousBilinearMap‖
  let R := 2 * Real.pi
  let M := T * A + R * F
  let C := L * (R * A) + L * M + (6 * L ^ 2 * M ^ 2 + L * R * A)
  have hL : 0 ≤ L := norm_nonneg _
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have h₀ : L * (R * A) ≤ C := by
    dsimp only [C]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have h₁ : L * M ≤ C := by
    dsimp only [C]
    have hleft : 0 ≤ L * (R * A) := by positivity
    have hright : 0 ≤ 6 * L ^ 2 * M ^ 2 + L * R * A := by positivity
    linarith
  have h₂ : 6 * L ^ 2 * M ^ 2 + L * R * A ≤ C := by
    dsimp only [C]
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨C, (by dsimp only [C]; positivity), ?_⟩
  intro t ht δ hδ hψ x P
  have ht' : t ∈ Ioo 0 (T - 0) := by simpa only [sub_zero] using ht
  have hcell : centredCellLift y x - y = δ := by
    rw [centredCellLift_torusProj (y := y)]
    · exact add_sub_cancel_left y δ
    · intro i
      have hi := abs_lt.mp (hδ i)
      change y i - Real.pi ≤ y i + δ i ∧ y i + δ i < y i + Real.pi
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hPeq (r : ℝ) : P r x = transportAlongRay act hSkew hB.1.continuousOn y r δ 1 := by
    simp only [P, localizedRayTransportOperator, hcell, hψ.self_of_nhds, one_smul]
  have hField (e : E) (z : Torus2) :
      P t z e = localizedRayTransportField act hSkew hB.1.continuousOn ψ y t e z := by
    simp only [P, localizedRayTransportOperator, localizedRayTransportField, smul_apply]
  let d := ∑ i : Fin 2, |δ i|
  have hd : 0 ≤ d := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdR : d ≤ R := by
    dsimp only [d, R]
    rw [Fin.sum_univ_two]
    linarith [(hδ 0).le, (hδ 1).le]
  have hBt : ∀ r ∈ Ioc 0 (0 + t), ∀ z j, ‖deriv (fun s => B s z) r j‖ ≤ A :=
    fun r hr => hAmajorant r ⟨hr.1, (by simpa only [zero_add] using hr.2 : r ≤ t).trans_lt ht.2⟩
  have hFt : ∀ r ∈ Ioc 0 (0 + t), ∀ z i j, ‖curvature S (B r) z i j‖ ≤ F :=
    fun r hr => hFmajorant r ⟨hr.1.le, (by simpa only [zero_add] using hr.2 : r ≤ t).trans ht.2.le⟩
  have hAint : IntervalIntegrable (fun _ => A) volume 0 (0 + t) := intervalIntegrable_const
  have hFint : IntervalIntegrable (fun _ => F) volume 0 (0 + t) := intervalIntegrable_const
  have hIntegral (a : ℝ) : t⁻¹ * (∫ _ in (0 : ℝ)..(0 + t), a) = a := by
    rw [intervalIntegral.integral_const, zero_add, sub_zero, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ ht.1.ne', one_mul]
  have hMain : t * A + d * F ≤ M :=
    add_le_add (mul_le_mul_of_nonneg_right ht.2.le hA) (mul_le_mul_of_nonneg_right hdR hF)
  refine ⟨?_, ?_, ?_⟩
  · rw [funext hPeq]
    have h := (norm_deriv_transportAlongRay_lag_le_time_L1 act hSkew hB.1 y δ ht' hAint hBt).2
    rw [hIntegral] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdR hA) hL).trans h₀)
  · intro j e
    rw [funext (hField e)]
    have hFs : IntervalIntegrable (fun _ : ℝ => F ^ 2) volume 0 (0 + t) :=
      intervalIntegrable_const
    have hNonneg (D : ℝ) (hD : 0 ≤ D) :
        ∀ r ∈ Icc (0 : ℝ) (0 + t), 0 ≤ D := fun _ _ => hD
    have h := norm_covD_localizedRayTransportField_le_time_curvature_majorants
      S act hSkew hBracket hB.1 y ht' j e hδ hψ (hNonneg A hA) (hNonneg F hF)
      hAint hFint hFs (fun r hr z => hBt r hr z j) (fun r hr z i => hFt r hr z i j)
    have hsqrt : d / Real.sqrt (3 * t) * Real.sqrt (t * F ^ 2) ≤ d * F := by
      rw [Real.sqrt_mul ht.1.le, Real.sqrt_sq hF]
      have hs := Real.sqrt_le_sqrt (show t ≤ 3 * t by linarith [ht.1])
      have hst : 0 < Real.sqrt (3 * t) := Real.sqrt_pos.2 (mul_pos (by norm_num) ht.1)
      calc
        _ = d * (Real.sqrt t / Real.sqrt (3 * t)) * F := by ring
        _ ≤ d * 1 * F := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((div_le_one hst).2 hs) hd) hF
        _ = _ := by rw [mul_one]
    simp only [zero_add, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left ((add_le_add (le_refl _) hsqrt).trans hMain) hL).trans h₁)
      (norm_nonneg e))
  · intro e
    rw [funext (hField e)]
    have h := norm_covLap_localizedRayTransportField_le_time_curvature_L1
      S act hSkew hBracket hB y ht' e hδ hψ hAint hFint hBt hFt
    rw [mul_assoc d, hIntegral, mul_assoc (L * d), hIntegral] at h
    simp only [zero_add, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    have hMain₀ : 0 ≤ t * A + d * F := add_nonneg (mul_nonneg ht.1.le hA) (mul_nonneg hd hF)
    have hSq := pow_le_pow_left₀ hMain₀ hMain 2
    have hD := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdR hL) hA
    exact h.trans (mul_le_mul_of_nonneg_right
      ((add_le_add (mul_le_mul_of_nonneg_left hSq (by positivity)) hD).trans h₂)
      (norm_nonneg e))

/-- At positive interior times, the actual residual is jointly continuous
and supported by the remainder cutoff. -/
theorem continuousOn_and_eq_zero_localizedMehlerTimeZeroResidual
    (S : YMHSetting n 𝔤 V) {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (y : Fin 2 → ℝ) (e : OneFormVal 𝔤)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    (hχ : ContDiff ℝ 2 χ) :
    let u := localizedMehlerTimeZeroRemainder S hB q y e ψ χ
    let X := curvature S (B 0) (torusProj y) 0 1
    let g (s : ℝ) (z : Fin 2 → ℝ) :=
      deriv (fun r => u r z) s - stationaryPhasedOpV (S.bracket X) (u s) z
    ContinuousOn (Function.uncurry g) (Ioo 0 T ×ˢ univ) ∧
      ∀ s ∈ Ioo 0 T, ∀ z ∉ tsupport χ, g s z = 0 := by
  intro u X g
  have hU : ContDiffOn ℝ 2 (Function.uncurry u) (Ioo 0 T ×ˢ univ) :=
    contDiffOn_localizedMehlerTimeZeroRemainder S hB hq y e hψ hρ hψρ hχ
  refine ⟨(continuousOn_deriv_localizedMehlerTimeZeroRemainder S hB hq y e hψ hρ hψρ hχ).sub
    (continuousOn_stationaryPhasedOpV_uncurry (S.bracket X) hU), ?_⟩
  intro s hs z hz
  have hD : deriv (fun r => u r z) s = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun z' => deriv (fun r => u r z') s) (fun h => hz
      (tsupport_deriv_localizedMehlerTimeZeroRemainder_subset S hB (q := q) y e
        (ψ := ψ) (χ := χ) s h))
  have hSlice : ContDiff ℝ 2 (u s) :=
    hU.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun z' => ⟨hs, mem_univ z'⟩)
  have hL := stationaryPhasedOpV_eq_zero_of_notMem_tsupport (S.bracket X) hSlice
    (fun h => hz (tsupport_localizedMehlerTimeZeroRemainder_subset S hB (q := q) y e
      (ψ := ψ) (χ := χ) s h))
  simp only [g, hD, hL, sub_zero]

/-- The residual of the actual localized Mehler remainder paired with the
backward phased column is integrable in time up to the terminal endpoint
on any window with positive lower endpoint. -/
theorem intervalIntegrable_localizedMehler_residual_pairing_terminal
    (S : YMHSetting n 𝔤 V) {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (y : Fin 2 → ℝ) (e : OneFormVal 𝔤)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    (hχ : ContDiff ℝ 2 χ) (hχs : HasCompactSupport χ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < T)
    (x : Fin 2 → ℝ) (w : OneFormVal 𝔤) :
    let u := localizedMehlerTimeZeroRemainder S hB q y e ψ χ
    let X := curvature S (B 0) (torusProj y) 0 1
    let v (s : ℝ) (z : Fin 2 → ℝ) :=
      (stationaryMehlerFTheta (S.bracket X) (S.inner_bracket_left X) s z b x).adjoint w
    let g (s : ℝ) (z : Fin 2 → ℝ) :=
      deriv (fun r => u r z) s - stationaryPhasedOpV (S.bracket X) (u s) z
    IntervalIntegrable (fun s => ∫ z, inner ℝ (g s z) (v s z)) volume a b := by
  intro u X v g
  obtain ⟨hG, hZero⟩ := continuousOn_and_eq_zero_localizedMehlerTimeZeroResidual
    S hB hq y e hψ hρ hψρ hχ
  change (∀ s ∈ Ioo 0 T, ∀ z ∉ tsupport χ, g s z = 0) at hZero
  have hsub : Icc a b ⊆ Ioo 0 T := fun _ hs => ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hχs).exists_bound_of_continuousOn
    (hG.mono (prod_mono hsub (subset_univ _)))
  have hV : ContinuousOn (Function.uncurry v) (Iio b ×ˢ univ) :=
    (contDiffOn_adjoint_stationaryMehlerFTheta_column (S.inner_bracket_left X) b x w).continuousOn
  have hPair : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => inner ℝ (g p.1 p.2) (v p.1 p.2))
      (Ioo a b ×ˢ univ) :=
    (hG.mono (prod_mono (Ioo_subset_Icc_self.trans hsub) Subset.rfl)).inner
      (hV.mono (prod_mono Ioo_subset_Iio_self Subset.rfl))
  have hIntegral : ContinuousOn (fun s => ∫ z, inner ℝ (g s z) (v s z)) (Ioo a b) :=
    continuousOn_integral_of_compact_support hχs hPair (fun s z hs hz => by
      rw [hZero s (hsub (Ioo_subset_Icc_self hs)) z hz, inner_zero_left])
  let M := max C 0 * (Real.exp (2 * ‖(S.bracket X).toContinuousLinearMap‖ * (b - a)) * ‖w‖)
  refine (intervalIntegrable_const (c := M)).mono_fun' ?_ ?_
  · rw [uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hIntegral.aestronglyMeasurable measurableSet_Ioo
  · rw [uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs' := hsub (Ioo_subset_Icc_self hs)
    have hGs : Continuous (g s) :=
      hG.comp_continuous (continuous_const.prodMk continuous_id) (fun z => ⟨hs', mem_univ z⟩)
    have hGcs : HasCompactSupport (g s) :=
      HasCompactSupport.intro hχs (hZero s hs')
    have hGnorm (z : Fin 2 → ℝ) : ‖g s z‖ ≤ max C 0 := by
      by_cases hz : z ∈ tsupport χ
      · exact (hC (s, z) ⟨Ioo_subset_Icc_self hs, hz⟩).trans (le_max_left _ _)
      · rw [hZero s hs' z hz, norm_zero]
        exact le_max_right _ _
    have hBound := norm_integral_inner_stationaryMehlerFTheta_adjoint_le
      (S.inner_bracket_left X) hs.2 x w hGs hGcs hGnorm
    refine hBound.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg w)) (le_max_right _ _))
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1.le b)
      (mul_nonneg zero_le_two (norm_nonneg _))

private theorem planeSq_le_twice_norm_sq (z : Fin 2 → ℝ) : planeSq z ≤ 2 * ‖z‖ ^ 2 := by
  have h (j : Fin 2) : z j ^ 2 ≤ ‖z‖ ^ 2 := by
    have h' := pow_le_pow_left₀ (norm_nonneg (z j)) (norm_le_pi_norm z j) 2
    simpa only [Real.norm_eq_abs, sq_abs] using h'
  unfold planeSq
  linarith only [h 0, h 1]

/-- A spatial Gaussian majorant for the forcing makes its pairing with the
actual backward phased column integrable on an interval separated from the
terminal time. The spatial integration leaves only a time singularity of
order at most `s ^ (-1/2)`. -/
theorem intervalIntegrable_phasedMehler_pairing_initial_of_gaussian_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : E →ₗ[ℝ] E} (hX : ∀ u v : E, inner ℝ (X u) v = -inner ℝ u (X v))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : Fin 2 → ℝ) (w : OneFormVal E)
    {g : ℝ → (Fin 2 → ℝ) → OneFormVal E} {K : Set (Fin 2 → ℝ)} (hK : IsCompact K)
    (hg : ContinuousOn (Function.uncurry g) (Ioo 0 a ×ˢ univ))
    (hSupp : ∀ s ∈ Ioo 0 a, ∀ z ∉ K, g s z = 0)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hGauss : ∀ s ∈ Ioo 0 a, ∀ z,
      ‖g s z‖ ≤ C * (s ^ (-1 : ℝ) + s ^ (-(3 / 2) : ℝ)) *
        Real.exp (-(c * ‖z‖ ^ 2 / s))) :
    IntervalIntegrable (fun s => ∫ z,
      inner ℝ (g s z) ((stationaryMehlerFTheta X hX s z b x).adjoint w)) volume 0 a := by
  let v (s : ℝ) (z : Fin 2 → ℝ) := (stationaryMehlerFTheta X hX s z b x).adjoint w
  have hV : ContinuousOn (Function.uncurry v) (Ioo 0 a ×ˢ univ) :=
    (contDiffOn_adjoint_stationaryMehlerFTheta_column hX b x w).continuousOn.mono
      (prod_mono (fun s hs => hs.2.trans hab) Subset.rfl)
  have hPair : ContinuousOn (fun s => ∫ z, inner ℝ (g s z) (v s z)) (Ioo 0 a) :=
    continuousOn_integral_of_compact_support hK (hg.inner hV) (fun s z hs hz => by
      rw [hSupp s hs z hz, inner_zero_left])
  let A := ‖X.toContinuousLinearMap‖
  let D := Real.exp (2 * A * b) * (1 / (4 * Real.pi * (b - a))) * ‖w‖
  have hA : 0 ≤ A := norm_nonneg _
  have hD : 0 ≤ D := by
    dsimp only [D]
    have hba := sub_pos.mpr hab
    positivity
  have hRow (s : ℝ) (hs : s ∈ Ioo 0 a) (z : Fin 2 → ℝ) : ‖v s z‖ ≤ D := by
    have hsb := hs.2.trans hab
    have hls := sub_pos.mpr hsb
    have hla := sub_pos.mpr hab
    have hHeat : mehlerKernel 0 (b - s) (z - x) ≤ 1 / (4 * Real.pi * (b - a)) := by
      rw [mehlerKernel_zero]
      have hGaussian : Real.exp (-(1 / (4 * (b - s)) * planeSq (z - x))) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        apply neg_nonpos.mpr
        unfold planeSq
        positivity
      apply (mul_le_of_le_one_right (by positivity) hGaussian).trans
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hs.2.le b) (by positivity)
    have hExp : Real.exp (2 * A * (b - s)) ≤ Real.exp (2 * A * b) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ hs.1.le)
        (mul_nonneg zero_le_two hA))
    change ‖(stationaryMehlerFTheta X hX s z b x).adjoint w‖ ≤ D
    rw [adjoint_stationaryMehlerFTheta]
    exact (norm_stationaryMehlerFTheta_apply_le hX hsb x z w hA
      (fun u => X.toContinuousLinearMap.le_opNorm u)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul hExp hHeat (mehlerKernel_pos 0 hls _).le (Real.exp_nonneg _)) (norm_nonneg w))
  let M := C * D * (2 * Real.pi / c)
  have hInt : IntervalIntegrable (fun s : ℝ => M * (1 + s ^ (-(1 / 2) : ℝ))) volume 0 a :=
    (intervalIntegrable_const.add
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).const_mul _
  refine hInt.mono_fun' ?_ ?_
  · rw [uIoc_of_le ha.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hPair.aestronglyMeasurable measurableSet_Ioo
  · rw [uIoc_of_le ha.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    let P := s ^ (-1 : ℝ) + s ^ (-(3 / 2) : ℝ)
    let k := c / (2 * s)
    have hk : 0 < k := div_pos hc (mul_pos zero_lt_two hs.1)
    have hP : 0 ≤ P := add_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg hs.1.le _)
    have hEnv (z : Fin 2 → ℝ) :
        Real.exp (-(c * ‖z‖ ^ 2 / s)) ≤ Real.exp (-(k * planeSq z)) := by
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      calc
        k * planeSq z ≤ k * (2 * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (planeSq_le_twice_norm_sq z) hk.le
        _ = c * ‖z‖ ^ 2 / s := by
          dsimp only [k]
          ring
    have hHalf : s ^ (-(3 / 2) : ℝ) * s = s ^ (-(1 / 2) : ℝ) := by
      calc
        _ = s ^ (-(3 / 2) : ℝ) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hs.1]; norm_num
    have hMass : (∫ z : Fin 2 → ℝ, Real.exp (-(k * planeSq z))) = (2 * Real.pi / c) * s := by
      rw [integral_exp_neg_mul_planeSq hk]
      dsimp only [k]
      field_simp [hc.ne', hs.1.ne']
    calc
      ‖∫ z, inner ℝ (g s z) (v s z)‖ ≤
          ∫ z, (C * D * P) * Real.exp (-(k * planeSq z)) := by
        apply norm_integral_le_of_norm_le ((integrable_exp_neg_mul_planeSq hk).const_mul _)
        refine ae_of_all _ fun z => ?_
        calc
          ‖inner ℝ (g s z) (v s z)‖ ≤ ‖g s z‖ * ‖v s z‖ := norm_inner_le_norm _ _
          _ ≤ (C * P * Real.exp (-(c * ‖z‖ ^ 2 / s))) * D :=
            mul_le_mul (hGauss s hs z) (hRow s hs z) (norm_nonneg _) (by positivity)
          _ = (C * D * P) * Real.exp (-(c * ‖z‖ ^ 2 / s)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hEnv z) (by positivity)
      _ = M * (1 + s ^ (-(1 / 2) : ℝ)) := by
        rw [integral_const_mul, hMass]
        have hOne : s ^ (-1 : ℝ) * s = 1 := by
          rw [Real.rpow_neg hs.1.le, Real.rpow_one, inv_mul_cancel₀ hs.1.ne']
        calc
          _ = M * (s ^ (-1 : ℝ) * s + s ^ (-(3 / 2) : ℝ) * s) := by
            dsimp only [M, P]
            ring
          _ = _ := by rw [hOne, hHalf]

end YangMillsGlobal
