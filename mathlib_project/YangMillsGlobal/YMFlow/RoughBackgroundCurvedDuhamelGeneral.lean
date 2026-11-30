/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.YMFlow.RoughBackgroundCurvedDifferenceGeneral

import Mathlib.Topology.ContinuousMap.Compact
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.KernelCurvGeneralExistence
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.RoughBackgroundCurvedRestartGeneral
import YangMillsGlobal.YMFlow.RoughBackgroundLateHessianLimit
import YangMillsGlobal.YMFlow.RoughBackgroundLinearJetBounds
import YangMillsGlobal.YMFlow.RoughBackgroundRemainderRunningHessian
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothHeatComparison

/-!
# Zero-trace Duhamel for curved heat differences in orthogonal representations

The raw forcing has an integrable time singularity in the continuous-field norm.
The difference with zero negative Hölder trace therefore has a genuine curved
Duhamel representation on every positive prefix (TeX L6357–6365 and L6686–6698).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V W : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

private theorem curvedDuhamel_connection_gradEntry_le (S : YMHSetting n 𝔤 V)
    (B u : Torus2 → OneFormVal 𝔤) (x : Torus2) (i j : Fin 2) :
    ‖covD S.bracket B i (fun y => u y j) x‖ ≤
      ‖covariantGradientOneForm S.bracket B u x‖ :=
  (PiLp.norm_apply_le (covariantGradientOneForm S.bracket B u x j) i).trans
    (PiLp.norm_apply_le (covariantGradientOneForm S.bracket B u x) j)

private theorem curvedDuhamel_unweight {t e C M : ℝ} (ht : 0 < t) (h : t ^ e * M ≤ C) :
    M ≤ C * t ^ (-e) := by
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ht e)).2 (by simpa only [mul_comm] using h)

private theorem curvedDuhamel_perturbation_bound (S : YMHSetting n 𝔤 V)
    {κ C₀ T K C : ℝ} (hκ : 0 ≤ κ) (hT₁ : T ≤ 1)
    {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤} {u₀ : TestDual (OneFormVal 𝔤)}
    {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hA : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀)
    (hBs : IsYMFlowOn S (Icc 0 T) Bs) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ t ∈ Ioc 0 T, ∀ x,
      ‖U t x‖ ≤ J * t ^ (-(κ / 2)) ∧
      ∀ i j : Fin 2,
        ‖covD S.bracket (Bs t) i (fun y => U t y j) x‖ ≤ J * t ^ (-((1 + κ) / 2)) := by
  obtain ⟨_, _, _, _, _, ⟨_, _, _, _, hB⟩, hU, _, hL, hR, _⟩ := hA
  have hT := hB.1
  let N := ENNReal.ofReal (C * K ^ 2 * T ^ ((1 - κ) / 2)) * gronwallPertLoss S C₀ T Bs 2
  have hN : N ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (gronwallPertLoss_ne_top_of_isYMFlowOn S hT hBs)
  have hR' := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le S hκ hT₁
    ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal hN]; exact hR T ⟨hT, le_rfl⟩)
  obtain ⟨CG, _, _, _, hJets⟩ :=
    exists_weighted_jetBounds_fullSlab_of_isCovHeatPropagationCurv (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨A, hA₀, hJet⟩ := hJets S hκ hT hT₁ hBs hL
  let D := CG * (2 : ℝ) ^ (κ / 2) * curvatureHeatGradientFactor S S.bracket Bs 0 T * A
  let J := N.toReal + max A D
  have hJ : 0 ≤ J := add_nonneg ENNReal.toReal_nonneg (hA₀.trans (le_max_left _ _))
  refine ⟨J, hJ, fun t ht x => ⟨?_, ?_⟩⟩
  · apply curvedDuhamel_unweight ht.1
    have h : ‖U t x‖ ≤ ‖(U - L) t x‖ + ‖L t x‖ := by
      simpa only [Pi.sub_apply, sub_add_cancel] using norm_add_le (U t x - L t x) (L t x)
    have hPow : 0 ≤ t ^ (κ / 2) := Real.rpow_nonneg ht.1.le _
    calc
      _ ≤ t ^ (κ / 2) * (‖(U - L) t x‖ + ‖L t x‖) := mul_le_mul_of_nonneg_left h hPow
      _ = t ^ (κ / 2) * ‖(U - L) t x‖ + t ^ (κ / 2) * ‖L t x‖ := mul_add _ _ _
      _ ≤ J := add_le_add (hR' t ht x).1 ((hJet t ht x).1.trans (le_max_left _ _))
  · intro i j
    apply curvedDuhamel_unweight ht.1
    let R := U - L
    have hl : ContDiff ℝ 1 ((fun y => L t y j) ∘ torusProj) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp
        ((contDiff_torusLift_slice hL.1.1 ht).of_le (by simp))
    have hu : ContDiff ℝ 1 ((fun y => U t y j) ∘ torusProj) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp
        ((contDiff_torusLift_slice hU ht).of_le (by simp))
    have hsplit : covD S.bracket (Bs t) i (fun y => U t y j) x =
        covD S.bracket (Bs t) i (fun y => R t y j) x +
          covD S.bracket (Bs t) i (fun y => L t y j) x := by
      rw [← covD_add_of_differentiable S.bracket (Bs t) (u := fun y => R t y j)
        (v := fun y => L t y j)
        ((hu.sub hl).differentiable (by simp)) (hl.differentiable (by simp)) i x]
      congr 1
      funext y
      exact (sub_add_cancel (U t y j) (L t y j)).symm
    rw [hsplit]
    let e := (1 + κ) / 2
    have hPow := Real.rpow_nonneg ht.1.le e
    calc
      _ ≤ t ^ e * (‖covD S.bracket (Bs t) i (fun y => R t y j) x‖ +
          ‖covD S.bracket (Bs t) i (fun y => L t y j) x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hPow
      _ ≤ t ^ e * (‖covariantGradientOneForm S.bracket (Bs t) (R t) x‖ +
          ‖covariantGradientOneForm S.bracket (Bs t) (L t) x‖) :=
        mul_le_mul_of_nonneg_left (add_le_add (curvedDuhamel_connection_gradEntry_le S _ _ x i j)
          (curvedDuhamel_connection_gradEntry_le S _ _ x i j)) hPow
      _ ≤ J := by
        rw [mul_add]
        exact add_le_add (hR' t ht x).2.1 ((hJet t ht x).2.1.trans (le_max_right _ _))

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ W] in
private theorem curvedDuhamel_covD_component (act : 𝔤 →ₗ[ℝ] W →ₗ[ℝ] W)
    {B : Torus2 → OneFormVal 𝔤} {u : Torus2 → OneFormVal W}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (i j : Fin 2) (x : Torus2) :
    covD (oneFormAct act) B i u x j = covD act B i (fun y => u y j) x := by
  obtain ⟨z, rfl⟩ := torusProj_surjective x
  have hd := hu.differentiable (by simp) z
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => W) j
  have hd' := p.hasFDerivAt.comp z hd.hasFDerivAt
  change HasFDerivAt ((fun y => u y j) ∘ torusProj) _ z at hd'
  change torusPartial i u (torusProj z) j + _ = torusPartial i (fun y => u y j) (torusProj z) + _
  rw [torusPartial_torusProj hd, torusPartial_torusProj hd'.differentiableAt, hd'.fderiv]
  rfl

private theorem curvedDuhamel_exists_continuousField {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : ℝ → Torus2 → E} (hf : Continuous (fun p : Ioc 0 T × Torus2 => f p.1 p.2)) :
    ∃ F : ℝ → C(Torus2, E), ContinuousOn F (Ioc 0 T) ∧
      ∀ s ∈ Ioc 0 T, ∀ x, F s x = f s x := by
  let field : C(Ioc 0 T × Torus2, E) := ⟨_, hf⟩
  let F (s : ℝ) : C(Torus2, E) := if hs : s ∈ Ioc 0 T then field.curry ⟨s, hs⟩ else 0
  have hF (s : Ioc 0 T) : F s = field.curry s := dite_eq_left s.property
  refine ⟨F, continuousOn_iff_continuous_domRestrict.mpr
    (field.curry.continuous.congr fun s => (hF s).symm), fun s hs x => ?_⟩
  exact congrArg (fun u : C(Torus2, E) => u x) (hF ⟨s, hs⟩)

private theorem curvedDuhamel_hasDerivAt_field {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} {u D : ℝ → C(Torus2, E)}
    (hu : ContinuousOn u (Ioc 0 T)) (hD : ContinuousOn D (Ioc 0 T))
    (heq : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => u r x) (D s x) s)
    {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt u (D t) t := by
  let a := t / 2
  have hat : a < t := half_lt_self ht.1
  have haT : a ≤ T := hat.le.trans ht.2.le
  have ha : 0 < a := half_pos ht.1
  have hSub : Icc a T ⊆ Ioc 0 T := fun _ hs => ⟨ha.trans_le hs.1, hs.2⟩
  let Dext := fun r => D (Set.projIcc a T haT r)
  have hDc : Continuous Dext := (hD.mono hSub).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun _ => Subtype.property _)
  have hExt {s : ℝ} (hs : s ∈ Icc a T) : Dext s = D s := by
    simp only [Dext, projIcc_of_mem haT hs]
  have hDeriv := (intervalIntegral.integral_hasDerivAt_right (hDc.intervalIntegrable a t)
    hDc.stronglyMeasurable.stronglyMeasurableAtFilter hDc.continuousAt).const_add (u a)
  rw [hExt ⟨hat.le, ht.2.le⟩] at hDeriv
  refine hDeriv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hat ht.2] with r hr
  ext x
  let ev : C(Torus2, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ x
  have hI : Icc a r ⊆ Ioc 0 T := (Icc_subset_Icc_right hr.2.le).trans hSub
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1.le
    (ev.continuous.comp_continuousOn (hu.mono hI)) (fun s hs => by
      change HasDerivAt (fun q => u q x) (Dext s x) s
      rw [hExt ⟨hs.1.le, hs.2.le.trans hr.2.le⟩]
      exact heq s ⟨ha.trans hs.1, hs.2.trans hr.2⟩ x)
    ((ev.continuous.comp hDc).intervalIntegrable a r)
  change (∫ s in a..r, ev (Dext s)) = _ at hi
  rw [ev.intervalIntegral_comp_comm (hDc.intervalIntegrable a r)] at hi
  change u r x = u a x + ev (∫ s in a..r, Dext s)
  rw [hi]
  change u r x = u a x + (u r x - u a x)
  abel

private theorem curvedDuhamel_raw_integrable {E : Type*} [NormedAddCommGroup E]
    {T a M : ℝ} (hT : 0 < T) (ha : -1 < a) {G : ℝ → C(Torus2, E)}
    (hc : ContinuousOn G (Ioc 0 T))
    (hG : ∀ s ∈ Ioc 0 T, ‖G s‖ ≤ M * s ^ a) :
    IntervalIntegrable G volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
  have hPow : IntervalIntegrable (fun s : ℝ => M * s ^ a) volume 0 T :=
    (intervalIntegral.intervalIntegrable_rpow' ha).const_mul M
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le] at hPow
  refine hPow.mono' (hc.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact hG s hs

variable (S : YMHSetting n 𝔤 V)
  (ρW : S.G →* (W ≃ₗᵢ[ℝ] W))
  (hρW : Continuous fun g : S.G => ((ρW g : W ≃ₗᵢ[ℝ] W) : W →L[ℝ] W))
  (dρW : 𝔤 →ₗ[ℝ] W →L[ℝ] W)
  (hExp : ∀ (X : 𝔤) (t : ℝ) (g : S.G),
    ((g : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      NormedSpace.exp (t • S.ι X) →
    ((ρW g : W ≃ₗᵢ[ℝ] W) : W →L[ℝ] W) = NormedSpace.exp (t • dρW X))

local notation "R" => S.withRepresentation ρW hρW dρW hExp
local notation "R₂" => componentSetting R

private theorem curvedDuhamel_raw_bound
    {κ C₀ T K C : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT₁ : T ≤ 1) (hCK : 0 ≤ C * K)
    {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤} {w : ℝ → Torus2 → OneFormVal W}
    {u₀ : TestDual (OneFormVal 𝔤)} {w₀ : TestDual (OneFormVal W)}
    {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hA : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀)
    (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    (hw : IsCovHeatPropagationCurv R (higgsAct R) κ T B w₀ w) :
    let pull := fun t x => (R₂).ρ (g t x)⁻¹ (w t x)
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 T, ∀ x,
      ‖roughCurvedDifferenceForcingGeneral S (higgsAct R) (Bs t) (U t) (pull t) x‖ ≤
        M * t ^ (-1 / 2 - κ) := by
  obtain ⟨J, hJ, hUbound⟩ := curvedDuhamel_perturbation_bound S hκ.le hT₁ hA hBs
  obtain ⟨H, hH, hMid⟩ := curvedDiff_midpointFactor_bound_of_act S (higgsAct R)
    hκ hκ' hT₁ hCK hA hBs
  obtain ⟨_, _, _, hg, _, ⟨_, _, _, _, hB⟩, hU, hAct, _⟩ := hA
  have hBR : IsYMFlowOn R (Ioc 0 T) B := hB.2.1
  obtain ⟨q, hq⟩ := (exists_isCovHeatKernelCurv_and_unique_on_of_smooth_skewAction
    R (higgsAct R) (R).inner_rhoStar_left hBR.1).1
  obtain ⟨E, hE, hEstimate⟩ :=
    exists_weighted_covariantGradient_isCovHeatPropagationCurv_le_of_act
      (n := n) (𝔤 := 𝔤) (V := W) (E := W)
  obtain ⟨A, hA₀, hW, hD⟩ := hEstimate R (higgsAct R) (R).ρStar_act
    (R).inner_rhoStar_left hBR hq hw
  let D := E * (2 : ℝ) ^ (κ / 2) * H * A
  have hD₀ : 0 ≤ D := by dsimp [D]; positivity
  let pull := fun t x => (R₂).ρ (g t x)⁻¹ (w t x)
  have hPull := (R₂).contDiffOn_ρ_gaugeInv_apply_lift (g := g) hg hw.1.1
  let a := higgsAct R
  let act := oneFormAct a
  let b := ‖a.toContinuousBilinearMap‖
  let c := ‖S.bracket.toContinuousBilinearMap‖
  have hb : 0 ≤ b := norm_nonneg a.toContinuousBilinearMap
  have hc : 0 ≤ c := norm_nonneg S.bracket.toContinuousBilinearMap
  let M := 2 * (4 * b * J * D + b ^ 2 * J ^ 2 * A) + 2 * b * (2 * J + c * J ^ 2) * A
  refine ⟨M, by dsimp [M]; positivity, fun t ht x => ?_⟩
  let p := t ^ (-(κ / 2))
  let d := t ^ (-((1 + κ) / 2))
  let r := t ^ (-1 / 2 - κ)
  have hp : 0 ≤ p := Real.rpow_nonneg ht.1.le _
  have hd : 0 ≤ d := Real.rpow_nonneg ht.1.le _
  have hpd : p * d = r := by
    dsimp only [p, d, r]
    rw [← Real.rpow_add ht.1]
    congr 1
    ring
  have hp₃ : p ^ 3 ≤ r := by
    dsimp only [p, r]
    rw [← Real.rpow_mul_natCast ht.1.le]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans hT₁) (by linarith)
  have hw₁ : ContDiff ℝ 1 (w t ∘ torusProj) :=
    (contDiff_torusLift_slice hw.1.1 ht).of_le (by simp)
  have hu₁ : ContDiff ℝ 1 (U t ∘ torusProj) :=
    (contDiff_torusLift_slice hU ht).of_le (by simp)
  have hp₁ : ContDiff ℝ 1 (pull t ∘ torusProj) :=
    (contDiff_torusLift_slice hPull ht).of_le (by simp)
  have huval (j : Fin 2) : ‖U t x j‖ ≤ J * p :=
    (PiLp.norm_apply_le (U t x) j).trans (hUbound t ht x).1
  have hpval : ‖pull t x‖ ≤ A * p := by
    change ‖(R₂).ρ (g t x)⁻¹ (w t x)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact curvedDuhamel_unweight ht.1 (hW t ht x)
  have hGrad : ‖covariantGradientOneForm a (B t) (w t) x‖ ≤ D * d := by
    apply curvedDuhamel_unweight ht.1
    exact (hD t ht (ht.2.trans hT₁) x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hMid t ht) (by positivity)) hA₀)
  have hCov (j : Fin 2) : ‖covD act (Bs t + U t) j (pull t) x‖ ≤ 2 * (D * d) := by
    have hCovariance := covD_componentSetting_of_smoothGaugeAction R (hAct t ht) hw₁ j x
    simp only [Pi.inv_apply] at hCovariance
    rw [show covD act (Bs t + U t) j (pull t) x = _ from hCovariance,
      LinearIsometryEquiv.norm_map]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have h (i : Fin 2) : ‖covD act (B t) j (w t) x i‖ ≤ D * d := by
      rw [curvedDuhamel_covD_component a hw₁]
      exact (PiLp.norm_apply_le (covariantGradientOneForm a (B t) (w t) x i) j).trans
        ((PiLp.norm_apply_le (covariantGradientOneForm a (B t) (w t) x) i).trans hGrad)
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (h 0) 2,
      pow_le_pow_left₀ (norm_nonneg _) (h 1) 2, sq_nonneg (D * d)]
  have hBr (X Y : 𝔤) : ‖S.bracket X Y‖ ≤ c * ‖X‖ * ‖Y‖ :=
    S.bracket.toContinuousBilinearMap.le_opNorm₂ X Y
  have hApply (X : 𝔤) (y : W) : ‖a X y‖ ≤ b * ‖X‖ * ‖y‖ :=
    a.toContinuousBilinearMap.le_opNorm₂ X y
  have hOneForm (X : 𝔤) (y : OneFormVal W) : ‖act X y‖ ≤ b * ‖X‖ * ‖y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow, show act X y i = a X (y i) from oneFormAct_apply_apply a X y i]
    exact pow_le_pow_left₀ (norm_nonneg _) (hApply X (y i)) 2
  have hActBound (j : Fin 2) {y : OneFormVal W} {m : ℝ} (hy : ‖y‖ ≤ m) :
      ‖act (U t x j) y‖ ≤ (b * (J * p)) * m :=
    (hOneForm _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (huval j) hb) hy
      (norm_nonneg _) (by positivity))
  have hTerm (j : Fin 2) :
      ‖(2 : ℝ) • act (U t x j) (covD act (Bs t + U t) j (pull t) x) -
        act (U t x j) (act (U t x j) (pull t x))‖ ≤ (4 * b * J * D + b ^ 2 * J ^ 2 * A) * r := by
    have h₁ := hActBound j (hCov j)
    have h₂ := hActBound j (hActBound j hpval)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_ofNat]
    refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂).trans ?_
    calc
      _ = (4 * b * J * D) * (p * d) + (b ^ 2 * J ^ 2 * A) * p ^ 3 := by ring
      _ ≤ _ := by
        rw [hpd, add_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp₃ (by positivity))
  let F := covariantCurl S (Bs t) (U t) x + S.bracket (U t x 0) (U t x 1)
  have hF : ‖F‖ ≤ 2 * (J * d) + c * (J * p) * (J * p) := by
    have hcurl : ‖covariantCurl S (Bs t) (U t) x‖ ≤ 2 * (J * d) := by
      unfold covariantCurl
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add ((hUbound t ht x).2 0 1)
        ((hUbound t ht x).2 1 0))
    exact (norm_add_le _ _).trans (add_le_add hcurl ((hBr _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (huval 0) hc) (huval 1)
        (norm_nonneg _) (by positivity))))
  have hRot : ‖(2 : ℝ) • rotBlock (a F) (pull t x)‖ ≤
      (2 * b * (2 * J + c * J ^ 2) * A) * r := by
    have hNorm : ‖rotBlock (a F) (pull t x)‖ ≤ b * ‖F‖ * ‖pull t x‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow]
      exact norm_sq_rotBlock_le (hApply F) (pull t x)
    rw [norm_smul, Real.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (hNorm.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hF hb) hpval (norm_nonneg _) (by positivity)))
      (by norm_num)).trans ?_
    calc
      _ = (2 * b * (2 * J) * A) * (p * d) + (2 * b * (c * J ^ 2) * A) * p ^ 3 := by ring
      _ ≤ (2 * b * (2 * J) * A) * r + (2 * b * (c * J ^ 2) * A) * r := by
        rw [hpd]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp₃ (by positivity))
      _ = _ := by ring
  rw [roughCurvedDifferenceForcingGeneral_eq_on_gaugedConnection S a (R).ρStar_act hu₁ hp₁ x,
    Fin.sum_univ_two]
  exact (norm_add_le _ _).trans (((add_le_add (norm_add_le _ _) le_rfl).trans
    (add_le_add (add_le_add (hTerm 0) (hTerm 1)) hRot)).trans_eq (by dsimp [M, r]; ring))

/-- Internal. The pulled-back difference converges to zero in negative Hölder norm. -/
theorem roughCurvedDifferenceGeneral_zeroTrace
    {κ C₀ T K C : ℝ} (_hκ : 0 < κ) (_hκ' : κ < 1 / 2)
    {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤} {v w : ℝ → Torus2 → OneFormVal W}
    {u₀ : TestDual (OneFormVal 𝔤)} {v₀ w₀ : TestDual (OneFormVal W)}
    {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hA : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀)
    (hAct : IsGaugeActionHiggs R₂ κ g₀ v₀ w₀)
    (hv : IsCovHeatPropagationCurv R (higgsAct R) κ T Bs v₀ v)
    (hw : IsCovHeatPropagationCurv R (higgsAct R) κ T B w₀ w)
    (ψ : ℝ → C(Torus2, OneFormVal W))
    (hψ : ∀ s ∈ Ioc 0 T, ∀ x, ψ s x = (R₂).ρ (g s x)⁻¹ (w s x) - v s x) :
    Tendsto (fun s => negHolderNorm (-κ) (torusContinuousTestDual (ψ s)))
      (𝓝[>] 0) (𝓝 0) := by
  have hAR : RoughAdmissibleWitness R κ C₀ T K C Bs u₀ B U L g g₀ := hA
  obtain ⟨_, _, _, _, _, ⟨_, _, _, _, hFlow⟩, _⟩ := hA
  have hT := hFlow.1
  obtain ⟨f, F, hf, hF, hTrace⟩ :=
    RoughAdmissibleWitness.exists_gaugeInv_componentCurved_difference_zeroTrace hAR
      ⟨hT, le_rfl⟩ hAct hv hw
  have hNear : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioc 0 T :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨T, hT, Ioo_subset_Ioc_self⟩
  refine hTrace.congr' (hNear.mono fun s hs => ?_)
  have hRep : IsRepresentedBy (F s) (ψ s) :=
    funext (fun x => (hf s hs x).trans (hψ s hs x).symm) ▸ hF s hs
  rw [hRep.testDual_eq (isRepresentedBy_torusContinuousTestDual (ψ s))]

/-- Internal. The curved kernel represents the gauge-paired difference on each positive prefix. -/
theorem roughCurvedDifferenceGeneral_eq_duhamel
    {κ C₀ T K C : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT₁ : T ≤ 1) (hCK : 0 ≤ C * K)
    {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤} {v w : ℝ → Torus2 → OneFormVal W}
    {u₀ : TestDual (OneFormVal 𝔤)} {v₀ w₀ : TestDual (OneFormVal W)}
    {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hA : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀)
    (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    (hAct : IsGaugeActionHiggs R₂ κ g₀ v₀ w₀)
    (hv : IsCovHeatPropagationCurv R (higgsAct R) κ T Bs v₀ v)
    (hw : IsCovHeatPropagationCurv R (higgsAct R) κ T B w₀ w)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal W →L[ℝ] OneFormVal W}
    (hq : IsCovHeatKernelCurv R (higgsAct R) T Bs q) :
    let pull := fun s x => (R₂).ρ (g s x)⁻¹ (w s x)
    ∃ G : ℝ → C(Torus2, OneFormVal W), ContinuousOn G (Ioc 0 T) ∧
      IntervalIntegrable G volume 0 T ∧
      (∀ s ∈ Ioc 0 T, ∀ y,
        G s y = roughCurvedDifferenceForcingGeneral S (higgsAct R) (Bs s) (U s) (pull s) y) ∧
      ∀ t ∈ Ioc 0 T, ∀ x,
        let row s := ∫ y, q s y t x
          (roughCurvedDifferenceForcingGeneral S (higgsAct R) (Bs s) (U s) (pull s) y)
        IntervalIntegrable row volume 0 t ∧ pull t x - v t x = ∫ s in 0..t, row s := by
  let fieldComplete : CompleteSpace W := FiniteDimensional.complete ℝ W
  let pull := fun s x => (R₂).ρ (g s x)⁻¹ (w s x)
  let ψ := pull - v
  let F := fun s => roughCurvedDifferenceForcingGeneral S (higgsAct R) (Bs s) (U s) (pull s)
  let P := fun s => covLapCurv R (higgsAct R) (Bs s) (ψ s)
  obtain ⟨M, hM, hRaw⟩ := curvedDuhamel_raw_bound S ρW hρW dρW hExp hκ hκ' hT₁ hCK hA hBs hw
  have hEq := roughCurvedDifferenceGeneral_classical S ρW hρW dρW hExp hA hBs hv hw
  have hTrace := roughCurvedDifferenceGeneral_zeroTrace S ρW hρW dρW hExp hκ hκ' hA hAct hv hw
  obtain ⟨_, _, _, hg, _, ⟨_, _, _, _, hFlow⟩, hU, _⟩ := hA
  have hT := hFlow.1
  have hPull := (R₂).contDiffOn_ρ_gaugeInv_apply_lift (g := g) hg hw.1.1
  have hF := (roughCurvedDifferenceForcingGeneral_smooth S (higgsAct R) (u := pull)
    (hBs.1.mono (prod_mono_left Ioc_subset_Icc_self)) hU hPull).2.2
  obtain ⟨G, hGc, hG⟩ :=
    curvedDuhamel_exists_continuousField (continuous_torusLift_slab (f := F) hF.continuousOn)
  obtain ⟨Vc, hVc, hV⟩ :=
    curvedDuhamel_exists_continuousField (continuous_torusLift_slab (f := ψ) hEq.1.continuousOn)
  obtain ⟨Q, hQc, hQ⟩ := curvedDuhamel_exists_continuousField (f := P)
    (continuous_covLapCurv_positiveSlab R (higgsAct R) hT hBs.1 (u := ψ) hEq.1)
  have hGI := curvedDuhamel_raw_integrable hT (show -1 < -1 / 2 - κ by linarith) hGc
    fun s hs => (ContinuousMap.norm_le _ (mul_nonneg hM (Real.rpow_nonneg hs.1.le _))).2
      fun x => by rw [hG s hs x]; exact hRaw s hs x
  have hGNorm : IntervalIntegrable (fun s => ‖G s‖) volume 0 T :=
    ⟨hGI.1.norm, hGI.2.norm⟩
  have hTr := hTrace Vc hV
  have hEq' (s : ℝ) (hs : s ∈ Ioo 0 T) (x : Torus2) :
      HasDerivAt (fun r => Vc r x) ((Q s + G s) x) s := by
    have hs' := Ioo_subset_Ioc_self hs
    have hd := hEq.2 s (by simpa only [interior_Ioc] using hs) x
    change HasDerivAt (fun r => ψ r x) (P s x + F s x) s at hd
    rw [ContinuousMap.add_apply, hQ s hs' x, hG s hs' x]
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact hV r (Ioo_subset_Ioc_self hr) x
  have hD (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt Vc (Q s + G s) s :=
    curvedDuhamel_hasDerivAt_field hVc (hQc.add hGc) hEq' hs
  have hBsR : IsYMFlowOn R (Icc 0 T) Bs := hBs
  refine ⟨G, hGc, hGI, hG, fun t ht x => ?_⟩
  have hSub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hGNorm' := hGNorm.mono_set (show [[(0 : ℝ), t]] ⊆ [[0, T]] by
    rw [uIcc_of_le ht.1.le, uIcc_of_le hT.le]
    exact Icc_subset_Icc_right ht.2)
  have hRowEq (s : ℝ) (hs : s ∈ Ioo 0 t) :
      (∫ y, q s y t x (G s y)) = ∫ y, q s y t x (F s y) :=
    integral_congr_ae (Eventually.of_forall fun y =>
      congrArg (q s y t x) (hG s (hSub (Ioo_subset_Ioc_self hs)) y))
  refine ⟨?_, ?_⟩
  · apply (intervalIntegrable_covariantCurvatureHeat_window_apply R (higgsAct R)
      (R).inner_rhoStar_left le_rfl ht.1 ht.2 hBsR hq G
      (hGc.mono (Ioo_subset_Ioc_self.trans hSub)) hGNorm' x).congr_uIoo
    rw [uIoo_of_le ht.1.le]
    exact hRowEq
  · have h := covariantCurvature_eq_duhamel_of_zero_negHolderTrace R (higgsAct R)
      (R).inner_rhoStar_left hκ (by linarith) ht.1 ht.2 hBsR hq Vc G (hVc.mono hSub)
      (fun s => torusContinuousTestDual (Vc s))
      (fun s _ => isRepresentedBy_torusContinuousTestDual (Vc s)) hTr (hGc.mono hSub) hGNorm'
      (fun s hs => by
        have hs' := hSub (Ioo_subset_Ioc_self hs)
        rw [show (Vc s : Torus2 → OneFormVal W) = ψ s from funext (hV s hs')]
        exact (contDiff_torusLift_slice hEq.1 hs').of_le (by simp))
      (fun s hs => by
        have hs' := Ioo_subset_Ioo_right ht.2 hs
        have hs'' := Ioo_subset_Ioc_self hs'
        refine ⟨Q s, hD s hs', fun y => ?_⟩
        rw [hQ s hs'' y, show (Vc s : Torus2 → OneFormVal W) = ψ s from funext (hV s hs'')]) x
    rw [hV t ht x] at h
    exact h.trans (intervalIntegral.integral_congr_Ioo_of_le ht.1.le hRowEq)

end YangMillsGlobal.Proofs

end
