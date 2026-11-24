module

public import YangMillsGlobal.Heat.StationaryMehlerClosedSource
public import YangMillsGlobal.Heat.StationaryMehlerRemainderIntegrability

import YangMillsGlobal.Heat.ActualRayCurvatureNorm
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.InverseRayTransportDerivatives
import YangMillsGlobal.Heat.StationaryMehlerActualAnnulus
import YangMillsGlobal.Heat.StationaryMehlerClosedSourceTransport
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantGradientEnergy
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison

/-! # Initial-time Gaussian bound for the actual curvature column

The closed-source kernel estimate descends to the canonical time-zero trace.
The estimate uses one finite real prefactor over all short terminal lags. -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Real short-time Gaussian bound for the canonical time-zero trace and its first
covariant terminal derivative, in the centered plane cell. -/
theorem exists_norm_curvatureKernelTimeZeroTrace_terminalWord_le_gaussian
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, t ≤ 1 →
      ∀ y z : Fin 2 → ℝ, (∀ i, |z i| < Real.pi) → ∀ w : List (Fin 2), w.length ≤ 1 →
        ‖covariantDerivativeKernelWord (oneFormAct S.bracket) (B t)
            (Proofs.curvatureKernelTimeZeroTrace q t (torusProj y)) w (torusProj (y + z))‖ ≤
          C * (t ^ (-((w.length : ℝ) + 2) / 2) * Real.exp (-(c * ‖z‖ ^ 2 / t))) := by
  obtain ⟨C₀, c, C₁, hc, _, hKernel⟩ :=
    (Proofs.eventually_exists_timeZeroTrace_curvatureKernel_gaussian S).exists
  let F (r : ℝ) := curvature S (B r)
  let A := ENNReal.ofReal C₁ * gronwallFactor C₀ F 0 T * (1 + curvNorm S B F 0 T 1)
  have hG : gronwallFactor C₀ F 0 T ≠ ⊤ := by
    have hF := twoFormL1LinfNorm_curvature_ne_top S hT hB
    unfold gronwallFactor ennrealExpMul
    rw [ite_eq_right hF]
    exact ENNReal.ofReal_ne_top
  have hF : curvNorm S B F 0 T 1 ≠ ⊤ :=
    ne_top_of_le_ne_top (curvNorm_ne_top_of_isYMFlowOn S hT hB)
      (curvNorm_mono_k S B F 0 T (by norm_num))
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hF⟩)
  refine ⟨c, A.toReal, hc, ENNReal.toReal_nonneg, ?_⟩
  intro t ht ht₁ y z hz w hw
  obtain ⟨K, _, _, hLim, hBound⟩ := hKernel hB hq t ht ht₁
  have hK : Proofs.curvatureKernelTimeZeroTrace q t (torusProj y) = K 0 (torusProj y) :=
    funext fun x => Proofs.curvatureKernelTimeZeroTrace_eq_of_tendsto (hLim (torusProj y) x)
  rw [hK]
  have h := hBound (torusProj y) (torusProj (y + z)) w hw
  rw [Proofs.dist_torusProj_add_eq_norm_of_abs_lt_pi y z hz] at h
  have hN : 0 ≤ t ^ (-((w.length : ℝ) + 2) / 2) * Real.exp (-(c * ‖z‖ ^ 2 / t)) :=
    mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_nonneg _)
  simpa only [ENNReal.toReal_ofReal hN, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (norm_nonneg _)] using
    (ENNReal.toReal_mono (ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top) h)

/-- Gaussian estimates for the actual time-zero column and its first ordinary
spatial derivatives in the inverse ray frame, before multiplying by cutoffs. -/
theorem exists_norm_adjoint_transportAlongRay_timeZeroTrace_column_and_partial_le_gaussian
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ t ∈ Ioo 0 T, t ≤ 1 →
      ∀ y z : Fin 2 → ℝ, (∀ i, |z i| < Real.pi) → ∀ e : OneFormVal 𝔤,
      let _ : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
      let D := oneFormDiagonalAction S.bracket
      let P (x : Fin 2 → ℝ) := transportAlongRay D
        (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left)
          hB.1.continuousOn y t x 1
      let U (x : Fin 2 → ℝ) := (P x).adjoint
        (Proofs.curvatureKernelTimeZeroTrace q t (torusProj y) (torusProj (y + x)) e)
      let G := Real.exp (-(c * ‖z‖ ^ 2 / t))
      ‖U z‖ ≤ C * (t ^ (-1 : ℝ) * G) * ‖e‖ ∧
        ∀ j, ‖planePartialV j U z‖ ≤
          C * ((t ^ (-1 : ℝ) + t ^ (-(3 / 2) : ℝ)) * G) * ‖e‖ := by
  obtain ⟨c, C₀, hc, hC₀, hWord⟩ :=
    exists_norm_curvatureKernelTimeZeroTrace_terminalWord_le_gaussian S hT hB hq
  obtain ⟨A, F, hA, hF, hBt, hFt⟩ := exists_uniform_timeDerivative_and_curvature_bounds S hT hB
  let D := oneFormDiagonalAction S.bracket
  let L := ‖D.toContinuousBilinearMap‖
  let R := 2 * Real.pi
  let M := L * (A + R * F)
  let C := C₀ + M * C₀
  have hL : 0 ≤ L := norm_nonneg _
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hMC : 0 ≤ M * C₀ := mul_nonneg hM hC₀
  have hC : 0 ≤ C := add_nonneg hC₀ hMC
  refine ⟨c, C, hc, hC, ?_⟩
  intro t ht ht₁ y z hz e _ D' P U G
  let Q := Proofs.curvatureKernelTimeZeroTrace q t (torusProj y)
  let W (x : Torus2) := Q x e
  let x := torusProj (y + z)
  have ht' : t ∈ Ioc 0 T := Ioo_subset_Ioc_self ht
  have htLag : t ∈ Ioo 0 (T - 0) := by simpa only [sub_zero] using ht
  have htC : t ∈ Icc 0 (T - 0) := Ioo_subset_Icc_self htLag
  let Y₀ := t ^ (-1 : ℝ) * G
  let Y₁ := t ^ (-(3 / 2) : ℝ) * G
  have hY₀ : 0 ≤ Y₀ := mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_nonneg _)
  have hY₁ : 0 ≤ Y₁ := mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_nonneg _)
  have hQ : ContDiff ℝ 1 (Q ∘ torusProj) :=
    ((Proofs.contDiff_curvatureKernelTimeZeroTrace S hB hq ht').comp
      (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hW : ContDiff ℝ 1 (W ∘ torusProj) :=
    (ContinuousLinearMap.apply ℝ (OneFormVal 𝔤) e).contDiff.comp hQ
  have hSkew := oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left
  have hBracket (a b : 𝔤) :
      D.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap a b) =
        (D.toContinuousBilinearMap a).comp (D.toContinuousBilinearMap b) -
          (D.toContinuousBilinearMap b).comp (D.toContinuousBilinearMap a) := by
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro j
    exact S.bracket_act a b (v j)
  have hIso (a : OneFormVal 𝔤) : ‖(P z).adjoint a‖ = ‖a‖ :=
    norm_adjoint_transportAlongRay_apply D hSkew hB.1.continuousOn y z htC a
  have hU : ‖U z‖ = ‖W x‖ := hIso (W x)
  have hW₀ : ‖W x‖ ≤ C₀ * Y₀ * ‖e‖ := by
    have hk := hWord t ht' ht₁ y z hz [] (by simp)
    have hExp : -((([] : List (Fin 2)).length : ℝ) + 2) / 2 = -1 := by norm_num
    rw [hExp, covariantDerivativeKernelWord] at hk
    exact (Q x).le_opNorm e |>.trans (mul_le_mul_of_nonneg_right hk (norm_nonneg e))
  refine ⟨?_, fun j => ?_⟩
  · rw [hU]
    exact hW₀.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hMC) hY₀) (norm_nonneg e))
  have hCovD : covD D (B t) j W x =
      covariantDerivativeKernelWord (oneFormAct S.bracket) (B t) Q [j] x e := by
    apply PiLp.ext
    intro i
    rw [covD_oneFormDiagonalAction_apply S.bracket hW]
    exact (Proofs.covariantDerivativeKernelWord_singleton_oneFormAct_apply
      S (B t) hQ j i x e).symm
  have hW₁ : ‖covD D (B t) j W x‖ ≤ C₀ * Y₁ * ‖e‖ := by
    have hk := hWord t ht' ht₁ y z hz [j] (by simp)
    have hExp : -((([j] : List (Fin 2)).length : ℝ) + 2) / 2 = -(3 / 2) := by norm_num
    rw [hExp] at hk
    rw [hCovD]
    exact ((covariantDerivativeKernelWord (oneFormAct S.bracket) (B t) Q [j] x).le_opNorm e).trans
      (mul_le_mul_of_nonneg_right hk (norm_nonneg e))
  let I := actualRayCurvatureIntegral D S.bracket.toContinuousBilinearMap hSkew
    hB.1.continuousOn y t j
  have hI : ‖I z‖ ≤ M := by
    have h := norm_actualRayCurvatureIntegral_le_time_curvature_L1
      S D hSkew hB.1 y htLag j z
      (a := fun _ => A) (f := fun _ => F) intervalIntegrable_const intervalIntegrable_const
      (fun s hs x' => hBt s ⟨hs.1, (by linarith [hs.2, ht.2])⟩ x' j)
      (fun s hs x' i => hFt s ⟨hs.1.le, (by linarith [hs.2, ht.2])⟩ x' i j)
    have hDist : (∑ i : Fin 2, |z i|) ≤ R := by
      dsimp only [R]
      rw [Fin.sum_univ_two]
      linarith [(hz 0).le, (hz 1).le]
    have hInt : t⁻¹ * (∫ _ in (0 : ℝ)..(0 + t), F) = F := by
      rw [intervalIntegral.integral_const, zero_add, sub_zero, smul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul]
    rw [mul_assoc (∑ i : Fin 2, |z i|), hInt, intervalIntegral.integral_const,
      zero_add, sub_zero, smul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht₁ hA)
        (mul_le_mul_of_nonneg_right hDist hF)) hL)
  have hline : HasDerivAt (fun u : ℝ => y + z + u • (Pi.single j (1 : ℝ) : Fin 2 → ℝ))
      (Pi.single j 1) 0 := by
    simpa only [id, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : Fin 2 → ℝ)).const_add (y + z)
  have hWd := hW.differentiable (by simp) (y + z)
  have hWd' : HasFDerivAt (W ∘ torusProj) (fderiv ℝ (W ∘ torusProj) (y + z))
      (y + z + (0 : ℝ) • Pi.single j 1) := by
    simpa only [zero_smul, add_zero] using hWd.hasFDerivAt
  have hLineW : HasDerivAt (fun u : ℝ => W (torusProj (y + z + u • Pi.single j 1)))
      (torusPartial j W x) 0 := by
    rw [torusPartial_torusProj hWd j]
    exact hWd'.comp_hasDerivAt (0 : ℝ) hline
  have hDeriv := hasDerivAt_adjoint_transportAlongRay_apply_space D
    S.bracket.toContinuousBilinearMap hSkew hBracket hB.1 y hT htC z j hLineW
  have hSingle (u : ℝ) : u • (Pi.single j (1 : ℝ) : Fin 2 → ℝ) = Pi.single j u := by
    funext k
    by_cases hk : k = j
    · subst k
      simp
    · simp [Pi.single_eq_of_ne hk]
  have hCurve (u : ℝ) :
      (P (z + u • Pi.single j 1)).adjoint (W (torusProj (y + z + u • Pi.single j 1))) =
        U (z + Pi.single j u) := by
    simp only [hSingle, add_assoc, U, W, Q]
  have hU₁ : planePartialV j U z =
      (P z).adjoint (covD D (B t) j W x) - I z ((P z).adjoint (W x)) := by
    unfold planePartialV
    rw [← funext hCurve]
    simpa only [zero_smul, add_zero, zero_add, D, D', I, P, x, covD,
      LinearMap.toContinuousBilinearMap_apply] using hDeriv.deriv
  rw [hU₁]
  calc
    _ ≤ ‖(P z).adjoint (covD D (B t) j W x)‖ + ‖I z ((P z).adjoint (W x))‖ := norm_sub_le _ _
    _ ≤ C₀ * Y₁ * ‖e‖ + M * (C₀ * Y₀ * ‖e‖) := by
      rw [hIso]
      refine add_le_add hW₁ ((I z).le_opNorm _ |>.trans ?_)
      rw [hIso]
      exact mul_le_mul hI hW₀ (norm_nonneg _) hM
    _ = (C₀ * Y₁ + M * C₀ * Y₀) * ‖e‖ := by ring
    _ ≤ (C * Y₁ + C * Y₀) * ‖e‖ :=
      mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hMC) hY₁)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀) hY₀)) (norm_nonneg e)
    _ = _ := by dsimp only [Y₀, Y₁]; ring

private theorem planePartialV_congr_eventuallyEq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : (Fin 2 → ℝ) → E} {z : Fin 2 → ℝ} (h : f =ᶠ[𝓝 z] g) (j : Fin 2) :
    planePartialV j f z = planePartialV j g z := by
  have hSingle : Continuous (fun r : ℝ => (Pi.single j r : Fin 2 → ℝ)) :=
    continuous_pi fun i => by
      by_cases hi : i = j
      · subst i
        have hFun : (fun r : ℝ => (Pi.single j r : Fin 2 → ℝ) j) = id := by
          funext r
          simp only [Pi.single_eq_same, id]
        rw [hFun]
        exact continuous_id
      · simpa only [Pi.single_eq_of_ne hi] using
          (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  have hCont : Continuous (fun r : ℝ => z + Pi.single j r) := continuous_const.add hSingle
  have hLine : Tendsto (fun r : ℝ => z + Pi.single j r) (𝓝 0) (𝓝 z) := by
    simpa only [Pi.single_zero, add_zero] using
      hCont.continuousAt (x := (0 : ℝ)).tendsto
  have hEq : (fun r : ℝ => f (z + Pi.single j r)) =ᶠ[𝓝 0]
      (fun r : ℝ => g (z + Pi.single j r)) := hLine.eventually h
  exact hEq.deriv_eq

/-- The same Gaussian bounds in the actual localized ray frame on the
cutoff plateau. Equality on a neighborhood preserves the ordinary derivative. -/
theorem exists_norm_localizedRayTransport_timeZeroTrace_column_and_partial_le_gaussian
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (ψ : (Fin 2 → ℝ) → ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ t ∈ Ioo 0 T, t ≤ 1 →
      ∀ y z : Fin 2 → ℝ, (∀ i, |z i| < Real.pi) →
      (∀ᶠ x in 𝓝 (torusProj (y + z)), ψ (centredCellLift y x - y) = 1) →
      ∀ e : OneFormVal 𝔤,
      let _ : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
      let D := oneFormDiagonalAction S.bracket
      let P := localizedRayTransportOperator D
        (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left)
          hB.1.continuousOn ψ y t
      let U (x : Fin 2 → ℝ) := (P (torusProj (y + x))).adjoint
        (Proofs.curvatureKernelTimeZeroTrace q t (torusProj y) (torusProj (y + x)) e)
      let G := Real.exp (-(c * ‖z‖ ^ 2 / t))
      ‖U z‖ ≤ C * (t ^ (-1 : ℝ) * G) * ‖e‖ ∧
        ∀ j, ‖planePartialV j U z‖ ≤ C * ((t ^ (-1 : ℝ) + t ^ (-(3 / 2) : ℝ)) * G) * ‖e‖ := by
  obtain ⟨c, C, hc, hC, hBounds⟩ :=
    exists_norm_adjoint_transportAlongRay_timeZeroTrace_column_and_partial_le_gaussian S hT hB hq
  refine ⟨c, C, hc, hC, ?_⟩
  intro t ht ht₁ y z hz hPlateau e _ D P U G
  let V₀ (w : Fin 2 → ℝ) := ((transportAlongRay D
    (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left)
      hB.1.continuousOn y t w 1).adjoint)
        (Proofs.curvatureKernelTimeZeroTrace q t (torusProj y) (torusProj (y + w)) e)
  have hAdd : Continuous (fun w : Fin 2 → ℝ => y + w) := continuous_const.add continuous_id
  have hAddLim := hAdd.continuousAt (x := z).tendsto
  have hProj : Continuous (fun w : Fin 2 → ℝ => torusProj (y + w)) :=
    torusProj_isOpenQuotientMap.continuous.comp hAdd
  have hNear : U =ᶠ[𝓝 z] V₀ := by
    filter_upwards [hAddLim.eventually (eventually_centredCellLift_torusProj hz),
      hProj.continuousAt (x := z).tendsto.eventually hPlateau] with w hCell hψ
    have hSub : centredCellLift y (torusProj (y + w)) - y = w := by
      rw [hCell, add_sub_cancel_left]
    have hψ' : ψ w = 1 := by simpa only [hSub] using hψ
    simp only [U, P, V₀, localizedRayTransportOperator, hSub, hψ', one_smul]
  obtain ⟨hValue, hPartial⟩ := hBounds t ht ht₁ y z hz e
  refine ⟨?_, fun j => ?_⟩
  · rw [hNear.self_of_nhds]
    exact hValue
  rw [planePartialV_congr_eventuallyEq hNear j]
  exact hPartial j

end YangMillsGlobal

end
