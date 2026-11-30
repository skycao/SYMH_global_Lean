/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.ParametrixLeadingGradient
public import YangMillsGlobal.Heat.TerminalCurvatureDifferenceBounds
public import YangMillsGlobal.Heat.OperatorColumnLaplacian
public import YangMillsGlobal.Heat.KernelCurvatureDifference
public import YangMillsGlobal.YMFlow.Bracket

import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.StationaryMehlerClosedSourceTransport
import YangMillsGlobal.Prelim.CovariantCommutators

/-! # The first terminal derivative of the curvature leading parametrix -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ 𝔤] in
private theorem scalarTerminalWord_apply_of_action
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔤) {P : Torus2 → E →L[ℝ] E}
    (hP : ContDiff ℝ 1 (P ∘ torusProj)) (j : Fin 2) (x : Torus2) (e : E) :
    covariantDerivativeKernelWord act A P [j] x e =
      covD act A j (fun z => P z e) x := by
  change covDTerminalKernel (kernelConnection act A j) j P x e = _
  rw [covDTerminalKernel_apply _ hP]
  rfl

private theorem curvatureTerminalWord_sub_scalar_of_action
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔤) {P : Torus2 → E →L[ℝ] E}
    {Q : Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hP : ContDiff ℝ 1 (P ∘ torusProj)) (hQ : ContDiff ℝ 1 (Q ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    covariantDerivativeKernelWord (oneFormAct act) A
        (fun z => Q z - oneFormHeatKernel (P z)) [j] x =
      covariantDerivativeKernelWord (oneFormAct act) A Q [j] x -
        oneFormHeatKernel (covariantDerivativeKernelWord act A P [j] x) := by
  let liftKernel : (E →L[ℝ] E) →L[ℝ] (OneFormVal E →L[ℝ] OneFormVal E) :=
    oneFormHeatKernel (E := E)
  have hP' : ContDiff ℝ 1 ((fun z => oneFormHeatKernel (P z)) ∘ torusProj) := by
    change ContDiff ℝ 1 (liftKernel ∘ (P ∘ torusProj))
    exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := 1) (E := E →L[ℝ] E)
      (F := OneFormVal E →L[ℝ] OneFormVal E) liftKernel).comp hP
  have hD : ContDiff ℝ 1 ((fun z => Q z - oneFormHeatKernel (P z)) ∘ torusProj) :=
    hQ.sub hP'
  apply ContinuousLinearMap.ext
  intro e
  apply PiLp.ext
  intro i
  let evalComponent : (OneFormVal E →L[ℝ] OneFormVal E) →L[ℝ] E :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).comp (ContinuousLinearMap.apply ℝ _ e)
  have hQi : ContDiff ℝ 1 ((fun z => Q z e i) ∘ torusProj) := by
    change ContDiff ℝ 1 (evalComponent ∘ (Q ∘ torusProj))
    exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := 1)
      (E := OneFormVal E →L[ℝ] OneFormVal E) (F := E) evalComponent).comp hQ
  let L : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (e i)
  have hPi : ContDiff ℝ 1 ((fun z => P z (e i)) ∘ torusProj) := by
    change ContDiff ℝ 1 (L ∘ (P ∘ torusProj))
    exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := 1) (E := E →L[ℝ] E) (F := E) L).comp hP
  rw [covariantDerivativeKernelWord_singleton_oneFormAct_apply_of_act act A hD]
  simp only [sub_apply, PiLp.sub_apply, oneFormHeatKernel_apply]
  change covD act A j ((fun z => Q z e i) - (fun z => P z (e i))) x = _
  rw [covD_sub_of_contDiff act A hQi hPi,
    covariantDerivativeKernelWord_singleton_oneFormAct_apply_of_act act A hQ j i x e,
    scalarTerminalWord_apply_of_action act A hP j x (e i)]
  rfl

/-- Generic finite-dimensional skew-action version of the positive-source curvature
parametrix length-one terminal-gradient estimate. -/
theorem exists_eventually_norm_curvatureParametrix_terminalGradient_le_of_skewAction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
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
      ∀ {s t T : ℝ} (hs : 0 < s) (_hst : s < t) (_ht : t ≤ T) (_hT : T ≤ 1)
        {α L : ℝ} (_hα : α ∈ Icc (0 : ℝ) 1) (_hL : 1 ≤ L)
        {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
        (_hNorm : (ENNReal.ofReal (T ^ ((1 - α) / 2)) *
          curvNorm S B (fun u x i j => u ^ (-(1 - α) / 2) • curvature S (B u) x i j)
            0 T 1) ^ 2 ≤ ENNReal.ofReal L)
        {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
        (_hp : IsCovHeatKernel act T B p)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
        (_hq : IsCovHeatKernelCurv S act T B q)
        (y : Fin 2 → ℝ) {ψ : (Fin 2 → ℝ) → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
        {ρ : ℝ} (_hρ : ρ < Real.pi)
        (_hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
        (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1) (j : Fin 2) (x : Torus2),
        let hsub : Icc s T ⊆ Ioc 0 T := fun _ hz => ⟨hs.trans_le hz.1, hz.2⟩
        let hBc := hB.1.continuousOn.mono (prod_mono hsub Subset.rfl)
        let τ := t - s
        let R := localizedRayTransportOperator act hSkew hBc ψ y τ x
        let k := torusPartial j (torusHeatKernel τ) (x - torusProj y) *
          χ (centredCellLift y x - y)
        let F := fun u => curvature S (B u)
        let A := ∫ u in s..t, ⨆ z : Torus2, ‖covDivCurvature S (B u) z‖
        let V := Real.sqrt (∫ u in s..t, (⨆ z : Torus2, ‖F u z 0 1‖) ^ 2)
        let N := L * (T⁻¹ * τ) ^ (1 - α) * s ^ (-α) * τ ^ α +
          (A + V) * Real.sqrt τ
        ENNReal.ofReal ‖covariantDerivativeKernelWord (oneFormAct act) (B t)
            (fun z => q s (torusProj y) t z) [j] x - k • oneFormHeatKernel R‖ ≤
          ENNReal.ofReal C * gronwallFactor C₀ F s t *
            (ENNReal.ofReal N * (1 + curvNorm S B F s t 0) + curvNorm S B F s t 1) *
            ENNReal.ofReal
              (Real.exp (-(c * dist x (torusProj y) ^ 2 / τ)) / (τ * Real.sqrt τ)) := by
  have hLie (X Y : 𝔤) (v : E) :
      act (S.bracket X Y) v = act X (act Y v) - act Y (act X v) := by
    have h := congrArg (fun f : E →L[ℝ] E => f v) (hBracket X Y)
    simpa using h
  obtain ⟨cD, hcD, hDiff⟩ :=
    exists_eventually_norm_terminal_curvatureKernelDifference_word_le_gaussian
      S act hLie hSkew
  obtain ⟨Cp, hCp, hScalar⟩ :=
    exists_norm_covD_isCovHeatKernel_sub_leading_le_strongerCurvNorm
      (E := E) hr hχs hχ hNear hχ₁ S
  let c := min cD (1 / 64)
  have hc := lt_min hcD (by norm_num : (0 : ℝ) < 1 / 64)
  let Cₛ := Cp * (1 + ‖act.toContinuousBilinearMap‖) ^ 3
  have hCₛ : 0 < Cₛ := by dsimp only [Cₛ]; positivity
  refine ⟨c, hc, ?_⟩
  filter_upwards [hDiff, eventually_ge_atTop (0 : ℝ)] with C₀ hDiff hC₀
  obtain ⟨Cd, hCd, hDiff⟩ := hDiff 1 (Or.inl rfl)
  refine ⟨Cₛ + 2 * Cd, by positivity, ?_⟩
  intro s t T hs hst ht hT α L hα hL B hB hNorm p hp q hq y ψ hψ ρ hρ hψρ hψχ j x
    hsub hBc τ R k F A V N
  let P (z : Torus2) := p s (torusProj y) t z
  let Q (z : Torus2) := q s (torusProj y) t z
  let Pj := covariantDerivativeKernelWord act (B t) P [j] x
  let Qj := covariantDerivativeKernelWord (oneFormAct act) (B t) Q [j] x
  let Dj := covariantDerivativeKernelWord (oneFormAct act) (B t)
    (fun z => Q z - oneFormHeatKernel (P z)) [j] x
  let A₀ := curvNorm S B F s t 0
  let A₁ := curvNorm S B F s t 1
  let G := Real.exp (-(c * dist x (torusProj y) ^ 2 / τ)) / (τ * Real.sqrt τ)
  let Gr := gronwallFactor C₀ F s t
  have hτ : 0 < τ := sub_pos.2 hst
  have hτ₁ : τ ≤ 1 := by dsimp only [τ]; linarith
  have hden : 0 < τ * Real.sqrt τ := mul_pos hτ (Real.sqrt_pos.2 hτ)
  have hG : 0 ≤ G := div_nonneg (Real.exp_nonneg _) hden.le
  have hGr : 1 ≤ Gr := one_le_gronwallFactor hC₀ F s t
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg_of_forall hst.le
    (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _)
  have hN : 0 ≤ N := by
    dsimp only [N]
    have hL₀ : 0 ≤ L := zero_le_one.trans hL
    have hT₀ : 0 < T := hs.trans (hst.trans_le ht)
    have hV : 0 ≤ V := Real.sqrt_nonneg _
    positivity
  have hLift : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 2 → ℝ => (s, y, t, z)) :=
    contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hP : ContDiff ℝ 1 (P ∘ torusProj) :=
    (hp.1.comp_contDiff hLift (fun _ => ⟨hs, hst, ht⟩)).of_le (by simp)
  have hQ : ContDiff ℝ 1 (Q ∘ torusProj) :=
    (hq.1.comp_contDiff hLift (fun _ => ⟨hs, hst, ht⟩)).of_le (by simp)
  have hSplit : Dj = Qj - oneFormHeatKernel Pj :=
    curvatureTerminalWord_sub_scalar_of_action act (B t) hP hQ j x
  have hGauss {a : ℝ} (hca : c ≤ a) :
      Real.exp (-(a * dist x (torusProj y) ^ 2 / τ)) / (τ * Real.sqrt τ) ≤ G := by
    apply div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hden.le
    exact neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hca (sq_nonneg _)) hτ.le)
  have hS : ‖Pj - k • R‖ ≤ Cₛ * (N * (1 + A₀.toReal)) * G := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro e
    have h := hScalar act hSkew hBracket hs hst ht hT hα hL hB hNorm hp y e hψ hρ hψρ hψχ j x
    change ‖covD act (B t) j (fun z => P z e) x - k • R e‖ ≤
      Cₛ * (1 + A₀.toReal) * ‖e‖ *
        Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ)) *
          (N / (τ * Real.sqrt τ)) at h
    rw [sub_apply, smul_apply, scalarTerminalWord_apply_of_action act (B t) hP j x e]
    calc
      _ ≤ _ := h
      _ = Cₛ * (N * (1 + A₀.toReal)) *
          (Real.exp (-((1 / 64 : ℝ) * dist x (torusProj y) ^ 2 / τ)) /
            (τ * Real.sqrt τ)) * ‖e‖ := by
        have hexp : -dist x (torusProj y) ^ 2 / (64 * τ) =
            -((1 / 64 : ℝ) * dist x (torusProj y) ^ 2 / τ) := by
          rw [div_mul_eq_div_div]
          ring
        rw [← dist_eq_norm, hexp]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hGauss (min_le_right _ _)) (by positivity))
        (norm_nonneg _)
  have hDE : ENNReal.ofReal ‖Dj‖ ≤
      ENNReal.ofReal (2 * Cd) * Gr * A₁ * ENNReal.ofReal G := by
    have h := hDiff hs hst ht hτ₁ hB hp hq (torusProj y) x [j] rfl
    change ENNReal.ofReal ‖Dj‖ ≤
      ENNReal.ofReal Cd * Gr * A₁ * (1 + A₁ ^ (1 - 1)) *
        ENNReal.ofReal
          (Real.exp (-(cD * dist x (torusProj y) ^ 2 / τ)) /
            Real.sqrt τ ^ (1 + 2)) at h
    rw [Nat.sub_self, pow_zero, one_add_one_eq_two,
      show (1 + 2 : ℕ) = 3 by decide, pow_succ (Real.sqrt τ) 2,
      Real.sq_sqrt hτ.le] at h
    refine (h.trans (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (hGauss (min_le_left _ _))))).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    ac_rfl
  have hSE : ENNReal.ofReal ‖oneFormHeatKernel (Pj - k • R)‖ ≤
      ENNReal.ofReal Cₛ * (ENNReal.ofReal N * (1 + A₀)) * ENNReal.ofReal G := by
    refine (ENNReal.ofReal_le_ofReal ((norm_oneFormHeatKernel_le _).trans hS)).trans ?_
    rw [ENNReal.ofReal_mul' hG, ENNReal.ofReal_mul hCₛ.le, ENNReal.ofReal_mul hN,
      ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one]
    exact mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' le_rfl
      (add_le_add le_rfl ENNReal.ofReal_toReal_le))) le_rfl
  have hEq : Qj - k • oneFormHeatKernel R =
      Dj + oneFormHeatKernel (Pj - k • R) := by
    rw [hSplit, map_sub, map_smul]
    abel
  rw [show covariantDerivativeKernelWord (oneFormAct act) (B t)
    (fun z => q s (torusProj y) t z) [j] x = Qj from rfl, hEq]
  refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  let C' := Cₛ + 2 * Cd
  have h1 : ENNReal.ofReal Cₛ ≤ ENNReal.ofReal C' * Gr := by
    calc
      _ ≤ ENNReal.ofReal C' := ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_right (by positivity))
      _ ≤ _ := le_mul_of_one_le_right' hGr
  have h2 : ENNReal.ofReal (2 * Cd) ≤ ENNReal.ofReal C' :=
    ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hCₛ.le)
  calc
    _ ≤ ENNReal.ofReal C' * Gr * A₁ * ENNReal.ofReal G +
        ENNReal.ofReal C' * Gr * (ENNReal.ofReal N * (1 + A₀)) * ENNReal.ofReal G :=
      add_le_add
        (hDE.trans (mul_le_mul' (mul_le_mul' (mul_le_mul' h2 le_rfl) le_rfl) le_rfl))
        (hSE.trans (mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl))
    _ = _ := by rw [← add_mul, ← mul_add, add_comm A₁]

/-- The length-one terminal estimate of TeX 5175–5182 for the curvature
kernel with Lie algebra coefficients. The flat term contains the actual
ray transport on the one-form fiber. -/
theorem exists_eventually_norm_curvatureParametrix_terminalGradient_le
    {r : ℝ} (hr : 0 < r) {χ : (Fin 2 → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hNear : ∀ z, ‖z‖ < r → χ z = 1) (hχ₁ : ∀ z, |χ z| ≤ 1) (S : YMHSetting n 𝔤 V) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ C₀ : ℝ in atTop, ∃ C : ℝ, 0 < C ∧
      ∀ {s t T : ℝ} (hs : 0 < s) (_hst : s < t) (_ht : t ≤ T) (_hT : T ≤ 1)
        {α L : ℝ} (_hα : α ∈ Icc (0 : ℝ) 1) (_hL : 1 ≤ L)
        {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
        (_hNorm : (ENNReal.ofReal (T ^ ((1 - α) / 2)) *
          curvNorm S B (fun u x i j => u ^ (-(1 - α) / 2) • curvature S (B u) x i j)
            0 T 1) ^ 2 ≤ ENNReal.ofReal L)
        {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤} (_hp : IsCovHeatKernel S.bracket T B p)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
        (_hq : IsCovHeatKernelCurv S S.bracket T B q)
        (y : Fin 2 → ℝ) {ψ : (Fin 2 → ℝ) → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
        {ρ : ℝ} (_hρ : ρ < Real.pi) (_hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
        (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1) (j : Fin 2) (x : Torus2),
        let hsub : Icc s T ⊆ Ioc 0 T := fun _ hz => ⟨hs.trans_le hz.1, hz.2⟩
        let hBc := hB.1.continuousOn.mono (prod_mono hsub Subset.rfl)
        let τ := t - s
        let R := localizedRayTransportOperator S.bracket S.inner_bracket_left hBc ψ y τ x
        let k := torusPartial j (torusHeatKernel τ) (x - torusProj y) *
          χ (centredCellLift y x - y)
        let F := fun u => curvature S (B u)
        let A := ∫ u in s..t, ⨆ z : Torus2, ‖covDivCurvature S (B u) z‖
        let V := Real.sqrt (∫ u in s..t, (⨆ z : Torus2, ‖F u z 0 1‖) ^ 2)
        let N := L * (T⁻¹ * τ) ^ (1 - α) * s ^ (-α) * τ ^ α + (A + V) * Real.sqrt τ
        ENNReal.ofReal ‖covariantDerivativeKernelWord (oneFormAct S.bracket) (B t)
            (fun z => q s (torusProj y) t z) [j] x - k • oneFormHeatKernel R‖ ≤
          ENNReal.ofReal C * gronwallFactor C₀ F s t *
            (ENNReal.ofReal N * (1 + curvNorm S B F s t 0) + curvNorm S B F s t 1) *
            ENNReal.ofReal
              (Real.exp (-(c * dist x (torusProj y) ^ 2 / τ)) / (τ * Real.sqrt τ)) := by
  have hBracket (X Y : 𝔤) :
      S.bracket.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
        (S.bracket.toContinuousBilinearMap X).comp (S.bracket.toContinuousBilinearMap Y) -
          (S.bracket.toContinuousBilinearMap Y).comp (S.bracket.toContinuousBilinearMap X) := by
    ext e
    exact S.bracket_act X Y e
  exact exists_eventually_norm_curvatureParametrix_terminalGradient_le_of_skewAction
    hr hχs hχ hNear hχ₁ S S.bracket S.inner_bracket_left hBracket

end YangMillsGlobal.Proofs

end
