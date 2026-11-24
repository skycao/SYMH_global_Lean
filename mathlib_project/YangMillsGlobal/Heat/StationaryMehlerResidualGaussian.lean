module

public import YangMillsGlobal.Heat.StationaryMehlerInitialGaussian

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.OperatorColumnLaplacian
import YangMillsGlobal.Heat.StationaryMehlerActualAnnulus
import YangMillsGlobal.Heat.StationaryMehlerDuhamelPairing
import YangMillsGlobal.Heat.StationaryMehlerGreenIdentity
import YangMillsGlobal.Heat.StationaryMehlerIntegrationByParts
import YangMillsGlobal.Heat.StationaryMehlerLocalized
import YangMillsGlobal.Heat.StationaryMehlerRemainderDuhamelBounds
import YangMillsGlobal.Prelim.CovariantCommutators

/-! # Gaussian control of the localized Mehler forcing

The short-time Gaussian profiles of the actual and model columns control the
integrability of their residual in the Duhamel formula, TeX L5946–5975. -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal

private theorem exists_uniform_norm_cutoff_partials_and_lap
    {χ : (Fin 2 → ℝ) → ℝ} (hχ : ContDiff ℝ 2 χ) (hK : HasCompactSupport χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ tsupport χ,
      ‖χ z‖ ≤ M ∧ (∀ j, ‖planePartial j χ z‖ ≤ M) ∧
        ‖planeLap χ z‖ ≤ M ∧ ‖planeAngularV χ z‖ ≤ M := by
  have h₁ : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hP (j : Fin 2) : Continuous (planePartial j χ) := continuous_planePartialV h₁ j
  have hLap : Continuous (planeLap χ) := by
    unfold planeLap
    exact continuous_finsetSum _ fun j _ =>
      continuous_planePartialV (contDiff_planePartialV hχ j) j
  have hAng : Continuous (planeAngularV χ) := continuous_planeAngularV h₁
  let f (z : Fin 2 → ℝ) :=
    ‖χ z‖ + (‖planePartial 0 χ z‖ + ‖planePartial 1 χ z‖) +
      ‖planeLap χ z‖ + ‖planeAngularV χ z‖
  have hf : Continuous f :=
    ((hχ.continuous.norm.add ((hP 0).norm.add (hP 1).norm)).add hLap.norm).add hAng.norm
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z hz => ?_⟩
  have h := (hM z hz).trans (le_max_left M 0)
  rw [Real.norm_of_nonneg (by dsimp only [f]; positivity)] at h
  dsimp only [f] at h
  have hχ₀ := norm_nonneg (χ z)
  have hP₀ := norm_nonneg (planePartial 0 χ z)
  have hP₁ := norm_nonneg (planePartial 1 χ z)
  have hL₀ := norm_nonneg (planeLap χ z)
  have hA₀ := norm_nonneg (planeAngularV χ z)
  refine ⟨by linarith, ?_, by linarith, by linarith⟩
  have h0 : ‖planePartial 0 χ z‖ ≤ max M 0 := by linarith
  have h1 : ‖planePartial 1 χ z‖ ≤ max M 0 := by linarith
  intro j
  fin_cases j
  · exact h0
  · exact h1

private theorem covLap_leftOperatorAct_apply_const
    {𝔤 E : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ 1 (A ∘ torusProj))
    {P : Torus2 → E →L[ℝ] E} (hP : ContDiff ℝ 2 (P ∘ torusProj))
    (x : Torus2) (e : E) :
    covLap (leftOperatorAct act) A P x e = covLap act A (fun y => P y e) x := by
  have hP₀ (j : Fin 2) : torusPartial j (fun _ : Torus2 => e) = 0 := by
    funext y
    simp only [torusPartial, deriv_const, Pi.zero_apply]
  have hLap : flatLap (fun _ : Torus2 => e) x = 0 := by
    simp only [flatLap, torusPartial, deriv_const, Finset.sum_const_zero]
  have h := covLap_operator_apply act hA hP (v := fun _ : Torus2 => e)
    (by simpa only [Function.comp_def] using (contDiff_const :
      ContDiff ℝ 2 (fun _ : Fin 2 → ℝ => e))) x
  simpa only [hP₀, Pi.zero_apply, map_zero, Finset.sum_const_zero, smul_zero, add_zero,
    hLap] using h.symm

private theorem norm_planeAngularV_le_of_partials {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : (Fin 2 → ℝ) → E} {x : Fin 2 → ℝ} (hu : DifferentiableAt ℝ u x)
    {R M : ℝ} (hR : ‖x‖ ≤ R) (hP : ∀ j, ‖planePartialV j u x‖ ≤ M) :
    ‖planeAngularV u x‖ ≤ 2 * R * M := by
  have hx (j : Fin 2) : ‖x j‖ ≤ R := (norm_le_pi_norm x j).trans hR
  rw [planeAngularV_eq_partials hu]
  calc
    _ ≤ ‖-(x 1) • planePartialV 0 u x‖ + ‖x 0 • planePartialV 1 u x‖ := norm_add_le _ _
    _ = ‖x 1‖ * ‖planePartialV 0 u x‖ + ‖x 0‖ * ‖planePartialV 1 u x‖ := by
      rw [norm_smul, norm_smul, norm_neg]
    _ ≤ R * M + R * M :=
      add_le_add (mul_le_mul (hx 1) (hP 0) (norm_nonneg _) ((norm_nonneg _).trans (hx 1)))
        (mul_le_mul (hx 0) (hP 1) (norm_nonneg _) ((norm_nonneg _).trans (hx 0)))
    _ = _ := by ring

private theorem planeSq_le_twice_sq_norm (x : Fin 2 → ℝ) : planeSq x ≤ 2 * ‖x‖ ^ 2 := by
  have h (j : Fin 2) : x j ^ 2 ≤ ‖x‖ ^ 2 := by
    have h' := pow_le_pow_left₀ (norm_nonneg (x j)) (norm_le_pi_norm x j) 2
    simpa only [Real.norm_eq_abs, sq_abs] using h'
  unfold planeSq
  linarith only [h 0, h 1]

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The actual localized forcing of the time-zero Mehler remainder admits
the integrable short-time Gaussian profile from its column and first jets. -/
theorem exists_norm_localizedMehlerTimeZeroResidual_le_gaussian
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (y : Fin 2 → ℝ)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    (hχ : ContDiff ℝ 2 χ) (hχs : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hplateau : ∀ z ∈ tsupport χ,
      ∀ᶠ x in 𝓝 (torusProj (y + z)), ψ (centredCellLift y x - y) = 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ 0 ≤ C ∧
      ∀ t ∈ Ioo 0 T, t ≤ 1 → ∀ z : Fin 2 → ℝ, ∀ e : OneFormVal 𝔤,
        let u := localizedMehlerTimeZeroRemainder S hB q y e ψ χ
        let X := S.bracket (curvature S (B 0) (torusProj y) 0 1)
        let g := deriv (fun r => u r z) t - stationaryPhasedOpV X (u t) z
        ‖g‖ ≤ C * (((t ^ (-1 : ℝ) + t ^ (-(3 / 2) : ℝ)) *
          Real.exp (-(c * planeSq z / t))) * ‖e‖) := by
  let : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
  let F₀ := curvature S (B 0) (torusProj y) 0 1
  let X := S.bracket F₀
  let hX := S.inner_bracket_left F₀
  let D := oneFormDiagonalAction S.bracket
  let hSkew := oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left
  have hBracket (a b : 𝔤) :
      D.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap a b) =
        (D.toContinuousBilinearMap a).comp (D.toContinuousBilinearMap b) -
          (D.toContinuousBilinearMap b).comp (D.toContinuousBilinearMap a) := by
    apply ContinuousLinearMap.ext
    intro e
    apply PiLp.ext
    intro j
    exact S.bracket_act a b (e j)
  obtain ⟨r, Cᵥ, hr, hCᵥ, hColumn⟩ :=
    exists_norm_localizedRayTransport_timeZeroTrace_column_and_partial_le_gaussian S hT hB hq ψ
  obtain ⟨Cₛ, hCₛ, hModel⟩ := exists_norm_stationaryMehlerF_column_and_partial_le_gaussian hX
  obtain ⟨Cₚ, hCₚ, hTransport⟩ :=
    exists_uniform_localizedRayTransport_derivative_bounds S D hSkew hBracket hT hB y
      (ψ := ψ)
  have hχc : HasCompactSupport χ :=
    (isCompact_closedBall (0 : Fin 2 → ℝ) (1 / 10)).of_isClosed_subset (isClosed_tsupport χ) hχs
  obtain ⟨Cχ, hCχ, hCutoff⟩ := exists_uniform_norm_cutoff_partials_and_lap hχ hχc
  obtain ⟨_, Ccurv, _, hCcurv, _, hCurvature⟩ :=
    exists_uniform_timeDerivative_and_curvature_bounds S hT hB
  let CF := 2 * ‖S.bracket.toContinuousBilinearMap‖ * Ccurv
  let CR := ‖(rotBlockLin X).toContinuousLinearMap‖
  let CD := ‖diagBlockCLM X‖
  let CQ := ‖diagBlockCLM (X ∘ₗ X)‖
  have hCF : 0 ≤ CF := by dsimp only [CF]; positivity
  have hCR : 0 ≤ CR := norm_nonneg _
  have hCD : 0 ≤ CD := norm_nonneg _
  have hCQ : 0 ≤ CQ := norm_nonneg _
  let K := Cᵥ + Cₛ + Cₚ + Cχ + CF + CR + CD + CQ
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hCvK : Cᵥ ≤ K := by dsimp only [K]; linarith
  have hCsK : Cₛ ≤ K := by dsimp only [K]; linarith
  have hCpK : Cₚ ≤ K := by dsimp only [K]; linarith
  have hCχK : Cχ ≤ K := by dsimp only [K]; linarith
  have hCFK : CF ≤ K := by dsimp only [K]; linarith
  have hCRK : CR ≤ K := by dsimp only [K]; linarith
  have hCDK : CD ≤ K := by dsimp only [K]; linarith
  have hCQK : CQ ≤ K := by dsimp only [K]; linarith
  let c := min r (1 / 8) / 2
  have hc : 0 < c := half_pos (lt_min hr (by norm_num))
  have hcr : 2 * c ≤ r := by dsimp only [c]; linarith [min_le_left r (1 / 8)]
  have hc₈ : 2 * c ≤ 1 / 8 := by dsimp only [c]; linarith [min_le_right r (1 / 8)]
  refine ⟨c, 14 * K ^ 3 + 10 * K ^ 2, hc, (by linarith), (by positivity), ?_⟩
  intro t ht ht₁ z e u X' g
  let L₀ := t ^ (-1 : ℝ)
  let L₁ := t ^ (-(3 / 2) : ℝ)
  let G := Real.exp (-(c * planeSq z / t))
  let W := ((L₀ + L₁) * G) * ‖e‖
  have h₀ : 0 ≤ L₀ := Real.rpow_nonneg ht.1.le _
  have h₁ : 0 ≤ L₁ := Real.rpow_nonneg ht.1.le _
  have hW : 0 ≤ W := by dsimp only [W, G]; positivity
  by_cases hz : z ∈ tsupport χ
  swap
  · obtain ⟨_, hZero⟩ :=
      continuousOn_and_eq_zero_localizedMehlerTimeZeroResidual S hB hq y e hψ hρ hψρ hχ
    have hg₀ : g = 0 := hZero t ht z hz
    rw [hg₀, norm_zero]
    change 0 ≤ (14 * K ^ 3 + 10 * K ^ 2) * W
    positivity
  have hz₁ : ‖z‖ ≤ 1 := by
    have hz' : ‖z‖ ≤ (1 / 10 : ℝ) := by simpa [Metric.mem_closedBall] using hχs hz
    linarith
  have hzCell (j : Fin 2) : |z j| < Real.pi := by
    have h : |z j| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j
    linarith [Real.pi_gt_three]
  have hLift : ∀ᶠ w in 𝓝 z, centredCellLift y (torusProj (y + w)) = y + w :=
    (continuous_const.add continuous_id).continuousAt.tendsto.eventually
      (eventually_centredCellLift_torusProj hzCell)
  have hProj : Continuous (fun w : Fin 2 → ℝ => torusProj (y + w)) :=
    torusProj_isOpenQuotientMap.continuous.comp (continuous_const.add continuous_id)
  have hψlocal : ∀ᶠ w in 𝓝 z, ψ w = 1 := by
    filter_upwards [hLift, hProj.continuousAt.tendsto.eventually (hplateau z hz)] with w hₗ hψw
    simpa only [hₗ, add_sub_cancel_left] using hψw
  let P := fun r => localizedRayTransportOperator D hSkew hB.1.continuousOn ψ y r
  let Q (x : Torus2) := Proofs.curvatureKernelTimeZeroTrace q t (torusProj y) x e
  let θ := torusProj (y + z)
  let v (w : Fin 2 → ℝ) := (P t (torusProj (y + w))).adjoint (Q (torusProj (y + w)))
  let f (w : Fin 2 → ℝ) := stationaryMehlerF X hX t w e
  let d (w : Fin 2 → ℝ) := v w - f w
  have hPt : P t θ = transportAlongRay D hSkew hB.1.continuousOn y t z 1 := by
    simp only [P, θ, localizedRayTransportOperator, hLift.self_of_nhds,
      add_sub_cancel_left, hψlocal.self_of_nhds, one_smul]
  have ht' : t ∈ Ioo 0 (T - 0) := by simpa only [sub_zero] using ht
  have hIso (a : OneFormVal 𝔤) : ‖(P t θ).adjoint a‖ = ‖a‖ := by
    rw [hPt]
    exact norm_adjoint_transportAlongRay_apply D hSkew hB.1.continuousOn y z
      (Ioo_subset_Icc_self ht') a
  have hExp {a : ℝ} (ha : 2 * c ≤ a) : Real.exp (-(a * ‖z‖ ^ 2 / t)) ≤ G := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    refine div_le_div_of_nonneg_right ?_ ht.1.le
    calc
      c * planeSq z ≤ c * (2 * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (planeSq_le_twice_sq_norm z) hc.le
      _ = (2 * c) * ‖z‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
  have hScale {A a p : ℝ} (hAK : A ≤ K) (hp₀ : 0 ≤ p) (hp : p ≤ L₀ + L₁) (ha : 2 * c ≤ a) :
      A * (p * Real.exp (-(a * ‖z‖ ^ 2 / t))) * ‖e‖ ≤ K * W := by
    calc
      _ ≤ K * ((L₀ + L₁) * G) * ‖e‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine mul_le_mul hAK ?_ ?_ hK
        · exact mul_le_mul hp (hExp ha) (Real.exp_nonneg _) (add_nonneg h₀ h₁)
        · exact mul_nonneg hp₀ (Real.exp_nonneg _)
      _ = _ := by dsimp only [W]; ring
  obtain ⟨hv₀, hv₁⟩ := hColumn t ht ht₁ y z hzCell (hplateau z hz) e
  have hv : ‖v z‖ ≤ K * W :=
    hv₀.trans (hScale hCvK h₀ (le_add_of_nonneg_right h₁) hcr)
  have hvP (j : Fin 2) : ‖planePartialV j v z‖ ≤ K * W :=
    (hv₁ j).trans (hScale hCvK (add_nonneg h₀ h₁) le_rfl hcr)
  obtain ⟨hf₀, hf₁⟩ := hModel t ht.1 ht₁ z e
  have hRate : Real.exp (-(‖z‖ ^ 2 / (8 * t))) = Real.exp (-((1 / 8) * ‖z‖ ^ 2 / t)) := by
    congr 1
    field_simp [ht.1.ne']
  rw [hRate] at hf₀ hf₁
  have hf : ‖f z‖ ≤ K * W :=
    hf₀.trans (hScale hCsK h₀ (le_add_of_nonneg_right h₁) hc₈)
  have hfP (j : Fin 2) : ‖planePartialV j f z‖ ≤ K * W :=
    (hf₁ j).trans (hScale hCsK h₁ (le_add_of_nonneg_left h₀) hc₈)
  have hQ : ‖Q θ‖ ≤ K * W := by
    rw [← hIso (Q θ)]
    exact hv
  have hPspace : ContDiff ℝ 2 (P t ∘ torusProj) :=
    ((contDiffOn_localizedRayTransportOperator D hSkew hB.1 y hψ hρ hψρ).comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht', mem_univ _⟩)).of_le (by simp)
  have hBspace : ContDiff ℝ 1 (B t ∘ torusProj) :=
    (hB.1.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ⟨Ioo_subset_Icc_self ht, mem_univ _⟩)).of_le (by simp)
  let adj : (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) →L[ℝ] OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hPs : ContDiff ℝ 2 (fun w : Fin 2 → ℝ => adj (P t (torusProj (y + w)))) :=
    adj.contDiff.comp (hPspace.comp (contDiff_const.add contDiff_id))
  have hQs : ContDiff ℝ 2 (fun w : Fin 2 → ℝ => Q (torusProj (y + w))) :=
    ((ContinuousLinearMap.apply ℝ (OneFormVal 𝔤) e).contDiff.comp
      ((Proofs.contDiff_curvatureKernelTimeZeroTrace S hB hq (Ioo_subset_Ioc_self ht)).comp
        (contDiff_const.prodMk (contDiff_const.add contDiff_id)))).of_le (by simp)
  have hdv : Differentiable ℝ v := (hPs.clm_apply hQs).differentiable (by norm_num)
  have hdf : Differentiable ℝ f :=
    ((contDiffOn_stationaryMehlerF_column_positive hX e).comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht.1, mem_univ _⟩)).differentiable (by simp)
  have hd : ‖d z‖ ≤ 2 * (K * W) := by
    exact (norm_sub_le _ _).trans ((add_le_add hv hf).trans_eq (by ring))
  have hdP (j : Fin 2) : ‖planePartialV j d z‖ ≤ 2 * (K * W) := by
    change ‖planePartialV j (fun w => v w - f w) z‖ ≤ _
    rw [planePartialV_sub hdv hdf]
    exact (norm_sub_le _ _).trans ((add_le_add (hvP j) (hfP j)).trans_eq (by ring))
  have hAng : ‖planeAngularV v z‖ ≤ 2 * (K * W) := by
    simpa only [mul_one] using norm_planeAngularV_le_of_partials (hdv z) hz₁ hvP
  obtain ⟨hPtD, hPtS, hPtL⟩ := hTransport t ht z hzCell hψlocal
  let g₁ := -(P t θ).adjoint
    ((deriv (fun r => P r θ) t - covLap (leftOperatorAct D) (B t) (P t) θ) (v z))
  let g₂ := (2 : ℝ) • ∑ j : Fin 2, (P t θ).adjoint
    (covD (leftOperatorAct D) (B t) j (P t) θ (planePartialV j v z))
  let g₃ := (P t θ).adjoint (Proofs.curvatureHeatPotential S S.bracket (B t) θ (Q θ))
  let g₄ := (2 : ℝ) • rotBlock X (v z) + (planeSq z / 4) • diagBlock (X ∘ₗ X) (v z)
    + diagBlock X (planeAngularV v z)
  have h₁G : ‖g₁‖ ≤ 2 * K ^ 2 * W := by
    dsimp only [g₁]
    rw [norm_neg, hIso, sub_apply,
      covLap_leftOperatorAct_apply_const D hBspace hPspace]
    have hTₖ := ((deriv (fun r => P r θ) t).le_opNorm (v z)).trans
      (mul_le_mul_of_nonneg_right (hPtD.trans hCpK) (norm_nonneg _))
    have hLₖ := (hPtL (v z)).trans
      (mul_le_mul_of_nonneg_right hCpK (norm_nonneg _))
    exact (norm_sub_le _ _).trans ((add_le_add
      (hTₖ.trans (mul_le_mul_of_nonneg_left hv hK))
      (hLₖ.trans (mul_le_mul_of_nonneg_left hv hK))).trans_eq (by ring))
  have h₂G : ‖g₂‖ ≤ 4 * K ^ 2 * W := by
    have h (j : Fin 2) : ‖(P t θ).adjoint
        (covD (leftOperatorAct D) (B t) j (P t) θ (planePartialV j v z))‖ ≤ K * (K * W) := by
      rw [hIso, covD_leftOperatorAct_apply D (B t) (hPspace.differentiable (by norm_num))]
      exact (hPtS j _).trans (mul_le_mul hCpK (hvP j) (norm_nonneg _) hK)
    dsimp only [g₂]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg zero_le_two, Fin.sum_univ_two]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (h 0) (h 1)))
      zero_le_two).trans_eq (by ring)
  have h₃G : ‖g₃‖ ≤ K ^ 2 * W := by
    dsimp only [g₃]
    rw [hIso]
    have hC := (Proofs.norm_curvatureHeatPotential_bracket_le S (B t) θ).trans
      (mul_le_mul_of_nonneg_left (hCurvature t (Ioo_subset_Icc_self ht) θ 0 1)
        (mul_nonneg zero_le_two (norm_nonneg _)))
    exact ((Proofs.curvatureHeatPotential S S.bracket (B t) θ).le_opNorm (Q θ)).trans
      ((mul_le_mul (hC.trans hCFK) hQ (norm_nonneg _) hK).trans_eq (by ring))
  have h₄G : ‖g₄‖ ≤ 5 * K ^ 2 * W := by
    have hR : ‖rotBlock X (v z)‖ ≤ K * (K * W) := by
      rw [← rotBlockLin_apply]
      exact ((rotBlockLin X).toContinuousLinearMap.le_opNorm (v z)).trans
        (mul_le_mul hCRK hv (norm_nonneg _) hK)
    have hQ' : ‖diagBlock (X ∘ₗ X) (v z)‖ ≤ K * (K * W) := by
      rw [← diagBlockCLM_apply]
      exact ((diagBlockCLM (X ∘ₗ X)).le_opNorm (v z)).trans
        (mul_le_mul hCQK hv (norm_nonneg _) hK)
    have hA : ‖diagBlock X (planeAngularV v z)‖ ≤ K * (2 * (K * W)) := by
      rw [← diagBlockCLM_apply]
      exact ((diagBlockCLM X).le_opNorm _).trans
        (mul_le_mul hCDK hAng (norm_nonneg _) hK)
    have hZ : ‖planeSq z / 4‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (by unfold planeSq; positivity)]
      have h := pow_le_pow_left₀ (norm_nonneg z) hz₁ 2
      linarith [planeSq_le_twice_sq_norm z]
    have hRot : ‖(2 : ℝ) • rotBlock X (v z)‖ ≤ 2 * (K * (K * W)) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left hR zero_le_two
    have hDiag : ‖(planeSq z / 4) • diagBlock (X ∘ₗ X) (v z)‖ ≤ K * (K * W) := by
      rw [norm_smul]
      exact (mul_le_mul hZ hQ' (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    dsimp only [g₄]
    exact ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hRot hDiag)) hA)).trans_eq (by ring)
  let G₀ := g₁ + g₂ + g₃ - g₄
  have hG₀ : ‖G₀‖ ≤ 12 * K ^ 2 * W := by
    dsimp only [G₀]
    exact (norm_sub_le _ _).trans
      ((add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add h₁G h₂G)) h₃G)) h₄G).trans_eq (by ring))
  obtain ⟨hχ₀, hχP, hχL, hχA⟩ := hCutoff z hz
  let R₁ := ∑ j : Fin 2, (2 * planePartial j χ z) • planePartialV j d z
  let R₂ := planeLap χ z • d z
  let R₃ := planeAngularV χ z • diagBlock X (d z)
  have hR₁ : ‖R₁‖ ≤ 8 * K ^ 2 * W := by
    have h (j : Fin 2) : ‖(2 * planePartial j χ z) • planePartialV j d z‖ ≤
        (2 * K) * (2 * (K * W)) := by
      rw [norm_smul, norm_mul]
      have hχj := (hχP j).trans hCχK
      have hh : ‖(2 : ℝ)‖ * ‖planePartial j χ z‖ ≤ 2 * K := by
        rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left hχj zero_le_two
      exact mul_le_mul hh (hdP j) (norm_nonneg _) (mul_nonneg zero_le_two hK)
    simp only [R₁, Fin.sum_univ_two]
    exact ((norm_add_le _ _).trans (add_le_add (h 0) (h 1))).trans_eq (by ring)
  have hR₂ : ‖R₂‖ ≤ 2 * K ^ 2 * W := by
    dsimp only [R₂]
    rw [norm_smul]
    exact (mul_le_mul (hχL.trans hCχK) hd (norm_nonneg _) hK).trans_eq (by ring)
  have hR₃ : ‖R₃‖ ≤ 2 * K ^ 3 * W := by
    dsimp only [R₃]
    rw [norm_smul, ← diagBlockCLM_apply]
    exact (mul_le_mul (hχA.trans hCχK) (((diagBlockCLM X).le_opNorm (d z)).trans
      (mul_le_mul hCDK hd (norm_nonneg _) hK)) (norm_nonneg _) hK).trans_eq (by ring)
  have hResidual : g = χ z • G₀ - R₁ - R₂ - R₃ := by
    simpa only [G₀, g₁, g₂, g₃, g₄, R₁, R₂, R₃, Proofs.curvatureHeatPotential_apply, map_smul]
      using deriv_localizedMehlerTimeZeroRemainder_sub_stationaryPhasedOpV
        S ht hB hq y e hψ hρ hψρ hχ z hplateau
  have hMain : ‖χ z • G₀‖ ≤ 12 * K ^ 3 * W := by
    rw [norm_smul]
    exact (mul_le_mul (hχ₀.trans hCχK) hG₀ (norm_nonneg _) hK).trans_eq (by ring)
  rw [hResidual]
  change ‖χ z • G₀ - R₁ - R₂ - R₃‖ ≤ (14 * K ^ 3 + 10 * K ^ 2) * W
  exact (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add hMain hR₁)) hR₂)) hR₃).trans_eq (by ring))

/-- The actual localized remainder has Gaussian decay with a short-time
gain over the time-zero kernel's `t⁻¹` size. -/
theorem exists_norm_localizedMehlerTimeZeroRemainder_le_gaussian
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (y : Fin 2 → ℝ)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    (hψ0 : ψ 0 = 1) (hχ : ContDiff ℝ 2 χ)
    (hχs : tsupport χ ⊆ Metric.closedBall 0 (1 / 10)) (hχ0 : χ 0 = 1)
    (hplateau : ∀ z ∈ tsupport χ,
      ∀ᶠ x in 𝓝 (torusProj (y + z)), ψ (centredCellLift y x - y) = 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ 0 ≤ C ∧
      ∀ b ∈ Ioo 0 T, b ≤ 1 → ∀ x : Fin 2 → ℝ, ∀ e : OneFormVal 𝔤,
        let u := localizedMehlerTimeZeroRemainder S hB q y e ψ χ
        let X := S.bracket (curvature S (B 0) (torusProj y) 0 1)
        ‖u b x‖ ≤ (Real.exp (2 * ‖X.toContinuousLinearMap‖ * b) / (4 * c * b) *
          Real.exp (-(c * planeSq x / b))) * (C * ‖e‖ * (b + 2 * √b)) := by
  obtain ⟨c, C, hc, hc₄, hC, hg⟩ :=
    exists_norm_localizedMehlerTimeZeroResidual_le_gaussian S hT hB hq y hψ hρ hψρ hχ
      hχs hplateau
  refine ⟨c, C, hc, hc₄, hC, fun b hb hb₁ x e => ?_⟩
  let m (s : ℝ) := (C * ‖e‖) * (1 + s ^ (-(1 / 2) : ℝ))
  have hHalf : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hm : IntervalIntegrable m volume 0 b := (intervalIntegrable_const.add hHalf).const_mul _
  have hm₀ (s : ℝ) (hs : s ∈ Ioo 0 b) : 0 ≤ m s := by
    have hpow := Real.rpow_nonneg hs.1.le (-(1 / 2) : ℝ)
    dsimp only [m]
    positivity
  have hIntHalf : (∫ s in (0 : ℝ)..b, s ^ (-(1 / 2) : ℝ)) = 2 * √b := by
    rw [integral_rpow (Or.inl (by norm_num)), Real.sqrt_eq_rpow]
    norm_num [Real.zero_rpow]
    ring
  have hInt : (∫ s in (0 : ℝ)..b, m s) = C * ‖e‖ * (b + 2 * √b) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      intervalIntegrable_const hHalf, intervalIntegral.integral_const, hIntHalf]
    simp
  have hBound := norm_localizedMehlerTimeZeroRemainder_le_of_gaussian_residual S hB hq y e hψ
    hρ hψρ hψ0 hχ hχs hχ0 hc hc₄ hb hm hm₀ x
  rw [← hInt]
  apply hBound
  intro s hs z
  have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans hb.2⟩
  refine (hg s hsT (hs.2.le.trans hb₁) z e).trans_eq ?_
  have hPow₀ : s ^ (-1 : ℝ) * s = 1 := by
    rw [Real.rpow_neg_one, inv_mul_cancel₀ hs.1.ne']
  have hPow₁ : s ^ (-(3 / 2) : ℝ) * s = s ^ (-(1 / 2) : ℝ) := by
    calc
      _ = s ^ (-(3 / 2) : ℝ) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hs.1]; norm_num
  have hPow : s ^ (-1 : ℝ) + s ^ (-(3 / 2) : ℝ) = (1 + s ^ (-(1 / 2) : ℝ)) / s :=
    (eq_div_iff hs.1.ne').mpr (by rw [add_mul, hPow₀, hPow₁])
  rw [hPow]
  dsimp only [m]
  ring

end YangMillsGlobal

end
