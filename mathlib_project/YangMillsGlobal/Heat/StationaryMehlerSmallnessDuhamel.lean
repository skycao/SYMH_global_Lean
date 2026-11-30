/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerInteriorGaussian
public import YangMillsGlobal.Heat.StationaryMehlerUniformLocalizedCutoff

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.OperatorColumnLaplacian
import YangMillsGlobal.Heat.StationaryMehlerRemainderDuhamelBounds
import YangMillsGlobal.Heat.StationaryMehlerRemainderIntegrability
import YangMillsGlobal.Prelim.CovariantCommutators

/-! # The quantitative near-Yang–Mills remainder -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal.Proofs

private theorem cutoff_partials_eq_zero_of_eventually_const
    {χ : (Fin 2 → ℝ) → ℝ} (hχ : ContDiff ℝ 2 χ) {z : Fin 2 → ℝ}
    (h : χ =ᶠ[𝓝 z] fun _ => (1 : ℝ)) :
    (∀ j, planePartial j χ z = 0) ∧ planeLap χ z = 0 ∧ planeAngularV χ z = 0 := by
  have hD : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  have hP (j : Fin 2) : planePartialV j χ =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [h.eventuallyEq_nhds] with w hw
    rw [planePartialV_eq_fderiv (hD w), hw.fderiv_eq]
    simp
  refine ⟨fun j => (hP j).self_of_nhds, ?_, ?_⟩
  · unfold planeLap
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : Differentiable ℝ (planePartialV j χ) :=
      (contDiff_planePartialV hχ j).differentiable (by simp)
    change planePartialV j (planePartialV j χ) z = 0
    rw [planePartialV_eq_fderiv (hj z), (hP j).fderiv_eq]
    simp
  · rw [planeAngularV_eq_partials (hD z), (hP 0).self_of_nhds, (hP 1).self_of_nhds]
    simp

private theorem exp_neg_planeSq_antitone {t a b : ℝ} (ht : 0 < t) (hab : a ≤ b)
    (z : Fin 2 → ℝ) :
    Real.exp (-(b * planeSq z / t)) ≤ Real.exp (-(a * planeSq z / t)) :=
  Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hab (add_nonneg (sq_nonneg _) (sq_nonneg _))) ht.le))

private theorem mehler_smallness_profiles_le {T t Φ Υ : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) (hT : T ≤ 1) (hΦ : 0 ≤ Φ) (hΥ : 0 ≤ Υ) :
    let P := (1 + T * Φ) ^ 5 * Υ * (1 + T * Υ) ^ 5
    (1 + 4 * T * Υ) * (1 + t * Φ + t * Υ) * Υ ≤ 4 * P ∧
      t ^ 10 * (1 + T * Υ) * (1 + t * Υ) ≤ t ^ 10 + 2 * P := by
  intro P
  have hx : 0 ≤ T * Υ := mul_nonneg (ht.trans htT) hΥ
  have hy : 0 ≤ T * Φ := mul_nonneg (ht.trans htT) hΦ
  have hx₁ : 1 ≤ 1 + T * Υ := le_add_of_nonneg_right hx
  have hy₁ : 1 ≤ 1 + T * Φ := le_add_of_nonneg_right hy
  have hx₂ : (1 + T * Υ) ^ (2 : ℕ) ≤ (1 + T * Υ) ^ (5 : ℕ) :=
    pow_le_pow_right₀ hx₁ (by norm_num)
  have hx₅ : (1 + T * Υ) ≤ (1 + T * Υ) ^ (5 : ℕ) := by
    simpa only [pow_one] using pow_le_pow_right₀ hx₁ (show 1 ≤ (5 : ℕ) by norm_num)
  have hy₅ : (1 + T * Φ) ≤ (1 + T * Φ) ^ (5 : ℕ) := by
    simpa only [pow_one] using pow_le_pow_right₀ hy₁ (show 1 ≤ (5 : ℕ) by norm_num)
  have hy₀ : 1 ≤ (1 + T * Φ) ^ (5 : ℕ) := hy₁.trans hy₅
  have htx := mul_le_mul_of_nonneg_right htT hΥ
  have hty := mul_le_mul_of_nonneg_right htT hΦ
  have hPoly : 1 + t * Φ + t * Υ ≤ (1 + T * Φ) * (1 + T * Υ) := by
    have hxy := mul_nonneg hx hy
    nlinarith only [htx, hty, hxy]
  have hPref : 1 + 4 * T * Υ ≤ 4 * (1 + T * Υ) := by linarith
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ (4 * (1 + T * Υ)) * ((1 + T * Φ) * (1 + T * Υ)) * Υ := by
        have h1 : 0 ≤ 1 + t * Φ + t * Υ := by positivity
        gcongr
      _ = 4 * ((1 + T * Φ) * Υ * (1 + T * Υ) ^ (2 : ℕ)) := by ring
      _ ≤ _ := by
        dsimp only [P]
        gcongr
  · have hPow : t ^ (10 : ℕ) ≤ 1 := pow_le_one₀ ht (htT.trans hT)
    have hTU : T * Υ ≤ Υ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hT hΥ
    have hProd : T * Υ * (1 + T * Υ) ≤ P := by
      calc
        _ ≤ Υ * (1 + T * Υ) ^ (5 : ℕ) := by gcongr
        _ ≤ P := by
          dsimp only [P]
          have h := mul_le_mul_of_nonneg_right hy₀
            (mul_nonneg hΥ (pow_nonneg (zero_le_one.trans hx₁) 5))
          simpa only [one_mul, mul_assoc] using h
    calc
      _ ≤ t ^ (10 : ℕ) * (1 + T * Υ) * (1 + T * Υ) := by gcongr
      _ ≤ t ^ (10 : ℕ) + 2 * (T * Υ * (1 + T * Υ)) := by
        have h := mul_le_mul_of_nonneg_right hPow (mul_nonneg hx (zero_le_one.trans hx₁))
        have h' := mul_nonneg (pow_nonneg ht 10) (sq_nonneg (T * Υ))
        nlinarith only [h, h', hPow, mul_nonneg hx (sq_nonneg (T * Υ)),
          mul_nonneg hx (sub_nonneg.mpr hPow),
          mul_nonneg (sq_nonneg (T * Υ)) (sub_nonneg.mpr hPow)]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hProd zero_le_two)

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section SkewAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem norm_localizedMehlerSkew_residual_le_interior_add_cutoff
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (ht : t ∈ Ioo 0 T)
    (y z : Fin 2 → ℝ) (e : OneFormVal E)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    (hχ : ContDiff ℝ 2 χ) (hplateau : ∀ z ∈ tsupport χ,
      ∀ᶠ x in 𝓝 (torusProj (y + z)), ψ (centredCellLift y x - y) = 1) :
    let _ : CompleteSpace (OneFormVal E) := FiniteDimensional.complete ℝ (OneFormVal E)
    let D := oneFormDiagonalAction act
    let P := fun r => localizedRayTransportOperator D
      (oneFormDiagonalAction_inner_skew act hskew)
      hB.1.continuousOn ψ y r
    let θ := torusProj (y + z)
    let Q := (curvatureKernelTimeZeroTrace q t (torusProj y) θ) e
    let v := (P t θ).adjoint Q
    let U := localizedTimeZeroTraceColumnSkew S act hskew hB (q := q) t y ψ e
    let w (j : Fin 2) := planePartialV j U z
    let F₀ := curvature S (B 0) (torusProj y) 0 1
    let X := act F₀
    let g := -(P t θ).adjoint
        ((deriv (fun r => P r θ) t - covLap (leftOperatorAct D) (B t) (P t) θ) v) +
      (2 : ℝ) • (∑ j : Fin 2, (P t θ).adjoint
        (covD (leftOperatorAct D) (B t) j (P t) θ (w j))) +
      (2 : ℝ) • (P t θ).adjoint (curvAct S act (B t) θ Q) -
      ((2 : ℝ) • rotBlock X v + (planeSq z / 4) • diagBlock (X ∘ₗ X) v +
        diagBlock X ((-z 1) • w 0 + z 0 • w 1))
    let d (δ : Fin 2 → ℝ) := U δ - stationaryMehlerF X (hskew F₀) t δ e
    let u := localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ
    ‖deriv (fun r => u r z) t - stationaryPhasedOpV X (u t) z‖ ≤
      |χ z| * ‖g‖ +
      ‖-(∑ j : Fin 2, (2 * planePartial j χ z) • planePartialV j d z)
        - planeLap χ z • d z - planeAngularV χ z • diagBlock X (d z)‖ := by
  intro _ D P θ Q v U w F₀ X g d u
  have hLag : t ∈ Ioo 0 (T - 0) := by simpa only [sub_zero] using ht
  have hP : ContDiff ℝ (⊤ : ℕ∞) (P t ∘ torusProj) :=
    (contDiffOn_localizedRayTransportOperator D
      (oneFormDiagonalAction_inner_skew act hskew)
      hB.1 y hψ hρ hψρ).comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun _ => ⟨hLag, mem_univ _⟩)
  let adj : (OneFormVal E →L[ℝ] OneFormVal E) →L[ℝ] OneFormVal E →L[ℝ] OneFormVal E :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hPs : ContDiff ℝ (⊤ : ℕ∞) (fun w : Fin 2 → ℝ => P t (torusProj (y + w))) :=
    hP.comp (contDiff_const.add contDiff_id)
  have hA : DifferentiableAt ℝ (fun w : Fin 2 → ℝ => adj (P t (torusProj (y + w)))) z :=
    adj.differentiableAt.comp z ((hPs.differentiable (by simp)) z)
  have hQ : ContDiff ℝ (⊤ : ℕ∞) (fun w : Fin 2 → ℝ =>
      curvatureKernelTimeZeroTrace q t (torusProj y) (torusProj (y + w)) e) :=
    ((contDiff_curvatureKernelTimeZeroTrace_of_skewAction
      S act hskew hB hq (Ioo_subset_Ioc_self ht)).comp
      (contDiff_const.prodMk (contDiff_const.add contDiff_id))).clm_apply contDiff_const
  have hU : DifferentiableAt ℝ U z := hA.clm_apply ((hQ.differentiable (by simp)) z)
  have hG : deriv (fun r => u r z) t - stationaryPhasedOpV X (u t) z =
      χ z • (-(P t θ).adjoint
          ((deriv (fun r => P r θ) t - covLap (leftOperatorAct D) (B t) (P t) θ) v) +
        (2 : ℝ) • (∑ j : Fin 2, (P t θ).adjoint
          (covD (leftOperatorAct D) (B t) j (P t) θ (w j))) +
        (2 : ℝ) • (P t θ).adjoint (curvAct S act (B t) θ Q) -
        ((2 : ℝ) • rotBlock X v + (planeSq z / 4) • diagBlock (X ∘ₗ X) v +
          diagBlock X (planeAngularV U z))) -
        ∑ j : Fin 2, (2 * planePartial j χ z) • planePartialV j d z
        - planeLap χ z • d z - planeAngularV χ z • diagBlock X (d z) :=
    deriv_localizedMehlerTimeZeroRemainderSkew_sub_stationaryPhasedOpV
      S act hskew ht hB hq y e hψ hρ hψρ hχ z hplateau
  rw [show planeAngularV U z = (-z 1) • w 0 + z 0 • w 1 from
    planeAngularV_eq_partials hU] at hG
  have hRes : deriv (fun r => u r z) t - stationaryPhasedOpV X (u t) z =
      χ z • g - ∑ j : Fin 2, (2 * planePartial j χ z) • planePartialV j d z
        - planeLap χ z • d z - planeAngularV χ z • diagBlock X (d z) := by
    exact hG
  rw [hRes, show χ z • g - ∑ j : Fin 2, (2 * planePartial j χ z) • planePartialV j d z
        - planeLap χ z • d z - planeAngularV χ z • diagBlock X (d z) =
      χ z • g + (-(∑ j : Fin 2, (2 * planePartial j χ z) • planePartialV j d z)
        - planeLap χ z • d z - planeAngularV χ z • diagBlock X (d z)) by abel]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])

/-- The localized actual time-zero Mehler remainder has the quantitative Gaussian
bound of TeX lines 5514–5522 and 5969–5975. The fixed cutoff derivative bound and
inner radius precede the curvature and flow data. -/
theorem eventually_exists_norm_localizedMehlerTimeZeroRemainderSkew_le_smallness_gaussian
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q → T ≤ 1 →
        ∀ {Υ Φ c₀ : ℝ}, 0 ≤ Υ → 0 ≤ Φ →
        (∀ r ∈ Ioo 0 T, ∀ x, Real.sqrt T *
          ‖covariantGradient S.bracket (B r) (fun u => curvature S (B r) u 0 1) x‖ ≤ Υ) →
        (∀ r ∈ Ioo 0 T, ∀ x, ‖curvature S (B r) x 0 1‖ ≤ Φ) →
        (∀ r ∈ Ioo 0 T, ∀ x, T * ‖deriv (fun s => curvature S (B s) x 0 1) r‖ ≤ Υ) →
        T * (1 + T * Φ) ^ 5 * Υ * (1 + T * Υ) ^ 5 ≤ c₀ →
        ∀ y : Fin 2 → ℝ, ‖curvature S (B 0) (torusProj y) 0 1‖ ≤ Φ →
        ∀ {ψ χ : (Fin 2 → ℝ) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) ψ →
        ∀ {ρ : ℝ}, ρ < Real.pi → tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ} →
        ContDiff ℝ 2 χ → tsupport χ ⊆ Metric.closedBall 0 (1 / 10) →
        (∀ z, ‖z‖ < δ → χ z = 1) →
        (∀ z ∈ tsupport χ, ∀ᶠ w in 𝓝 z, ψ w = 1) →
        (∀ z ∈ tsupport χ, |χ z| ≤ M ∧ (∀ j, |planePartial j χ z| ≤ M) ∧
          |planeLap χ z| ≤ M ∧ |planeAngularV χ z| ≤ M) →
        ∀ b ∈ Ioo 0 T, ∀ (x : Fin 2 → ℝ) (e : OneFormVal E),
          let L := ‖act.toContinuousBilinearMap‖
          ‖localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ b x‖ ≤
            C * (c₀ + b ^ (10 : ℕ)) * Real.exp ((C₀ + 3 + 6 * L) * T * Φ) *
              b ^ (-1 : ℝ) * Real.exp (-(c * planeSq x / b)) * ‖e‖ := by
  have hIntEvent :=
    eventually_exists_uniform_localizedTimeZeroTrace_interiorForcing_le_gaussian_of_skewAction
      S act hskew hLie
  have hAnnEvent :=
    eventually_exists_uniform_localizedTimeZeroTrace_cutoffCommutator_le_gaussian_of_skewAction
      S act hskew hLie hδ hM
  filter_upwards [hIntEvent, hAnnEvent] with C₀ hInt hAnn
  obtain ⟨cI, CI, hcI, hCI, hInt⟩ := hInt
  obtain ⟨cA, CA, hcA, hCA, hAnn⟩ := hAnn
  let c := min (min cI cA) (1 / 4)
  have hc : 0 < c := lt_min (lt_min hcI hcA) (by norm_num)
  have hc₄ : c ≤ 1 / 4 := min_le_right _ _
  have hcI' : c ≤ cI := (min_le_left _ _).trans (min_le_left _ _)
  have hcA' : c ≤ cA := (min_le_left _ _).trans (min_le_right _ _)
  let K := 4 * M * CI + 2 * CA
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨c, K / (4 * c), hc, div_pos hK (mul_pos four_pos hc), ?_⟩
  intro T B hB q hq hT₁ Υ Φ c₀ hΥ hΦ hGrad hCurv hTime hSmall y hPole
    ψ χ hψ ρ hρ hψρ hχ hχs hχflat hψχ hχbounds b hb x e L
  let P := (1 + T * Φ) ^ 5 * Υ * (1 + T * Υ) ^ 5
  let H := Real.exp ((C₀ + 3 + 4 * L) * T * Φ)
  have hT : 0 < T := hb.1.trans hb.2
  have hL : 0 ≤ L := norm_nonneg act.toContinuousBilinearMap
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hH : 0 ≤ H := Real.exp_nonneg _
  have hχ0 : χ 0 = 1 := hχflat 0 (by simpa using hδ)
  have h0 : (0 : Fin 2 → ℝ) ∈ tsupport χ :=
    subset_tsupport χ (by simp [Function.mem_support, hχ0])
  have hψ0 : ψ 0 = 1 := (hψχ 0 h0).self_of_nhds
  have hCell (z : Fin 2 → ℝ) (hz : z ∈ tsupport χ) (j : Fin 2) : |z j| < Real.pi := by
    have h := (show |z j| ≤ ‖z‖ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j)
      |>.trans (mem_closedBall_zero_iff.mp (hχs hz))
    linarith [Real.pi_gt_three]
  have hplateau (z : Fin 2 → ℝ) (hz : z ∈ tsupport χ) :
      ∀ᶠ w in 𝓝 (torusProj (y + z)), ψ (centredCellLift y w - y) = 1 := by
    have hMap : Filter.map torusProj (𝓝 (y + z)) = 𝓝 (torusProj (y + z)) :=
      torusProj_isOpenQuotientMap.isOpenMap.map_nhds_eq
        torusProj_isOpenQuotientMap.continuous.continuousAt
    have hSub : Tendsto (fun w : Fin 2 → ℝ => w - y) (𝓝 (y + z)) (𝓝 z) := by
      simpa only [add_sub_cancel_left] using (continuous_sub_right y).tendsto (y + z)
    rw [← hMap]
    apply Filter.eventually_map.2
    filter_upwards [eventually_centredCellLift_torusProj (hCell z hz),
      hSub.eventually (hψχ z hz)] with w hw hψw
    simpa only [hw] using hψw
  let m (t : ℝ) := K * H * ‖e‖ * (P + t ^ (10 : ℕ))
  have hm : IntervalIntegrable m volume 0 b := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hm₀ (t : ℝ) (ht : t ∈ Ioo 0 b) : 0 ≤ m t := by
    dsimp only [m]
    positivity
  obtain ⟨_, hZero⟩ :=
    continuousOn_and_eq_zero_localizedMehlerTimeZeroResidualSkew S act hskew hB hq y e
      hψ hρ hψρ hχ
  have hBound := norm_localizedMehlerTimeZeroRemainderSkew_le_of_gaussian_residual
    S act hskew hB hq y e hψ hρ hψρ hψ0 hχ hχs hχ0 hc hc₄ hb hm hm₀ x
  let u := localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ
  let F₀ := curvature S (B 0) (torusProj y) 0 1
  let X := act F₀
  have hForcing (t : ℝ) (ht : t ∈ Ioo 0 b) (z : Fin 2 → ℝ) :
      ‖deriv (fun r => u r z) t - stationaryPhasedOpV X (u t) z‖ ≤
        m t / t * Real.exp (-(c * planeSq z / t)) := by
    have htT : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans hb.2⟩
    have ht₁ : t ≤ 1 := htT.2.le.trans hT₁
    have ht₀ := ht.1.le
    by_cases hz : z ∈ tsupport χ
    swap
    · rw [show deriv (fun r => u r z) t - stationaryPhasedOpV X (u t) z = 0 from
        hZero t htT z hz, norm_zero]
      exact mul_nonneg (div_nonneg (hm₀ t ht) ht₀) (Real.exp_nonneg _)
    obtain ⟨hχabs, hχ₁, hχ₂, hχ₃⟩ := hχbounds z hz
    have hR := norm_localizedMehlerSkew_residual_le_interior_add_cutoff
      S act hskew hB hq htT y z e hψ hρ hψρ hχ hplateau
    let d (w : Fin 2 → ℝ) :=
      localizedTimeZeroTraceColumnSkew S act hskew hB (q := q) t y ψ e w -
        stationaryMehlerF X (hskew F₀) t w e
    let E := Real.exp (-(c * planeSq z / t))
    let W := H * t ^ (-1 : ℝ) * E * ‖e‖
    have hW : 0 ≤ W := by
      exact mul_nonneg (mul_nonneg (mul_nonneg hH (Real.rpow_nonneg ht₀ _))
        (Real.exp_nonneg _)) (norm_nonneg _)
    have hProfiles := mehler_smallness_profiles_le ht₀ htT.2.le hT₁ hΦ hΥ
    have hExp : Real.exp ((C₀ + 2) * T * Φ) ≤ H := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hL]) hT.le) hΦ
    have hBndI := hInt hB hq htT ht₁ hΥ hΦ hGrad hCurv hTime y z (hCell z hz)
      hψ hρ hψρ (hψχ z hz) hPole e
    have hMainPref :
        |χ z| * (CI * (Real.exp ((C₀ + 2) * T * Φ) * (1 + 4 * T * Υ)) *
          t ^ (-1 : ℝ) * (1 + t * Φ + t * Υ) * Υ *
          Real.exp (-(cI * planeSq z / t)) * ‖e‖) ≤ 4 * M * CI * P * W := by
      calc
        _ = (|χ z| * CI) * ((1 + 4 * T * Υ) * (1 + t * Φ + t * Υ) * Υ) *
            (Real.exp ((C₀ + 2) * T * Φ) * t ^ (-1 : ℝ) *
              Real.exp (-(cI * planeSq z / t)) * ‖e‖) := by ring
        _ ≤ (M * CI) * (4 * P) * W := by
          have hW' : Real.exp ((C₀ + 2) * T * Φ) * t ^ (-1 : ℝ) *
              Real.exp (-(cI * planeSq z / t)) * ‖e‖ ≤ W := by
            dsimp only [W, E]
            have h := exp_neg_planeSq_antitone ht.1 hcI' z
            have hpow := Real.rpow_nonneg ht₀ (-1)
            gcongr
          exact mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_right hχabs hCI.le) hProfiles.1
              (by positivity) (mul_nonneg hM hCI.le))
            hW' (by positivity) (by positivity)
        _ = _ := by ring
    have hCut :
        ‖-(∑ j : Fin 2, (2 * planePartial j χ z) • planePartialV j d z)
            - planeLap χ z • d z - planeAngularV χ z • diagBlock X (d z)‖ ≤
          CA * (t ^ (10 : ℕ) + 2 * P) * W := by
      by_cases hδz : δ ≤ ‖z‖
      · have hA := hAnn hB hq (Ioo_subset_Ioc_self htT) hT₁ hΥ hΦ hGrad hCurv y z
          (hCell z hz) hδz (hplateau z hz) hχ₁ hχ₂ hχ₃ hPole e
        refine hA.trans ?_
        calc
          _ = CA * (t ^ (10 : ℕ) * (1 + T * Υ) * (1 + t * Υ)) *
              (H * t ^ (-1 : ℝ) * Real.exp (-(cA * planeSq z / t)) * ‖e‖) := by ring
          _ ≤ _ := by
            have hW' : H * t ^ (-1 : ℝ) * Real.exp (-(cA * planeSq z / t)) * ‖e‖ ≤ W := by
              dsimp only [W, E]
              have h := exp_neg_planeSq_antitone ht.1 hcA' z
              have hpow := Real.rpow_nonneg ht₀ (-1)
              gcongr
            exact mul_le_mul (mul_le_mul_of_nonneg_left hProfiles.2 hCA.le) hW'
              (by positivity) (by positivity)
      · have hzδ := lt_of_not_ge hδz
        have hloc : χ =ᶠ[𝓝 z] fun _ => 1 :=
          (continuous_norm.continuousAt.tendsto.eventually (Iio_mem_nhds hzδ)).mono hχflat
        obtain ⟨h₁, h₂, h₃⟩ := cutoff_partials_eq_zero_of_eventually_const hχ hloc
        simpa only [h₁, h₂, h₃, mul_zero, zero_smul, Finset.sum_const_zero, neg_zero,
          sub_zero, norm_zero] using (show 0 ≤ CA * (t ^ (10 : ℕ) + 2 * P) * W by positivity)
    refine hR.trans ((add_le_add
      ((mul_le_mul_of_nonneg_left hBndI (abs_nonneg _)).trans hMainPref) hCut).trans ?_)
    calc
      _ = (K * P + CA * t ^ (10 : ℕ)) * W := by dsimp only [K]; ring
      _ ≤ (K * P + K * t ^ (10 : ℕ)) * W := by
        have hCAK : CA ≤ K := by
          have h := mul_nonneg (mul_nonneg zero_le_four hM) hCI.le
          dsimp only [K]
          linarith only [h, hCA]
        gcongr
      _ = _ := by
        dsimp only [m, W, E]
        rw [Real.rpow_neg_one, div_eq_mul_inv]
        ring
  have hMInt : (∫ t in (0 : ℝ)..b, m t) ≤ K * H * ‖e‖ * (c₀ + b ^ (10 : ℕ)) := by
    have hOn (t : ℝ) (ht : t ∈ Ioo 0 b) :
        m t ≤ K * H * ‖e‖ * (P + b ^ (10 : ℕ)) := by
      dsimp only [m]
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (pow_le_pow_left₀ ht.1.le ht.2.le _)) (by positivity)
    have hMono := intervalIntegral.integral_mono_on_of_le_Ioo hb.1.le hm
      intervalIntegrable_const hOn
    have hSmall' : b * P ≤ c₀ := by
      calc
        _ ≤ T * P := mul_le_mul_of_nonneg_right hb.2.le hP
        _ = T * (1 + T * Φ) ^ 5 * Υ * (1 + T * Υ) ^ 5 := by dsimp only [P]; ring
        _ ≤ _ := hSmall
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hMono
    refine hMono.trans ?_
    calc
      _ = K * H * ‖e‖ * (b * P + b * b ^ (10 : ℕ)) := by ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (hb.2.le.trans hT₁)
          (pow_nonneg hb.1.le 10)
        rw [one_mul] at h
        exact mul_le_mul_of_nonneg_left (add_le_add hSmall' h) (by positivity)
  have hX : ‖X.toContinuousLinearMap‖ ≤ L * Φ :=
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL hΦ) (fun w =>
      (act.toContinuousBilinearMap.le_opNorm₂ F₀ w).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPole hL) (norm_nonneg _)))
  have hXexp : Real.exp (2 * ‖X.toContinuousLinearMap‖ * b) ≤ Real.exp (2 * L * T * Φ) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ 2 * (L * Φ) * b :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX zero_le_two) hb.1.le
      _ ≤ 2 * (L * Φ) * T := mul_le_mul_of_nonneg_left hb.2.le (by positivity)
      _ = _ := by ring
  have hb₀ := hb.1.le
  refine (hBound hForcing).trans ?_
  calc
    _ ≤ (Real.exp (2 * L * T * Φ) / (4 * c * b) *
        Real.exp (-(c * planeSq x / b))) * (K * H * ‖e‖ * (c₀ + b ^ (10 : ℕ))) := by
      have hCoef : 0 ≤ Real.exp (2 * L * T * Φ) / (4 * c * b) *
          Real.exp (-(c * planeSq x / b)) := by positivity
      have hInt₀ : 0 ≤ (∫ s in (0 : ℝ)..b, m s) := by
        simpa only [intervalIntegral.integral_zero] using
          intervalIntegral.integral_mono_on_of_le_Ioo hb₀ intervalIntegrable_const hm hm₀
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hXexp (by positivity))
          (Real.exp_nonneg _)) hMInt hInt₀ hCoef
    _ = _ := by
      have hExp : Real.exp (2 * L * T * Φ) * H =
          Real.exp ((C₀ + 3 + 6 * L) * T * Φ) := by
        dsimp only [H]
        rw [← Real.exp_add]
        exact congrArg Real.exp (by ring)
      rw [← hExp, Real.rpow_neg_one, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
      ring

end SkewAction

/-- The quantitative comparison specialized to the adjoint action. -/
theorem eventually_exists_norm_localizedMehlerTimeZeroRemainder_le_smallness_gaussian
    (S : YMHSetting n 𝔤 V) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T B q → T ≤ 1 →
        ∀ {Υ Φ c₀ : ℝ}, 0 ≤ Υ → 0 ≤ Φ →
        (∀ r ∈ Ioo 0 T, ∀ x, Real.sqrt T *
          ‖covariantGradient S.bracket (B r) (fun u => curvature S (B r) u 0 1) x‖ ≤ Υ) →
        (∀ r ∈ Ioo 0 T, ∀ x, ‖curvature S (B r) x 0 1‖ ≤ Φ) →
        (∀ r ∈ Ioo 0 T, ∀ x, T * ‖deriv (fun s => curvature S (B s) x 0 1) r‖ ≤ Υ) →
        T * (1 + T * Φ) ^ 5 * Υ * (1 + T * Υ) ^ 5 ≤ c₀ →
        ∀ y : Fin 2 → ℝ, ‖curvature S (B 0) (torusProj y) 0 1‖ ≤ Φ →
        ∀ {ψ χ : (Fin 2 → ℝ) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) ψ →
        ∀ {ρ : ℝ}, ρ < Real.pi → tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ} →
        ContDiff ℝ 2 χ → tsupport χ ⊆ Metric.closedBall 0 (1 / 10) →
        (∀ z, ‖z‖ < δ → χ z = 1) →
        (∀ z ∈ tsupport χ, ∀ᶠ w in 𝓝 z, ψ w = 1) →
        (∀ z ∈ tsupport χ, |χ z| ≤ M ∧ (∀ j, |planePartial j χ z| ≤ M) ∧
          |planeLap χ z| ≤ M ∧ |planeAngularV χ z| ≤ M) →
        ∀ b ∈ Ioo 0 T, ∀ (x : Fin 2 → ℝ) (e : OneFormVal 𝔤),
          let L := ‖S.bracket.toContinuousBilinearMap‖
          ‖localizedMehlerTimeZeroRemainder S hB q y e ψ χ b x‖ ≤
            C * (c₀ + b ^ (10 : ℕ)) * Real.exp ((C₀ + 3 + 6 * L) * T * Φ) *
              b ^ (-1 : ℝ) * Real.exp (-(c * planeSq x / b)) * ‖e‖ := by
  exact eventually_exists_norm_localizedMehlerTimeZeroRemainderSkew_le_smallness_gaussian
    S S.bracket S.inner_bracket_left S.bracket_act hδ hM

end YangMillsGlobal.Proofs

end
