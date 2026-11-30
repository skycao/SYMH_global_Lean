/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerResidualGaussian

import YangMillsGlobal.Heat.LocalizedRayTransport
import YangMillsGlobal.Heat.OneFormRayTransportComponents
import YangMillsGlobal.Heat.StationaryMehlerClosedSourceTransport
import YangMillsGlobal.Heat.StationaryMehlerGaussianWeights
import YangMillsGlobal.Heat.StationaryMehlerLocalizedCutoff
import YangMillsGlobal.Heat.StationaryMehlerUniformPrefactor
import Mathlib.Analysis.Calculus.Deriv.Prod

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Uniform Gaussian bounds for the localized time-zero column -/

public section

open Filter Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The exact localized inverse-transport column of the time-zero trace. -/
@[expose] noncomputable def localizedTimeZeroTraceColumn
    (S : YMHSetting n 𝔤 V) {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (b : ℝ) (y : Fin 2 → ℝ) (ψ : (Fin 2 → ℝ) → ℝ)
    (e : OneFormVal 𝔤) (δ : Fin 2 → ℝ) : OneFormVal 𝔤 :=
  let D := oneFormDiagonalAction S.bracket
  let hSkew := oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left
  let P := localizedRayTransportOperator D hSkew hB.1.continuousOn ψ y b
  (P (torusProj (y + δ))).adjoint
    (curvatureKernelTimeZeroTrace q b (torusProj y) (torusProj (y + δ)) e)

private theorem hasDerivAt_oneFormVal_of_components {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → OneFormVal E} {f' : OneFormVal E} {r : ℝ}
    (hf : ∀ i : Fin 2, HasDerivAt (fun t => f t i) (f' i) r) :
    HasDerivAt f f' r := by
  have h : HasDerivAt (fun t i => f t i) (fun i => f' i) r := hasDerivAt_pi.mpr hf
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => E)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt r h

private theorem piSingle_eq_smul_one (j : Fin 2) (r : ℝ) :
    (Pi.single j r : Fin 2 → ℝ) = r • Pi.single j 1 := by
  ext i
  by_cases hi : i = j <;> simp [hi]

private theorem ennreal_ofReal_mul4_toReal_le {x a b c d : ℝ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ENNReal.ofReal x ≤ (ENNReal.ofReal a * ENNReal.ofReal b) *
      ENNReal.ofReal c * ENNReal.ofReal d) :
    x ≤ a * b * c * d := by
  have hAB : ENNReal.ofReal a * ENNReal.ofReal b ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hABC : (ENNReal.ofReal a * ENNReal.ofReal b) * ENNReal.ofReal c ≠ ⊤ :=
    ENNReal.mul_ne_top hAB ENNReal.ofReal_ne_top
  have htop : ((ENNReal.ofReal a * ENNReal.ofReal b) *
      ENNReal.ofReal c * ENNReal.ofReal d) ≠ ⊤ :=
    ENNReal.mul_ne_top hABC ENNReal.ofReal_ne_top
  have h' := ENNReal.toReal_mono htop h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hx,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb,
    ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hd] using h'

section SkewAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem norm_curvature_component_le_curvature01
    (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤) (x : Torus2) (i j : Fin 2) :
    ‖curvature S A x i j‖ ≤ ‖curvature S A x 0 1‖ := by
  fin_cases i <;> fin_cases j
  · rw [curvature_self, norm_zero]
    exact norm_nonneg _
  · exact le_rfl
  · change ‖curvature S A x 1 0‖ ≤ ‖curvature S A x 0 1‖
    rw [curvature_swap S A x 0 1, norm_neg]
  · rw [curvature_self, norm_zero]
    exact norm_nonneg _

private theorem sqrt_mul_const_ray_majorant_le {T b Υ Φ d : ℝ}
    (hb : 0 < b) (hbT : b ≤ T) (hΥ : 0 ≤ Υ) (hΦ : 0 ≤ Φ) :
    Real.sqrt b * ((∫ _ in (0 : ℝ)..b, Υ / Real.sqrt T) +
        (d / Real.sqrt (3 * b)) * Real.sqrt (∫ _ in (0 : ℝ)..b, Φ ^ 2)) ≤
      b * Υ + Real.sqrt b * d * Φ / Real.sqrt 3 := by
  have hT : 0 < T := hb.trans_le hbT
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 three_pos
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hcurv : (d / Real.sqrt (3 * b)) * Real.sqrt (b * Φ ^ 2) = d * Φ / Real.sqrt 3 := by
    rw [Real.sqrt_mul (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_mul hb.le, Real.sqrt_sq hΦ]
    field_simp [hsb.ne', hs3.ne']
  have htime : Real.sqrt b * (b * (Υ / Real.sqrt T)) ≤ b * Υ := calc
    _ = (b * Υ) * (Real.sqrt b / Real.sqrt T) := by ring
    _ ≤ (b * Υ) * 1 := mul_le_mul_of_nonneg_left
      ((div_le_one hsT).2 (Real.sqrt_le_sqrt hbT)) (mul_nonneg hb.le hΥ)
    _ = _ := mul_one _
  rw [hcurv, mul_add]
  exact add_le_add htime (le_of_eq (by ring))

private theorem normalized_ray_deriv_profile_le {b c r d ℓ L Υ Φ : ℝ}
    (hb : 0 < b) (hb₁ : b ≤ 1) (hc : 0 < c) (hr : 0 ≤ r) (hd : d ≤ 2 * r)
    (hL : 0 ≤ L) (hΥ : 0 ≤ Υ) (hΦ : 0 ≤ Φ)
    (hℓ : Real.sqrt b * ℓ ≤ L * (b * Υ + Real.sqrt b * d * Φ / Real.sqrt 3)) :
    b ^ (-(3 / 2) : ℝ) * Real.exp (-(c * r ^ 2 / b)) +
        ℓ * (b ^ (-1 : ℝ) * Real.exp (-(c * r ^ 2 / b))) ≤
      b ^ (-(3 / 2) : ℝ) *
        ((1 + L * (b * Υ + (3 + 2 / (c / 2)) * b * Φ)) *
          Real.exp (-(c / 2 * r ^ 2 / b))) := by
  let g := Real.exp (-(c * r ^ 2 / b))
  let g' := Real.exp (-(c / 2 * r ^ 2 / b))
  let A := 3 + 2 / (c / 2)
  have hg : 0 ≤ g := Real.exp_nonneg _
  have hg' : g ≤ g' := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg r)) hb.le)
  have hdg : d * g ≤ A * Real.sqrt b * g' := by
    have h := add_displacement_mul_gaussian_le hb hb₁ (half_pos hc) hr hd
    rw [show 2 * (c / 2) = c by ring] at h
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hb.le) hg).trans h
  have hdiv : Φ / Real.sqrt 3 ≤ Φ := by
    have hs3 : (1 : ℝ) ≤ Real.sqrt 3 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 3 by norm_num)
    exact (div_le_iff₀ (Real.sqrt_pos.2 three_pos)).2 (le_mul_of_one_le_right hΦ hs3)
  have hcurv : (Real.sqrt b * d * Φ / Real.sqrt 3) * g ≤ (A * b * Φ) * g' := calc
    _ = (Real.sqrt b * (Φ / Real.sqrt 3)) * (d * g) := by ring
    _ ≤ (Real.sqrt b * (Φ / Real.sqrt 3)) * (A * Real.sqrt b * g') :=
      mul_le_mul_of_nonneg_left hdg (by positivity)
    _ ≤ (Real.sqrt b * Φ) * (A * Real.sqrt b * g') := by gcongr
    _ = _ := by
      calc
        _ = (A * Real.sqrt b ^ 2 * Φ) * g' := by ring
        _ = _ := by rw [Real.sq_sqrt hb.le]
  have hscaled : (1 + Real.sqrt b * ℓ) * g ≤ (1 + L * (b * Υ + A * b * Φ)) * g' := calc
    _ ≤ (1 + L * (b * Υ + Real.sqrt b * d * Φ / Real.sqrt 3)) * g :=
      mul_le_mul_of_nonneg_right (add_le_add_right hℓ 1) hg
    _ = g + L * ((b * Υ) * g + (Real.sqrt b * d * Φ / Real.sqrt 3) * g) := by ring
    _ ≤ g' + L * ((b * Υ) * g' + (A * b * Φ) * g') :=
      add_le_add hg' (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hg' (mul_nonneg hb.le hΥ)) hcurv) hL)
    _ = _ := by ring
  have hp : b ^ (-(3 / 2) : ℝ) * Real.sqrt b = b ^ (-1 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hb]
    norm_num
  calc
    _ = b ^ (-(3 / 2) : ℝ) * ((1 + Real.sqrt b * ℓ) * g) := by rw [← hp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscaled (Real.rpow_nonneg hb.le _)

/-- The exact localized inverse-transport column of the time-zero trace. -/
@[expose] noncomputable def localizedTimeZeroTraceColumnSkew
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (b : ℝ) (y : Fin 2 → ℝ) (ψ : (Fin 2 → ℝ) → ℝ)
    (e : OneFormVal E) (δ : Fin 2 → ℝ) : OneFormVal E :=
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let D := oneFormDiagonalAction act
  let hSkew := oneFormDiagonalAction_inner_skew act hskew
  let P := localizedRayTransportOperator D hSkew hB.1.continuousOn ψ y b
  (P (torusProj (y + δ))).adjoint
    (curvatureKernelTimeZeroTrace q b (torusProj y) (torusProj (y + δ)) e)

/-- Uniform Gaussian bounds for the actual localized inverse-transport column
and its ordinary first spatial derivatives. The coefficient has the slab-wide
curvature prefactor from TeX 5972--5977, while the lag powers and curvature
polynomial remain explicit for the later interior and annular absorptions. -/
theorem
    eventually_exists_uniform_localized_timeZeroTrace_column_and_partial_le_gaussian_of_skewAction
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
        (hB : IsYMFlowOn S (Icc 0 T) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q →
        ∀ b ∈ Ioc 0 T, b ≤ 1 → ∀ {Υ Φ : ℝ}, 0 ≤ Υ → 0 ≤ Φ →
        (∀ t ∈ Ioo 0 T, ∀ x,
          Real.sqrt T *
            ‖covariantGradient S.bracket (B t)
              (fun z => curvature S (B t) z 0 1) x‖ ≤ Υ) →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖curvature S (B t) x 0 1‖ ≤ Φ) →
        ∀ (y z : Fin 2 → ℝ), (∀ i, |z i| < Real.pi) →
        ∀ {ψ : (Fin 2 → ℝ) → ℝ},
          (∀ᶠ x in 𝓝 (torusProj (y + z)), ψ (centredCellLift y x - y) = 1) →
        ∀ e : OneFormVal E,
          let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
          let U (δ : Fin 2 → ℝ) :=
            localizedTimeZeroTraceColumnSkew S act hskew hB (q := q) b y ψ e δ
          let F :=
            Real.exp ((C₀ + 2) * T * Φ) * (1 + 4 * T * Υ)
          let G := Real.exp (-(c * ‖z‖ ^ 2 / b))
          let L := ‖act.toContinuousBilinearMap‖
          ENNReal.ofReal ‖U z‖ ≤
            ENNReal.ofReal ((C * F) * (b ^ (-1 : ℝ) * G) * ‖e‖) ∧
          ∀ j : Fin 2, ENNReal.ofReal ‖planePartialV j U z‖ ≤
            ENNReal.ofReal ((C * F) *
              (b ^ (-(3 / 2) : ℝ) *
                ((1 + L * (b * Υ + (3 + 2 / c) * b * Φ)) * G)) * ‖e‖) := by
  filter_upwards [eventually_exists_timeZeroTrace_conjugated_column_bounds_uniform_of_skewAction
    S act hLie hskew] with C₀ hC₀
  obtain ⟨c, C₁, hc, hC₁, hUniform⟩ := hC₀
  refine ⟨c, 2 * C₁, hc, by positivity, ?_⟩
  intro T B hB q hq b hb hb₁ Υ Φ hΥ hΦ hgrad hcurv y z hz ψ hψ e
  change _ ∧ _ at hB
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨K, hK, hKq, hLim, hColumn⟩ :=
    hUniform hB hq b hb hb₁ hΥ hΦ hgrad hcurv
  let D := oneFormDiagonalAction act
  let hSkew := oneFormDiagonalAction_inner_skew act hskew
  have hBcont : ContinuousOn
      (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc 0 T ×ˢ Set.univ) := hB.1.continuousOn
  let P₀ (w : Fin 2 → ℝ) :=
    transportAlongRay D hSkew hBcont y b w 1
  let Q (x : Torus2) := curvatureKernelTimeZeroTrace q b (torusProj y) x
  let V₀ (w : Fin 2 → ℝ) :=
    (P₀ w).adjoint (Q (torusProj (y + w)) e)
  let P := localizedRayTransportOperator D hSkew hBcont ψ y b
  let U (w : Fin 2 → ℝ) :=
    (P (torusProj (y + w))).adjoint (Q (torusProj (y + w)) e)
  let F := Real.exp ((C₀ + 2) * T * Φ) * (1 + 4 * T * Υ)
  let G := Real.exp (-(c * ‖z‖ ^ 2 / b))
  let A₀ := b ^ (-1 : ℝ) * G
  let A₁ := b ^ (-(3 / 2) : ℝ) *
    ((1 + ‖act.toContinuousBilinearMap‖ *
      (b * Υ + (3 + 2 / c) * b * Φ)) * G)
  have hT : 0 < T := lt_of_lt_of_le hb.1 hb.2
  have hF : 0 ≤ F := by
    dsimp [F]
    positivity
  have hA₀ : 0 ≤ A₀ := by
    dsimp [A₀, G]
    exact mul_nonneg (Real.rpow_nonneg hb.1.le _) (Real.exp_nonneg _)
  have hA₁ : 0 ≤ A₁ := by
    dsimp [A₁, G]
    have hCoeff : 0 ≤ (3 + 2 / c : ℝ) := by positivity
    have hCurvature : 0 ≤ b * Υ + (3 + 2 / c) * b * Φ :=
      add_nonneg (mul_nonneg hb.1.le hΥ)
        (mul_nonneg (mul_nonneg hCoeff hb.1.le) hΦ)
    have hPoly : 0 ≤ 1 + ‖act.toContinuousBilinearMap‖ *
        (b * Υ + (3 + 2 / c) * b * Φ) :=
      add_nonneg (by norm_num)
        (mul_nonneg (norm_nonneg act.toContinuousBilinearMap) hCurvature)
    apply mul_nonneg (Real.rpow_nonneg hb.1.le _)
    apply mul_nonneg
    · exact hPoly
    · exact Real.exp_nonneg _
  have hDist : dist (torusProj (y + z)) (torusProj y) = ‖z‖ :=
    dist_torusProj_add_eq_norm_of_abs_lt_pi y z hz
  have hbLag : b ∈ Icc (0 : ℝ) (T - 0) := by
    simpa only [sub_zero] using ⟨hb.1.le, hb.2⟩
  have hTrace (w : Fin 2 → ℝ) :
      curvatureKernelTimeZeroTrace q b (torusProj y) (torusProj (y + w)) =
        K 0 (torusProj y) (torusProj (y + w)) :=
    curvatureKernelTimeZeroTrace_eq_of_tendsto (hLim (torusProj y) (torusProj (y + w)))
  have hAdj (w : Fin 2 → ℝ) (i : Fin 2) :
      V₀ w i =
        (transportAlongRay act hskew hBcont y b w 1).adjoint
          (Q (torusProj (y + w)) e i) :=
    adjoint_transportAlongRay_oneFormDiagonalAction_apply act
      hskew hBcont y w hbLag
      (by norm_num) (Q (torusProj (y + w)) e) i
  have hNear : U =ᶠ[𝓝 z] V₀ := by
    have hAdd : Continuous (fun w : Fin 2 → ℝ => y + w) := continuous_const.add continuous_id
    have hProj : Continuous (fun w : Fin 2 → ℝ => torusProj (y + w)) :=
      torusProj_isOpenQuotientMap.continuous.comp hAdd
    filter_upwards [hAdd.continuousAt.tendsto.eventually
        (eventually_centredCellLift_torusProj hz),
      hProj.continuousAt.tendsto.eventually hψ] with w hCell hψw
    have hCell' : centredCellLift y (torusProj (y + w)) - y = w := by
      rw [hCell, add_sub_cancel_left]
    have hψ' : ψ w = 1 := by simpa only [hCell'] using hψw
    simp only [U, P, V₀, P₀, localizedRayTransportOperator, hCell', hψ', one_smul]
  have hValueComp (i : Fin 2) :
      ‖V₀ z i‖ ≤ C₁ * F * A₀ * ‖e‖ := by
    have hValue := (hColumn y hz 0 i e).1
    rw [hDist] at hValue
    have hV0 : V₀ z i =
        (transportAlongRay act hskew hBcont y b z 1).adjoint
          (K 0 (torusProj y) (torusProj (y + z)) e i) := by
      simpa only [Q, hTrace z] using hAdj z i
    rw [← hV0] at hValue
    have hValue' := ennreal_ofReal_mul4_toReal_le
      (a := C₁) (b := F) (c := A₀) (d := ‖e‖)
      (norm_nonneg (V₀ z i)) (le_of_lt hC₁) hF hA₀
      (norm_nonneg e)
      (by simpa only [F, A₀] using hValue)
    simpa only [F, A₀] using hValue'
  have hValue : ‖U z‖ ≤ (2 * C₁) * F * A₀ * ‖e‖ := by
    rw [hNear.self_of_nhds]
    calc
      ‖V₀ z‖ ≤ ‖V₀ z 0‖ + ‖V₀ z 1‖ := norm_oneFormVal_le_add _
      _ ≤ C₁ * F * A₀ * ‖e‖ + C₁ * F * A₀ * ‖e‖ :=
        add_le_add (hValueComp 0) (hValueComp 1)
      _ = (2 * C₁) * F * A₀ * ‖e‖ := by ring
  refine ⟨ENNReal.ofReal_le_ofReal hValue, ?_⟩
  intro j
  have hData (k : Fin 2) := hColumn y hz j k e
  let d (k : Fin 2) : E := Classical.choose (hData k).2
  have hD (k : Fin 2) :
      HasDerivAt
        (fun u : ℝ =>
          (transportAlongRay act hskew hB.1.continuousOn y b
            (z + u • Pi.single j 1) 1).adjoint
            (K 0 (torusProj y) (torusProj (y + z + u • Pi.single j 1)) e k))
        (d k) 0 := (Classical.choose_spec (hData k).2).1
  have hDBound (k : Fin 2) : ‖d k‖ ≤ C₁ * F * A₁ * ‖e‖ := by
    have hBound := (Classical.choose_spec (hData k).2).2
    have hBoundE :
        ENNReal.ofReal ‖d k‖ ≤
          (ENNReal.ofReal C₁ * ENNReal.ofReal F) *
            ENNReal.ofReal A₁ * ENNReal.ofReal ‖e‖ := by
      simpa only [d, F, A₁, hDist] using hBound
    exact ennreal_ofReal_mul4_toReal_le
      (a := C₁) (b := F) (c := A₁) (d := ‖e‖)
      (norm_nonneg (d k)) (le_of_lt hC₁) hF hA₁
      (norm_nonneg e)
      hBoundE
  let d₁ (k : Fin 2) : E := d k
  let D₁ : OneFormVal E := WithLp.toLp 2 d₁
  have hVLine : HasDerivAt (fun s : ℝ => V₀ (z + Pi.single j s)) D₁ 0 := by
    apply hasDerivAt_oneFormVal_of_components
    intro k
    have hLineEq :
        (fun s : ℝ => V₀ (z + Pi.single j s) k) =
          (fun u : ℝ =>
            (transportAlongRay act hskew hB.1.continuousOn y b
              (z + u • Pi.single j 1) 1).adjoint
              (K 0 (torusProj y) (torusProj (y + z + u • Pi.single j 1)) e k)) := by
      funext s
      rw [piSingle_eq_smul_one j s]
      rw [hAdj (z + s • Pi.single j 1) k]
      simp only [Q, hTrace]
      simp only [add_assoc]
    rw [hLineEq]
    simpa only [D₁, d₁] using hD k
  have hLine : Tendsto (fun s : ℝ => z + Pi.single j s) (𝓝 0) (𝓝 z) := by
    have hSingle : Continuous (fun s : ℝ => (Pi.single j s : Fin 2 → ℝ)) :=
      continuous_pi fun i => by
        by_cases hi : i = j
        · subst i
          have hCoord :
              (fun s : ℝ => (Pi.single j s : Fin 2 → ℝ) j) = id := by
            funext s
            simp
          rw [hCoord]
          exact continuous_id
        · simpa only [Pi.single_eq_of_ne hi] using
            (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
    have hCont : Continuous (fun s : ℝ => z + Pi.single j s) := continuous_const.add hSingle
    simpa only [Pi.single_zero, add_zero] using hCont.continuousAt (x := 0) |>.tendsto
  have hLineNear :
      (fun s : ℝ => U (z + Pi.single j s)) =ᶠ[𝓝 0]
        (fun s : ℝ => V₀ (z + Pi.single j s)) := hLine.eventually hNear
  have hULine : HasDerivAt (fun s : ℝ => U (z + Pi.single j s)) D₁ 0 :=
    hVLine.congr_of_eventuallyEq hLineNear
  have hPartial : planePartialV j U z = D₁ := by
    simpa only [planePartialV] using hULine.deriv
  have hDeriv : ‖planePartialV j U z‖ ≤ (2 * C₁) * F * A₁ * ‖e‖ := by
    rw [hPartial]
    calc
      ‖D₁‖ ≤ ‖D₁ 0‖ + ‖D₁ 1‖ := norm_oneFormVal_le_add _
      _ ≤ C₁ * F * A₁ * ‖e‖ + C₁ * F * A₁ * ‖e‖ :=
        add_le_add (by simpa only [D₁, d₁] using hDBound 0)
          (by simpa only [D₁, d₁] using hDBound 1)
      _ = (2 * C₁) * F * A₁ * ‖e‖ := by ring
  exact ENNReal.ofReal_le_ofReal hDeriv

end SkewAction

/-- The uniform bound specialized to the adjoint action. -/
theorem eventually_exists_uniform_localized_timeZeroTrace_column_and_partial_le_gaussian
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
        (hB : IsYMFlowOn S (Icc 0 T) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T B q →
        ∀ b ∈ Ioc 0 T, b ≤ 1 → ∀ {Υ Φ : ℝ}, 0 ≤ Υ → 0 ≤ Φ →
        (∀ t ∈ Ioo 0 T, ∀ x,
          Real.sqrt T *
            ‖covariantGradient S.bracket (B t)
              (fun z => curvature S (B t) z 0 1) x‖ ≤ Υ) →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖curvature S (B t) x 0 1‖ ≤ Φ) →
        ∀ (y z : Fin 2 → ℝ), (∀ i, |z i| < Real.pi) →
        ∀ {ψ : (Fin 2 → ℝ) → ℝ},
          (∀ᶠ x in 𝓝 (torusProj (y + z)), ψ (centredCellLift y x - y) = 1) →
        ∀ e : OneFormVal 𝔤,
          let _ : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
          let U (δ : Fin 2 → ℝ) :=
            localizedTimeZeroTraceColumn S hB (q := q) b y ψ e δ
          let F :=
            Real.exp ((C₀ + 2) * T * Φ) * (1 + 4 * T * Υ)
          let G := Real.exp (-(c * ‖z‖ ^ 2 / b))
          let L := ‖S.bracket.toContinuousBilinearMap‖
          ENNReal.ofReal ‖U z‖ ≤
            ENNReal.ofReal ((C * F) * (b ^ (-1 : ℝ) * G) * ‖e‖) ∧
          ∀ j : Fin 2, ENNReal.ofReal ‖planePartialV j U z‖ ≤
            ENNReal.ofReal ((C * F) *
              (b ^ (-(3 / 2) : ℝ) *
                ((1 + L * (b * Υ + (3 + 2 / c) * b * Φ)) * G)) * ‖e‖) := by
  simpa only [localizedTimeZeroTraceColumnSkew, localizedTimeZeroTraceColumn] using
    eventually_exists_uniform_localized_timeZeroTrace_column_and_partial_le_gaussian_of_skewAction
      S S.bracket S.bracket_act S.inner_bracket_left

end YangMillsGlobal.Proofs

end
