/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerUniformLocalizedColumn
public import YangMillsGlobal.Heat.StationaryMehlerScaledCoefficients

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Prelim.CovariantCommutators

/-! # The interior scaled Gaussian bound for the localized time-zero column -/

public section

open Filter Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem planeSq_le_twice_norm_sq (z : Fin 2 → ℝ) :
    planeSq z ≤ 2 * ‖z‖ ^ 2 := by
  have h (j : Fin 2) : z j ^ 2 ≤ ‖z‖ ^ 2 := by
    have h' := pow_le_pow_left₀ (norm_nonneg (z j)) (norm_le_pi_norm z j) 2
    simpa only [Real.norm_eq_abs, sq_abs] using h'
  unfold planeSq
  linarith only [h 0, h 1]

private theorem exp_neg_norm_sq_le_planeSq {a c t : ℝ} (hc : 0 ≤ c) (ht : 0 < t)
    (ha : 2 * c ≤ a) (z : Fin 2 → ℝ) :
    Real.exp (-(a * ‖z‖ ^ 2 / t)) ≤ Real.exp (-(c * planeSq z / t)) := by
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  refine div_le_div_of_nonneg_right ?_ ht.le
  calc
    c * planeSq z ≤ c * (2 * ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (planeSq_le_twice_norm_sq z) hc
    _ = (2 * c) * ‖z‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ha (sq_nonneg _)

private theorem ennreal_ofReal_le_ofReal_real {x y : ℝ} (hy : 0 ≤ y)
    (h : ENNReal.ofReal x ≤ ENNReal.ofReal y) : x ≤ y :=
  (ENNReal.ofReal_le_ofReal_iff hy).mp h

section SkewAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- On the cutoff plateau, the exact inverse-transported time-zero trace column
satisfies the scaled interior Mehler forcing estimate. The extra time-curvature
and initial-pole bounds are the explicit inputs of the interior coefficient
estimate. The spatial curvature and gradient bounds are uniform on the slab.
See TeX lines 5946–5962 and 5971–5975. -/
theorem eventually_exists_uniform_localizedTimeZeroTrace_interiorForcing_le_gaussian_of_skewAction
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u)) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {T t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
        (hB : IsYMFlowOn S (Icc 0 T) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q →
        (ht : t ∈ Ioo 0 T) → t ≤ 1 →
        ∀ {Υ Φ : ℝ}, 0 ≤ Υ → 0 ≤ Φ →
        (∀ r ∈ Ioo 0 T, ∀ x, Real.sqrt T *
          ‖covariantGradient S.bracket (B r)
            (fun u => curvature S (B r) u 0 1) x‖ ≤ Υ) →
        (∀ r ∈ Ioo 0 T, ∀ x, ‖curvature S (B r) x 0 1‖ ≤ Φ) →
        (∀ r ∈ Ioo 0 T, ∀ x,
          T * ‖deriv (fun s => curvature S (B s) x 0 1) r‖ ≤ Υ) →
        ∀ (y z : Fin 2 → ℝ), (∀ j, |z j| < Real.pi) →
        {ψ : (Fin 2 → ℝ) → ℝ} → ContDiff ℝ (⊤ : ℕ∞) ψ →
        ∀ {ρ : ℝ}, ρ < Real.pi → tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ} →
        (∀ᶠ w in 𝓝 z, ψ w = 1) →
        ‖curvature S (B 0) (torusProj y) 0 1‖ ≤ Φ →
        ∀ e : OneFormVal E,
          let _ : CompleteSpace (OneFormVal E) :=
            FiniteDimensional.complete ℝ (OneFormVal E)
          let D := oneFormDiagonalAction act
          let P := fun r => localizedRayTransportOperator D
            (oneFormDiagonalAction_inner_skew act hskew)
            hB.1.continuousOn ψ y r
          let θ := torusProj (y + z)
          let Q := (curvatureKernelTimeZeroTrace q t (torusProj y) θ) e
          let v := (P t θ).adjoint Q
          let U (δ : Fin 2 → ℝ) :=
            localizedTimeZeroTraceColumnSkew S act hskew hB (q := q) t y ψ e δ
          let w (j : Fin 2) := planePartialV j U z
          let X := act (curvature S (B 0) (torusProj y) 0 1)
          let F := Real.exp ((C₀ + 2) * T * Φ) * (1 + 4 * T * Υ)
          ‖-(P t θ).adjoint
              ((deriv (fun r => P r θ) t -
                covLap (leftOperatorAct D) (B t) (P t) θ) v) +
            (2 : ℝ) • (∑ j : Fin 2, (P t θ).adjoint
              (covD (leftOperatorAct D) (B t) j (P t) θ (w j))) +
            (2 : ℝ) • (P t θ).adjoint (curvAct S act (B t) θ Q) -
            ((2 : ℝ) • rotBlock X v + (planeSq z / 4) •
              diagBlock (X ∘ₗ X) v +
              diagBlock X ((-z 1) • w 0 + z 0 • w 1))‖ ≤
          C * F * t ^ (-1 : ℝ) * (1 + t * Φ + t * Υ) * Υ *
            Real.exp (-(c * planeSq z / t)) * ‖e‖ := by
  filter_upwards
    [eventually_exists_uniform_localized_timeZeroTrace_column_and_partial_le_gaussian_of_skewAction
      S act hLie hskew]
    with C₀ hColumn
  obtain ⟨c₀, Ccol, hc₀, hCcol, hColumn⟩ := hColumn
  let : CompleteSpace (OneFormVal E) := FiniteDimensional.complete ℝ (OneFormVal E)
  let c := c₀ / 6
  let R₀ := ContinuousLinearMap.opNorm (σ₁₂ := RingHom.id ℝ) (E := 𝔤)
    (F := OneFormVal E →L[ℝ] OneFormVal E)
    (oneFormDiagonalAction act).toContinuousBilinearMap
  let L₀ := ‖act.toContinuousBilinearMap‖
  let Aforce₀ := R₀ + 4 * R₀ ^ 2 + (10 / 3) * R₀ ^ 2 + 2 * L₀
  let Kderiv := 1 + L₀ + L₀ * (3 + 2 / c₀)
  let Kgauss := (2 * (1 + 2 / c)) ^ 2
  let Ctotal := Ccol * Kgauss * (Aforce₀ + 2 * R₀ * Kderiv + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hR₀ : 0 ≤ R₀ := by
    dsimp only [R₀]
    unfold ContinuousLinearMap.opNorm
    exact Real.sInf_nonneg fun _ => And.left
  have hL₀ : 0 ≤ L₀ := by
    simpa only [L₀] using norm_nonneg act.toContinuousBilinearMap
  have hKgauss : 0 < Kgauss := by dsimp [Kgauss]; positivity
  have hCtotal : 0 < Ctotal := by
    dsimp [Ctotal, Kgauss, Aforce₀, Kderiv]
    positivity
  refine ⟨c, Ctotal, hc, hCtotal, ?_⟩
  intro T t B hB q hq ht ht₁ Υ Φ hΥ hΦ hGrad hCurv hTime y z hz ψ hψ ρ hρ hψρ
    hψlocal hPole e _ D P θ Q v U w X F
  have hAforce₀ : 0 ≤ Aforce₀ := by dsimp [Aforce₀]; positivity
  have hKderiv : 0 ≤ Kderiv := by dsimp [Kderiv]; positivity
  have hψcolumn : ∀ᶠ x in 𝓝 (torusProj (y + z)),
      ψ (centredCellLift y x - y) = 1 := by
    have hMap : Filter.map torusProj (𝓝 (y + z)) = 𝓝 (torusProj (y + z)) :=
      torusProj_isOpenQuotientMap.isOpenMap.map_nhds_eq
        torusProj_isOpenQuotientMap.continuous.continuousAt
    have hsub : Tendsto (fun x : Fin 2 → ℝ => x - y) (𝓝 (y + z)) (𝓝 z) := by
      simpa only [add_sub_cancel_left] using (continuous_sub_right y).tendsto (y + z)
    rw [← hMap]
    apply Filter.eventually_map.2
    filter_upwards [eventually_centredCellLift_torusProj hz, hsub.eventually hψlocal]
      with x hCell hLocal
    have hCell' : centredCellLift y (torusProj x) - y = x - y := by rw [hCell]
    simpa only [hCell'] using hLocal
  have htT : t ∈ Ioc 0 T := ⟨ht.1, ht.2.le⟩
  have hColumnAt := hColumn hB hq t htT ht₁ hΥ hΦ hGrad hCurv y z hz hψcolumn e
  let G₀ := Real.exp (-(c₀ * ‖z‖ ^ 2 / t))
  let Poly₀ := 1 + L₀ * (t * Υ + (3 + 2 / c₀) * t * Φ)
  let σ := (∑ j : Fin 2, |z j|) / Real.sqrt t
  let p := 1 + σ + σ ^ 2
  have hT : 0 < T := ht.1.trans ht.2
  have htInv : 0 ≤ t ^ (-1 : ℝ) := Real.rpow_nonneg ht.1.le _
  have hCoeff₀ : 0 ≤ (3 + 2 / c₀ : ℝ) := by positivity
  have hPoly₀ : 0 ≤ Poly₀ := by
    dsimp only [Poly₀]
    apply add_nonneg (by norm_num)
    apply mul_nonneg hL₀
    exact add_nonneg (mul_nonneg ht.1.le hΥ)
      (mul_nonneg (mul_nonneg hCoeff₀ ht.1.le) hΦ)
  have hG₀ : 0 ≤ G₀ := by dsimp only [G₀]; exact Real.exp_nonneg _
  have hF : 0 ≤ F := by
    dsimp only [F]
    apply mul_nonneg (Real.exp_nonneg _)
    have hTΥ : 0 ≤ T * Υ := mul_nonneg hT.le hΥ
    linarith
  have hValue : ‖v‖ ≤ Ccol * F * (t ^ (-1 : ℝ) * G₀) * ‖e‖ := by
    apply ennreal_ofReal_le_ofReal_real (by positivity)
    have hv := hColumnAt.1
    simpa only [localizedTimeZeroTraceColumnSkew, G₀] using hv
  have hDerivative (j : Fin 2) :
      ‖w j‖ ≤ Ccol * F * (t ^ (-(3 / 2) : ℝ) * (Poly₀ * G₀)) * ‖e‖ := by
    apply ennreal_ofReal_le_ofReal_real
      (mul_nonneg (mul_nonneg (mul_nonneg hCcol.le hF)
        (mul_nonneg (Real.rpow_nonneg ht.1.le _) (mul_nonneg hPoly₀ hG₀))) (norm_nonneg e))
    have hw := hColumnAt.2 j
    simpa only [localizedTimeZeroTraceColumnSkew, U, w, Poly₀, G₀, L₀] using hw
  have hGnorm : G₀ ≤ Real.exp (-(3 * c * planeSq z / t)) := by
    dsimp only [G₀, c]
    exact exp_neg_norm_sq_le_planeSq (by positivity) ht.1 (by ring_nf; linarith) z
  have hσ : 0 ≤ σ := by dsimp only [σ]; positivity
  have hp₁ : 1 ≤ p := by
    dsimp only [p]
    exact (le_add_of_nonneg_right hσ).trans (le_add_of_nonneg_right (sq_nonneg σ))
  have hAbsorb := mehler_scaled_displacement_gaussian_le ht.1 hc z
  have hScaled :
      p ^ 2 * G₀ ≤ Kgauss * Real.exp (-(c * planeSq z / t)) := by
    calc
      _ ≤ p ^ 2 * Real.exp (-(3 * c * planeSq z / t)) :=
        mul_le_mul_of_nonneg_left hGnorm (sq_nonneg p)
      _ ≤ _ := by simpa only [Kgauss, p, σ] using hAbsorb
  have hpG : p * G₀ ≤ Kgauss * Real.exp (-(c * planeSq z / t)) := by
    calc
      _ ≤ p ^ 2 * G₀ := by
        exact mul_le_mul_of_nonneg_right
          (by rw [pow_two]; exact le_mul_of_one_le_right (zero_le_one.trans hp₁) hp₁) hG₀
      _ ≤ _ := hScaled
  have hPoly : Poly₀ ≤ Kderiv * (1 + t * Φ + t * Υ) := by
    have htΦ : 0 ≤ t * Φ := mul_nonneg ht.1.le hΦ
    have htΥ : 0 ≤ t * Υ := mul_nonneg ht.1.le hΥ
    have hcoeff : 0 ≤ 3 + 2 / c₀ := hCoeff₀
    have hK₁ : 1 ≤ Kderiv := by
      dsimp only [Kderiv]
      have hprod := mul_nonneg hL₀ hcoeff
      linarith
    have hKL : L₀ ≤ Kderiv := by
      dsimp only [Kderiv]
      have hprod := mul_nonneg hL₀ hcoeff
      linarith
    have hKLC : L₀ * (3 + 2 / c₀) ≤ Kderiv := by
      dsimp only [Kderiv]
      linarith
    dsimp only [Poly₀]
    calc
      _ = 1 + L₀ * (t * Υ) +
          (L₀ * (3 + 2 / c₀)) * (t * Φ) := by ring
      _ ≤ Kderiv + Kderiv * (t * Υ) + Kderiv * (t * Φ) := by
        exact add_le_add
          (add_le_add hK₁ (mul_le_mul_of_nonneg_right hKL htΥ))
          (mul_le_mul_of_nonneg_right hKLC htΦ)
      _ = _ := by ring
  have hPower : Real.sqrt t * t ^ (-(3 / 2) : ℝ) = t ^ (-1 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht.1]
    exact congrArg (fun a : ℝ => t ^ a) (by norm_num)
  have hInterior := norm_localizedMehler_interiorForcing_le_scaled_of_skewAction
    S act hskew hLie hB ht y z hz
    hψ hρ hψρ hψlocal hΥ hΦ hGrad hTime hPole Q w
  have hp : 0 ≤ p := zero_le_one.trans hp₁
  have hPolyTarget : 0 ≤ 1 + t * Φ + t * Υ := by
    exact add_nonneg (add_nonneg (by norm_num) (mul_nonneg ht.1.le hΦ))
      (mul_nonneg ht.1.le hΥ)
  have hForceBase : 0 ≤ F * t ^ (-1 : ℝ) * (1 + t * Φ + t * Υ) * Υ := by
    exact mul_nonneg (mul_nonneg (mul_nonneg hF htInv) hPolyTarget) hΥ
  let H := F * t ^ (-1 : ℝ) * (1 + t * Φ + t * Υ) * Υ *
    Real.exp (-(c * planeSq z / t)) * ‖e‖
  have hH : 0 ≤ H := by
    dsimp only [H]
    exact mul_nonneg (mul_nonneg hForceBase (Real.exp_nonneg _)) (norm_nonneg _)
  have hFirstFactor : 0 ≤ Aforce₀ * (Υ * (1 + t * Φ + t * Υ) * p ^ 2) :=
    mul_nonneg hAforce₀ (mul_nonneg (mul_nonneg hΥ hPolyTarget) (sq_nonneg p))
  have hFirstScale : 0 ≤ (Ccol * Aforce₀) * F * t ^ (-1 : ℝ) *
      (1 + t * Φ + t * Υ) * Υ * ‖e‖ := by positivity
  have hSecondFactor : 0 ≤ R₀ * (Real.sqrt t * Υ * p) :=
    mul_nonneg hR₀ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hΥ) hp)
  have hSecondScale : 0 ≤ (2 * R₀ * Ccol * Kderiv) *
      (F * t ^ (-1 : ℝ) * (1 + t * Φ + t * Υ) * Υ * ‖e‖) := by
    exact mul_nonneg (by positivity) (mul_nonneg hForceBase (norm_nonneg _))
  have hFirst :
      Aforce₀ * (Υ * (1 + t * Φ + t * Υ) * p ^ 2) * ‖v‖ ≤
        (Ccol * Kgauss * Aforce₀) * H := by
    calc
      _ ≤ Aforce₀ * (Υ * (1 + t * Φ + t * Υ) * p ^ 2) *
          (Ccol * F * (t ^ (-1 : ℝ) * G₀) * ‖e‖) :=
        mul_le_mul_of_nonneg_left hValue hFirstFactor
      _ = (Ccol * Aforce₀) * F * t ^ (-1 : ℝ) *
          (1 + t * Φ + t * Υ) * Υ * ‖e‖ * (p ^ 2 * G₀) := by ring
      _ ≤ (Ccol * Aforce₀) * F * t ^ (-1 : ℝ) *
          (1 + t * Φ + t * Υ) * Υ * ‖e‖ *
          (Kgauss * Real.exp (-(c * planeSq z / t))) :=
        mul_le_mul_of_nonneg_left hScaled hFirstScale
      _ = (Ccol * Kgauss * Aforce₀) * H := by dsimp only [H]; ring
  have hDerivSum : ‖w 0‖ + ‖w 1‖ ≤
      2 * (Ccol * F * (t ^ (-(3 / 2) : ℝ) * (Poly₀ * G₀)) * ‖e‖) := by
    linarith [hDerivative 0, hDerivative 1]
  have hSecond :
      R₀ * (Real.sqrt t * Υ * p) * (‖w 0‖ + ‖w 1‖) ≤
        (Ccol * Kgauss * (2 * R₀ * Kderiv)) * H := by
    calc
      _ ≤ R₀ * (Real.sqrt t * Υ * p) *
          (2 * (Ccol * F * (t ^ (-(3 / 2) : ℝ) * (Poly₀ * G₀)) * ‖e‖)) :=
        mul_le_mul_of_nonneg_left hDerivSum hSecondFactor
      _ = (2 * R₀ * Ccol * F * (Real.sqrt t * t ^ (-(3 / 2) : ℝ)) *
          Υ * p * Poly₀ * G₀ * ‖e‖) := by ring
      _ ≤ (2 * R₀ * Ccol * F * t ^ (-1 : ℝ) * Υ * p *
          (Kderiv * (1 + t * Φ + t * Υ)) * G₀ * ‖e‖) := by
        rw [hPower]
        gcongr
      _ = (2 * R₀ * Ccol * Kderiv) *
          (F * t ^ (-1 : ℝ) * (1 + t * Φ + t * Υ) * Υ * ‖e‖) * (p * G₀) := by ring
      _ ≤ (2 * R₀ * Ccol * Kderiv) *
          (F * t ^ (-1 : ℝ) * (1 + t * Φ + t * Υ) * Υ * ‖e‖) *
          (Kgauss * Real.exp (-(c * planeSq z / t))) :=
        mul_le_mul_of_nonneg_left hpG hSecondScale
      _ = (Ccol * Kgauss * (2 * R₀ * Kderiv)) * H := by dsimp only [H]; ring
  have hCoeff : Ccol * Kgauss * (Aforce₀ + 2 * R₀ * Kderiv) ≤ Ctotal := by
    have hbase : 0 ≤ Ccol * Kgauss := mul_nonneg (le_of_lt hCcol) (le_of_lt hKgauss)
    calc
      _ ≤ Ccol * Kgauss * (Aforce₀ + 2 * R₀ * Kderiv + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hbase
      _ = Ctotal := rfl
  calc
    _ ≤ Aforce₀ * (Υ * (1 + t * Φ + t * Υ) * p ^ 2) * ‖v‖ +
        R₀ * (Real.sqrt t * Υ * p) * (‖w 0‖ + ‖w 1‖) := hInterior
    _ ≤ (Ccol * Kgauss * Aforce₀) * H +
        (Ccol * Kgauss * (2 * R₀ * Kderiv)) * H := add_le_add hFirst hSecond
    _ = Ccol * Kgauss * (Aforce₀ + 2 * R₀ * Kderiv) * H := by ring
    _ ≤ Ctotal * H := mul_le_mul_of_nonneg_right hCoeff hH
    _ = Ctotal * F * t ^ (-1 : ℝ) * (1 + t * Φ + t * Υ) * Υ *
        Real.exp (-(c * planeSq z / t)) * ‖e‖ := by dsimp only [H]; ring

end SkewAction

/-- On the cutoff plateau, the exact inverse-transported time-zero trace column
satisfies the scaled interior Mehler forcing estimate. The extra time-curvature
and initial-pole bounds are the explicit inputs of the interior coefficient
estimate. The spatial curvature and gradient bounds are uniform on the slab.
See TeX lines 5946–5962 and 5971–5975. -/
theorem eventually_exists_uniform_localizedTimeZeroTrace_interiorForcing_le_gaussian
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {T t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
        (hB : IsYMFlowOn S (Icc 0 T) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T B q →
        (ht : t ∈ Ioo 0 T) → t ≤ 1 →
        ∀ {Υ Φ : ℝ}, 0 ≤ Υ → 0 ≤ Φ →
        (∀ r ∈ Ioo 0 T, ∀ x, Real.sqrt T *
          ‖covariantGradient S.bracket (B r)
            (fun u => curvature S (B r) u 0 1) x‖ ≤ Υ) →
        (∀ r ∈ Ioo 0 T, ∀ x, ‖curvature S (B r) x 0 1‖ ≤ Φ) →
        (∀ r ∈ Ioo 0 T, ∀ x,
          T * ‖deriv (fun s => curvature S (B s) x 0 1) r‖ ≤ Υ) →
        ∀ (y z : Fin 2 → ℝ), (∀ j, |z j| < Real.pi) →
        {ψ : (Fin 2 → ℝ) → ℝ} → ContDiff ℝ (⊤ : ℕ∞) ψ →
        ∀ {ρ : ℝ}, ρ < Real.pi → tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ} →
        (∀ᶠ w in 𝓝 z, ψ w = 1) →
        ‖curvature S (B 0) (torusProj y) 0 1‖ ≤ Φ →
        ∀ e : OneFormVal 𝔤,
          let _ : CompleteSpace (OneFormVal 𝔤) :=
            FiniteDimensional.complete ℝ (OneFormVal 𝔤)
          let D := oneFormDiagonalAction S.bracket
          let P := fun r => localizedRayTransportOperator D
            (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left)
            hB.1.continuousOn ψ y r
          let θ := torusProj (y + z)
          let Q := (curvatureKernelTimeZeroTrace q t (torusProj y) θ) e
          let v := (P t θ).adjoint Q
          let U (δ : Fin 2 → ℝ) :=
            localizedTimeZeroTraceColumn S hB (q := q) t y ψ e δ
          let w (j : Fin 2) := planePartialV j U z
          let X := S.bracket (curvature S (B 0) (torusProj y) 0 1)
          let F := Real.exp ((C₀ + 2) * T * Φ) * (1 + 4 * T * Υ)
          ‖-(P t θ).adjoint
              ((deriv (fun r => P r θ) t -
                covLap (leftOperatorAct D) (B t) (P t) θ) v) +
            (2 : ℝ) • (∑ j : Fin 2, (P t θ).adjoint
              (covD (leftOperatorAct D) (B t) j (P t) θ (w j))) +
            (P t θ).adjoint
              (curvatureHeatPotential S S.bracket (B t) θ Q) -
            ((2 : ℝ) • rotBlock X v + (planeSq z / 4) •
              diagBlock (X ∘ₗ X) v +
              diagBlock X ((-z 1) • w 0 + z 0 • w 1))‖ ≤
          C * F * t ^ (-1 : ℝ) * (1 + t * Φ + t * Υ) * Υ *
            Real.exp (-(c * planeSq z / t)) * ‖e‖ := by
  simpa only [localizedTimeZeroTraceColumnSkew, localizedTimeZeroTraceColumn,
    curvatureHeatPotential_apply, map_smul] using
    eventually_exists_uniform_localizedTimeZeroTrace_interiorForcing_le_gaussian_of_skewAction
      S S.bracket S.inner_bracket_left S.bracket_act

end YangMillsGlobal.Proofs

end
