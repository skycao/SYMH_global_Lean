module

public import YangMillsGlobal.Heat.StationaryMehlerResidualGaussian

import YangMillsGlobal.Heat.LocalizedRayTransport
import YangMillsGlobal.Heat.OneFormRayTransportComponents
import YangMillsGlobal.Heat.StationaryMehlerClosedSourceTransport
import YangMillsGlobal.Heat.StationaryMehlerLocalizedCutoff
import YangMillsGlobal.Heat.StationaryMehlerUniformPrefactor
import Mathlib.Analysis.Calculus.Deriv.Prod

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

/-- Uniform Gaussian bounds for the actual localized inverse-transport column
and its ordinary first spatial derivatives. The coefficient has the slab-wide
curvature prefactor from TeX 5972--5977, while the lag powers and curvature
polynomial remain explicit for the later interior and annular absorptions. -/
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
  filter_upwards [eventually_exists_timeZeroTrace_conjugated_column_bounds_uniform S]
    with C₀ hC₀
  obtain ⟨c, C₁, hc, hC₁, hUniform⟩ := hC₀
  refine ⟨c, 2 * C₁, hc, by positivity, ?_⟩
  intro T B hB q hq b hb hb₁ Υ Φ hΥ hΦ hgrad hcurv y z hz ψ hψ e
  change _ ∧ _ at hB
  let _ : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  obtain ⟨K, hK, hKq, hLim, hColumn⟩ :=
    hUniform hB hq b hb hb₁ hΥ hΦ hgrad hcurv
  let D := oneFormDiagonalAction S.bracket
  let hSkew := oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left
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
    ((1 + ‖S.bracket.toContinuousBilinearMap‖ *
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
    have hPoly : 0 ≤ 1 + ‖S.bracket.toContinuousBilinearMap‖ *
        (b * Υ + (3 + 2 / c) * b * Φ) :=
      add_nonneg (by norm_num)
        (mul_nonneg (norm_nonneg S.bracket.toContinuousBilinearMap) hCurvature)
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
        (transportAlongRay S.bracket S.inner_bracket_left hBcont y b w 1).adjoint
          (Q (torusProj (y + w)) e i) :=
    adjoint_transportAlongRay_oneFormDiagonalAction_apply S.bracket
      S.inner_bracket_left hBcont y w hbLag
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
        (transportAlongRay S.bracket S.inner_bracket_left hBcont y b z 1).adjoint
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
  let d (k : Fin 2) : 𝔤 := Classical.choose (hData k).2
  have hD (k : Fin 2) :
      HasDerivAt
        (fun u : ℝ =>
          (transportAlongRay S.bracket S.inner_bracket_left hB.1.continuousOn y b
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
  let d₁ (k : Fin 2) : 𝔤 := d k
  let D₁ : OneFormVal 𝔤 := WithLp.toLp 2 d₁
  have hVLine : HasDerivAt (fun s : ℝ => V₀ (z + Pi.single j s)) D₁ 0 := by
    apply hasDerivAt_oneFormVal_of_components
    intro k
    have hLineEq :
        (fun s : ℝ => V₀ (z + Pi.single j s) k) =
          (fun u : ℝ =>
            (transportAlongRay S.bracket S.inner_bracket_left hB.1.continuousOn y b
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

end YangMillsGlobal.Proofs

end
