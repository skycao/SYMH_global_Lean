/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.Gauge.ChartMild
public import YangMillsGlobal.Gauge.TraceTransfer
import YangMillsGlobal.Heat.RoughCoefficientBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Gauge.MatrixRepresentation
import YangMillsGlobal.YMFlow.AdmissibleTimeScale
import YangMillsGlobal.YMFlow.DeTurck.RoughDifference
import YangMillsGlobal.YMFlow.RoughBackgroundRegularity
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Sharp pointwise time rates for the exponential gauge chart -/

public section

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance sharpJetSpace :
    NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1

omit [CompleteSpace E] in
private theorem continuousOn_chartSharpUnweight {T b : ℝ} (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, C(Torus2, E))) :
    ContinuousOn (roughHeatUnweight hT b f) (Ioc 0 T) := by
  have hP : ContinuousOn (fun s : ℝ => s ^ (-b)) (Ioc 0 T) :=
    continuousOn_id.rpow_const fun _ hs => Or.inl hs.1.ne'
  exact hP.smul (f.continuous.Icc_extend' (h := hT)).continuousOn

/-- The weight used to define a continuous forcing path can exceed the actual
positive-time singularity. Duhamel retains the two sharp powers of the
actual singularity in value and in each coordinate derivative. -/
theorem exists_roughFlatJetDuhamel_pointwise_le_of_unweighted_bound {κ T b M : ℝ}
    (hκ : κ < 1) (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hb : b < 1) (hM : 0 ≤ M)
    (f : C(Icc (0 : ℝ) T, C(Torus2, E)))
    (hF : ∀ t ∈ Ioc 0 T, ‖roughHeatUnweight hT b f t‖ ≤ M * t ^ (-κ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      ‖(roughFlatJetDuhamel hT b f t).1.1 x‖ ≤ C * t ^ (1 - κ) ∧
      ∀ j : Fin 2, ‖torusPartial j (roughFlatJetDuhamel hT b f t).1.1 x‖ ≤
        C * t ^ (1 / 2 - κ) := by
  obtain ⟨A, hA, hK⟩ := exists_norm_flatHeatSmoothing_le E
  obtain ⟨C₀, hC₀, hVol₀⟩ := exists_norm_volterraIntegral_le (a := 0) zero_lt_one hκ
  obtain ⟨C₁, hC₁, hVol₁⟩ := exists_norm_volterraIntegral_le
    (a := 1 / 2) (by norm_num) hκ
  let P := M * C₀
  let Q := ((1 + A) * M) * C₁
  have hP : 0 ≤ P := mul_nonneg hM hC₀
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg (by positivity) hM) hC₁
  refine ⟨max P Q, hP.trans (le_max_left _ _), fun t ht x => ?_⟩
  let F₀ (s : ℝ) := flatHeatOperator (t - s) (roughHeatUnweight hT b f s)
  let F₁ (s : ℝ) := flatHeatSmoothing E (t - s) (roughHeatUnweight hT b f s)
  have hFc := (continuousOn_chartSharpUnweight (b := b) hT f).mono
    (fun _ (hs : _ ∈ Ioo 0 t) => ⟨hs.1, hs.2.le.trans ht.2⟩)
  have hC₀' : ContinuousOn F₀ (Ioo 0 t) := by
    have hLag := continuous_real_toNNReal.comp (continuous_const.sub continuous_id :
      Continuous (fun s : ℝ => t - s))
    exact continuous_flatHeatEvolution_apply.comp_continuousOn (hLag.continuousOn.prodMk hFc)
  have hC₁' : ContinuousOn F₁ (Ioo 0 t) :=
    ((continuousOn_flatHeatSmoothing E).comp (continuousOn_const.sub continuousOn_id)
      (show MapsTo (fun s : ℝ => t - s) (Ioo 0 t) (Ioi 0) from
        fun _ hs => sub_pos.mpr hs.2)).clm_apply hFc
  have hF₀ (s : ℝ) (hs : s ∈ Ioo 0 t) :
      ‖F₀ s‖ ≤ M * (s ^ (-κ) * (t - s) ^ (-(0 : ℝ))) := by
    simp only [neg_zero, Real.rpow_zero, mul_one]
    let Z := roughHeatUnweight hT b f s
    calc
      ‖F₀ s‖ ≤ ‖flatHeatOperator (E := E) (t - s)‖ * ‖Z‖ :=
        (flatHeatOperator (E := E) (t - s)).le_opNorm Z
      _ ≤ ‖Z‖ := mul_le_of_le_one_left (norm_nonneg Z)
        (norm_flatHeatOperator_le_one (E := E) (t - s))
      _ ≤ _ := hF s ⟨hs.1, hs.2.le.trans ht.2⟩
  have hF₁ (s : ℝ) (hs : s ∈ Ioo 0 t) :
      ‖F₁ s‖ ≤ ((1 + A) * M) * (s ^ (-κ) * (t - s) ^ (-(1 / 2 : ℝ))) := by
    have hd : 0 < t - s := sub_pos.mpr hs.2
    have hd₁ : t - s ≤ 1 := (sub_le_self _ hs.1.le).trans (ht.2.trans hT₁)
    have hLag : 1 ≤ (t - s) ^ (-(1 : ℝ) / 2) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd₁ (by norm_num)
    have hOp : ‖flatHeatSmoothing E (t - s)‖ ≤ (1 + A) * (t - s) ^ (-(1 : ℝ) / 2) :=
      (hK _ hd).trans (by rw [add_mul, one_mul]; exact add_le_add_left hLag _)
    calc
      _ ≤ ((1 + A) * (t - s) ^ (-(1 : ℝ) / 2)) * (M * s ^ (-κ)) :=
        ((flatHeatSmoothing E (t - s)).le_opNorm _).trans
          (mul_le_mul hOp (hF s ⟨hs.1, hs.2.le.trans ht.2⟩) (norm_nonneg _)
            (mul_nonneg (by positivity) (Real.rpow_nonneg hd.le _)))
      _ = _ := by rw [neg_div]; ring
  have hValue := (hVol₀ ht.1 hC₀' hF₀).2
  have hJet := (hVol₁ ht.1 hC₁' hF₁).2
  let J := roughFlatJetDuhamel hT b f t
  have hJ₀ : ‖J.1.1‖ ≤ P * t ^ (1 - κ) := by
    rw [roughFlatJetDuhamel_value_eq_integral hT hT₁ hb f ht]
    simpa only [P, sub_zero] using hValue
  have hJ₁ : ‖J‖ ≤ Q * t ^ (1 / 2 - κ) := by
    change ‖∫ s in 0..t, F₁ s‖ ≤ _
    simpa only [Q, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hJet
  refine ⟨(J.1.1.norm_coe_le_norm x).trans (hJ₀.trans ?_), fun j => ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.1.le _)
  · rw [torusPartial_eq_torusC1Submodule_snd]
    have h := (J.1.2 x).le_opNorm (Pi.single j (1 : ℝ))
    simp only [Pi.norm_single, norm_one, mul_one] at h
    exact (h.trans ((J.1.2.norm_coe_le_norm x).trans
      ((le_max_right ‖J.1.1‖ ‖J.1.2‖).trans hJ₁))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.1.le _))

private theorem exists_chartCompactNormBound {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup Y] {f : X → Y} (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x (mem_univ _)).trans (le_max_left _ _)⟩

namespace YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

private theorem exists_chartMildForcingSharpBound
    {κ T b MB MD : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T) (hT₁ : T ≤ 1)
    (hMB : 0 ≤ MB) (hMD : 0 ≤ MD) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖B t x‖ ≤ MB)
    (hD : ∀ t ∈ Ioc 0 T, ∀ x, t ^ κ * ‖divFlat (B t) x‖ ≤ MD)
    (J : C(Icc (0 : ℝ) T, torusC1Submodule 𝔤))
    (f : C(Icc (0 : ℝ) T, C(Torus2, 𝔤)))
    (hJ₀ : J ⟨0, le_rfl, hT⟩ = 0)
    (hActual : ∀ t : Ioc (0 : ℝ) T, ∀ x,
      let q : Icc (0 : ℝ) T := ⟨t, t.property.1.le, t.property.2⟩
      (S.gaugeExpRightLogDifferential ((J q).1.1 x)).IsInvertible ∧
      roughHeatUnweight hT b f t x = S.gaugeExpChartForcing (J q).1.1 (B t) x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 T, ‖roughHeatUnweight hT b f t‖ ≤ M * t ^ (-κ) := by
  let I := Icc (0 : ℝ) T
  let U (p : I × Torus2) := (J p.1).1.1 p.2
  have hU : Continuous U := continuous_eval.comp
    ((continuous_fst.comp (continuous_subtype_val.comp
      (J.continuous.comp continuous_fst))).prodMk continuous_snd)
  have hInv (p : I × Torus2) : (S.gaugeExpRightLogDifferential (U p)).IsInvertible := by
    rcases p.1.property.1.eq_or_lt with h0 | hp
    · have hh : p.1 = ⟨0, le_rfl, hT⟩ := Subtype.ext h0.symm
      have hz : U p = 0 := by simp only [U, hh, hJ₀]; rfl
      rw [hz, S.gaugeExpRightLogDifferential_zero]
      exact ⟨ContinuousLinearEquiv.refl ℝ 𝔤, rfl⟩
    · exact (hActual ⟨p.1, hp, p.1.property.2⟩ p.2).1
  have hKinv : Continuous (fun p => (S.gaugeExpRightLogDifferential (U p)).inverse) :=
    S.contDiffOn_gaugeExpRightLogDifferential_inverse.continuousOn.comp_continuous hU hInv
  have hDK₁ : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ S.gaugeExpRightLogDifferential) :=
    S.contDiff_gaugeExpRightLogDifferential.fderiv_right (by simp)
  have hDE₁ : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ S.gaugeExpAdjoint) :=
    S.contDiff_gaugeExpAdjoint.fderiv_right (by simp)
  have hDK := hDK₁.continuous.comp hU
  have hDE := hDE₁.continuous.comp hU
  have hE := S.contDiff_gaugeExpAdjoint.continuous.comp hU
  obtain ⟨A, hA, hA'⟩ := exists_chartCompactNormBound hKinv
  obtain ⟨DK, hDK₀, hDK'⟩ := exists_chartCompactNormBound hDK
  obtain ⟨DE, hDE₀, hDE'⟩ := exists_chartCompactNormBound hDE
  obtain ⟨P, hP, hP'⟩ := exists_chartCompactNormBound hE
  let R := ‖J‖
  have hR : 0 ≤ R := norm_nonneg J
  have hJet (q : I) (x : Torus2) (j : Fin 2) :
      ‖torusPartial j (J q).1.1 x‖ ≤ R := by
    rw [torusPartial_eq_torusC1Submodule_snd]
    have h := ((J q).1.2 x).le_opNorm (Pi.single j (1 : ℝ))
    simp only [Pi.norm_single, norm_one, mul_one] at h
    exact (h.trans (((J q).1.2.norm_coe_le_norm x).trans (le_max_right _ _))).trans
      (J.norm_coe_le_norm q)
  let M := A * (2 * (DK * R * R) + (2 * (DE * R * MB) + P * MD))
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨M, hM, fun t ht => ?_⟩
  have hp : 0 ≤ t ^ (-κ) := Real.rpow_nonneg ht.1.le _
  have hp₁ : 1 ≤ t ^ (-κ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 (ht.2.trans hT₁) (neg_nonpos.mpr hκ.le)
  apply (ContinuousMap.norm_le _ (mul_nonneg hM hp)).2
  intro x
  let q : I := ⟨t, Ioc_subset_Icc_self ht⟩
  let u := (J q).1.1
  let K := (S.gaugeExpRightLogDifferential (u x)).inverse
  have hb' : ‖B t x‖ ≤ MB * t ^ (-κ) := by
    have hp' : t ^ (-(κ / 2)) ≤ t ^ (-κ) :=
      Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans hT₁) (by linarith)
    exact (Proofs.RoughDeTurckResearch.unweight_rpow ht.1 (hB t ht x)).trans
      (mul_le_mul_of_nonneg_left hp' hMB)
  have hd' : ‖divFlat (B t) x‖ ≤ MD * t ^ (-κ) :=
    Proofs.RoughDeTurckResearch.unweight_rpow ht.1 (hD t ht x)
  have hQ (j : Fin 2) : ‖fderiv ℝ S.gaugeExpRightLogDifferential (u x)
      (torusPartial j u x) (torusPartial j u x)‖ ≤ DK * R * R := by
    let v := torusPartial j u x
    let D := fderiv ℝ S.gaugeExpRightLogDifferential (u x)
    have hDv : ‖D v‖ ≤ DK * R :=
      (D.le_opNorm v).trans (mul_le_mul (hDK' (q, x)) (hJet q x j) (norm_nonneg _) hDK₀)
    exact ((D v).le_opNorm v).trans
      (mul_le_mul hDv (hJet q x j) (norm_nonneg _) (mul_nonneg hDK₀ hR))
  have hL (j : Fin 2) : ‖fderiv ℝ S.gaugeExpAdjoint (u x)
      (torusPartial j u x) (B t x j)‖ ≤ (DE * R * MB) * t ^ (-κ) := by
    let v := torusPartial j u x
    let D := fderiv ℝ S.gaugeExpAdjoint (u x)
    have hDv : ‖D v‖ ≤ DE * R :=
      (D.le_opNorm v).trans (mul_le_mul (hDE' (q, x)) (hJet q x j) (norm_nonneg _) hDE₀)
    exact ((D v).le_opNorm _).trans ((mul_le_mul hDv
      ((PiLp.norm_apply_le (B t x) j).trans hb') (norm_nonneg _)
      (mul_nonneg hDE₀ hR)).trans_eq (by ring))
  have hLdiv : ‖S.gaugeExpAdjoint (u x) (divFlat (B t) x)‖ ≤ (P * MD) * t ^ (-κ) :=
    ((S.gaugeExpAdjoint (u x)).le_opNorm _).trans
      ((mul_le_mul (hP' (q, x)) hd' (norm_nonneg _) hP).trans_eq (by ring))
  let Q := ∑ j : Fin 2, fderiv ℝ S.gaugeExpRightLogDifferential (u x)
    (torusPartial j u x) (torusPartial j u x)
  let L := (∑ j : Fin 2, fderiv ℝ S.gaugeExpAdjoint (u x)
    (torusPartial j u x) (B t x j)) + S.gaugeExpAdjoint (u x) (divFlat (B t) x)
  have hQ' : ‖Q‖ ≤ 2 * (DK * R * R) := by
    calc
      ‖Q‖ ≤ ∑ j : Fin 2, ‖fderiv ℝ S.gaugeExpRightLogDifferential (u x)
          (torusPartial j u x) (torusPartial j u x)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 2, DK * R * R := Finset.sum_le_sum fun j _ => hQ j
      _ = _ := by simp [two_mul]
  have hL' : ‖L‖ ≤ (2 * (DE * R * MB) + P * MD) * t ^ (-κ) := by
    dsimp only [L]
    rw [Fin.sum_univ_two]
    exact ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (hL 0) (hL 1))) hLdiv)).trans_eq (by ring)
  rw [(hActual ⟨t, ht⟩ x).2]
  change ‖K Q - K L‖ ≤ _
  calc
    _ ≤ ‖K Q‖ + ‖K L‖ := norm_sub_le _ _
    _ ≤ A * (2 * (DK * R * R)) + A * ((2 * (DE * R * MB) + P * MD) * t ^ (-κ)) :=
      add_le_add ((K.le_opNorm Q).trans (mul_le_mul (hA' (q, x)) hQ' (norm_nonneg _) hA))
        ((K.le_opNorm L).trans (mul_le_mul (hA' (q, x)) hL' (norm_nonneg _) hA))
    _ ≤ A * ((2 * (DK * R * R)) * t ^ (-κ)) +
        A * ((2 * (DE * R * MB) + P * MD) * t ^ (-κ)) := by
      have h : 2 * (DK * R * R) ≤ (2 * (DK * R * R)) * t ^ (-κ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hp₁
          (show 0 ≤ 2 * (DK * R * R) by positivity)
      exact add_le_add (mul_le_mul_of_nonneg_left h hA) le_rfl
    _ = _ := by dsimp only [M]; ring

private theorem gaugeExpAdjoint_zero_apply (v : 𝔤) : S.gaugeExpAdjoint 0 v = v := by
  rw [S.gaugeExpAdjoint_eq, S.gaugeExpElement_zero]
  apply S.ι_injective
  rw [S.iota_matrixAdjointOperator]
  change S.matrixOf 1 * S.ι v * S.matrixOf (1⁻¹) = S.ι v
  simp only [inv_one, S.matrixOf_one, one_mul, mul_one]

private theorem exists_chartMildGaugeErrorBound
    {κ T MB C : ℝ} (hMB : 0 ≤ MB) (hC : 0 ≤ C)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hValue : ∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖B t x‖ ≤ MB)
    (J : C(Icc (0 : ℝ) T, torusC1Submodule 𝔤))
    (hRate : ∀ t : Ioc (0 : ℝ) T, ∀ x,
      let u := (J ⟨t, Ioc_subset_Icc_self t.property⟩).1.1
      ‖u x‖ ≤ C * (t : ℝ) ^ (1 - κ) ∧
      ∀ j : Fin 2, ‖torusPartial j u x‖ ≤ C * (t : ℝ) ^ (1 / 2 - κ)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : Ioc (0 : ℝ) T, ∀ x,
      let u := (J ⟨t, Ioc_subset_Icc_self t.property⟩).1.1
      ‖S.gaugeExpChartConnection u (B t) x - B t x‖ ≤
        D * ((t : ℝ) ^ (1 - 3 * κ / 2) + (t : ℝ) ^ (1 / 2 - κ)) := by
  let R := ‖J‖ + 1
  have hR : 0 ≤ R := add_nonneg (norm_nonneg J) zero_le_one
  let A := Metric.closedBall (0 : 𝔤) R
  have hA : IsCompact A := isCompact_closedBall _ _
  have h0 : (0 : 𝔤) ∈ A := Metric.mem_closedBall_self hR
  obtain ⟨L, hL⟩ := (S.contDiff_gaugeExpAdjoint.contDiffOn (s := A)).exists_lipschitzOnWith
    (by simp) (convex_closedBall _ _) hA
  obtain ⟨K, hK⟩ := hA.exists_bound_of_continuousOn
    S.contDiff_gaugeExpRightLogDifferential.continuous.continuousOn
  let K₀ := max K 0
  have hK₀ : 0 ≤ K₀ := le_max_right _ _
  let D := 2 * max ((L : ℝ) * C * MB) (K₀ * C)
  have hD : 0 ≤ D := by
    dsimp only [D]
    exact mul_nonneg zero_le_two ((mul_nonneg (mul_nonneg L.coe_nonneg hC) hMB).trans
      (le_max_left _ _))
  refine ⟨D, hD, fun t x => ?_⟩
  let q : Icc (0 : ℝ) T := ⟨t, Ioc_subset_Icc_self t.property⟩
  let u := (J q).1.1
  let V := (t : ℝ) ^ (1 - 3 * κ / 2)
  let W := (t : ℝ) ^ (1 / 2 - κ)
  let A₀ := (L : ℝ) * C * MB
  let A₁ := K₀ * C
  let A₂ := max A₀ A₁ * (V + W)
  have hV : 0 ≤ V := Real.rpow_nonneg t.property.1.le _
  have hW : 0 ≤ W := Real.rpow_nonneg t.property.1.le _
  have hA₂ : 0 ≤ A₂ := mul_nonneg
    ((mul_nonneg (mul_nonneg L.coe_nonneg hC) hMB).trans (le_max_left _ _)) (add_nonneg hV hW)
  have hux : u x ∈ A := by
    rw [show A = Metric.closedBall (0 : 𝔤) R from rfl, Metric.mem_closedBall, dist_zero_right]
    exact ((u.norm_coe_le_norm x).trans ((le_max_left _ _).trans
      (J.norm_coe_le_norm q))).trans (le_add_of_nonneg_right zero_le_one)
  have hE : ‖S.gaugeExpAdjoint (u x) - S.gaugeExpAdjoint 0‖ ≤ (L : ℝ) * ‖u x‖ := by
    simpa only [dist_eq_norm, sub_zero] using hL.dist_le_mul (u x) hux 0 h0
  have hu : ‖u x‖ ≤ C * (t : ℝ) ^ (1 - κ) := (hRate t x).1
  have hB := Proofs.RoughDeTurckResearch.unweight_rpow t.property.1 (hValue t t.property x)
  have hComponent (j : Fin 2) : ‖(S.gaugeExpChartConnection u (B t) x - B t x) j‖ ≤ A₂ := by
    let E' := S.gaugeExpAdjoint (u x) - S.gaugeExpAdjoint 0
    let K' := S.gaugeExpRightLogDifferential (u x)
    have hEq : (S.gaugeExpChartConnection u (B t) x - B t x) j =
        E' (B t x j) - K' (torusPartial j u x) := by
      change S.gaugeExpAdjoint (u x) (B t x j) - K' (torusPartial j u x) - B t x j = _
      dsimp only [E']
      rw [sub_apply, S.gaugeExpAdjoint_zero_apply]
      abel
    have hE' : ‖E' (B t x j)‖ ≤ A₀ * V := by
      have hp := mul_le_mul ((hE.trans (mul_le_mul_of_nonneg_left hu L.coe_nonneg)))
        ((PiLp.norm_apply_le (B t x) j).trans hB) (norm_nonneg _)
        (mul_nonneg L.coe_nonneg (mul_nonneg hC (Real.rpow_nonneg t.property.1.le _)))
      refine ((E'.le_opNorm _).trans hp).trans_eq ?_
      have hP : (t : ℝ) ^ (1 - κ) * (t : ℝ) ^ (-(κ / 2)) = V := by
        change _ = (t : ℝ) ^ (1 - 3 * κ / 2)
        rw [← Real.rpow_add t.property.1, show 1 - κ + -(κ / 2) = 1 - 3 * κ / 2 by ring]
      calc
        _ = A₀ * ((t : ℝ) ^ (1 - κ) * (t : ℝ) ^ (-(κ / 2))) := by
          dsimp only [A₀]
          ring
        _ = _ := by rw [hP]
    have hK' : ‖K' (torusPartial j u x)‖ ≤ A₁ * W :=
      (K'.le_opNorm _).trans ((mul_le_mul ((hK _ hux).trans (le_max_left _ _))
        ((hRate t x).2 j) (norm_nonneg _) hK₀).trans_eq (mul_assoc _ _ _).symm)
    rw [hEq]
    refine ((norm_sub_le _ _).trans (add_le_add hE' hK')).trans ?_
    dsimp only [A₂]
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hV)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hW)
  calc
    ‖S.gaugeExpChartConnection u (B t) x - B t x‖ ≤ 2 * A₂ := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two hA₂)).mp
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have hsq (j : Fin 2) := pow_le_pow_left₀ (norm_nonneg _) (hComponent j) 2
      nlinarith only [hsq 0, hsq 1, sq_nonneg A₂]
    _ = _ := (mul_assoc _ _ _).symm

/-- The actual zero-start chart has the two sharp time powers from the
unweighted forcing and yields the pointwise gauge error used at the trace. -/
theorem exists_gaugeExpChartMild_with_trace_rates
    {κ T : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hDF : ∃ C : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C) :
    ∃ b ∈ Ioo κ (1 / 2), ∃ τ : Ioc (0 : ℝ) T,
      ∃ J : C(Icc (0 : ℝ) (τ : ℝ), torusC1Submodule 𝔤),
      ∃ f : C(Icc (0 : ℝ) (τ : ℝ), C(Torus2, 𝔤)),
      ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
        J ⟨0, le_rfl, τ.property.1.le⟩ = 0 ∧ f ⟨0, le_rfl, τ.property.1.le⟩ = 0 ∧
        (∀ t : Icc (0 : ℝ) (τ : ℝ), J t = roughFlatJetDuhamel τ.property.1.le b f t) ∧
        ∀ t : Ioc (0 : ℝ) (τ : ℝ),
          let u := (J ⟨t, Ioc_subset_Icc_self t.property⟩).1.1
          u = (∫ s in 0..(t : ℝ),
            flatHeatOperator (t - s) (roughHeatUnweight τ.property.1.le b f s)) ∧
          ∀ x : Torus2,
            (S.gaugeExpRightLogDifferential (u x)).IsInvertible ∧
            roughHeatUnweight τ.property.1.le b f t x = S.gaugeExpChartForcing u (B t) x ∧
            ‖u x‖ ≤ C * (t : ℝ) ^ (1 - κ) ∧
            (∀ j : Fin 2, ‖torusPartial j u x‖ ≤ C * (t : ℝ) ^ (1 / 2 - κ)) ∧
            ‖S.gaugeExpChartConnection u (B t) x - B t x‖ ≤
              D * ((t : ℝ) ^ (1 - 3 * κ / 2) + (t : ℝ) ^ (1 / 2 - κ)) := by
  obtain ⟨b, hb, hb₁, τ, J, f, hJ₀, hf₀, hJ, hActual⟩ :=
    S.exists_gaugeExpChartMild hκ hκ₁ hT hT₁ hB hDF
  obtain ⟨MB, hMB, hVal⟩ := exists_weighted_norm_ymFlow hκ hT hB hDF
  obtain ⟨MD, hMD, hDiv⟩ := exists_weighted_norm_divFlat_ymFlow hκ hT hB hDF
  let hτ₁ := τ.property.2.trans hT₁
  have hBt t (ht : t ∈ Ioc 0 (τ : ℝ)) := hVal t (Ioc_subset_Ioc_right τ.property.2 ht)
  have hDt t (ht : t ∈ Ioc 0 (τ : ℝ)) := hDiv t (Ioc_subset_Ioc_right τ.property.2 ht)
  obtain ⟨M, hM, hForce⟩ := S.exists_chartMildForcingSharpBound hκ τ.property.1.le hτ₁
    hMB hMD hBt hDt J f hJ₀ (fun t => (hActual t).2)
  obtain ⟨C, hC, hRate⟩ := exists_roughFlatJetDuhamel_pointwise_le_of_unweighted_bound
    (hκ₁.trans (by norm_num)) τ.property.1.le hτ₁ (hb₁.trans (by norm_num)) hM f hForce
  have hR (t : Ioc (0 : ℝ) (τ : ℝ)) (x : Torus2) :
      let u := (J ⟨t, Ioc_subset_Icc_self t.property⟩).1.1
      ‖u x‖ ≤ C * (t : ℝ) ^ (1 - κ) ∧
      ∀ j : Fin 2, ‖torusPartial j u x‖ ≤ C * (t : ℝ) ^ (1 / 2 - κ) := by
    dsimp
    rw [hJ]
    exact hRate t t.property x
  obtain ⟨D, hD, hError⟩ := S.exists_chartMildGaugeErrorBound hMB hC hBt J hR
  refine ⟨b, ⟨hb, hb₁⟩, τ, J, f, C, D, hC, hD, hJ₀, hf₀, hJ, fun t => ?_⟩
  refine ⟨(hActual t).1, fun x => ?_⟩
  exact ⟨((hActual t).2 x).1, ((hActual t).2 x).2, (hR t x).1, (hR t x).2, hError t x⟩

private theorem exists_chartSharpGaugeTrace
    {κ T D : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2) (hT : 0 ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : Continuous (fun p : Ioc (0 : ℝ) T × Torus2 => B p.1 p.2))
    {W : ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsContNegHolderOn (-κ) (Icc 0 T) W)
    (hRep : ∀ t ∈ Ioc 0 T, IsRepresentedBy (W t) (B t))
    (J : C(Icc (0 : ℝ) T, torusC1Submodule 𝔤))
    (hError : ∀ t : Ioc (0 : ℝ) T, ∀ x,
      let u := (J ⟨t, Ioc_subset_Icc_self t.property⟩).1.1
      ‖S.gaugeExpChartConnection u (B t) x - B t x‖ ≤
        D * ((t : ℝ) ^ (1 - 3 * κ / 2) + (t : ℝ) ^ (1 / 2 - κ))) :
    ∃ Z : ℝ → TestDual (OneFormVal 𝔤),
      IsContNegHolderOn (-κ) (Icc 0 T) Z ∧ Z 0 = W 0 ∧
      ∀ t : Ioc (0 : ℝ) T, IsRepresentedBy (Z t)
        (S.gaugeExpChartConnection (J ⟨t, Ioc_subset_Icc_self t.property⟩).1.1 (B t)) := by
  let I := Ioc (0 : ℝ) T
  let q (t : I) : Icc (0 : ℝ) T := ⟨t, Ioc_subset_Icc_self t.property⟩
  have hq : Continuous q := continuous_subtype_val.subtype_mk _
  let X := I × Torus2
  let u (p : X) := (J (q p.1)).1.1 p.2
  have hJ : Continuous (fun p : X => (J (q p.1)).1) :=
    continuous_subtype_val.comp (J.continuous.comp (hq.comp continuous_fst))
  have hu : Continuous u := continuous_eval.comp
    ((continuous_fst.comp hJ).prodMk continuous_snd)
  have hDer : Continuous (fun p : X => (J (q p.1)).1.2 p.2) :=
    continuous_eval.comp ((continuous_snd.comp hJ).prodMk continuous_snd)
  let U (p : X) := S.gaugeExpChartConnection (J (q p.1)).1.1 (B p.1) p.2
  have hU : Continuous U := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => 𝔤)).comp
    apply continuous_pi
    intro j
    let v (p : X) := (J (q p.1)).1.2 p.2 (Pi.single j 1)
    have hv : Continuous v := hDer.clm_apply continuous_const
    have hBj : Continuous (fun p : X => B p.1 p.2 j) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp hB
    have h := ((S.contDiff_gaugeExpAdjoint.continuous.comp hu).clm_apply hBj).sub
      ((S.contDiff_gaugeExpRightLogDifferential.continuous.comp hu).clm_apply hv)
    apply h.congr
    intro p
    change S.gaugeExpAdjoint (u p) (B p.1 p.2 j) -
      S.gaugeExpRightLogDifferential (u p) (v p) =
        S.gaugeExpAdjoint (u p) (B p.1 p.2 j) -
          S.gaugeExpRightLogDifferential (u p) (torusPartial j (J (q p.1)).1.1 p.2)
    rw [torusPartial_eq_torusC1Submodule_snd]
  let lift (F : C(X, OneFormVal 𝔤)) (t : ℝ) : C(Torus2, OneFormVal 𝔤) :=
    if ht : t ∈ Ioc 0 T then F.curry ⟨t, ht⟩ else 0
  have hLift (F : C(X, OneFormVal 𝔤)) : ContinuousOn (lift F) (Ioc 0 T) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply F.curry.continuous.congr
    intro t
    change F.curry t = lift F t
    have ht : (t : ℝ) ∈ Ioc 0 T := t.property
    dsimp only [lift]
    rw [dite_eq_left ht]
  let Bc : C(X, OneFormVal 𝔤) := ⟨_, hB⟩
  let Uc : C(X, OneFormVal 𝔤) := ⟨U, hU⟩
  have hBc (t : ℝ) (ht : t ∈ Ioc 0 T) : ⇑(lift Bc t) = B t := by
    simp only [lift, dite_eq_left ht]
    rfl
  have hUc (t : ℝ) (ht : t ∈ Ioc 0 T) :
      ⇑(lift Uc t) = S.gaugeExpChartConnection (J (q ⟨t, ht⟩)).1.1 (B t) := by
    simp only [lift, dite_eq_left ht]
    rfl
  obtain ⟨Z, hZ, hZ₀, hZR⟩ :=
    Proofs.RoughDeTurckResearch.exists_isContNegHolderOn_of_gauge_trace_error_bound
      (B := lift Bc) (U := lift Uc) (C := D) hκ hκ₁ hT hW
      (fun t ht => hBc t ht ▸ hRep t ht) (hLift Uc) (by
        filter_upwards [eventually_mem_nhdsWithin] with t ht
        intro x
        rw [hUc t ht, hBc t ht]
        exact hError ⟨t, ht⟩ x)
  refine ⟨Z, hZ, hZ₀, fun t => ?_⟩
  have h := hZR t t.property
  rwa [hUc t t.property] at h

/-- The mild exponential-chart connection has the same represented negative
Hölder trace as its Yang–Mills background on the chart's positive slab. -/
theorem exists_gaugeExpChartMild_with_gaugeTrace
    {κ T : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hDF : ∃ C : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C)
    {W : ℝ → TestDual (OneFormVal 𝔤)} (hW : IsContNegHolderOn (-κ) (Icc 0 T) W)
    (hRep : ∀ t ∈ Ioc 0 T, IsRepresentedBy (W t) (B t)) :
    ∃ b ∈ Ioo κ (1 / 2), ∃ τ : Ioc (0 : ℝ) T,
      ∃ J : C(Icc (0 : ℝ) (τ : ℝ), torusC1Submodule 𝔤),
      ∃ f : C(Icc (0 : ℝ) (τ : ℝ), C(Torus2, 𝔤)),
      ∃ Z : ℝ → TestDual (OneFormVal 𝔤),
        J ⟨0, le_rfl, τ.property.1.le⟩ = 0 ∧ f ⟨0, le_rfl, τ.property.1.le⟩ = 0 ∧
        (∀ t : Icc (0 : ℝ) (τ : ℝ), J t = roughFlatJetDuhamel τ.property.1.le b f t) ∧
        IsContNegHolderOn (-κ) (Icc 0 (τ : ℝ)) Z ∧ Z 0 = W 0 ∧
        ∀ t : Ioc (0 : ℝ) (τ : ℝ),
          let u := (J ⟨t, Ioc_subset_Icc_self t.property⟩).1.1
          IsRepresentedBy (Z t) (S.gaugeExpChartConnection u (B t)) ∧
          ∀ x : Torus2, (S.gaugeExpRightLogDifferential (u x)).IsInvertible ∧
            roughHeatUnweight τ.property.1.le b f t x = S.gaugeExpChartForcing u (B t) x := by
  obtain ⟨b, hb, τ, J, f, C, D, hC, hD, hJ₀, hf₀, hJ, hRates⟩ :=
    S.exists_gaugeExpChartMild_with_trace_rates hκ hκ₁ hT hT₁ hB hDF
  have hSub : Icc (0 : ℝ) (τ : ℝ) ⊆ Icc 0 T :=
    fun _ ht => ⟨ht.1, ht.2.trans τ.property.2⟩
  have hWτ : IsContNegHolderOn (-κ) (Icc 0 (τ : ℝ)) W :=
    ⟨fun t ht => hW.1 t (hSub ht),
      fun t ht => (hW.2 t (hSub ht)).mono_left (nhdsWithin_mono _ hSub)⟩
  have hBc : Continuous (fun p : Ioc (0 : ℝ) (τ : ℝ) × Torus2 => B p.1 p.2) :=
    continuous_torusLift_slab (f := B) (hB.1.continuousOn.mono
      (Set.prod_mono (Ioc_subset_Ioc_right τ.property.2) Subset.rfl))
  obtain ⟨Z, hZ, hZ₀, hZR⟩ := S.exists_chartSharpGaugeTrace hκ hκ₁ τ.property.1.le hBc hWτ
    (fun t ht => hRep t (Ioc_subset_Ioc_right τ.property.2 ht)) J
    (fun t x => ((hRates t).2 x).2.2.2.2)
  refine ⟨b, hb, τ, J, f, Z, hJ₀, hf₀, hJ, hZ, hZ₀, fun t => ⟨hZR t, fun x => ?_⟩⟩
  exact ⟨((hRates t).2 x).1, ((hRates t).2 x).2.1⟩

end YMHSetting

end YangMillsGlobal
