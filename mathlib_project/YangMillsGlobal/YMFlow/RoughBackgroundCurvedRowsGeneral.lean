/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.YMFlow.RoughBackgroundCurvedDifferenceGeneral

import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.StationaryComparison
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.RoughBackgroundCurvedSourceLpGeneral
import YangMillsGlobal.YMFlow.RoughBackgroundCurvedTerminalLpGeneral
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Curved heat difference rows for general representations

Internal coefficient estimates and weighted Duhamel bounds for the curved clause of
the rough-background comparison (TeX L6357–6365).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal. Pointwise bounds for the directional flux and lower-order curved forcing. -/
theorem sameGauge_curved_forcing_le_general (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {κ t K A : ℝ} (ht : 0 < t) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hSmall : K * t ^ ((1 - κ) / 2) ≤ 1) (Bs U : Torus2 → OneFormVal 𝔤)
    (u : Torus2 → OneFormVal E) (x : Torus2)
    (hU : ‖U x‖ ≤ A * K * t ^ (-(κ / 2)))
    (hD : ∀ i j : Fin 2, ‖covD S.bracket Bs i (fun y => U y j) x‖ ≤
      A * K * t ^ (-((1 + κ) / 2))) :
    let b := max ‖S.bracket.toContinuousBilinearMap‖ ‖act.toContinuousBilinearMap‖
    (∀ j, ‖roughCurvedDifferenceFluxGeneral act U u j x‖ ≤
      (2 * b * A * K * t ^ (-(κ / 2))) * ‖u x‖) ∧
    ‖roughCurvedDifferenceLowerOrderGeneral S act Bs U u x‖ ≤
      ((8 * b * A + 4 * b ^ 2 * A ^ 2) * K * t ^ (-((1 + κ) / 2))) * ‖u x‖ := by
  intro b
  let c := A * K * t ^ (-(κ / 2))
  let d := A * K * t ^ (-((1 + κ) / 2))
  have hBracket : ‖S.bracket.toContinuousBilinearMap‖ ≤ b := le_max_left _ _
  have hAction : ‖act.toContinuousBilinearMap‖ ≤ b := le_max_right _ _
  have hb : 0 ≤ b := (norm_nonneg act.toContinuousBilinearMap).trans hAction
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg hA hK) (Real.rpow_nonneg ht.le _)
  have hd : 0 ≤ d := mul_nonneg (mul_nonneg hA hK) (Real.rpow_nonneg ht.le _)
  have hu j : ‖U x j‖ ≤ c := (PiLp.norm_apply_le (U x) j).trans hU
  have hquad : c ^ 2 ≤ A ^ 2 * K * t ^ (-((1 + κ) / 2)) := by
    have hPow : t ^ (-((1 + κ) / 2)) * t ^ ((1 - κ) / 2) = (t ^ (-(κ / 2))) ^ 2 := by
      rw [← Real.rpow_add ht, ← Real.rpow_mul_natCast ht.le]
      congr 1
      push_cast
      ring
    calc
      c ^ 2 = (A ^ 2 * K * t ^ (-((1 + κ) / 2))) * (K * t ^ ((1 - κ) / 2)) := by
        dsimp only [c]
        rw [show (A ^ 2 * K * t ^ (-((1 + κ) / 2))) * (K * t ^ ((1 - κ) / 2)) =
          A ^ 2 * K ^ 2 * (t ^ (-((1 + κ) / 2)) * t ^ ((1 - κ) / 2)) by ring, hPow]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hSmall
  have hActEntry (X : 𝔤) (v : E) : ‖act X v‖ ≤ b * ‖X‖ * ‖v‖ :=
    (act.toContinuousBilinearMap.le_opNorm₂ X v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAction (norm_nonneg _))
        (norm_nonneg _))
  have hAct (X : 𝔤) (v : OneFormVal E) : ‖oneFormAct act X v‖ ≤ b * ‖X‖ * ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow, oneFormAct_apply_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) (hActEntry X (v i)) 2
  have hRot (X : 𝔤) (v : OneFormVal E) : ‖rotBlock (act X) v‖ ≤ b * ‖X‖ * ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow]
    exact norm_sq_rotBlock_le (hActEntry X) v
  have hDivergence : ‖backgroundCovDivergence S Bs U x‖ ≤ 2 * d := by
    rw [backgroundCovDivergence, Fin.sum_univ_two, two_mul]
    exact (norm_add_le _ _).trans (add_le_add (hD 0 0) (hD 1 1))
  have hCurl : ‖covariantCurl S Bs U x + S.bracket (U x 0) (U x 1)‖ ≤ 2 * d + b * c ^ 2 := by
    have hCurl' : ‖covariantCurl S Bs U x‖ ≤ 2 * d := by
      rw [covariantCurl, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hD 0 1) (hD 1 0))
    refine (norm_add_le _ _).trans (add_le_add hCurl' ?_)
    calc
      _ ≤ ‖S.bracket.toContinuousBilinearMap‖ * ‖U x 0‖ * ‖U x 1‖ :=
        S.bracket.toContinuousBilinearMap.le_opNorm₂ _ _
      _ ≤ b * c ^ 2 := by rw [pow_two, ← mul_assoc]; gcongr <;> apply hu
  constructor
  · intro j
    rw [roughCurvedDifferenceFluxGeneral, norm_smul, Real.norm_ofNat]
    calc
      _ ≤ 2 * (b * c * ‖u x‖) := by gcongr; exact (hAct _ _).trans (by gcongr; apply hu)
      _ = _ := by dsimp only [c]; ring
  · have h₁ : ‖-((2 : ℝ) • oneFormAct act (backgroundCovDivergence S Bs U x) (u x))‖ ≤
        2 * (b * (2 * d) * ‖u x‖) := by
      rw [norm_neg, norm_smul, Real.norm_ofNat]
      gcongr
      exact (hAct _ _).trans (by gcongr)
    have h₂ (j : Fin 2) : ‖oneFormAct act (U x j)
        (oneFormAct act (U x j) (u x))‖ ≤ b ^ 2 * c ^ 2 * ‖u x‖ := by
      refine (hAct _ _).trans ?_
      calc
        _ ≤ (b * c) * (b * c * ‖u x‖) := by
          have hInner : ‖oneFormAct act (U x j) (u x)‖ ≤ b * c * ‖u x‖ :=
            (hAct _ _).trans (by gcongr; exact hu j)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hu j) hb) hInner (norm_nonneg _)
            (mul_nonneg hb hc)
        _ = _ := by ring
    have h₃ : ‖(2 : ℝ) • rotBlock (act
        (covariantCurl S Bs U x + S.bracket (U x 0) (U x 1))) (u x)‖ ≤
          2 * (b * (2 * d + b * c ^ 2) * ‖u x‖) := by
      rw [norm_smul, Real.norm_ofNat]
      gcongr
      exact (hRot _ _).trans (by gcongr)
    rw [roughCurvedDifferenceLowerOrderGeneral, Fin.sum_univ_two]
    calc
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add h₁ ((norm_add_le _ _).trans (add_le_add (h₂ 0) (h₂ 1))))) h₃)
      _ = (8 * b * d + 4 * b ^ 2 * c ^ 2) * ‖u x‖ := by ring
      _ ≤ (8 * b * d + 4 * b ^ 2 * (A ^ 2 * K * t ^ (-((1 + κ) / 2)))) * ‖u x‖ := by gcongr
      _ = _ := by dsimp only [d]; ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem curvedRowsGeneral_continuous_slice {I : Set ℝ} {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (Function.uncurry f) (I ×ˢ univ)) {s : ℝ} (hs : s ∈ I) :
    Continuous (f s) :=
  hf.comp_continuous (continuous_const.prodMk continuous_id) fun y => ⟨hs, mem_univ y⟩

private theorem curvedRowsGeneral_continuous_covD {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (act : 𝔤 →ₗ[ℝ] F →ₗ[ℝ] F)
    {B : Torus2 → OneFormVal 𝔤} (hB : Continuous B)
    {f : Torus2 → F} (hf : ContDiff ℝ 1 (f ∘ torusProj)) (j : Fin 2) :
    Continuous (covD act B j f) := by
  have hBj := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp hB
  exact (continuous_torusPartial hf j).add
    ((act.toContinuousBilinearMap.continuous.comp hBj).clm_apply
      (continuous_of_continuous_comp_torusProj hf.continuous))

/-- Internal. Split the curved forcing integral when both time rows are integrable. -/
theorem sameGauge_curved_split_general (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {t T : ℝ}
    (ht : 0 < t) (htT : t ≤ T) {Bs U : ℝ → Torus2 → OneFormVal 𝔤}
    {u : ℝ → Torus2 → OneFormVal E}
    (hBs : IsYMFlowOn S (Icc 0 T) Bs) {q : OperatorKernel (OneFormVal E)}
    (hq : IsCovHeatKernelCurv S act T Bs q)
    (hFlux : ∀ j, ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) =>
      roughCurvedDifferenceFluxGeneral act (U z.1) (u z.1) j (torusProj z.2))
      (Ioo 0 t ×ˢ univ))
    (hLower : ContinuousOn (Function.uncurry (fun s => roughCurvedDifferenceLowerOrderGeneral
      S act (Bs s) (U s) (u s))) (Ioo 0 t ×ˢ univ)) :
    let divRow (s : ℝ) (x : Torus2) := ∫ y, q s y t x
      (∑ j : Fin 2, covD (oneFormAct act) (Bs s) j
        (roughCurvedDifferenceFluxGeneral act (U s) (u s) j) y)
    let lowerRow (s : ℝ) (x : Torus2) := ∫ y, q s y t x
      (roughCurvedDifferenceLowerOrderGeneral S act (Bs s) (U s) (u s) y)
    ∀ x : Torus2, IntervalIntegrable (fun s => divRow s x) volume 0 t →
      IntervalIntegrable (fun s => lowerRow s x) volume 0 t →
      (∫ s in 0..t, ∫ y, q s y t x (roughCurvedDifferenceForcingGeneral
        S act (Bs s) (U s) (u s) y)) =
        (∫ s in 0..t, divRow s x) + (∫ s in 0..t, lowerRow s x) := by
  intro divRow lowerRow x hDiv hLow
  rw [← intervalIntegral.integral_add hDiv hLow]
  refine intervalIntegral.integral_congr_Ioo_of_le ht.le fun s hs => ?_
  have hA : Continuous (Bs s) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hBs.1 ⟨hs.1.le, hs.2.le.trans htT⟩).continuous
  let f (j : Fin 2) (r : ℝ) := roughCurvedDifferenceFluxGeneral act (U r) (u r) j
  have hD (j : Fin 2) : Continuous (covD (oneFormAct act) (Bs s) j (f j s)) :=
    curvedRowsGeneral_continuous_covD (oneFormAct act) hA
      (contDiff_torusLift_slice (f := f j) (hFlux j) hs) j
  have hL : Continuous (roughCurvedDifferenceLowerOrderGeneral S act (Bs s) (U s) (u s)) :=
    curvedRowsGeneral_continuous_slice (f := fun r =>
      roughCurvedDifferenceLowerOrderGeneral S act (Bs r) (U r) (u r)) hLower hs
  have hqC : Continuous (fun y => q s y t x) :=
    (continuous_fundamentalSol_spatial_pair_lp (show IsFundamentalSolOn _ _ _ from hq)
      hs.1 hs.2 htT).comp (continuous_id.prodMk continuous_const)
  have hDivInt : Integrable (fun y => q s y t x
      (covD (oneFormAct act) (Bs s) 0 (f 0 s) y + covD (oneFormAct act) (Bs s) 1 (f 1 s) y))
      volume := (hqC.clm_apply ((hD 0).add (hD 1))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hLowInt : Integrable (fun y => q s y t x
      (roughCurvedDifferenceLowerOrderGeneral S act (Bs s) (U s) (u s) y)) volume :=
    (hqC.clm_apply hL).integrable_of_hasCompactSupport (.of_compactSpace _)
  simpa only [roughCurvedDifferenceForcingGeneral, divRow, lowerRow, f, map_add,
    Fin.sum_univ_two] using integral_add hDivInt hLowInt

omit [FiniteDimensional ℝ E] in
private theorem curvedRowsGeneral_scaled_source {f u : Torus2 → E} {p : ℝ≥0∞} {s a b c M : ℝ}
    (hs : 0 < s) (hc : 0 ≤ c) (hM : 0 ≤ M) (hf : Continuous f)
    (h : ∀ x, ‖f x‖ ≤ (c * s ^ (-b)) * ‖u x‖)
    (hu : ENNReal.ofReal (s ^ a) * eLpNorm u p volume ≤ ENNReal.ofReal M) :
    eLpNorm f p volume ≤ ENNReal.ofReal ((c * M) * s ^ (-(a + b))) := by
  have hScale : 0 ≤ c * s ^ (-b) := mul_nonneg hc (Real.rpow_nonneg hs.le _)
  have hInv : ENNReal.ofReal (s ^ (-a)) * ENNReal.ofReal (s ^ a) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_add hs, neg_add_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  have hUnweighted : eLpNorm u p volume ≤ ENNReal.ofReal (M * s ^ (-a)) := calc
    _ = ENNReal.ofReal (s ^ (-a)) * (ENNReal.ofReal (s ^ a) * eLpNorm u p volume) := by
      rw [← mul_assoc, hInv, one_mul]
    _ ≤ ENNReal.ofReal (s ^ (-a)) * ENNReal.ofReal M := mul_le_mul' le_rfl hu
    _ = _ := by rw [mul_comm, ← ENNReal.ofReal_mul hM]
  calc
    _ ≤ eLpNorm ((c * s ^ (-b)) • u) p volume :=
      eLpNorm_mono hf.aestronglyMeasurable fun x => by
        simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hScale] using h x
    _ = ENNReal.ofReal (c * s ^ (-b)) * eLpNorm u p volume := by
      rw [eLpNorm_const_smul, Real.enorm_of_nonneg hScale]
    _ ≤ ENNReal.ofReal (c * s ^ (-b)) * ENNReal.ofReal (M * s ^ (-a)) :=
      mul_le_mul' le_rfl hUnweighted
    _ = _ := by
      rw [← ENNReal.ofReal_mul hScale]
      congr 1
      rw [show c * s ^ (-b) * (M * s ^ (-a)) = c * M * (s ^ (-b) * s ^ (-a)) by ring,
        ← Real.rpow_add hs, show -b + -a = -(a + b) by ring]

/-- Internal. Weighted slice bound for any field with the curved difference Duhamel formula.
The divergence and lower-order bounds supply the row integrability used in the split. -/
theorem sameGauge_curvedDuhamelLp_general_of_duhamel (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ : ℝ}, κ < 1 / 2 → ∀ {C : ℝ}, 0 ≤ C →
    ∃ D : ℝ, 0 < D ∧
      ∀ {t₀ K : ℝ}, 0 ≤ K → t₀ ≤ 1 →
      ∀ {Bs U : ℝ → Torus2 → OneFormVal 𝔤} {u ψ : ℝ → Torus2 → OneFormVal V},
      IsYMFlowOn S (Icc 0 t₀) Bs →
      ∀ {q : OperatorKernel (OneFormVal V)}, IsCovHeatKernelCurv S (higgsAct S) t₀ Bs q →
      (∀ s ∈ Ioc 0 t₀, K * s ^ ((1 - κ) / 2) ≤ 1) →
      (∀ s ∈ Ioc 0 t₀, ∀ x,
        ‖U s x‖ ≤ (1 + C) * K * s ^ (-(κ / 2)) ∧
        ∀ i j : Fin 2, ‖covD S.bracket (Bs s) i (fun y => U s y j) x‖ ≤
          (1 + C) * K * s ^ (-((1 + κ) / 2))) →
      (∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
        roughCurvedDifferenceFluxGeneral (higgsAct S) (U z.1) (u z.1) i (torusProj z.2))
        (Ioc 0 t₀ ×ˢ univ)) →
      ContinuousOn (Function.uncurry (fun s => roughCurvedDifferenceLowerOrderGeneral
        S (higgsAct S) (Bs s) (U s) (u s))) (Ioc 0 t₀ ×ˢ univ) →
      (∀ t ∈ Ioc 0 t₀, ∀ x, ψ t x =
        ∫ s in 0..t, ∫ y, q s y t x (roughCurvedDifferenceForcingGeneral
          S (higgsAct S) (Bs s) (U s) (u s) y)) →
      ∀ t ∈ Ioc 0 t₀, ∀ γ ∈ Icc (0 : ℝ) (1 / 2), ∀ {p : ℝ≥0∞}, 1 ≤ p →
      ∀ {M : ℝ}, 0 ≤ M →
      (∀ s ∈ Ioo 0 t, ENNReal.ofReal (s ^ (γ / 2)) * eLpNorm (u s) p volume ≤
        ENNReal.ofReal M) →
      ENNReal.ofReal (t ^ (γ / 2)) * eLpNorm (ψ t) p volume ≤
        ENNReal.ofReal D * gronwallPertLoss S C₀ t₀ Bs 1 *
          ENNReal.ofReal (t ^ ((1 - κ) / 2) * K) * ENNReal.ofReal M := by
  let act := higgsAct S
  filter_upwards [eventually_exists_curvedHeat_divergenceDuhamelLp_le_of_act S act
    S.ρStar_act S.inner_rhoStar_left, eventually_exists_curvedHeat_terminalDuhamelLp_le_of_act
      S act S.ρStar_act S.inner_rhoStar_left] with C₀ hDiv hLow
  intro κ hκ' C hC
  obtain ⟨D₁, hD₁, hDiv⟩ := hDiv hκ'
  obtain ⟨D₂, hD₂, hLow⟩ := hLow (β := (1 + κ) / 2) (by linarith) 0 (by omega)
  let a := (1 - κ) / 2
  let b := max ‖S.bracket.toContinuousBilinearMap‖ ‖act.toContinuousBilinearMap‖
  let A := 1 + C
  let F := 2 * b * A
  let G := 8 * b * A + 4 * b ^ 2 * A ^ 2
  let D := D₁ * (F + F) + D₂ * G + 1
  have hb : 0 ≤ b := (norm_nonneg S.bracket.toContinuousBilinearMap).trans (le_max_left _ _)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hD : 1 ≤ D := le_add_of_nonneg_left (by positivity)
  refine ⟨D, zero_lt_one.trans_le hD, ?_⟩
  intro t₀ K hK hT Bs U u ψ hBs q hq hSmall hU hFlux hLower hDuhamel t ht γ hγ p hp M hM hBound
  let Z (s : ℝ) := ENNReal.ofReal (s ^ a * K)
  have hsub : Ioo (0 : ℝ) t ⊆ Ioc 0 t₀ := Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2)
  let f (i : Fin 2) (s : ℝ) := roughCurvedDifferenceFluxGeneral act (U s) (u s) i
  let l (s : ℝ) := roughCurvedDifferenceLowerOrderGeneral S act (Bs s) (U s) (u s)
  have hf (i : Fin 2) : ContDiffOn ℝ 1
      (fun z : ℝ × (Fin 2 → ℝ) => f i z.1 (torusProj z.2)) (Ioo 0 t ×ˢ univ) :=
    ((hFlux i).of_le (by simp)).mono (prod_mono_left hsub)
  have hl : ContinuousOn (Function.uncurry l) (Ioo 0 t ×ˢ univ) :=
    hLower.mono (prod_mono_left hsub)
  have hcoef (s : ℝ) (hs : s ∈ Ioo 0 t) (x : Torus2) :=
    sameGauge_curved_forcing_le_general S act hs.1 hK hA (hSmall s (hsub hs))
      (Bs s) (U s) (u s) x (hU s (hsub hs) x).1 (hU s (hsub hs) x).2
  have hfLp (i : Fin 2) (s : ℝ) (hs : s ∈ Ioo 0 t) : eLpNorm (f i s) p volume ≤
      ENNReal.ofReal ((F * K * M) * s ^ (-(γ / 2 + κ / 2))) := by
    have hc : Continuous (f i s) := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice (f := f i) (hf i) hs).continuous
    exact curvedRowsGeneral_scaled_source hs.1 (mul_nonneg hF hK) hM hc
      (fun x => (hcoef s hs x).1 i) (hBound s hs)
  have hlLp (s : ℝ) (hs : s ∈ Ioo 0 t) : eLpNorm (l s) p volume ≤
      ENNReal.ofReal ((G * K * M) * s ^ (-(γ / 2 + (1 + κ) / 2))) := by
    have hc := curvedRowsGeneral_continuous_slice (f := l) hl hs
    exact curvedRowsGeneral_scaled_source hs.1 (mul_nonneg hG hK) hM hc
      (fun x => (hcoef s hs x).2) (hBound s hs)
  let J (s : ℝ) (x : Torus2) := ∫ y, q s y t x
    (∑ i : Fin 2, covD (oneFormAct act) (Bs s) i (f i s) y)
  let R (s : ℝ) (x : Torus2) := ∫ y, q s y t x (l s y)
  let Jt (x : Torus2) := ∫ s in 0..t, J s x
  let Rt (x : Torus2) := ∫ s in 0..t, R s x
  let m := gronwallPertLoss S C₀ t₀ Bs 1
  have hJ : (∀ᵐ x ∂(volume : Measure Torus2), IntervalIntegrable (fun s => J s x) volume 0 t) ∧
      ENNReal.ofReal (t ^ (γ / 2)) * eLpNorm Jt p volume ≤
        ENNReal.ofReal (D₁ * t ^ a) * m * ENNReal.ofReal (F * K * M + F * K * M) :=
    hDiv ht.1 ht.2 le_rfl (ht.2.trans hT) hBs hq hγ hp
      (fun _ => by positivity) hf hfLp
  have hR : (∀ᵐ x ∂(volume : Measure Torus2), IntervalIntegrable (fun s => R s x) volume 0 t) ∧
      ENNReal.ofReal (t ^ (γ / 2)) * eLpNorm Rt p volume ≤
        ENNReal.ofReal (D₂ * t ^ a) * m * ENNReal.ofReal (G * K * M) := by
    simpa only [Nat.cast_zero, zero_div, add_zero, covariantDerivativeKernelWord,
      show 1 - (1 + κ) / 2 = a by dsimp [a]; ring] using
      hLow ht.1 ht.2 le_rfl (ht.2.trans hT) hBs hq [] rfl hγ hp
        (show 0 ≤ G * K * M by positivity) hl hlLp
  have hEq : ψ t =ᵐ[(volume : Measure Torus2)] Jt + Rt := by
    filter_upwards [hJ.1, hR.1] with x hji hri
    exact (hDuhamel t ht x).trans
      (sameGauge_curved_split_general S act ht.1 ht.2 hBs hq hf hl x hji hri)
  rw [eLpNorm_congr_ae hEq]
  refine (mul_le_mul' le_rfl (eLpNorm_add_le hp)).trans ?_
  rw [mul_add]
  refine (add_le_add hJ.2 hR.2).trans ?_
  have ha₀ : 0 ≤ t ^ a := Real.rpow_nonneg ht.1.le _
  have hCollect (d c : ℝ) (hd : 0 ≤ d) (hc : 0 ≤ c) :
      ENNReal.ofReal (d * t ^ a) * m * ENNReal.ofReal (c * K * M) =
        ENNReal.ofReal (d * c) * m * Z t * ENNReal.ofReal M := by
    calc
      _ = m * ENNReal.ofReal ((d * t ^ a) * (c * K * M)) := by
        rw [mul_comm (ENNReal.ofReal (d * t ^ a)), mul_assoc,
          ← ENNReal.ofReal_mul (mul_nonneg hd ha₀)]
      _ = m * ENNReal.ofReal ((d * c) * (t ^ a * K) * M) := by ring_nf
      _ = _ := by
        dsimp only [Z]
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ d * c * (t ^ a * K)),
          ENNReal.ofReal_mul (mul_nonneg hd hc)]
        ac_rfl
  calc
    _ = ENNReal.ofReal (D₁ * (F + F) + D₂ * G) * m * Z t * ENNReal.ofReal M := by
      rw [show F * K * M + F * K * M = (F + F) * K * M by ring,
        hCollect D₁ (F + F) hD₁.le (add_nonneg hF hF), hCollect D₂ G hD₂.le hG,
        ENNReal.ofReal_add (by positivity : 0 ≤ D₁ * (F + F))
          (by positivity : 0 ≤ D₂ * G)]
      simp only [add_mul]
    _ ≤ _ := mul_le_mul' (mul_le_mul' (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)) le_rfl) le_rfl) le_rfl

end YangMillsGlobal.Proofs
