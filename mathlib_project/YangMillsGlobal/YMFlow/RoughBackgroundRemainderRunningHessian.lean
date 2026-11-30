/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundRemainderHessianSplit
public import YangMillsGlobal.YMFlow.RoughBackgroundRemainderForceBounds
import YangMillsGlobal.Heat.HigherCovariantCommutation
public import YangMillsGlobal.Heat.HigherCurvatureKernelGradients
import YangMillsGlobal.Heat.PositiveTimeEvolution
public import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantSmoothing
import YangMillsGlobal.YMFlow.RoughBackgroundLateHessianLimit
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatKernelCurv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Order-two estimate for the actual rough remainder along the rough Duhamel path -/

public section

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace YangMillsGlobal

open Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The spatial supremum of a continuous norm profile is continuous on the time slab. -/
theorem continuousOn_iSup_norm_of_torusSlab
    {W : Type*} [NormedAddCommGroup W] {F : ℝ → Torus2 → W} {s t : ℝ}
    (hF : Continuous (fun q : Icc s t × Torus2 => F q.1 q.2)) :
    ContinuousOn (fun r => ⨆ z : Torus2, ‖F r z‖) (Icc s t) := by
  let H : C(Icc s t × Torus2, W) := ⟨_, hF⟩
  rw [continuousOn_iff_continuous_domRestrict]
  convert H.curry.continuous.norm using 1
  funext r
  exact (ContinuousMap.norm_eq_iSup_norm (H.curry r)).symm

private noncomputable abbrev curvatureNorm01 (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (r : ℝ) :=
  ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖

private noncomputable abbrev curvatureGradNorm01 (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (r : ℝ) :=
  ⨆ z : Torus2, ‖covariantGradient S.bracket (B r) (fun y => curvature S (B r) y 0 1) z‖

private noncomputable abbrev curvatureHessNorm01 (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (r : ℝ) :=
  ⨆ z : Torus2, ‖covariantHessian S.bracket (B r) (fun y => curvature S (B r) y 0 1) z‖

/-- Curvature loss in the early and late Hessian estimates along the smooth background. -/
noncomputable def roughRemainderHessianFactor (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (C₁ C₂ t : ℝ) : ℝ :=
  C₁ * curvatureHeatHessianFactor S S.bracket B 0 t +
    Real.exp (∫ s in (t / 2)..t, 96 * ‖S.bracket.toContinuousBilinearMap‖ *
      curvatureNorm01 S B s) *
      (768 * ‖S.bracket.toContinuousBilinearMap‖ *
        (2 * (Real.exp (∫ r in 0..t, ⨆ z : Torus2,
              ‖curvatureHeatPotential S S.bracket (B r) z‖) +
            C₂ * curvatureHeatGradientFactor S S.bracket B 0 t) *
          ((∫ s in (t / 2)..t, Real.sqrt s * curvatureGradNorm01 S B s) +
            ∫ s in (t / 2)..t, s * curvatureHessNorm01 S B s)) + 24)

private theorem norm_le_iSup_norm_of_torusSlab
    {W : Type*} [NormedAddCommGroup W] {F : ℝ → Torus2 → W} {s t r : ℝ}
    (hF : Continuous (fun q : Icc s t × Torus2 => F q.1 q.2)) (hr : r ∈ Icc s t)
    (z : Torus2) : ‖F r z‖ ≤ ⨆ x : Torus2, ‖F r x‖ := by
  let H : C(Icc s t × Torus2, W) := ⟨_, hF⟩
  have hz := (H.curry ⟨r, hr⟩).norm_coe_le_norm z
  rwa [ContinuousMap.norm_eq_iSup_norm] at hz

/-- Continuity and componentwise bounds for the curvature profiles through order two. -/
private theorem background_curvature_runningProfiles
    (S : YMHSetting n 𝔤 V) {T₀ : ℝ} (hT₀ : 0 < T₀)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T₀) B) :
    ContinuousOn (fun r => ⨆ z : Torus2,
      ‖curvatureHeatPotential S S.bracket (B r) z‖) (Icc 0 T₀) ∧
    ContinuousOn (curvatureNorm01 S B) (Icc 0 T₀) ∧
    ContinuousOn (curvatureGradNorm01 S B) (Icc 0 T₀) ∧
    ContinuousOn (curvatureHessNorm01 S B) (Icc 0 T₀) ∧
    (∀ s ∈ Icc 0 T₀, ∀ y, ‖curvature S (B s) y 0 1‖ ≤ curvatureNorm01 S B s) ∧
    (∀ s ∈ Icc 0 T₀, ∀ y (i j d : Fin 2),
      ‖covD S.bracket (B s) d (fun z => curvature S (B s) z i j) y‖ ≤
        curvatureGradNorm01 S B s) ∧
    (∀ s ∈ Icc 0 T₀, ∀ y (i j d e : Fin 2),
      ‖covD S.bracket (B s) e (covD S.bracket (B s) d
        (fun z => curvature S (B s) z i j)) y‖ ≤ curvatureHessNorm01 S B s) := by
  have hF (i j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => curvature S (B p.1) (torusProj p.2) i j)
      (Icc 0 T₀ ×ˢ univ) :=
    contDiffOn_curvature_torusLift S hT₀ (m := (⊤ : ℕ∞)) (by simpa using hB.1) i j
  have hD (i j d : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) =>
        covD S.bracket (B p.1) d (fun z => curvature S (B p.1) z i j) (torusProj p.2))
      (Icc 0 T₀ ×ˢ univ) :=
    contDiffOn_covD_torusLift S.bracket hT₀ (m := (⊤ : ℕ∞))
      (u := fun r z => curvature S (B r) z i j) hB.1 (by simpa using hF i j) d
  have hDD (i j d e : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => covD S.bracket (B p.1) e
        (covD S.bracket (B p.1) d (fun z => curvature S (B p.1) z i j)) (torusProj p.2))
      (Icc 0 T₀ ×ˢ univ) :=
    contDiffOn_covD_torusLift S.bracket hT₀ (m := (⊤ : ℕ∞))
      (u := fun r => covD S.bracket (B r) d (fun z => curvature S (B r) z i j)) hB.1
      (by simpa using hD i j d) e
  have hcurv : Continuous (fun q : Icc (0 : ℝ) T₀ × Torus2 => curvature S (B q.1) q.2) :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_torusLift_slab (f := fun r x => curvature S (B r) x i j) (hF i j).continuousOn
  have hP : Continuous (fun q : Icc (0 : ℝ) T₀ × Torus2 =>
      curvatureHeatPotential S S.bracket (B q.1) q.2) := by
    change Continuous (fun q : Icc (0 : ℝ) T₀ × Torus2 =>
      (2 : ℝ) • curvatureHeatAction S.bracket (curvature S (B q.1) q.2))
    exact ((curvatureHeatAction S.bracket).continuous.comp hcurv).const_smul (2 : ℝ)
  have hF01 : Continuous (fun q : Icc (0 : ℝ) T₀ × Torus2 => curvature S (B q.1) q.2 0 1) :=
    continuous_torusLift_slab (f := fun r x => curvature S (B r) x 0 1) (hF 0 1).continuousOn
  have hGrad : Continuous (fun q : Icc (0 : ℝ) T₀ × Torus2 =>
      covariantGradient S.bracket (B q.1) (fun y => curvature S (B q.1) y 0 1) q.2) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => 𝔤)).comp (continuous_pi fun d =>
      continuous_torusLift_slab
        (f := fun r x => covD S.bracket (B r) d (fun y => curvature S (B r) y 0 1) x)
        (hD 0 1 d).continuousOn)
  have hHess : Continuous (fun q : Icc (0 : ℝ) T₀ × Torus2 =>
      covariantHessian S.bracket (B q.1) (fun y => curvature S (B q.1) y 0 1) q.2) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => OneFormVal 𝔤)).comp (continuous_pi fun d =>
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => 𝔤)).comp (continuous_pi fun e =>
        continuous_torusLift_slab (f := fun r x => covD S.bracket (B r) e
          (covD S.bracket (B r) d (fun y => curvature S (B r) y 0 1)) x)
          (hDD 0 1 d e).continuousOn))
  refine ⟨continuousOn_iSup_norm_of_torusSlab hP, continuousOn_iSup_norm_of_torusSlab hF01,
    continuousOn_iSup_norm_of_torusSlab hGrad, continuousOn_iSup_norm_of_torusSlab hHess,
    ?_, ?_, ?_⟩
  · intro s hs y
    exact norm_le_iSup_norm_of_torusSlab
      (F := fun r x => curvature S (B r) x 0 1) hF01 hs y
  · intro s hs y i j d
    exact (Proofs.curvature_component_jet_norm_le S (B s) y i j d 0).2.1.trans
      (norm_le_iSup_norm_of_torusSlab
        (F := fun r x => covariantGradient S.bracket (B r)
          (fun z => curvature S (B r) z 0 1) x) hGrad hs y)
  · intro s hs y i j d e
    exact (Proofs.curvature_component_jet_norm_le S (B s) y i j d e).2.2.trans
      (norm_le_iSup_norm_of_torusSlab
        (F := fun r x => covariantHessian S.bracket (B r)
          (fun z => curvature S (B r) z 0 1) x) hHess hs y)

/-- Continuity of the three running curvature jet norms on a smooth closed slab. -/
theorem continuousOn_curvatureJetNorms_of_isYMFlowOn (S : YMHSetting n 𝔤 V) {T : ℝ}
    (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) :
    ContinuousOn (fun r => ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) (Icc 0 T) ∧
    ContinuousOn (fun r => ⨆ z : Torus2, ‖covariantGradient S.bracket (B r)
      (fun y => curvature S (B r) y 0 1) z‖) (Icc 0 T) ∧
    ContinuousOn (fun r => ⨆ z : Torus2, ‖covariantHessian S.bracket (B r)
      (fun y => curvature S (B r) y 0 1) z‖) (Icc 0 T) := by
  obtain ⟨-, h0, h1, h2, -⟩ := background_curvature_runningProfiles S hT hB
  exact ⟨h0, h1, h2⟩

/-- Pointwise bounds of the curvature jets by the running suprema on a smooth closed slab. -/
theorem curvatureJet_norm_le_iSup_of_isYMFlowOn (S : YMHSetting n 𝔤 V) {T : ℝ}
    (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) :
    (∀ s ∈ Icc 0 T, ∀ y, ‖curvature S (B s) y 0 1‖ ≤
      ⨆ z : Torus2, ‖curvature S (B s) z 0 1‖) ∧
    (∀ s ∈ Icc 0 T, ∀ y (i j d : Fin 2),
      ‖covD S.bracket (B s) d (fun z => curvature S (B s) z i j) y‖ ≤
        ⨆ z : Torus2, ‖covariantGradient S.bracket (B s)
          (fun y => curvature S (B s) y 0 1) z‖) ∧
    (∀ s ∈ Icc 0 T, ∀ y (i j d e : Fin 2),
      ‖covD S.bracket (B s) e (covD S.bracket (B s) d
        (fun z => curvature S (B s) z i j)) y‖ ≤
        ⨆ z : Torus2, ‖covariantHessian S.bracket (B s)
          (fun y => curvature S (B s) y 0 1) z‖) := by
  obtain ⟨-, -, -, -, h0, h1, h2⟩ := background_curvature_runningProfiles S hT hB
  exact ⟨h0, h1, h2⟩

private theorem roughRemainder_hessianFactor_algebra
    {a g h e p w C₁ C₂ : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hp₀ : 0 ≤ p) (hw₀ : 0 ≤ w) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (he : e ≤ Real.exp (48 * a)) (hp : p ≤ (1 + C₂) * Real.exp (2 * a) * (1 + g))
    (hw : w ≤ g + h) :
    C₁ * (Real.exp (54 * a) * (1 + g ^ 2 + h)) + e * (768 * p * w + 24) ≤
      (C₁ + 768 * C₂ + 792) * (Real.exp (54 * a) * (1 + g + h) ^ 2) := by
  let Q := (1 + g + h) ^ 2
  have hQ : 1 ≤ Q := by
    dsimp only [Q]
    have hn : 1 ≤ 1 + g + h := by linarith
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hn 2
  have hH : 1 + g ^ 2 + h ≤ Q := by
    dsimp only [Q]
    nlinarith [sq_nonneg h, mul_nonneg hg hh]
  have hG : (1 + g) * (g + h) ≤ Q := by
    dsimp only [Q]
    rw [pow_two]
    have hgl : 1 + g ≤ 1 + g + h := by linarith
    have hgr : g + h ≤ 1 + g + h := by linarith
    exact mul_le_mul hgl hgr (by positivity) (by positivity)
  have hW : p * w ≤ (1 + C₂) * Real.exp (2 * a) * Q := by
    have hcoeff : 0 ≤ (1 + C₂) * Real.exp (2 * a) := by positivity
    calc
      _ ≤ ((1 + C₂) * Real.exp (2 * a) * (1 + g)) * (g + h) :=
        mul_le_mul hp hw hw₀ (hp₀.trans hp)
      _ = ((1 + C₂) * Real.exp (2 * a)) * ((1 + g) * (g + h)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hG hcoeff
  have hE : e * (p * w) ≤ (1 + C₂) * (Real.exp (54 * a) * Q) := by
    calc
      _ ≤ Real.exp (48 * a) * ((1 + C₂) * Real.exp (2 * a) * Q) :=
        mul_le_mul he hW (mul_nonneg hp₀ hw₀) (Real.exp_nonneg _)
      _ = (1 + C₂) * (Real.exp (48 * a + 2 * a) * Q) := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _))
          (by positivity)
  have hEs : e ≤ Real.exp (54 * a) * Q := by
    calc
      _ ≤ Real.exp (48 * a) * 1 := by simpa only [mul_one] using he
      _ ≤ _ := mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hQ zero_le_one (Real.exp_nonneg _)
  have hHs : C₁ * (Real.exp (54 * a) * (1 + g ^ 2 + h)) ≤
      C₁ * (Real.exp (54 * a) * Q) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH (Real.exp_nonneg _)) hC₁
  calc
    _ = C₁ * (Real.exp (54 * a) * (1 + g ^ 2 + h)) + (768 * (e * (p * w)) + 24 * e) := by ring
    _ ≤ C₁ * (Real.exp (54 * a) * Q) +
        (768 * ((1 + C₂) * (Real.exp (54 * a) * Q)) + 24 * (Real.exp (54 * a) * Q)) := by
      exact add_le_add hHs (add_le_add (mul_le_mul_of_nonneg_left hE (by norm_num))
        (mul_le_mul_of_nonneg_left hEs (by norm_num)))
    _ = _ := by dsimp only [Q]; ring

/-- Order-zero/one curvature loss at any earlier time is bounded by the full-slab integrals. -/
theorem curvatureHeatGradientFactor_le_fullSlab (S : YMHSetting n 𝔤 V) {T₀ : ℝ}
    (hT₀ : 0 < T₀) {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T₀) B)
    {T t : ℝ} (ht : 0 < t) (htT : t ≤ T) (hTT₀ : T ≤ T₀) :
    curvatureHeatGradientFactor S S.bracket B 0 t ≤
      Real.exp (2 * curvature01ActionL1 S S.bracket B 0 T) *
        (1 + weightedCurvatureGradient01L1 S S.bracket B 0 T) := by
  obtain ⟨hPc, hF₀c, hF₁c, -, h₀, -, -⟩ := background_curvature_runningProfiles S hT₀ hB
  have hT := ht.trans_le htT
  have hTT : Icc 0 T ⊆ Icc 0 T₀ := Icc_subset_Icc_right hTT₀
  have hc : 0 ≤ 2 * ‖S.bracket.toContinuousBilinearMap‖ := by positivity
  have hg0 : 0 ≤ weightedCurvatureGradient01L1 S S.bracket B 0 T :=
    intervalIntegral.integral_nonneg hT.le fun r _ => mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg hc (Real.iSup_nonneg fun _ => norm_nonneg _))
  have hP : (∫ r in (0 : ℝ)..T, ⨆ z : Torus2, ‖curvatureHeatPotential S S.bracket (B r) z‖) ≤
      curvature01ActionL1 S S.bracket B 0 T := by
    refine intervalIntegral.integral_mono_on hT.le
      ((hPc.mono hTT).intervalIntegrable_of_Icc hT.le)
      (((hF₀c.mono hTT).const_mul (2 * ‖S.bracket.toContinuousBilinearMap‖)
        ).intervalIntegrable_of_Icc hT.le) ?_
    intro r hr
    apply ciSup_le
    intro z
    exact (Proofs.norm_curvatureHeatPotential_bracket_le S (B r) z).trans
      (mul_le_mul_of_nonneg_left (h₀ r (hTT hr) z) hc)
  refine (curvatureHeatGradientFactor_le_final_of_continuousOn S S.bracket ht.le htT
    (hPc.mono hTT) (hF₁c.mono hTT)).trans ?_
  unfold curvatureHeatGradientFactor
  exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hP (by norm_num)))
    le_rfl (by linarith) (Real.exp_nonneg _)

/-- The full-slab weighted curvature integrals bound the Hessian factor at every earlier time. -/
theorem roughRemainderHessianFactor_le_fullSlab (S : YMHSetting n 𝔤 V) {T₀ : ℝ}
    (hT₀ : 0 < T₀) {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T₀) B)
    {C₁ C₂ T t : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (ht : 0 < t) (htT : t ≤ T)
    (hTT₀ : T ≤ T₀) :
    roughRemainderHessianFactor S B C₁ C₂ t ≤
      (C₁ + 768 * C₂ + 792) *
        (Real.exp (54 * curvature01ActionL1 S S.bracket B 0 T) *
          (1 + weightedCurvatureGradient01L1 S S.bracket B 0 T +
            weightedCurvatureHessian01L1 S S.bracket B 0 T) ^ 2) := by
  obtain ⟨hPc, hF₀c, hF₁c, hF₂c, h₀, -, -⟩ := background_curvature_runningProfiles S hT₀ hB
  have hT := ht.trans_le htT
  have hTT : Icc 0 T ⊆ Icc 0 T₀ := Icc_subset_Icc_right hTT₀
  have htT' : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right htT
  let c := 2 * ‖S.bracket.toContinuousBilinearMap‖
  let f₀ (r : ℝ) := c * curvatureNorm01 S B r
  let f₁ (r : ℝ) := Real.sqrt r * (c * curvatureGradNorm01 S B r)
  let f₂ (r : ℝ) := r * (c * curvatureHessNorm01 S B r)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hf₀ : ContinuousOn f₀ (Icc 0 T) := (hF₀c.mono hTT).const_mul c
  have hf₁ : ContinuousOn f₁ (Icc 0 T) :=
    Real.continuous_sqrt.continuousOn.mul ((hF₁c.mono hTT).const_mul c)
  have hf₂ : ContinuousOn f₂ (Icc 0 T) :=
    continuous_id.continuousOn.mul ((hF₂c.mono hTT).const_mul c)
  have hn₀ (r : ℝ) : 0 ≤ f₀ r :=
    mul_nonneg hc (Real.iSup_nonneg fun _ => norm_nonneg _)
  have hn₁ (r : ℝ) : 0 ≤ f₁ r := mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg hc (Real.iSup_nonneg fun _ => norm_nonneg _))
  have hn₂ (r : ℝ) (hr : 0 ≤ r) : 0 ≤ f₂ r :=
    mul_nonneg hr (mul_nonneg hc (Real.iSup_nonneg fun _ => norm_nonneg _))
  let a := ∫ r in 0..T, f₀ r
  let g := ∫ r in 0..T, f₁ r
  let h := ∫ r in 0..T, f₂ r
  have ha : 0 ≤ a := intervalIntegral.integral_nonneg hT.le fun r _ => hn₀ r
  have hg : 0 ≤ g := intervalIntegral.integral_nonneg hT.le fun r _ => hn₁ r
  have hh : 0 ≤ h := intervalIntegral.integral_nonneg hT.le fun r hr => hn₂ r hr.1
  have hmono {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T))
      (hn : ∀ r ∈ Ioc 0 T, 0 ≤ f r) {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      (∫ r in s..t, f r) ≤ ∫ r in 0..T, f r :=
    intervalIntegral.integral_mono_interval hs hst htT
      ((ae_restrict_mem measurableSet_Ioc).mono hn) (hf.intervalIntegrable_of_Icc hT.le)
  let P (r : ℝ) := ⨆ z : Torus2, ‖curvatureHeatPotential S S.bracket (B r) z‖
  let p := ∫ r in 0..t, P r
  have hp : p ≤ a := by
    calc
      _ ≤ ∫ r in 0..t, f₀ r := by
        refine intervalIntegral.integral_mono_on ht.le
          ((hPc.mono (htT'.trans hTT)).intervalIntegrable_of_Icc ht.le)
          ((hf₀.mono htT').intervalIntegrable_of_Icc ht.le) ?_
        intro r hr
        apply ciSup_le
        intro z
        exact (Proofs.norm_curvatureHeatPotential_bracket_le S (B r) z).trans
          (mul_le_mul_of_nonneg_left (h₀ r (hTT (htT' hr)) z) hc)
      _ ≤ _ := hmono hf₀ (fun r _ => hn₀ r) le_rfl ht.le
  have hGrad : curvatureHeatGradientFactor S S.bracket B 0 t ≤ Real.exp (2 * a) * (1 + g) := by
    simpa only [a, g, f₀, f₁, c, curvature01ActionL1, weightedCurvatureGradient01L1, sub_zero]
      using curvatureHeatGradientFactor_le_fullSlab S hT₀ hB ht htT hTT₀
  have hHess : curvatureHeatHessianFactor S S.bracket B 0 t ≤
      Real.exp (54 * a) * (1 + g ^ 2 + h) := by
    have hB₃ : ContDiffOn ℝ 3
        (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Icc 0 T₀ ×ˢ univ) :=
      hB.1.of_le (by simp)
    calc
      _ ≤ curvatureHeatHessianFactor S S.bracket B 0 T :=
        curvatureHeatHessianFactor_le_final S S.bracket ht.le htT hT
          (hB₃.mono (prod_mono_left hTT))
      _ = _ := by
        simp only [curvatureHeatHessianFactor, curvatureHessianWindowControl, curvature01ActionL1,
          weightedCurvatureGradient01L1, weightedCurvatureHessian01L1, sub_zero, add_assoc,
          a, g, h, f₀, f₁, f₂, c]
  let e := Real.exp (∫ r in (t / 2)..t, 96 * ‖S.bracket.toContinuousBilinearMap‖ *
    curvatureNorm01 S B r)
  have hs : 0 ≤ t / 2 := (half_pos ht).le
  have hst : t / 2 ≤ t := half_le_self ht.le
  have he : e ≤ Real.exp (48 * a) := by
    apply Real.exp_le_exp.mpr
    calc
      _ = 48 * ∫ r in (t / 2)..t, f₀ r := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro r _
        dsimp only [f₀, c]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono hf₀ (fun r _ => hn₀ r) hs hst) (by norm_num)
  let W₁ := ∫ r in (t / 2)..t, Real.sqrt r * curvatureGradNorm01 S B r
  let W₂ := ∫ r in (t / 2)..t, r * curvatureHessNorm01 S B r
  let w := c * (W₁ + W₂)
  have hW₁ : c * W₁ = ∫ r in (t / 2)..t, f₁ r := by
    dsimp only [W₁]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [f₁]
    ring
  have hW₂ : c * W₂ = ∫ r in (t / 2)..t, f₂ r := by
    dsimp only [W₂]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [f₂]
    ring
  have hw : w ≤ g + h := by
    dsimp only [w]
    rw [mul_add, hW₁, hW₂]
    exact add_le_add (hmono hf₁ (fun r _ => hn₁ r) hs hst)
      (hmono hf₂ (fun r hr => hn₂ r hr.1.le) hs hst)
  have hw₀ : 0 ≤ w := by
    dsimp only [w]
    rw [mul_add, hW₁, hW₂]
    exact add_nonneg (intervalIntegral.integral_nonneg hst fun r _ => hn₁ r)
      (intervalIntegral.integral_nonneg hst fun r hr => hn₂ r (hs.trans hr.1))
  let q := Real.exp p + C₂ * curvatureHeatGradientFactor S S.bracket B 0 t
  have hq₀ : 0 ≤ q := add_nonneg (Real.exp_nonneg _) (mul_nonneg hC₂
    (curvatureHeatGradientFactor_nonneg S S.bracket B ht.le))
  have hq : q ≤ (1 + C₂) * Real.exp (2 * a) * (1 + g) := by
    have hPexp : Real.exp p ≤ Real.exp (2 * a) * (1 + g) := by
      calc
        _ ≤ Real.exp (2 * a) * 1 := by
          rw [mul_one]; exact Real.exp_le_exp.mpr (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
    calc
      _ ≤ Real.exp (2 * a) * (1 + g) + C₂ * (Real.exp (2 * a) * (1 + g)) :=
        add_le_add hPexp (mul_le_mul_of_nonneg_left hGrad hC₂)
      _ = _ := by ring
  calc
    _ = C₁ * curvatureHeatHessianFactor S S.bracket B 0 t + e * (768 * q * w + 24) := by
      unfold roughRemainderHessianFactor
      dsimp only [e, p, P, q, w, W₁, W₂, c]
      ring
    _ ≤ C₁ * (Real.exp (54 * a) * (1 + g ^ 2 + h)) + e * (768 * q * w + 24) :=
      add_le_add (mul_le_mul_of_nonneg_left hHess hC₁) le_rfl
    _ ≤ (C₁ + 768 * C₂ + 792) * (Real.exp (54 * a) * (1 + g + h) ^ 2) :=
      roughRemainder_hessianFactor_algebra ha hg hh hq₀ hw₀ hC₁ hC₂ he hq hw
    _ = _ := by
      simp only [curvature01ActionL1, weightedCurvatureGradient01L1, weightedCurvatureHessian01L1,
        sub_zero, a, g, h, f₀, f₁, f₂, c]

/-- Collects the four force integrals in the early-late Hessian bound. -/
private theorem roughRemainder_hessian_assembly_le {a E β P W N Vv Q L R Z : ℝ}
    (ha : 0 ≤ a) (hE : 0 ≤ E) (hβ : 0 ≤ β) (hP : 0 ≤ P) (hW : 0 ≤ W)
    (hN : N ≤ R) (hV : Vv ≤ R) (hQ : Q ≤ R) (hL : L ≤ R)
    (hZ : Z ≤ a * N + E * (768 * β * (P * W * (N + Vv)) + 8 * Q + 16 * L)) :
    Z ≤ (a + E * (768 * β * (2 * P * W) + 24)) * R := by
  have hPW : 0 ≤ 768 * β * (P * W) := by positivity
  have h₁ : 768 * β * (P * W * (N + Vv)) ≤ 768 * β * (P * W * (R + R)) := by
    calc 768 * β * (P * W * (N + Vv)) = 768 * β * (P * W) * (N + Vv) := by ring
      _ ≤ 768 * β * (P * W) * (R + R) := mul_le_mul_of_nonneg_left (add_le_add hN hV) hPW
      _ = _ := by ring
  have h₂ : 768 * β * (P * W * (N + Vv)) + 8 * Q + 16 * L ≤
      768 * β * (P * W * (R + R)) + 8 * R + 16 * R :=
    add_le_add (add_le_add h₁ (mul_le_mul_of_nonneg_left hQ (by norm_num)))
      (mul_le_mul_of_nonneg_left hL (by norm_num))
  calc Z ≤ _ := hZ
    _ ≤ a * R + E * (768 * β * (P * W * (R + R)) + 8 * R + 16 * R) :=
      add_le_add (mul_le_mul_of_nonneg_left hN ha) (mul_le_mul_of_nonneg_left h₂ hE)
    _ = _ := by ring

/-- The four integrated force bounds control the actual Hessian remainder at time t. -/
theorem exists_roughRemainder_covariantHessian_le_of_forceIntegrals :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (S : YMHSetting n 𝔤 V) {T₀ : ℝ}, 0 < T₀ →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T₀) B →
      ∀ {T t R : ℝ}, T ≤ T₀ → 0 < t → t ≤ T → t ≤ 1 →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T₀ B q →
      ∀ {κ : ℝ} {u₀ : TestDual (OneFormVal 𝔤)} {v : ℝ → Torus2 → OneFormVal 𝔤},
        IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v →
      ∀ {u G : ℝ → C(Torus2, OneFormVal 𝔤)}
        (JG : C(Ioc (0 : ℝ) T, torusC1Submodule (OneFormVal 𝔤))),
        ContinuousOn G (Ioc 0 T) → IntervalIntegrable (fun s => ‖G s‖) volume 0 T →
        (∀ s : Ioc (0 : ℝ) T, (JG s).1.1 = G s) →
        (∀ s ∈ Ioc 0 T, ∀ x, G s x = backgroundDeturckForce S (B s) (u s) x) →
        (∀ i : Fin 2, Continuous (fun s : Ioc (0 : ℝ) T =>
          backgroundDeturckForceSpatialNorm S B (fun r => u r) i s)) →
        (∀ r ∈ Ioc 0 T, ContDiff ℝ 2 (u r ∘ torusProj)) →
        (∀ r ∈ Ioc 0 T, ∀ x, u r x - v r x = ∫ s in 0..r, ∫ y, q s y r x (G s y)) →
        IntervalIntegrable (backgroundDeturckForceSpatialNorm S B (fun r => u r) 0) volume 0 t →
        (∫ s in 0..t, backgroundDeturckForceSpatialNorm S B (fun r => u r) 0 s) ≤ R →
        (∀ w ∈ Icc 0 t, IntervalIntegrable (fun s => (w - s) ^ (-(1 / 2 : ℝ)) *
            backgroundDeturckForceTimeWeight S B (fun r => u r) 0 s) volume 0 w ∧
          (∫ s in 0..w, (w - s) ^ (-(1 / 2 : ℝ)) *
            backgroundDeturckForceTimeWeight S B (fun r => u r) 0 s) ≤ R) →
        IntervalIntegrable (fun s =>
          backgroundDeturckForceTimeWeight S B (fun r => u r) 1 s ^ 2) volume 0 t →
        Real.sqrt (∫ s in 0..t,
          backgroundDeturckForceTimeWeight S B (fun r => u r) 1 s ^ 2) ≤ R →
        IntervalIntegrable (fun s => (t - s) ^ (-(1 / 2 : ℝ)) *
          backgroundDeturckForceTimeWeight S B (fun r => u r) 1 s) volume 0 t →
        (∫ s in 0..t, (t - s) ^ (-(1 / 2 : ℝ)) *
          backgroundDeturckForceTimeWeight S B (fun r => u r) 1 s) ≤ R →
        ∀ x, t * ‖covariantHessianOneForm S.bracket (B t) (fun y => u t y - v t y) x‖ ≤
          roughRemainderHessianFactor S B C₁ C₂ t * R := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hEL⟩ := exists_roughRemainder_covariantHessian_early_late_le
    (𝔤 := 𝔤) (V := V) (n := n)
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro S T₀ hT₀ B hB
  obtain ⟨hPc, hF₀c, hFc, hF₂c, h₀, h₁, h₂⟩ := background_curvature_runningProfiles S hT₀ hB
  intro T t R hTT₀ ht htT ht₁ q hq κ u₀ v hv u G JG hGc hGI hJG hGval hM hu₂ hRep
    hF0I hF0 hV₀ hW1I hW1 hV1I hV1 x
  have htT₀ : t ≤ T₀ := htT.trans hTT₀
  have hsub : Icc (t / 2) t ⊆ Icc 0 T₀ := fun s hs => ⟨(half_pos ht).le.trans hs.1, hs.2.trans htT₀⟩
  have : Nonempty (Icc (0 : ℝ) t) := ⟨⟨0, le_rfl, ht.le⟩⟩
  have hBdd : BddAbove (range fun w : Icc (0 : ℝ) t => ∫ s in 0..(w : ℝ),
      ((w : ℝ) - s) ^ (-(1 / 2 : ℝ)) * backgroundDeturckForceTimeWeight S B (fun r => u r) 0 s) :=
    ⟨R, by rintro _ ⟨w, rfl⟩; exact (hV₀ w w.2).2⟩
  have hSup : (⨆ w : Icc (0 : ℝ) t, ∫ s in 0..(w : ℝ), ((w : ℝ) - s) ^ (-(1 / 2 : ℝ)) *
      backgroundDeturckForceTimeWeight S B (fun r => u r) 0 s) ≤ R :=
    ciSup_le fun w => (hV₀ w w.2).2
  have hsub₀ : Icc 0 t ⊆ Icc 0 T₀ := Icc_subset_Icc_right htT₀
  obtain ⟨_, -, -, -, hH⟩ := hEL S hTT₀ ht htT ht₁ hB (hPc.mono hsub₀) (hFc.mono hsub₀) hq
    (m₀ := curvatureNorm01 S B) (m₁ := curvatureGradNorm01 S B) (m₂ := curvatureHessNorm01 S B)
    (hF₀c.mono hsub) (hFc.mono hsub) (hF₂c.mono hsub)
    (fun s hs y => h₀ s (hsub hs) y) (fun s hs y i j d => h₁ s (hsub hs) y i j d)
    (fun s hs y i j d e => h₂ s (hsub hs) y i j d e) le_rfl le_rfl
    hv JG hGc hGI hJG hGval hM hu₂ hRep hF0I (fun w hw => (hV₀ w hw).1) hBdd hW1I hV1I
  have hHess : 0 ≤ curvatureHeatHessianFactor S S.bracket B 0 t := by
    have h : 0 ≤ weightedCurvatureHessian01L1 S S.bracket B 0 t := by
      apply intervalIntegral.integral_nonneg ht.le
      intro r hr
      exact mul_nonneg (sub_nonneg.2 hr.1)
        (mul_nonneg (by positivity) (Real.iSup_nonneg fun _ => norm_nonneg _))
    unfold curvatureHeatHessianFactor curvatureHessianWindowControl
    exact mul_nonneg (Real.exp_nonneg _)
      (by linarith [sq_nonneg (weightedCurvatureGradient01L1 S S.bracket B 0 t)])
  have hP : 0 ≤ Real.exp (∫ r in 0..t, ⨆ z : Torus2,
      ‖curvatureHeatPotential S S.bracket (B r) z‖) +
        C₂ * curvatureHeatGradientFactor S S.bracket B 0 t :=
    add_nonneg (Real.exp_nonneg _)
      (mul_nonneg hC₂.le (curvatureHeatGradientFactor_nonneg S S.bracket B ht.le))
  have hW : 0 ≤ (∫ s in (t / 2)..t, Real.sqrt s * curvatureGradNorm01 S B s) +
      ∫ s in (t / 2)..t, s * curvatureHessNorm01 S B s :=
    add_nonneg
      (intervalIntegral.integral_nonneg (half_le_self ht.le) fun s _ =>
        mul_nonneg (Real.sqrt_nonneg _) (Real.iSup_nonneg fun _ => norm_nonneg _))
      (intervalIntegral.integral_nonneg (half_le_self ht.le) fun s hs =>
        mul_nonneg ((half_pos ht).le.trans hs.1) (Real.iSup_nonneg fun _ => norm_nonneg _))
  unfold roughRemainderHessianFactor
  exact roughRemainder_hessian_assembly_le (mul_nonneg hC₁.le hHess) (Real.exp_nonneg _)
    (ContinuousLinearMap.opNorm_nonneg S.bracket.toContinuousBilinearMap)
    hP hW hF0 hSup hW1 hV1 (hH x)


/-- The actual Hessian remainder is controlled by the running norm at the
same terminal time, with the curvature losses of the heat kernel estimate. -/
theorem exists_backgroundDeturck_roughRemainder_covariantHessian_runningTimeBound
    (S : YMHSetting n 𝔤 V) {κ T₀ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (hT₀ : 0 < T₀) (hT₁ : T₀ ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T₀) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T₀ B q)
    {u₀ : TestDual (OneFormVal 𝔤)} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    {v : ℝ → Torus2 → OneFormVal 𝔤} (hv : IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v) :
    ∃ C C₁ C₂ : ℝ, 0 ≤ C ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∃ T : Ioc (0 : ℝ) T₀,
      ∃ u : ℝ → C(Torus2, OneFormVal 𝔤), ∃ W : ℝ → TestDual (OneFormVal 𝔤),
      ∃ G : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ JG : C(Ioc (0 : ℝ) T, torusC1Submodule (OneFormVal 𝔤)),
      ∃ A : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)),
      ∃ D : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal 𝔤))),
      ∃ H : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal (OneFormVal 𝔤)))),
      ∃ X : C(Icc (0 : ℝ) T, ℝ),
        X ⟨0, le_rfl, T.2.1.le⟩ = 0 ∧ (∀ t, 0 ≤ X t) ∧
        (∀ (t : Icc (0 : ℝ) T) (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
          let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
          ‖(A z, D z, H z)‖ ≤ X t) ∧
        (∀ (t : Icc (0 : ℝ) T) {M : ℝ}, 0 ≤ M →
          (∀ (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
            let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
            ‖(A z, D z, H z)‖ ≤ M) → X t ≤ M) ∧
        (∀ (s : Icc (0 : ℝ) T), 0 < (s : ℝ) → ∀ x,
          A s x = (s : ℝ) ^ (κ / 2) • u s x ∧
          (∀ i j, D s x i j = (s : ℝ) ^ ((1 + κ) / 2) •
            covD S.bracket (B s) j (fun y => u s y i) x) ∧
          ∀ i j k, H s x i j k = (s : ℝ) ^ (1 + κ / 2) •
            covariantHessianOneForm S.bracket (B s) (u s) x i j k) ∧
        IsContNegHolderOn (-κ) (Icc 0 (T : ℝ)) W ∧ W 0 = u₀ ∧
        ContinuousOn G (Ioc 0 (T : ℝ)) ∧ IntervalIntegrable (fun s => ‖G s‖) volume 0 T ∧
        (∀ s : Ioc (0 : ℝ) T, (JG s).1.1 = G s) ∧
        (∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ x, G s x = backgroundDeturckForce S (B s) (u s) x) ∧
        (∀ i : Fin 2, Continuous (fun s : Ioc (0 : ℝ) T =>
          backgroundDeturckForceSpatialNorm S B (fun r => u r) i s)) ∧
        (∀ t ∈ Ioc 0 (T : ℝ), IsRepresentedBy (W t) (u t) ∧
          ContDiff ℝ 2 (u t ∘ torusProj) ∧ ∀ x,
            u t x - v t x = ∫ s in 0..t, ∫ y, q s y t x (G s y)) ∧
        ∀ (t : ℝ) (ht : t ∈ Ioc 0 (T : ℝ)) (x : Torus2),
          t ^ (κ / 2) * (t * ‖covariantHessianOneForm S.bracket (B t)
              (fun y => u t y - v t y) x‖) ≤
            roughRemainderHessianFactor S B C₁ C₂ t *
              (C * (X ⟨t, ht.1.le, ht.2⟩ ^ 2 * t ^ ((1 - κ) / 2) +
                X ⟨t, ht.1.le, ht.2⟩ ^ 3 * t ^ (1 - κ))) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hHess⟩ :=
    exists_roughRemainder_covariantHessian_le_of_forceIntegrals (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨C, hC, T, u, W, G, JG, A, D, H, X, hX₀, hXpos, hXle, hXmin, hJets, hW, hW₀,
    hGc, hGi, hJG, hG, hMc, hReg, hFinal⟩ :=
    exists_backgroundDeturck_roughRemainder_withRunningForceTimeBounds S hκ hκ' hT₀ hT₁
      hB hq hu₀ hv
  refine ⟨C, C₁, C₂, hC, hC₁, hC₂, T, u, W, G, JG, A, D, H, X,
    hX₀, hXpos, hXle, hXmin, hJets, hW, hW₀, hGc, hGi, hJG, hG, hMc, hReg, ?_⟩
  intro t ht x
  obtain ⟨⟨hF0I, hF0⟩, hV, -, -⟩ := hFinal t ht
  have hTt : t ≤ 1 := ht.2.trans (T.2.2.trans hT₁)
  have hBound := hHess S hT₀ hB (T := (T : ℝ)) (t := t) T.2.2 ht.1 ht.2 hTt hq hv JG
    hGc hGi hJG hG
    hMc (fun r hr => (hReg r hr).2.1) (fun r hr => (hReg r hr).2.2) hF0I hF0
    (hV 0).2.2 (hV 1).1 (hV 1).2.1
    ((hV 1).2.2 t ⟨ht.1.le, le_rfl⟩).1 ((hV 1).2.2 t ⟨ht.1.le, le_rfl⟩).2 x
  have e₁ : t ^ (κ / 2) * t ^ (1 / 2 - κ) = t ^ ((1 - κ) / 2) := by
    rw [← Real.rpow_add ht.1]; congr 1; ring
  have e₂ : t ^ (κ / 2) * t ^ (1 - 3 * κ / 2) = t ^ (1 - κ) := by
    rw [← Real.rpow_add ht.1]; congr 1; ring
  calc t ^ (κ / 2) * (t * ‖covariantHessianOneForm S.bracket (B t)
          (fun y => u t y - v t y) x‖)
      ≤ t ^ (κ / 2) * _ := mul_le_mul_of_nonneg_left hBound (Real.rpow_nonneg ht.1.le _)
    _ = _ := by
      rw [← e₁, ← e₂]; ring


private theorem runningJet_sqrt_weight {t : ℝ} (ht : 0 < t) (κ : ℝ) :
    t ^ (κ / 2) * Real.sqrt t = t ^ ((1 + κ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht]
  congr 1
  ring

private theorem runningJet_weight_powers {t : ℝ} (ht : 0 < t) (κ M : ℝ) :
    t ^ (κ / 2) * (M ^ 2 * t ^ (1 / 2 - κ) + M ^ 3 * t ^ (1 - 3 * κ / 2)) =
      M ^ 2 * t ^ ((1 - κ) / 2) + M ^ 3 * t ^ (1 - κ) := by
  rw [mul_add]
  congr 1
  · rw [mul_left_comm, ← Real.rpow_add ht]; congr 2; ring
  · rw [mul_left_comm, ← Real.rpow_add ht]; congr 2; ring

/-- The value, gradient and Hessian remainder bounds on a supplied flat mild trajectory. -/
theorem exists_backgroundDeturck_roughRemainder_runningJetBounds_of_mild_uniform
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ C K C₁ C₂ : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ 0 < C₁ ∧ 0 < C₂ ∧
    ∀ {T₀ : ℝ}, 0 < T₀ → T₀ ≤ 1 →
    ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T₀) B →
    ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
      IsCovHeatKernelCurv S S.bracket T₀ B q →
    ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
    ∀ {v : ℝ → Torus2 → OneFormVal 𝔤}, IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v →
      ∀ (T : Ioc (0 : ℝ) T₀)
        (U : C(Icc (0 : ℝ) (T : ℝ), TorusJetFields (OneFormVal 𝔤)))
        (f : C(Icc (0 : ℝ) (T : ℝ), C(Torus2, OneFormVal 𝔤)))
        (J : Icc (0 : ℝ) (T : ℝ) → torusC1Submodule (OneFormVal 𝔤))
        (_hU₀ : U ⟨0, le_rfl, T.property.1.le⟩ = 0)
        (_hU : ∀ t : Icc (0 : ℝ) (T : ℝ), U t = roughJetWeight (κ / 2) t (J t))
        (_hMild : ∀ s : Ioc (0 : ℝ) (T : ℝ), ∀ x : Torus2,
          let z : Icc (0 : ℝ) (T : ℝ) := ⟨s, s.property.1.le, s.property.2⟩
          ((s : ℝ) ^ (-(κ + 1 / 2)) • f z) x = backgroundFlatForcing S (B s) (J z).1.1 x ∧
          (J z).1.1 x = heatFlow s u₀ x +
            (roughFlatJetDuhamel T.property.1.le (κ + 1 / 2) f s).1.1 x),
      ∃ u : ℝ → C(Torus2, OneFormVal 𝔤), ∃ W : ℝ → TestDual (OneFormVal 𝔤),
      ∃ G : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ JG : C(Ioc (0 : ℝ) T, torusC1Submodule (OneFormVal 𝔤)),
      ∃ A : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)),
      ∃ D : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal 𝔤))),
      ∃ H : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal (OneFormVal 𝔤)))),
      ∃ X : C(Icc (0 : ℝ) T, ℝ),
        (∀ s : ℝ, u s = (J (projIcc 0 (T : ℝ) T.2.1.le s)).1.1) ∧
        X ⟨0, le_rfl, T.2.1.le⟩ = 0 ∧ (∀ t, 0 ≤ X t) ∧
        (∀ (t : Icc (0 : ℝ) T) (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
          let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
          ‖(A z, D z, H z)‖ ≤ X t) ∧
        (∀ (t : Icc (0 : ℝ) T) {M : ℝ}, 0 ≤ M →
          (∀ (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
            let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
            ‖(A z, D z, H z)‖ ≤ M) → X t ≤ M) ∧
        (∀ (s : Icc (0 : ℝ) T), 0 < (s : ℝ) → ∀ x,
          A s x = (s : ℝ) ^ (κ / 2) • u s x ∧
          (∀ i j, D s x i j = (s : ℝ) ^ ((1 + κ) / 2) •
            covD S.bracket (B s) j (fun y => u s y i) x) ∧
          ∀ i j k, H s x i j k = (s : ℝ) ^ (1 + κ / 2) •
            covariantHessianOneForm S.bracket (B s) (u s) x i j k) ∧
        IsContNegHolderOn (-κ) (Icc 0 (T : ℝ)) W ∧ W 0 = u₀ ∧
        ContinuousOn G (Ioc 0 (T : ℝ)) ∧ IntervalIntegrable (fun s => ‖G s‖) volume 0 T ∧
        (∀ s : Ioc (0 : ℝ) T, (JG s).1.1 = G s) ∧
        (∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ x, G s x = backgroundDeturckForce S (B s) (u s) x) ∧
        (∀ i : Fin 2, Continuous (fun s : Ioc (0 : ℝ) T =>
          backgroundDeturckForceSpatialNorm S B (fun r => u r) i s)) ∧
        (∀ t ∈ Ioc 0 (T : ℝ), IsRepresentedBy (W t) (u t) ∧
          ContDiff ℝ 2 (u t ∘ torusProj) ∧ ∀ x,
            u t x - v t x = ∫ s in 0..t, ∫ y, q s y t x (G s y)) ∧
        ∀ (t : ℝ) (ht : t ∈ Ioc 0 (T : ℝ)) (x : Torus2),
          t ^ (κ / 2) * ‖u t x - v t x‖ ≤
            K * curvatureHeatGradientFactor S S.bracket B 0 t *
              (X ⟨t, ht.1.le, ht.2⟩ ^ 2 * t ^ ((1 - κ) / 2) +
                X ⟨t, ht.1.le, ht.2⟩ ^ 3 * t ^ (1 - κ)) ∧
          t ^ ((1 + κ) / 2) *
              ‖covariantGradientOneForm S.bracket (B t) (fun y => u t y - v t y) x‖ ≤
            K * curvatureHeatGradientFactor S S.bracket B 0 t *
              (X ⟨t, ht.1.le, ht.2⟩ ^ 2 * t ^ ((1 - κ) / 2) +
                X ⟨t, ht.1.le, ht.2⟩ ^ 3 * t ^ (1 - κ)) ∧
          t ^ (κ / 2) * (t * ‖covariantHessianOneForm S.bracket (B t)
              (fun y => u t y - v t y) x‖) ≤
            roughRemainderHessianFactor S B C₁ C₂ t *
              (C * (X ⟨t, ht.1.le, ht.2⟩ ^ 2 * t ^ ((1 - κ) / 2) +
                X ⟨t, ht.1.le, ht.2⟩ ^ 3 * t ^ (1 - κ))) := by
  obtain ⟨C, hC, hGraph⟩ :=
    exists_backgroundDeturck_roughRemainder_withRunningForceTimeBounds_of_mild_uniform S hκ hκ'
  obtain ⟨Kh, hKh, hHeat⟩ := exists_covariantCurvatureDuhamel_firstJet
    (𝔨 := 𝔤) (E := 𝔤) (V := V) (n := n)
  obtain ⟨C₁, C₂, hC₁, hC₂, hHess⟩ :=
    exists_roughRemainder_covariantHessian_le_of_forceIntegrals (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, C * (1 + 2 * Kh), C₁, C₂, hC, mul_nonneg hC (by positivity), hC₁, hC₂, ?_⟩
  intro T₀ hT₀ hT₁ B hB q hq u₀ hu₀ v hv T U f J hU₀ hU hMild
  obtain ⟨u, W, G, JG, A, D, H, X, hu, hX₀, hXpos, hXle, hXmin, hJets, hW, hW₀,
    hGc, hGi, hJG, hG, hMc, hReg, hFinal⟩ :=
    hGraph hT₀ hT₁ hB hq hu₀ hv T U f J hU₀ hU hMild
  refine ⟨u, W, G, JG, A, D, H, X, hu, hX₀, hXpos, hXle, hXmin, hJets, hW, hW₀,
    hGc, hGi, hJG, hG, hMc, hReg, ?_⟩
  intro t ht x
  obtain ⟨⟨hF0I, hF0⟩, hV, -, -⟩ := hFinal t ht
  have htT₀ : t ≤ T₀ := ht.2.trans T.2.2
  have ht₁ : t ≤ 1 := htT₀.trans hT₁
  have hsT : Ioo 0 t ⊆ Ioc 0 (T : ℝ) := Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2)
  let P := X ⟨t, ht.1.le, ht.2⟩ ^ 2 * t ^ (1 / 2 - κ) +
    X ⟨t, ht.1.le, ht.2⟩ ^ 3 * t ^ (1 - 3 * κ / 2)
  let Hf := curvatureHeatGradientFactor S S.bracket B 0 t
  have hP : 0 ≤ P :=
    add_nonneg (mul_nonneg (pow_nonneg (hXpos _) _) (Real.rpow_nonneg ht.1.le _))
      (mul_nonneg (pow_nonneg (hXpos _) _) (Real.rpow_nonneg ht.1.le _))
  have hHf : 0 ≤ Hf := by
    apply mul_nonneg (Real.exp_nonneg _)
    apply add_nonneg zero_le_one
    apply intervalIntegral.integral_nonneg ht.1.le
    intro s _
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by positivity) (Real.iSup_nonneg fun _ => norm_nonneg _))
  -- order two, same force integrals
  have hBound := hHess S hT₀ hB (T := (T : ℝ)) (t := t) T.2.2 ht.1 ht.2 ht₁ hq hv JG
    hGc hGi hJG hG
    hMc (fun r hr => (hReg r hr).2.1) (fun r hr => (hReg r hr).2.2) hF0I hF0
    (hV 0).2.2 (hV 1).1 (hV 1).2.1
    ((hV 1).2.2 t ⟨ht.1.le, le_rfl⟩).1 ((hV 1).2.2 t ⟨ht.1.le, le_rfl⟩).2 x
  -- orders zero and one: scalar force bounds at the terminal lag
  have hFun (s : ℝ) (hs : s ∈ Ioo 0 t) :
      ‖G s‖ = backgroundDeturckForceSpatialNorm S B (fun r => u r) 0 s := by
    rw [ContinuousMap.norm_eq_iSup_norm, backgroundDeturckForceSpatialNorm, ite_eq_left rfl]
    exact congrArg iSup (funext fun y => congrArg norm (hG s (hsT hs) y))
  have hWF (s : ℝ) (hs : s ∈ Ioo 0 t) :
      Real.sqrt s * ‖G s‖ / Real.sqrt (t - s) =
        (t - s) ^ (-(1 / 2 : ℝ)) * backgroundDeturckForceTimeWeight S B (fun r => u r) 0 s := by
    dsimp only [backgroundDeturckForceTimeWeight]
    rw [hFun s hs, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.rpow_neg (sub_nonneg.mpr hs.2.le), div_eq_mul_inv]
    simp only [Fin.val_zero, Nat.cast_zero, zero_add]
    exact mul_comm _ _
  have hRawI := hF0I.congr_uIoo (by
    rw [uIoo_of_le ht.1.le]
    exact fun s hs => (hFun s hs).symm)
  obtain ⟨hWI, hWbound⟩ := (hV 0).2.2 t ⟨ht.1.le, le_rfl⟩
  have hWeightedI := hWI.congr_uIoo (by
    rw [uIoo_of_le ht.1.le]
    exact fun s hs => (hWF s hs).symm)
  obtain ⟨J, hJ⟩ := hHeat S S.bracket S.bracket_act S.inner_bracket_left hB hq
    ht.1 htT₀ ht₁ G (hGc.mono hsT) hRawI hWeightedI
  have hEq : (fun y => u t y - v t y) = J.1.1 :=
    funext fun y => ((hReg t ht).2.2 y).trans (hJ y).1.symm
  have hRaw : (∫ s in 0..t, ‖G s‖) ≤ C * P :=
    (intervalIntegral.integral_congr_Ioo_of_le ht.1.le fun s hs => hFun s hs).trans_le hF0
  have hWeighted : (∫ s in 0..t, Real.sqrt s * ‖G s‖ / Real.sqrt (t - s)) ≤ C * P :=
    (intervalIntegral.integral_congr_Ioo_of_le ht.1.le fun s hs => hWF s hs).trans_le hWbound
  refine ⟨?_, ?_, ?_⟩
  · rw [show u t x - v t x = J.1.1 x from congrFun hEq x]
    calc
      _ ≤ t ^ (κ / 2) * (Hf * (C * P)) :=
        mul_le_mul_of_nonneg_left ((hJ x).2.2.1.trans (mul_le_mul_of_nonneg_left hRaw hHf))
          (Real.rpow_nonneg ht.1.le _)
      _ ≤ C * (1 + 2 * Kh) * Hf * (t ^ (κ / 2) * P) := by
        have h := mul_nonneg (mul_nonneg (mul_nonneg hC (by positivity : 0 ≤ 2 * Kh)) hHf)
          (mul_nonneg (Real.rpow_nonneg ht.1.le (κ / 2)) hP)
        nlinarith only [h]
      _ = _ := by dsimp only [P]; rw [runningJet_weight_powers ht.1]
  · rw [hEq, ← runningJet_sqrt_weight ht.1, mul_assoc]
    calc
      _ ≤ t ^ (κ / 2) * (Kh * Hf * (C * P + C * P)) :=
        mul_le_mul_of_nonneg_left
          ((hJ x).2.2.2.trans (mul_le_mul_of_nonneg_left (add_le_add hRaw hWeighted)
            (mul_nonneg hKh.le hHf))) (Real.rpow_nonneg ht.1.le _)
      _ ≤ C * (1 + 2 * Kh) * Hf * (t ^ (κ / 2) * P) := by
        have h := mul_nonneg (mul_nonneg hC hHf)
          (mul_nonneg (Real.rpow_nonneg ht.1.le (κ / 2)) hP)
        nlinarith only [h]
      _ = _ := by dsimp only [P]; rw [runningJet_weight_powers ht.1]
  · calc
      _ ≤ t ^ (κ / 2) * (roughRemainderHessianFactor S B C₁ C₂ t * (C * P)) :=
        mul_le_mul_of_nonneg_left hBound (Real.rpow_nonneg ht.1.le _)
      _ = roughRemainderHessianFactor S B C₁ C₂ t * (C * (t ^ (κ / 2) * P)) := by ring
      _ = _ := by dsimp only [P]; rw [runningJet_weight_powers ht.1]

/-- On the same weighted rough trajectory, the value, covariant gradient and
covariant Hessian of the Duhamel remainder share the running norm bound. -/
theorem exists_backgroundDeturck_roughRemainder_runningJetBounds
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ C K C₁ C₂ : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ 0 < C₁ ∧ 0 < C₂ ∧
    ∀ {T₀ : ℝ}, 0 < T₀ → T₀ ≤ 1 →
    ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T₀) B →
    ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
      IsCovHeatKernelCurv S S.bracket T₀ B q →
    ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
    ∀ {v : ℝ → Torus2 → OneFormVal 𝔤}, IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v →
      ∃ T : Ioc (0 : ℝ) T₀,
      ∃ u : ℝ → C(Torus2, OneFormVal 𝔤), ∃ W : ℝ → TestDual (OneFormVal 𝔤),
      ∃ G : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ JG : C(Ioc (0 : ℝ) T, torusC1Submodule (OneFormVal 𝔤)),
      ∃ A : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)),
      ∃ D : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal 𝔤))),
      ∃ H : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal (OneFormVal 𝔤)))),
      ∃ X : C(Icc (0 : ℝ) T, ℝ),
        X ⟨0, le_rfl, T.2.1.le⟩ = 0 ∧ (∀ t, 0 ≤ X t) ∧
        (∀ (t : Icc (0 : ℝ) T) (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
          let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
          ‖(A z, D z, H z)‖ ≤ X t) ∧
        (∀ (t : Icc (0 : ℝ) T) {M : ℝ}, 0 ≤ M →
          (∀ (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
            let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
            ‖(A z, D z, H z)‖ ≤ M) → X t ≤ M) ∧
        (∀ (s : Icc (0 : ℝ) T), 0 < (s : ℝ) → ∀ x,
          A s x = (s : ℝ) ^ (κ / 2) • u s x ∧
          (∀ i j, D s x i j = (s : ℝ) ^ ((1 + κ) / 2) •
            covD S.bracket (B s) j (fun y => u s y i) x) ∧
          ∀ i j k, H s x i j k = (s : ℝ) ^ (1 + κ / 2) •
            covariantHessianOneForm S.bracket (B s) (u s) x i j k) ∧
        IsContNegHolderOn (-κ) (Icc 0 (T : ℝ)) W ∧ W 0 = u₀ ∧
        ContinuousOn G (Ioc 0 (T : ℝ)) ∧ IntervalIntegrable (fun s => ‖G s‖) volume 0 T ∧
        (∀ s : Ioc (0 : ℝ) T, (JG s).1.1 = G s) ∧
        (∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ x, G s x = backgroundDeturckForce S (B s) (u s) x) ∧
        (∀ i : Fin 2, Continuous (fun s : Ioc (0 : ℝ) T =>
          backgroundDeturckForceSpatialNorm S B (fun r => u r) i s)) ∧
        (∀ t ∈ Ioc 0 (T : ℝ), IsRepresentedBy (W t) (u t) ∧
          ContDiff ℝ 2 (u t ∘ torusProj) ∧ ∀ x,
            u t x - v t x = ∫ s in 0..t, ∫ y, q s y t x (G s y)) ∧
        ∀ (t : ℝ) (ht : t ∈ Ioc 0 (T : ℝ)) (x : Torus2),
          t ^ (κ / 2) * ‖u t x - v t x‖ ≤
            K * curvatureHeatGradientFactor S S.bracket B 0 t *
              (X ⟨t, ht.1.le, ht.2⟩ ^ 2 * t ^ ((1 - κ) / 2) +
                X ⟨t, ht.1.le, ht.2⟩ ^ 3 * t ^ (1 - κ)) ∧
          t ^ ((1 + κ) / 2) *
              ‖covariantGradientOneForm S.bracket (B t) (fun y => u t y - v t y) x‖ ≤
            K * curvatureHeatGradientFactor S S.bracket B 0 t *
              (X ⟨t, ht.1.le, ht.2⟩ ^ 2 * t ^ ((1 - κ) / 2) +
                X ⟨t, ht.1.le, ht.2⟩ ^ 3 * t ^ (1 - κ)) ∧
          t ^ (κ / 2) * (t * ‖covariantHessianOneForm S.bracket (B t)
              (fun y => u t y - v t y) x‖) ≤
            roughRemainderHessianFactor S B C₁ C₂ t *
              (C * (X ⟨t, ht.1.le, ht.2⟩ ^ 2 * t ^ ((1 - κ) / 2) +
                X ⟨t, ht.1.le, ht.2⟩ ^ 3 * t ^ (1 - κ))) := by
  obtain ⟨C, K, C₁, C₂, hC, hK, hC₁, hC₂, hMain⟩ :=
    exists_backgroundDeturck_roughRemainder_runningJetBounds_of_mild_uniform S hκ hκ'
  refine ⟨C, K, C₁, C₂, hC, hK, hC₁, hC₂, ?_⟩
  intro T₀ hT₀ hT₁ B hB q hq u₀ hu₀ v hv
  obtain ⟨T, U, f, J, _W, hU₀, hU, hMild, _⟩ :=
    exists_backgroundDeturck_roughMild S hκ hκ' hT₀ hT₁ hB hu₀
  obtain ⟨u, W, G, JG, A, D, H, X, _, h⟩ :=
    hMain hT₀ hT₁ hB hq hu₀ hv T U f J hU₀ hU hMild
  exact ⟨T, u, W, G, JG, A, D, H, X, h⟩

/-! ## Full-slab bounds for the actual restarted curvature propagator -/

section PropagationFirstJet

open scoped ContDiff ENNReal

/-- Half-window curvature loss is bounded by the full-slab loss at the fixed terminal time. -/
private theorem curvatureHeatGradientFactor_halfWindow_le_terminal
    (S : YMHSetting n 𝔤 V) {T₀ T t : ℝ} (hT₀ : 0 < T₀)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T₀) B)
    (hTT₀ : T ≤ T₀) (ht : 0 < t) (htT : t ≤ T) :
    curvatureHeatGradientFactor S S.bracket B (t / 2) t ≤
      curvatureHeatGradientFactor S S.bracket B 0 T := by
  obtain ⟨hPc, -, hFc, -⟩ := background_curvature_runningProfiles S hT₀ hB
  have hsub : Icc 0 T ⊆ Icc 0 T₀ := Icc_subset_Icc_right hTT₀
  have hBt : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 t ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono (prod_mono_left (Icc_subset_Icc_right (htT.trans hTT₀)))
  exact (curvatureHeatGradientFactor_le_initial S S.bracket (half_pos ht).le
      (half_lt_self ht) hBt).1.trans
    (curvatureHeatGradientFactor_le_final_of_continuousOn S S.bracket ht.le htT
      (hPc.mono hsub) (hFc.mono hsub))

omit [FiniteDimensional ℝ 𝔤] in
/-- Index relation: `covDOneForm` fixes the derivative direction `i` and keeps the one-form
index `j`; in `covariantGradientOneForm` the one-form index is outer, direction inner. -/
private theorem covDOneForm_apply_eq_covariantGradientOneForm_apply
    (act : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] 𝔤) (A : Torus2 → OneFormVal 𝔤)
    (ψ : Torus2 → OneFormVal 𝔤) (i j : Fin 2) (x : Torus2) :
    covDOneForm act A i ψ x j = covariantGradientOneForm act A ψ x j i := by
  rfl

omit [FiniteDimensional ℝ 𝔤] in
private theorem norm_covDOneForm_le_norm_covariantGradientOneForm
    (act : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] 𝔤) (A : Torus2 → OneFormVal 𝔤)
    (ψ : Torus2 → OneFormVal 𝔤) (i : Fin 2) (x : Torus2) :
    ‖covDOneForm act A i ψ x‖ ≤ ‖covariantGradientOneForm act A ψ x‖ := by
  have h (j : Fin 2) :
      ‖covDOneForm act A i ψ x j‖ ≤ ‖covariantGradientOneForm act A ψ x j‖ := by
    rw [covDOneForm_apply_eq_covariantGradientOneForm_apply]
    exact PiLp.norm_apply_le _ i
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2

private theorem ofReal_min_mul_enorm_le {E : Type*} [NormedAddCommGroup E]
    {w M : ℝ} (hw : 0 ≤ w) (e : E) (h : w * ‖e‖ ≤ M) :
    ENNReal.ofReal (min w 1) * ‖e‖ₑ ≤ ENNReal.ofReal M := by
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (le_min hw zero_le_one)]
  exact ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans h)

/-- The weighted first-order Hölder norm of a path with a value bound `A` and a weighted
gradient bound `M` is finite and bounded by `max A (M + M)`. -/
private theorem covHolderNormOf_covDOneForm_toReal_le
    (S : YMHSetting n 𝔤 V) {κ T A M : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {v : ℝ → Torus2 → OneFormVal 𝔤} (hA₀ : 0 ≤ A) (hM₀ : 0 ≤ M)
    (hval : ∀ t ∈ Ioc 0 T, ∀ x : Torus2, t ^ (κ / 2) * ‖v t x‖ ≤ A)
    (hG : ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((1 + κ) / 2) * ‖covariantGradientOneForm S.bracket (B t) (v t) x‖ ≤ M) :
    covHolderNormOf (fun r i => covDOneForm S.bracket (B r) i) (-κ) T v ≠ ⊤ ∧
      (covHolderNormOf (fun r i => covDOneForm S.bracket (B r) i) (-κ) T v).toReal ≤
        max A (M + M) := by
  have h1 : (⨆ s ∈ Ioc (0 : ℝ) T, ENNReal.ofReal (min (s ^ (-(-κ) / 2)) 1) *
        ⨆ x : Torus2, ‖v s x‖ₑ) ≤ ENNReal.ofReal A := by
    refine iSup₂_le fun s hs => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun x => ofReal_min_mul_enorm_le (Real.rpow_nonneg hs.1.le _) _ ?_
    rw [neg_neg]
    exact hval s hs x
  have h2 : (⨆ s ∈ Ioc (0 : ℝ) T, ENNReal.ofReal (min (s ^ ((-(-κ) + 1) / 2)) 1) *
        ∑ i : Fin 2, ⨆ x : Torus2,
          ‖(fun r i => covDOneForm S.bracket (B r) i) s i (v s) x‖ₑ) ≤
      ENNReal.ofReal M + ENNReal.ofReal M := by
    refine iSup₂_le fun s hs => ?_
    rw [Fin.sum_univ_two, mul_add]
    refine add_le_add ?_ ?_ <;>
    · rw [ENNReal.mul_iSup]
      refine iSup_le fun x => ofReal_min_mul_enorm_le (Real.rpow_nonneg hs.1.le _) _ ?_
      refine le_trans ?_ (hG s hs x)
      rw [neg_neg, add_comm 1 κ]
      exact mul_le_mul_of_nonneg_left
        (norm_covDOneForm_le_norm_covariantGradientOneForm _ _ _ _ _)
        (Real.rpow_nonneg hs.1.le _)
  have hle : covHolderNormOf (fun r i => covDOneForm S.bracket (B r) i) (-κ) T v ≤
      max (ENNReal.ofReal A) (ENNReal.ofReal M + ENNReal.ofReal M) :=
    max_le_max h1 h2
  have hne : max (ENNReal.ofReal A) (ENNReal.ofReal M + ENNReal.ofReal M) ≠ ⊤ :=
    (max_lt ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)).ne
  refine ⟨ne_top_of_le_ne_top hne hle, ?_⟩
  calc (covHolderNormOf (fun r i => covDOneForm S.bracket (B r) i) (-κ) T v).toReal
      ≤ (max (ENNReal.ofReal A) (ENNReal.ofReal M + ENNReal.ofReal M)).toReal :=
        ENNReal.toReal_mono hne hle
    _ = max A (M + M) := by
        rw [ENNReal.toReal_max ENNReal.ofReal_ne_top
            (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩),
          ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hA₀, ENNReal.toReal_ofReal hM₀]

/-- Finiteness of the weighted first jet of the actual curvature heat propagation
on a smooth closed slab. -/
theorem covHolderNormOf_covDOneForm_ne_top_of_isCovHeatPropagationCurv
    (S : YMHSetting n 𝔤 V) {κ T : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {u₀ : TestDual (OneFormVal 𝔤)} {v : ℝ → Torus2 → OneFormVal 𝔤}
    (hv : IsCovHeatPropagationCurv S S.bracket κ T B u₀ v) :
    covHolderNormOf (fun r i => covDOneForm S.bracket (B r) i) (-κ) T v ≠ ⊤ := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_weighted_covariantGradient_isCovHeatPropagationCurv_le (n := n) (𝔤 := 𝔤) (V := V)
  have hB' : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun s hs => hB.2 s (interior_mono Ioc_subset_Icc_self hs)⟩
  obtain ⟨q, hq⟩ := (existsUnique_isCovHeatKernelCurv S hT hB').1
  obtain ⟨A, hA₀, hval, hgrad⟩ := hbound S hB' hq hv
  set F₀ := curvatureHeatGradientFactor S S.bracket B 0 T with hF₀
  set M : ℝ := C * (2 : ℝ) ^ (κ / 2) * F₀ * A with hM
  have hG : ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((1 + κ) / 2) * ‖covariantGradientOneForm S.bracket (B t) (v t) x‖ ≤ M := by
    intro t ht x
    calc _ ≤ C * (2 : ℝ) ^ (κ / 2) *
            curvatureHeatGradientFactor S S.bracket B (t / 2) t * A :=
          hgrad t ht (ht.2.trans hT₁) x
      _ ≤ C * (2 : ℝ) ^ (κ / 2) * F₀ * A := by
          have := curvatureHeatGradientFactor_halfWindow_le_terminal S hT hB le_rfl ht.1 ht.2
          have hc : 0 ≤ C * (2 : ℝ) ^ (κ / 2) := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hc) hA₀
  have hF₀nn : 0 ≤ F₀ := by
    have h : 0 ≤ weightedCurvatureGradient01L1 S S.bracket B 0 T := by
      apply intervalIntegral.integral_nonneg hT.le
      intro r _
      exact mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (by positivity) (Real.iSup_nonneg fun _ => norm_nonneg _))
    exact mul_nonneg (Real.exp_nonneg _) (add_nonneg zero_le_one h)
  have hM₀ : 0 ≤ M := mul_nonneg (mul_nonneg (by positivity) hF₀nn) hA₀
  exact (covHolderNormOf_covDOneForm_toReal_le S hA₀ hM₀ hval hG).1

/-- Weighted Hessian of the actual curvature heat propagation on a smooth closed slab,
with the full-slab Hessian loss and the first-order covariant Hölder norm. -/
theorem exists_weighted_covariantHessian_le_fullSlab_of_isCovHeatPropagationCurv :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ}
      {B : ℝ → Torus2 → OneFormVal 𝔤}, 0 ≤ κ → 0 < T → T ≤ 1 →
      IsYMFlowOn S (Icc 0 T) B →
      ∀ {u₀ : TestDual (OneFormVal 𝔤)} {v : ℝ → Torus2 → OneFormVal 𝔤},
        IsCovHeatPropagationCurv S S.bracket κ T B u₀ v →
      ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
        t ^ (1 + κ / 2) * ‖covariantHessianOneForm S.bracket (B t) (v t) x‖ ≤
          C * (2 : ℝ) ^ (κ / 2) * curvatureHeatHessianFactor S S.bracket B 0 T *
            (covHolderNormOf (fun r i => covDOneForm S.bracket (B r) i) (-κ) T v).toReal := by
  obtain ⟨C, hC, hH⟩ :=
    exists_weighted_covariantHessian_isCovHeatPropagationCurv_le (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S κ T B hκ hT hT₁ hB u₀ v hv t ht x
  have hB' : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun s hs => hB.2 s (interior_mono Ioc_subset_Icc_self hs)⟩
  obtain ⟨q, hq⟩ := (existsUnique_isCovHeatKernelCurv S hT hB').1
  have hfin := covHolderNormOf_covDOneForm_ne_top_of_isCovHeatPropagationCurv S hT hT₁ hB hv
  have hB₃ : ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 T ×ˢ univ) := hB.1.of_le (by simp)
  have hF : curvatureHeatHessianFactor S S.bracket B (t / 2) t ≤
      curvatureHeatHessianFactor S S.bracket B 0 T :=
    (curvatureHeatHessianFactor_le_initial S S.bracket (half_pos ht.1).le (half_lt_self ht.1)
        (hB₃.mono (prod_mono_left (Icc_subset_Icc_right ht.2)))).trans
      (curvatureHeatHessianFactor_le_final S S.bracket ht.1.le ht.2 hT hB₃)
  refine (hH S hκ hB' hq hv hfin ht (ht.2.trans hT₁) x).trans ?_
  have hc : 0 ≤ C * (2 : ℝ) ^ (κ / 2) := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF hc) ENNReal.toReal_nonneg

/-- Joint weighted order-zero, one and two bounds for the actual restarted curvature
propagation, with one amplitude `A` coming from `hv` and full-slab losses. -/
theorem exists_weighted_jetBounds_fullSlab_of_isCovHeatPropagationCurv :
    ∃ CG CH : ℝ, 0 < CG ∧ 0 < CH ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ}
      {B : ℝ → Torus2 → OneFormVal 𝔤}, 0 ≤ κ → 0 < T → T ≤ 1 →
      IsYMFlowOn S (Icc 0 T) B →
      ∀ {u₀ : TestDual (OneFormVal 𝔤)} {v : ℝ → Torus2 → OneFormVal 𝔤},
        IsCovHeatPropagationCurv S S.bracket κ T B u₀ v →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
        t ^ (κ / 2) * ‖v t x‖ ≤ A ∧
        t ^ ((1 + κ) / 2) * ‖covariantGradientOneForm S.bracket (B t) (v t) x‖ ≤
          CG * (2 : ℝ) ^ (κ / 2) * curvatureHeatGradientFactor S S.bracket B 0 T * A ∧
        t ^ (1 + κ / 2) * ‖covariantHessianOneForm S.bracket (B t) (v t) x‖ ≤
          CH * (2 : ℝ) ^ (κ / 2) * curvatureHeatHessianFactor S S.bracket B 0 T *
            (A * max 1 (2 * CG * (2 : ℝ) ^ (κ / 2) *
              curvatureHeatGradientFactor S S.bracket B 0 T)) := by
  obtain ⟨CG, hCG, hG⟩ :=
    exists_weighted_covariantGradient_isCovHeatPropagationCurv_le (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨CH, hCH, hH⟩ :=
    exists_weighted_covariantHessian_le_fullSlab_of_isCovHeatPropagationCurv
      (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨CG, CH, hCG, hCH, ?_⟩
  intro S κ T B hκ hT hT₁ hB u₀ v hv
  have hB' : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun s hs => hB.2 s (interior_mono Ioc_subset_Icc_self hs)⟩
  obtain ⟨q, hq⟩ := (existsUnique_isCovHeatKernelCurv S hT hB').1
  obtain ⟨A, hA₀, hval, hgrad⟩ := hG S hB' hq hv
  set F₀ := curvatureHeatGradientFactor S S.bracket B 0 T with hF₀
  have hGfull : ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((1 + κ) / 2) * ‖covariantGradientOneForm S.bracket (B t) (v t) x‖ ≤
        CG * (2 : ℝ) ^ (κ / 2) * F₀ * A := fun t ht x =>
    (hgrad t ht (ht.2.trans hT₁) x).trans <| by
      have := curvatureHeatGradientFactor_halfWindow_le_terminal S hT hB le_rfl ht.1 ht.2
      have hc : 0 ≤ CG * (2 : ℝ) ^ (κ / 2) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hc) hA₀
  have hF₀nn : 0 ≤ F₀ := by
    have h : 0 ≤ weightedCurvatureGradient01L1 S S.bracket B 0 T := by
      apply intervalIntegral.integral_nonneg hT.le
      intro r _
      exact mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (by positivity) (Real.iSup_nonneg fun _ => norm_nonneg _))
    exact mul_nonneg (Real.exp_nonneg _) (add_nonneg zero_le_one h)
  have hM₀ : 0 ≤ CG * (2 : ℝ) ^ (κ / 2) * F₀ * A :=
    mul_nonneg (mul_nonneg (by positivity) hF₀nn) hA₀
  obtain ⟨-, hK⟩ := covHolderNormOf_covDOneForm_toReal_le S hA₀ hM₀ hval hGfull
  have hKA : (covHolderNormOf (fun r i => covDOneForm S.bracket (B r) i) (-κ) T v).toReal ≤
      A * max 1 (2 * CG * (2 : ℝ) ^ (κ / 2) * F₀) := by
    refine hK.trans (max_le ?_ ?_)
    · exact le_mul_of_one_le_right hA₀ (le_max_left _ _)
    · calc _ = A * (2 * CG * (2 : ℝ) ^ (κ / 2) * F₀) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hA₀
  refine ⟨A, hA₀, fun t ht x => ⟨hval t ht x, hGfull t ht x, ?_⟩⟩
  refine (hH S hκ hT hT₁ hB hv t ht x).trans ?_
  have hHnn : 0 ≤ curvatureHeatHessianFactor S S.bracket B 0 T := by
    have hg : 0 ≤ weightedCurvatureGradient01L1 S S.bracket B 0 T ^ 2 := sq_nonneg _
    have hh : 0 ≤ weightedCurvatureHessian01L1 S S.bracket B 0 T := by
      apply intervalIntegral.integral_nonneg hT.le
      intro r hr
      exact mul_nonneg (sub_nonneg.2 hr.1)
        (mul_nonneg (by positivity) (Real.iSup_nonneg fun _ => norm_nonneg _))
    exact mul_nonneg (Real.exp_nonneg _)
      (add_nonneg zero_le_one (add_nonneg hg hh))
  have hc : 0 ≤ CH * (2 : ℝ) ^ (κ / 2) * curvatureHeatHessianFactor S S.bracket B 0 T :=
    mul_nonneg (by positivity) hHnn
  exact mul_le_mul_of_nonneg_left hKA hc

end PropagationFirstJet

end YangMillsGlobal

end
