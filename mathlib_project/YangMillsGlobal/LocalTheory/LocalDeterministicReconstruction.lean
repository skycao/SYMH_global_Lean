/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.IsDeterministicBackground
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.LocalTheory.LocalMap

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import YangMillsGlobal.Deterministic.ConnectionCorrection
import YangMillsGlobal.Deterministic.ConnectionCorrectionJets
import YangMillsGlobal.Deterministic.SystemEstimates
import YangMillsGlobal.Deterministic.SystemNormTransfer
import YangMillsGlobal.Deterministic.WeightedBackground
import YangMillsGlobal.Heat.CovHeatPropagationLinear
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.FixedPoint
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.RoughVariationOfConstants

/-! # Reconstruction of the deterministic local-map blocks -/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal TensorProduct

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem deterministic_forces_continuousOn (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V} {H₀ : TestDual V}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hSol : IsDeterministicSystemSol S T B C H H₀) :
    ContinuousOn (fun z : ℝ × Torus2 => deterministicConnectionForce S
      (B z.1) (C z.1) (H z.1) z.2) (Ioc 0 T ×ˢ univ) ∧
    ContinuousOn (fun z : ℝ × Torus2 => deterministicHiggsForce S
      (B z.1) (C z.1) (H z.1) z.2) (Ioc 0 T ×ˢ univ) := by
  let lift (z : ℝ × (Fin 2 → ℝ)) :=
    (deterministicConnectionForce S (B z.1) (C z.1) (H z.1) (torusProj z.2),
      deterministicHiggsForce S (B z.1) (C z.1) (H z.1) (torusProj z.2))
  suffices h : ContDiffOn ℝ ∞ lift (Ioc 0 T ×ˢ univ) from
    ⟨continuousOn_torus_slab_of_lift h.continuousOn.fst,
      continuousOn_torus_slab_of_lift h.continuousOn.snd⟩
  apply contDiffOn_of_locally_contDiffOn
  intro z hz
  let a := z.1 / 2
  have ha : a < z.1 := half_lt_self hz.1.1
  have haT := ha.trans_le hz.1.2
  have hSub : Icc a T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (fun _ ht => ⟨(half_pos hz.1.1).trans_le ht.1, ht.2⟩) Subset.rfl
  refine ⟨Ioi a ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨ha, mem_univ _⟩, ?_⟩
  refine ContDiffOn.mono (s := Icc a T ×ˢ univ) ?_
    (fun _ ht => ⟨⟨ht.2.1.le, ht.1.1.2⟩, ht.1.2⟩)
  have hBs := hB.1.mono hSub
  have hCs := hSol.2.1.1.mono hSub
  have hHs := hSol.2.2.1.1.mono hSub
  have hCj (j : Fin 2) : ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin 2 → ℝ) => C z.1 (torusProj z.2) j) (Icc a T ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hCs
  have hD (j i : Fin 2) := contDiffOn_covD_torusLift S.bracket haT
    (m := (⊤ : ℕ∞)) (u := fun t x => C t x i) hBs (by simpa using hCj i) j
  have hbr {f g : ℝ × (Fin 2 → ℝ) → 𝔤}
      (hf : ContDiffOn ℝ ∞ f (Icc a T ×ˢ univ))
      (hg : ContDiffOn ℝ ∞ g (Icc a T ×ˢ univ)) :
      ContDiffOn ℝ ∞ (fun z => S.bracket (f z) (g z)) (Icc a T ×ˢ univ) :=
    (S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn hf).clm_apply hg
  have hSelf : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      backgroundDeturckForce S (B z.1) (C z.1) (torusProj z.2)) (Icc a T ×ˢ univ) := by
    apply contDiffOn_piLp'
    intro i
    exact ContDiffOn.sum (s := Finset.univ) fun j _ =>
      (((hbr (hCj j) (hD j i)).const_smul (2 : ℝ)).sub (hbr (hCj j) (hD i j))).add
        (hbr (hCj j) (hbr (hCj j) (hCj i)))
  have hCurrent : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      deterministicHiggsCurrent S (B z.1 + C z.1) (H z.1) (torusProj z.2))
      (Icc a T ×ˢ univ) := by
    apply contDiffOn_piLp'
    intro i
    have hDH := contDiffOn_covD_torusLift (higgsAct S) haT (m := (⊤ : ℕ∞))
      (B := B + C) (hBs.add hCs) (u := H) (by simpa using hHs) i
    let bilinear := ((TensorProduct.mk ℝ V V).compr₂ (bil S)).toContinuousBilinearMap
    exact (bilinear.contDiff.comp_contDiffOn hHs).clm_apply hDH
  have hρ (j : Fin 2) : ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin 2 → ℝ) => S.ρStar (C z.1 (torusProj z.2) j)) (Icc a T ×ˢ univ) :=
    S.ρStar.toContinuousLinearMap.contDiff.comp_contDiffOn (hCj j)
  have hDH (j : Fin 2) := contDiffOn_covD_torusLift (higgsAct S) haT
    (m := (⊤ : ℕ∞)) hBs (u := H) (by simpa using hHs) j
  have hCube : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      higgsCube (H z.1 (torusProj z.2))) (Icc a T ×ˢ univ) := by
    simpa only [higgsCube, real_inner_self_eq_norm_sq] using (hHs.inner ℝ hHs).fun_smul hHs
  have hForce : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      deterministicHiggsForce S (B z.1) (C z.1) (H z.1) (torusProj z.2))
      (Icc a T ×ˢ univ) := by
    unfold deterministicHiggsForce
    exact ((ContDiffOn.sum (s := Finset.univ)
      (fun j _ => ((hρ j).clm_apply (hDH j)).const_smul (2 : ℝ))).add
      (ContDiffOn.sum (s := Finset.univ)
        (fun j _ => (hρ j).clm_apply ((hρ j).clm_apply hHs)))).sub hCube
  exact (hSelf.add hCurrent).prodMk hForce

private theorem forceJet_le_of_finite_norm {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T a : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hNorm : deterministicContinuityNorm act B T a u ≠ ⊤)
    (j : Fin 3) {s : ℝ} (hs : s ∈ Ioc 0 T) (x : Torus2) :
    deterministicForceJetSize act (B s) (u s) x j ≤
      (deterministicContinuityNorm act B T a u).toReal * s ^ (-((j : ℕ) + a) / 2) := by
  let jet (i : Fin 3) (r : ℝ) (y : Torus2) := ENNReal.ofReal
    (r ^ (((i : ℕ) + a) / 2) * deterministicForceJetSize act (B r) (u r) y i)
  have hCmp := (deterministicContinuityNorm_compare_pointwise_jets (a := a) act hT hB hu).1
  have hPoint : jet j s x ≤ deterministicContinuityNorm act B T a u :=
    (le_iSup_of_le j (le_iSup_of_le s (le_iSup_of_le hs (le_iSup (jet j s) x)))).trans hCmp
  have hReal := (ENNReal.ofReal_le_iff_le_toReal hNorm).mp hPoint
  change s ^ (((j : ℕ) + a) / 2) * deterministicForceJetSize act (B s) (u s) x j ≤ _ at hReal
  rw [neg_div, Real.rpow_neg hs.1.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hs.1 _)).mpr (by rwa [mul_comm])

omit [FiniteDimensional ℝ 𝔤] in
private theorem forceJet_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤) (f : Torus2 → E) (x : Torus2) :
    deterministicForceJetSize act A f x 0 = ‖f x‖ := by
  simp [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord]

omit [FiniteDimensional ℝ 𝔤] in
private theorem forceJet_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤) (f : Torus2 → E) (x : Torus2)
    (j : ℕ) : 0 ≤ deterministicForceJetSize act A f x j := by
  apply List.sum_nonneg
  rintro _ hy
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
  exact norm_nonneg _

private theorem exists_deterministic_force_majorant (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 4) (hT₁ : T ≤ 1)
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V} {H₀ : TestDual V}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hSol : IsDeterministicSystemSol S T B C H H₀)
    (hC : deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤)
    (hH : deterministicContinuityNorm (higgsAct S) B T κ H < ⊤) :
    ∃ g : ℝ → ℝ, IntervalIntegrable g volume 0 T ∧
      ∀ s ∈ Ioc 0 T, ∀ x : Torus2, ‖deterministicConnectionForce S (B s) (C s) (H s) x‖ ≤ g s ∧
        ‖deterministicHiggsForce S (B s) (C s) (H s) x‖ ≤ g s := by
  let M := (deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C).toReal
  let P := (deterministicContinuityNorm (higgsAct S) B T κ H).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hP : 0 ≤ P := ENNReal.toReal_nonneg
  obtain ⟨K, hK, hForce⟩ := exists_deterministicForces_jetSize_le S
  let e : ℝ := -(1 / 2 + κ)
  let D := M ^ 2 + M ^ 3 + P ^ 2 + M * P ^ 2 + (M * P + M ^ 2 * P + P ^ 3)
  refine ⟨fun s => (K * D) * s ^ e,
    (intervalIntegral.intervalIntegrable_rpow' (show -1 < e by dsimp [e]; linarith)).const_mul _,
    fun s hs x => ?_⟩
  let b := deterministicForceJetSize (oneFormAct S.bracket) (B s) (C s) x
  let h := deterministicForceJetSize (higgsAct S) (B s) (H s) x
  have hb₀ : b 0 ≤ M := by
    simpa [b, M] using forceJet_le_of_finite_norm (oneFormAct S.bracket)
      hSol.1 hB.1 hSol.2.1.1 hC.ne 0 hs x
  have hb₁ : b 1 ≤ M * s ^ (-(1 / 2 : ℝ)) := by
    simpa [b, M, neg_div] using forceJet_le_of_finite_norm (oneFormAct S.bracket)
      hSol.1 hB.1 hSol.2.1.1 hC.ne 1 hs x
  have hh₀ : h 0 ≤ P * s ^ (-κ / 2) := by
    simpa [h, P] using forceJet_le_of_finite_norm (higgsAct S)
      hSol.1 hB.1 hSol.2.2.1.1 hH.ne 0 hs x
  have hh₁ : h 1 ≤ P * s ^ (-(1 + κ) / 2) := by
    simpa [h, P] using forceJet_le_of_finite_norm (higgsAct S)
      hSol.1 hB.1 hSol.2.2.1.1 hH.ne 1 hs x
  have hb₀' : 0 ≤ b 0 := forceJet_nonneg (oneFormAct S.bracket) (B s) (C s) x 0
  have hb₁' : 0 ≤ b 1 := forceJet_nonneg (oneFormAct S.bracket) (B s) (C s) x 1
  have hh₀' : 0 ≤ h 0 := forceJet_nonneg (higgsAct S) (B s) (H s) x 0
  have hh₁' : 0 ≤ h 1 := forceJet_nonneg (higgsAct S) (B s) (H s) x 1
  have hPwr (d : ℝ) (hd : e ≤ d) : s ^ d ≤ s ^ e :=
    Real.rpow_le_rpow_of_exponent_ge hs.1 (hs.2.trans hT₁) hd
  have hOne : 1 ≤ s ^ e := by
    simpa only [Real.rpow_zero] using hPwr 0 (by dsimp [e]; linarith)
  have h2 : (s ^ (-κ / 2)) ^ 2 = s ^ (-κ) := by
    rw [← Real.rpow_mul_natCast hs.1.le]
    congr 1
    push_cast
    ring
  have h3 : (s ^ (-κ / 2)) ^ 3 = s ^ (-(3 * κ) / 2) := by
    rw [← Real.rpow_mul_natCast hs.1.le]
    congr 1
    push_cast
    ring
  have hc₀₁ : b 0 * b 1 ≤ M ^ 2 * s ^ e := calc
    _ ≤ M * (M * s ^ (-(1 / 2 : ℝ))) := mul_le_mul hb₀ hb₁ hb₁' hM
    _ = M ^ 2 * s ^ (-(1 / 2 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hPwr _ (by dsimp [e]; linarith)) (sq_nonneg _)
  have hc₃ : b 0 ^ 3 ≤ M ^ 3 * s ^ e :=
    (pow_le_pow_left₀ hb₀' hb₀ 3).trans (le_mul_of_one_le_right (by positivity) hOne)
  have hh₀₁ : h 0 * h 1 ≤ P ^ 2 * s ^ e := calc
    _ ≤ (P * s ^ (-κ / 2)) * (P * s ^ (-(1 + κ) / 2)) :=
      mul_le_mul hh₀ hh₁ hh₁' (mul_nonneg hP (Real.rpow_nonneg hs.1.le _))
    _ = P ^ 2 * (s ^ (-κ / 2) * s ^ (-(1 + κ) / 2)) := by ring
    _ = _ := by rw [← Real.rpow_add hs.1]; congr 2; dsimp [e]; ring
  have hch₂ : b 0 * h 0 ^ 2 ≤ M * P ^ 2 * s ^ e := calc
    _ ≤ M * (P * s ^ (-κ / 2)) ^ 2 :=
      mul_le_mul hb₀ (pow_le_pow_left₀ hh₀' hh₀ 2) (sq_nonneg _) hM
    _ = M * P ^ 2 * s ^ (-κ) := by rw [mul_pow, h2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hPwr _ (by dsimp [e]; linarith)) (by positivity)
  have hch₁ : b 0 * h 1 ≤ M * P * s ^ e := calc
    _ ≤ M * (P * s ^ (-(1 + κ) / 2)) :=
      mul_le_mul hb₀ hh₁ hh₁' hM
    _ = M * P * s ^ (-(1 + κ) / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hPwr _ (by dsimp [e]; linarith)) (by positivity)
  have hc₂h : b 0 ^ 2 * h 0 ≤ M ^ 2 * P * s ^ e := calc
    _ ≤ M ^ 2 * (P * s ^ (-κ / 2)) :=
      mul_le_mul (pow_le_pow_left₀ hb₀' hb₀ 2) hh₀ hh₀' (sq_nonneg _)
    _ = M ^ 2 * P * s ^ (-κ / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hPwr _ (by dsimp [e]; linarith)) (by positivity)
  have hh₃ : h 0 ^ 3 ≤ P ^ 3 * s ^ e := calc
    _ ≤ (P * s ^ (-κ / 2)) ^ 3 := pow_le_pow_left₀ hh₀' hh₀ 3
    _ = P ^ 3 * s ^ (-(3 * κ) / 2) := by rw [mul_pow, h3]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hPwr _ (by dsimp [e]; linarith)) (by positivity)
  obtain ⟨hConn, _, hHiggs, _⟩ := hForce
    ((contDiff_torusLift_slice hB.1 hs).of_le (by simp))
    ((contDiff_torusLift_slice hSol.2.1.1 hs).of_le (by simp))
    ((contDiff_torusLift_slice hSol.2.2.1.1 hs).of_le (by simp)) x
  change deterministicForceJetSize (oneFormAct S.bracket) (B s)
    (deterministicConnectionForce S (B s) (C s) (H s)) x 0 ≤ _ at hConn
  change deterministicForceJetSize (higgsAct S) (B s)
    (deterministicHiggsForce S (B s) (C s) (H s)) x 0 ≤ _ at hHiggs
  rw [forceJet_zero] at hConn hHiggs
  constructor
  · refine hConn.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add hc₀₁ hc₃) hh₀₁) hch₂) hK.le |>.trans ?_)
    calc
      _ = K * ((M ^ 2 + M ^ 3 + P ^ 2 + M * P ^ 2) * s ^ e) := by ring
      _ ≤ K * (D * s ^ e) := by
        apply mul_le_mul_of_nonneg_left _ hK.le
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
          (Real.rpow_nonneg hs.1.le _)
      _ = _ := by ring
  · refine hHiggs.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hch₁ hc₂h) hh₃) hK.le |>.trans ?_)
    calc
      _ = K * ((M * P + M ^ 2 * P + P ^ 3) * s ^ e) := by ring
      _ ≤ K * (D * s ^ e) := by
        apply mul_le_mul_of_nonneg_left _ hK.le
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
          (Real.rpow_nonneg hs.1.le _)
      _ = _ := by ring

private theorem deterministic_higgs_remainder (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 4) (hT : 0 < T) (hT₁ : T ≤ 1)
    {A₀ : TestDual (OneFormVal 𝔤)} {H₀ : TestDual V}
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {H v : ℝ → Torus2 → V}
    (hBackground : IsDeterministicBackground S (2 * κ) T A₀ B)
    (hSol : IsDeterministicSystemSol S T B C H H₀)
    (hNC : deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤)
    (hNH : deterministicContinuityNorm (higgsAct S) B T κ H < ⊤)
    (hv : IsCovHeatPropagation (higgsAct S) (2 * κ) T B H₀ v) :
    IsClassicalSolOn (fun s f y => covLap (higgsAct S) (B s) f y +
      deterministicHiggsForce S (B s) (C s) (H s) y) (Ioc 0 T) (H - v) ∧
      HasUniformZeroInitialTrace T (H - v) := by
  have hFlow := hBackground.1.2.1
  obtain ⟨_, _, hH, _, _⟩ := (isDeterministicSystemSol_iff_isExpanded S hFlow).mp hSol
  constructor
  · refine ⟨hH.1.sub hv.1.1, fun s hs y => ?_⟩
    have hs' := interior_subset hs
    have hLap := covLap_sub_of_contDiff (higgsAct S)
      ((contDiff_torusLift_slice hFlow.1 hs').of_le (by simp))
      ((contDiff_torusLift_slice hH.1 hs').of_le (by simp))
      ((contDiff_torusLift_slice hv.1.1 hs').of_le (by simp))
    refine ((hH.2 s hs y).sub (hv.1.2 s hs y)).congr_deriv ?_
    let F := deterministicHiggsForce S (B s) (C s) (H s)
    change covLap (higgsAct S) (B s) (H s) y + F y - covLap (higgsAct S) (B s) (v s) y =
      covLap (higgsAct S) (B s) (H s - v s) y + F y
    rw [hLap, Pi.sub_apply]
    abel
  · have hκ₂ : 0 < 2 * κ := by linarith
    have hZero : IsCovHeatPropagation (higgsAct S) (2 * κ) T B (H₀ - H₀) 0 := by
      rw [sub_self]
      exact isCovHeatPropagation_zero (higgsAct S) hκ₂ B
    have hN := (deterministicContinuityNorm_mono_weight (higgsAct S) B hT₁
      (by linarith : κ ≤ 2 * κ) H).trans_lt hNH
    have hTrace := deterministicHiggs_affineRemainder_hasUniformZeroInitialTrace S hκ₂
      (by linarith : 2 * κ < 1 / 2) hT hT₁ hBackground hSol hv hZero hNC hN
    change HasUniformZeroInitialTrace T (H - v - 0) at hTrace
    rwa [sub_zero] at hTrace

/-- Internal (L7896–7914). At every positive time the deterministic blocks of the local map sum
over the admissible dyadic scales to the §5 pair. -/
theorem hasSum_localDetY_deterministicBlocks (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {H₀ : TestDual V}
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {H v : ℝ → Torus2 → V}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {χ : ℝ → ℝ} :
    0 < κ → κ < 1 / 4 → 0 < T → T ≤ 1 / 128 → χ ∈ dyadicCutoffClass →
    IsInitialClassFlow S κ T A₀ B →
    IsDeterministicBackground S (2 * κ) T A₀ B →
    IsCovHeatKernelCurv S S.bracket T B q → IsCovHeatKernel (higgsAct S) T B p →
    IsDeterministicSystemSol S T B C H H₀ →
    deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ →
    deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ →
    IsCovHeatPropagation (higgsAct S) (2 * κ) T B H₀ v →
    ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      HasSum (fun j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} =>
        localDetY (deterministicConnBlocks S B q χ C H)
          (deterministicHiggsBlocks S B p χ C H v) j t x)
        (yInl (C t x) + yInr (H t x)) := by
  intro hκ hκ' hT hShort hχ hInitial hBackground hq hp hSol hNC hNH hv t ht x
  have hT₁ : T ≤ 1 := hShort.trans (by norm_num)
  have hFlow := hInitial.1.2.1
  let G (s : ℝ) := deterministicConnectionForce S (B s) (C s) (H s)
  let F (s : ℝ) := deterministicHiggsForce S (B s) (C s) (H s)
  obtain ⟨hGc, hFc⟩ := deterministic_forces_continuousOn S hFlow hSol
  obtain ⟨g, hg, hForce⟩ := exists_deterministic_force_majorant S hκ hκ' hT₁ hFlow hSol hNC hNH
  have hC := hSol.2.1
  have hH := hSol.2.2.1
  have hTraceC := hSol.2.2.2.1
  have hCeq : IsClassicalSolOn (fun s f y => covLapCurv S S.bracket (B s) f y + G s y)
      (Ioc 0 T) C := ⟨hC.1, hC.2⟩
  obtain ⟨hVeq, hTraceV⟩ := deterministic_higgs_remainder S hκ hκ' hT hT₁
    hBackground hSol hNC hNH hv
  obtain ⟨hGi, hCval⟩ := curved_duhamel_of_uniformZeroInitialTrace S hInitial
    (by linarith) hq (F := G) hGc hCeq hTraceC hg (fun s hs y => (hForce s hs y).1) ht x
  obtain ⟨hFi, hVval⟩ := scalar_duhamel_of_uniformZeroInitialTrace S (higgsAct S)
    S.inner_rhoStar_left hFlow hp (F := F) hFc hVeq hTraceV hg
    (fun s hs y => (hForce s hs y).2) ht x
  have hConn := hasSum_dyadicDuhamel_ge_lowDyadicScale q hχ hT hShort ht hGi
  rw [← hCval] at hConn
  have hHiggs := hasSum_dyadicDuhamel_ge_lowDyadicScale p hχ hT hShort ht hFi
  rw [← hVval] at hHiggs
  have hχSum : HasSum (fun j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} =>
      dyadicCutoffN χ ((2 : ℝ) ^ (j : ℕ)) t) 1 :=
    hasSum_subtype_iff_indicator.mpr
      (hasSum_indicator_chi_sq_ge_lowScale hχ.2.2.1 hχ.2.2.2 hT hShort
        (isGreatest_lowDyadicScale hT hShort) ht)
  have hHsum := (hχSum.smul_const (v t x)).add hHiggs
  have hTotal : v t x + (H - v) t x = H t x := by
    change v t x + (H t x - v t x) = H t x
    abel
  rw [one_smul, hTotal] at hHsum
  have hHblock (j : ℕ) : deterministicHiggsBlocks S B p χ C H v j t x =
      dyadicCutoffN χ ((2 : ℝ) ^ j) t • v t x + dyadicDuhamel p χ ((2 : ℝ) ^ j) F t x := by
    unfold deterministicHiggsBlocks
    congr 1
    apply dyadicDuhamel_congr_Ioo
    intro s hs
    have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
    funext y
    have h := deterministicHiggsOperator_sub_higgsCube_eq S
      ((contDiff_torusLift_slice hFlow.1 hs').of_le (by simp))
      ((contDiff_torusLift_slice hC.1 hs').of_le (by simp))
      ((contDiff_torusLift_slice hH.1 hs').of_le (by simp)) y
    change _ - _ - _ = F s y
    rw [sub_right_comm, h, add_comm, add_sub_cancel_right]
  simpa only [localDetY, deterministicConnBlocks, hHblock] using
    (hConn.mapL (yInl (V := V))).add (hHsum.mapL (yInr (𝔤 := 𝔤)))

end YangMillsGlobal.Proofs
