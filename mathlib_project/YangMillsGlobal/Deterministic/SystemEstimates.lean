/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.System

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Measure.OpenPos
import YangMillsGlobal.Deterministic.ConnectionCorrectionJets
import YangMillsGlobal.Deterministic.ConnectionTerminalWords
import YangMillsGlobal.Deterministic.RestartEstimates
import YangMillsGlobal.Deterministic.SystemInitialTrace
import YangMillsGlobal.Deterministic.SystemNormTransfer
import YangMillsGlobal.Gauge.FourierDensity
import YangMillsGlobal.Heat.CurvatureGradientLocalization
import YangMillsGlobal.Heat.CurvatureMidpointRestart
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.IteratedCovariantKernelGradients
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.SYMHEps.CoefficientGrowth
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison

/-! # Continuity estimate for the deterministic connection correction

Bound the actual connection correction in the weighted continuity norm by the integrated
nonlinear force in §5 of `Yang-Mills_Global.tex` (L6849–6874).
-/

public section

open Filter Set
open scoped ContDiff ENNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem contDiffOn_deterministicConnectionForce (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hC : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => C z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => H z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      deterministicConnectionForce S (B z.1) (C z.1) (H z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := by
  apply contDiffOn_of_locally_contDiffOn
  intro z hz
  let a := z.1 / 2
  have ha : a < z.1 := half_lt_self hz.1.1
  have hsub : Icc a T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (fun _ ht => ⟨(half_pos hz.1.1).trans_le ht.1, ht.2⟩) Subset.rfl
  refine ⟨Ioi a ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨ha, mem_univ _⟩, ?_⟩
  refine ContDiffOn.mono (s := Icc a T ×ˢ univ) ?_
    (fun _ ht => ⟨⟨ht.2.1.le, ht.1.1.2⟩, ht.1.2⟩)
  have hCj (j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => C p.1 (torusProj p.2) j) (Icc a T ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn (hC.mono hsub)
  have hD (j i : Fin 2) := contDiffOn_covD_torusLift S.bracket (ha.trans_le hz.1.2)
    (m := (⊤ : ℕ∞)) (u := fun t x => C t x i) (hB.mono hsub) (by simpa using hCj i) j
  have hbr {f g : ℝ × (Fin 2 → ℝ) → 𝔤}
      (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Icc a T ×ˢ univ))
      (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Icc a T ×ˢ univ)) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => S.bracket (f p) (g p)) (Icc a T ×ˢ univ) :=
    (S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn hf).clm_apply hg
  have hSelf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      backgroundDeturckForce S (B p.1) (C p.1) (torusProj p.2)) (Icc a T ×ˢ univ) := by
    apply contDiffOn_piLp'
    intro i
    exact ContDiffOn.sum (s := Finset.univ) fun j _ =>
      (((hbr (hCj j) (hD j i)).const_smul (2 : ℝ)).sub (hbr (hCj j) (hD i j))).add
        (hbr (hCj j) (hbr (hCj j) (hCj i)))
  have hCurrent : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      deterministicHiggsCurrent S (B p.1 + C p.1) (H p.1) (torusProj p.2))
      (Icc a T ×ˢ univ) := by
    apply contDiffOn_piLp'
    intro i
    have hDH := contDiffOn_covD_torusLift (higgsAct S) (ha.trans_le hz.1.2)
      (m := (⊤ : ℕ∞)) (B := B + C) ((hB.mono hsub).add (hC.mono hsub))
      (u := H) (by simpa using hH.mono hsub) i
    let bilinear := ((TensorProduct.mk ℝ V V).compr₂ (bil S)).toContinuousBilinearMap
    exact (bilinear.contDiff.comp_contDiffOn (hH.mono hsub)).clm_apply hDH
  exact hSelf.add hCurrent

private theorem deterministicJet_le_of_continuityNorm_ne_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T a : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hNorm : deterministicContinuityNorm act B T a u ≠ ⊤)
    {j : ℕ} (hj : j ≤ 2) {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    deterministicForceJetSize act (B t) (u t) x j ≤
      (deterministicContinuityNorm act B T a u).toReal * t ^ (-((j : ℝ) + a) / 2) := by
  let k : Fin 3 := ⟨j, by omega⟩
  let jet (i : Fin 3) (s : ℝ) (y : Torus2) := ENNReal.ofReal
    (s ^ ((((i : ℕ) : ℝ) + a) / 2) * deterministicForceJetSize act (B s) (u s) y i)
  have hCmp := (deterministicContinuityNorm_compare_pointwise_jets (a := a) act hT hB hu).1
  have hPoint : jet k t x ≤ deterministicContinuityNorm act B T a u :=
    (le_iSup_of_le k (le_iSup_of_le t (le_iSup_of_le ht (le_iSup (jet k t) x)))).trans hCmp
  have hReal := (ENNReal.ofReal_le_iff_le_toReal hNorm).mp hPoint
  change t ^ (((j : ℝ) + a) / 2) * deterministicForceJetSize act (B t) (u t) x j ≤ _ at hReal
  rw [neg_div, Real.rpow_neg ht.1.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ht.1 _)).mpr (by rwa [mul_comm])

/-- Internal (L6849–6874). Apply the zero-trace terminal words to the actual
connection force, using its integrated polynomial profile. -/
theorem eventually_exists_deterministicConnectionContinuityNorm_le
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ : ℝ}, 0 < κ → κ < 1 / 2 →
      ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V} {H₀ : TestDual V},
      IsYMFlowOn S (Ioc 0 T) B → IsDeterministicSystemSol S T B C H H₀ →
      gronwallPertLoss S C₀ T B 2 < ⊤ →
      let M := deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C
      let P := deterministicContinuityNorm (higgsAct S) B T κ H
      M ≤ ENNReal.ofReal K * gronwallPertLoss S C₀ T B 2 *
        (ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * M ^ 2 + ENNReal.ofReal T * M ^ 3 +
          ENNReal.ofReal (T ^ (1 / 2 - κ)) * P ^ 2 *
            (1 + ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * M)) := by
  filter_upwards [eventually_exists_connection_zeroTrace_terminal_words_le S] with C₀ hWords
  intro κ hκ hκ'
  obtain ⟨Kword, hKword, hWords⟩ := hWords
  obtain ⟨Kforce, hKforce, hForce⟩ := exists_deterministicTerminalForces_le S hκ hκ'
  refine ⟨4 * Kword * Kforce, by positivity, ?_⟩
  intro T hT hT₁ B C H H₀ hB hSol hLoss M P
  let L := gronwallPertLoss S C₀ T B 2
  let R := ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * M ^ 2 + ENNReal.ofReal T * M ^ 3 +
    ENNReal.ofReal (T ^ (1 / 2 - κ)) * P ^ 2 * (1 + ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * M)
  change M ≤ ENNReal.ofReal (4 * Kword * Kforce) * L * R
  have hCoeff : ENNReal.ofReal (4 * Kword * Kforce) * L ≠ 0 := by
    refine mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ?_
    unfold L gronwallPertLoss gronwallFactor
    exact mul_ne_zero (ennrealExpMul_ne_zero _ _) (pow_ne_zero _ (by positivity))
  -- Each infinite norm contributes an infinite term with a positive coefficient.
  by_cases hM : M = ⊤
  · have hR : R = ⊤ := by
      simp [R, hM, ENNReal.top_pow (show (2 : ℕ) ≠ 0 by decide),
        ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hT _))]
    rw [hR, ENNReal.mul_top hCoeff]
    exact le_top
  by_cases hP : P = ⊤
  · have hR : R = ⊤ := by
      simp [R, hP, ENNReal.top_pow (show (2 : ℕ) ≠ 0 by decide),
        ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hT _))]
    rw [hR, ENNReal.mul_top hCoeff]
    exact le_top
  obtain ⟨_, hC, hH, hTrace, _⟩ := hSol
  let act := oneFormAct S.bracket
  let G (t : ℝ) := deterministicConnectionForce S (B t) (C t) (H t)
  have hClassical : IsClassicalSolOn (fun t f x => covLapCurv S S.bracket (B t) f x + G t x)
      (Ioc 0 T) C := ⟨hC.1, hC.2⟩
  have hTerminal := hWords hT hT₁ hB hClassical
    (contDiffOn_deterministicConnectionForce S hB.1 hC.1 hH.1)
    (by simpa only [HasUniformZeroInitialTrace, ofReal_norm] using hTrace) hLoss
  have hEnv (j : ℕ) (hj : j ≤ 2) (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      deterministicForceJetSize act (B t) (C t) x j ≤ M.toReal * t ^ (-(j : ℝ) / 2) ∧
        deterministicForceJetSize (higgsAct S) (B t) (H t) x j ≤
          P.toReal * t ^ (-((j : ℝ) + κ) / 2) := by
    exact ⟨by simpa only [add_zero] using
      deterministicJet_le_of_continuityNorm_ne_top act hT hB.1 hC.1 hM hj ht x,
      deterministicJet_le_of_continuityNorm_ne_top (higgsAct S) hT hB.1 hH.1 hP hj ht x⟩
  let profile (t : ℝ) := t ^ (1 / 2 : ℝ) * M.toReal ^ 2 + t * M.toReal ^ 3 +
    t ^ (1 / 2 - κ) * P.toReal ^ 2 * (1 + t ^ (1 / 2 : ℝ) * M.toReal)
  have hR : ENNReal.ofReal (profile T) = R := by
    simp (disch := positivity) only [profile, R, ENNReal.ofReal_mul, ENNReal.ofReal_add,
      ENNReal.ofReal_pow, ENNReal.ofReal_toReal hM, ENNReal.ofReal_toReal hP, ENNReal.ofReal_one]
  have hForcing (b : ℝ) (hb : b ∈ Ioc 0 T) :
      terminalForcingNorm act B G 0 b 2 ≤ ENNReal.ofReal Kforce * R := by
    have hSlab (t : ℝ) (ht : t ∈ Ioo 0 b) : t ∈ Ioc 0 T := ⟨ht.1, ht.2.le.trans hb.2⟩
    have hs (t : ℝ) (ht : t ∈ Ioo 0 b) : ContDiff ℝ 1 (B t ∘ torusProj) ∧
        ContDiff ℝ 2 (C t ∘ torusProj) ∧ ContDiff ℝ 2 (H t ∘ torusProj) :=
      ⟨contDiff_torusLift_slice (hB.1.of_le (by simp)) (hSlab t ht),
        contDiff_torusLift_slice (hC.1.of_le (by simp)) (hSlab t ht),
        contDiff_torusLift_slice (hH.1.of_le (by simp)) (hSlab t ht)⟩
    have hBound := (hForce (a := 0) (b := b) (M := M.toReal) (P := P.toReal) le_rfl hb.1
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg hs
      (fun j hj t ht x => hEnv j hj t (hSlab t ht) x)).1
    have hPower : b ^ (1 - κ) = b ^ (1 / 2 - κ) * b ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hb.1]
      congr 1
      ring
    rw [← hR]
    refine hBound.trans ?_
    rw [hPower, ENNReal.ofReal_mul hKforce.le]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ = profile b := by dsimp only [profile]; ring
      _ ≤ profile T := by
        have hb₀ : 0 < b := hb.1
        have hbT : b ≤ T := hb.2
        have hHalf := Real.rpow_le_rpow hb.1.le hb.2 (show 0 ≤ (1 / 2 : ℝ) by norm_num)
        have hKappa := Real.rpow_le_rpow hb.1.le hb.2 (sub_nonneg.mpr hκ'.le)
        dsimp only [profile]
        gcongr
  have hCmp := (deterministicContinuityNorm_compare_pointwise_jets (a := 0) act hT hB.1 hC.1).2
  have hPoint : (⨆ (j : Fin 3) (b ∈ Ioc 0 T) (x : Torus2),
      ENNReal.ofReal (b ^ ((((j : ℕ) : ℝ) + 0) / 2) *
        deterministicForceJetSize act (B b) (C b) x j)) ≤
      ENNReal.ofReal Kword * L * (ENNReal.ofReal Kforce * R) := by
    refine iSup_le fun j => iSup_le fun b => iSup_le fun hb => iSup_le fun x => ?_
    simpa only [add_zero] using (hTerminal b hb j (Nat.le_of_lt_succ j.isLt) x).trans
      (mul_le_mul' le_rfl (hForcing b hb))
  refine hCmp.trans ((mul_le_mul' le_rfl hPoint).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Kword),
    ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)), ENNReal.ofReal_ofNat]
  ac_rfl

section RegularHiggs

open MeasureTheory

private theorem le_rpow_unweight {t a y c : ℝ} (ht : 0 < t) (h : t ^ a * y ≤ c) :
    y ≤ c * t ^ (-a) := by
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).mpr (by rwa [mul_comm])

private theorem contDiffOn_deterministicHiggsForce (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hC : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => C z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => H z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      deterministicHiggsForce S (B z.1) (C z.1) (H z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := by
  apply contDiffOn_of_locally_contDiffOn
  intro z hz
  let a := z.1 / 2
  have ha : a < z.1 := half_lt_self hz.1.1
  have hsub : Icc a T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (fun _ ht => ⟨(half_pos hz.1.1).trans_le ht.1, ht.2⟩) Subset.rfl
  refine ⟨Ioi a ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨ha, mem_univ _⟩, ?_⟩
  refine ContDiffOn.mono (s := Icc a T ×ˢ univ) ?_
    (fun _ ht => ⟨⟨ht.2.1.le, ht.1.1.2⟩, ht.1.2⟩)
  have hρ (j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => S.ρStar (C p.1 (torusProj p.2) j)) (Icc a T ×ˢ univ) := by
    let ρj := S.ρStar.toContinuousLinearMap.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j)
    exact ρj.contDiff.comp_contDiffOn (hC.mono hsub)
  have hD (j : Fin 2) := contDiffOn_covD_torusLift (higgsAct S) (ha.trans_le hz.1.2)
    (m := (⊤ : ℕ∞)) (hB.mono hsub) (hH.mono hsub) j
  have hCube : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      ‖H p.1 (torusProj p.2)‖ ^ 2 • H p.1 (torusProj p.2)) (Icc a T ×ˢ univ) := by
    simpa only [real_inner_self_eq_norm_sq] using
      ((hH.mono hsub).inner ℝ (hH.mono hsub)).fun_smul (hH.mono hsub)
  unfold deterministicHiggsForce
  exact
    ((ContDiffOn.sum (s := Finset.univ)
      (fun j _ => ((hρ j).clm_apply (hD j)).const_smul (2 : ℝ))).add
      (ContDiffOn.sum (s := Finset.univ)
        (fun j _ => (hρ j).clm_apply ((hρ j).clm_apply (hH.mono hsub))))).sub hCube

private theorem weakTrace_of_higgsPropagation (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {v₀ : TestDual V} {v : ℝ → Torus2 → V}
    (hv : IsCovHeatPropagation (higgsAct S) κ T B v₀ v) : HasWeakInitialTrace T v v₀ := by
  obtain ⟨w, hw, hw₀, hrep⟩ := hv.2.1
  intro φ
  have hN := (hw.2 0 ⟨le_rfl, hT.le⟩).mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
  have hFinite : ∀ᶠ s in 𝓝[Ioc 0 T] (0 : ℝ), negHolderNorm (-κ) (w s - w 0) ≠ ⊤ :=
    (hN.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < ⊤ by simp))).mono fun _ hs => hs.ne
  have hReal : Tendsto (fun s => (negHolderNorm (-κ) (w s - w 0)).toReal)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hN
  have hEval : Tendsto (fun s => (w s - w 0) φ) (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun s =>
      negNormOrderConst * (negHolderNorm (-κ) (w s - w 0)).toReal * cNorm 6 φ)
    · exact hFinite.mono fun s hs => norm_apply_le_negHolderNorm_mul_cNorm hκ hκ₂ hs φ
    · simpa only [mul_zero, zero_mul] using (hReal.const_mul negNormOrderConst).mul_const
        (cNorm 6 (φ : Torus2 → ℝ))
  have hLimit := hEval.add (tendsto_const_nhds (x := w 0 φ))
  rw [zero_add] at hLimit
  rw [← hw₀]
  refine hLimit.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [LinearMap.sub_apply, sub_add_cancel, hrep s hs φ]

omit [FiniteDimensional ℝ V] in
private theorem weakTrace_higgs_sub {T : ℝ} {u v : ℝ → Torus2 → V} {u₀ v₀ : TestDual V}
    (hu : HasWeakInitialTrace T u u₀) (hv : HasWeakInitialTrace T v v₀)
    (huSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hvSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => v z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) : HasWeakInitialTrace T (u - v) (u₀ - v₀) := by
  intro φ
  have hφLift : ContDiff ℝ (⊤ : ℕ∞) ((φ : Torus2 → ℝ) ∘ torusProj) := φ.2
  have hφ := continuous_of_continuous_comp_torusProj hφLift.continuous
  have hInt {f : ℝ → Torus2 → V}
      (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
        (Ioc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ioc 0 T) :
      Integrable (fun x => (φ : Torus2 → ℝ) x • f t x) :=
    (hφ.smul (continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hf ht).continuous)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  refine ((hu φ).sub (hv φ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [Pi.sub_apply, smul_sub] using
    (integral_sub (hInt huSmooth ht) (hInt hvSmooth ht)).symm

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem uniformZeroTrace_of_higgsDecay {T K γ : ℝ} (hγ : 0 < γ)
    {u : ℝ → Torus2 → V} (h : ∀ t ∈ Ioc 0 T, ∀ x, ‖u t x‖ ≤ K * t ^ γ) :
    HasUniformZeroInitialTrace T u := by
  have hPow : Tendsto (fun t : ℝ => t ^ γ) (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow hγ.ne'] using
      (Real.continuousAt_rpow_const 0 γ (.inr hγ.le)).tendsto.mono_left nhdsWithin_le_nhds
  have hLim : Tendsto (fun t : ℝ => ENNReal.ofReal (K * t ^ γ))
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero, mul_zero] using
      (ENNReal.continuous_ofReal.continuousAt (x := 0)).tendsto.comp (by
        simpa only [mul_zero] using hPow.const_mul K)
  refine tendsto_order.2 ⟨fun a ha => (not_lt_zero ha).elim, fun a ha => ?_⟩
  filter_upwards [self_mem_nhdsWithin, (tendsto_order.1 hLim).2 a ha] with t ht hta
  refine lt_of_le_of_lt (iSup_le fun x => ?_) hta
  simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (h t ht x)

private theorem exists_background_weighted_covDiv_le (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsDeterministicBackground S κ T B₀ B) :
    ∃ D : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ D := by
  let Q (i : Fin 2) := ⨆ t ∈ Ioc 0 T, ⨆ x : Torus2,
    ENNReal.ofReal (t ^ (1 + κ / 2)) *
      ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ₑ
  have hQ (i : Fin 2) : Q i ≠ ⊤ :=
    ((Finset.single_le_sum (f := Q) (fun _ _ => zero_le) (Finset.mem_univ i)).trans_lt
      hB.2.2).ne
  refine ⟨(Q 1).toReal + (Q 0).toReal, fun t ht x => ?_⟩
  have hD (i : Fin 2) : t ^ (1 + κ / 2) *
      ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ ≤ (Q i).toReal := by
    refine (ENNReal.ofReal_le_iff_le_toReal (hQ i)).mp ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm]
    exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup (fun y =>
      ENNReal.ofReal (t ^ (1 + κ / 2)) *
        ‖covD S.bracket (B t) i (fun z => curvature S (B t) z 0 1) y‖ₑ) x))
  rw [show (2 + κ) / 2 = 1 + κ / 2 by ring]
  refine (mul_le_mul_of_nonneg_left (norm_oneFormVal_le _) (Real.rpow_nonneg ht.1.le _)).trans ?_
  rw [mul_add, covDivCurvature_apply_zero, covDivCurvature_apply_one, norm_neg]
  exact add_le_add (hD 1) (hD 0)

private theorem background_curvNorm_one_lt_top (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsDeterministicBackground S κ T B₀ B) :
    curvNorm S B (fun t => curvature S (B t)) 0 T 1 < ⊤ := by
  let F := fun t => curvature S (B t)
  let Q := ⨆ t ∈ Ioc 0 T, ⨆ x : Torus2,
    ENNReal.ofReal (t ^ ((1 + κ) / 2)) * ‖F t x 0 1‖ₑ
  have hQ : Q ≠ ⊤ := hB.2.1.ne
  have hF (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      ‖F t x 0 1‖ ≤ Q.toReal * t ^ (-((1 + κ) / 2)) := by
    apply le_rpow_unweight ht.1
    refine (ENNReal.ofReal_le_iff_le_toReal hQ).mp ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm]
    exact le_iSup_of_le t (le_iSup_of_le ht
      (le_iSup (fun y => ENNReal.ofReal (t ^ ((1 + κ) / 2)) * ‖F t y 0 1‖ₑ) x))
  have hInt (a d : ℝ) (ha : -1 < a) (hd : 0 ≤ d) :
      (∫⁻ t in Ioc 0 T, ENNReal.ofReal (d * t ^ a)) ≠ ⊤ := by
    have hi : IntegrableOn (fun t : ℝ => d * t ^ a) (Ioc 0 T) := by
      simpa only [uIoc_of_le hT.le] using
        ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) ha).const_mul d).1
    exact ((hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioc
      fun t ht => mul_nonneg hd (Real.rpow_nonneg ht.1.le _))).1 hi.2).ne
  have hW (a t : ℝ) (ht : t ∈ Ioc 0 T) :
      weightedTwoFormSup S B F [] a 0 t ≤
        ENNReal.ofReal (Q.toReal * t ^ (a - (1 + κ) / 2)) := by
    simp only [weightedTwoFormSup, sub_zero, ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
    dsimp only [F]
    rw [twoFormNorm_twoFormDerivativeWord_curvature, covariantDerivativeWord]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left (hF t ht x) (Real.rpow_nonneg ht.1.le _)).trans_eq ?_
    rw [sub_eq_add_neg, Real.rpow_add ht.1]
    ring
  have hZero : curvNorm S B F 0 T 0 ≠ ⊤ := by
    rw [curvNorm_eq_Ioc]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, zero_div, covariantDerivativeWords,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ENNReal.add_ne_top]
    constructor
    · refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top
        (hInt (-κ) (Q.toReal ^ 2) (by linarith) (sq_nonneg _)) ?_)
      refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
      refine (ENNReal.rpow_le_rpow (hW (1 / 2) t ht) (by norm_num)).trans_eq ?_
      rw [show (1 : ℝ) / 2 - (1 + κ) / 2 = -κ / 2 by ring, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ht.1.le _)),
        mul_pow, ← Real.rpow_mul_natCast ht.1.le]
      norm_num
    · exact ne_top_of_le_ne_top
        (hInt (-((1 + κ) / 2)) Q.toReal (by linarith) ENNReal.toReal_nonneg)
        (setLIntegral_mono' measurableSet_Ioc fun t ht => by simpa only [zero_sub] using hW 0 t ht)
  obtain ⟨D, _, hD⟩ := exists_curvNorm_curvature_succ_le S 0
  have hOneAdd : 1 + curvNorm S B F 0 T 0 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hZero⟩
  exact (hD hT hT₁ hB.1.2.1).trans_lt (by
    simpa only [Nat.zero_add, pow_one] using
      (ENNReal.add_ne_top.2 ⟨hZero, ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hOneAdd) hZero⟩).lt_top)

private theorem forcedHiggs_sub_propagation (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {u v G : ℝ → Torus2 → V}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hu : IsClassicalSolOn (fun t f x => covLap (higgsAct S) (B t) f x + G t x) (Ioc 0 T) u)
    (hv : IsClassicalSolOn (fun t => covLap (higgsAct S) (B t)) (Ioc 0 T) v) :
    IsClassicalSolOn (fun t f x => covLap (higgsAct S) (B t) f x + G t x) (Ioc 0 T) (u - v) := by
  refine ⟨hu.1.sub hv.1, fun t ht x => ?_⟩
  have ht' : t ∈ Ioc 0 T := interior_subset ht
  have hLap := covLap_sub_of_contDiff (higgsAct S)
    (contDiff_torusLift_slice (hB.1.of_le (by simp)) ht')
    (contDiff_torusLift_slice (hu.1.of_le (by simp)) ht')
    (contDiff_torusLift_slice (hv.1.of_le (by simp)) ht')
  refine ((hu.2 t ht x).sub (hv.2 t ht x)).congr_deriv ?_
  change covLap (higgsAct S) (B t) (u t) x + G t x - covLap (higgsAct S) (B t) (v t) x =
    covLap (higgsAct S) (B t) (u t - v t) x + G t x
  rw [hLap, Pi.sub_apply]
  abel

omit [FiniteDimensional ℝ 𝔤] in
private theorem forceJetSize_at_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : Torus2 → OneFormVal 𝔤) (u : Torus2 → E) (x : Torus2) :
    deterministicForceJetSize act B u x 0 = ‖u x‖ := by
  simp [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord]

private theorem exists_higgsForce_size_le (S : YMHSetting n 𝔤 V)
    {κ T M P : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT₁ : T ≤ 1)
    (hM : 0 ≤ M) (hP : 0 ≤ P)
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V}
    (hSmooth : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (B t ∘ torusProj) ∧
      ContDiff ℝ 2 (C t ∘ torusProj) ∧ ContDiff ℝ 2 (H t ∘ torusProj))
    (hJets : ∀ j : ℕ, j ≤ 2 → ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      deterministicForceJetSize (oneFormAct S.bracket) (B t) (C t) x j ≤ M * t ^ (-(j : ℝ) / 2) ∧
      deterministicForceJetSize (higgsAct S) (B t) (H t) x j ≤ P * t ^ (-((j : ℝ) + κ) / 2)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      ‖deterministicHiggsForce S (B t) (C t) (H t) x‖ ≤ A * t ^ (-((1 + κ) / 2)) := by
  obtain ⟨D, hD, hForce⟩ := exists_deterministicForces_jetSize_le S
  refine ⟨D * (M * P + M ^ 2 * P + P ^ 3), by positivity, fun t ht x => ?_⟩
  have hJ : 0 ≤ deterministicForceJetSize (higgsAct S) (B t) (H t) x 1 := by
    apply List.sum_nonneg
    intro y hy
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hy
    exact norm_nonneg _
  obtain ⟨hBt, hCt, hHt⟩ := hSmooth t ht
  have h := (hForce hBt hCt hHt x).2.2.1
  simp only [forceJetSize_at_zero] at h
  have hC₀ := (hJets 0 (by decide) t ht x).1
  have hH₀ := (hJets 0 (by decide) t ht x).2
  have hH₁ := (hJets 1 (by decide) t ht x).2
  simp only [forceJetSize_at_zero, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one]
    at hC₀
  simp only [forceJetSize_at_zero, Nat.cast_zero, zero_add, neg_div] at hH₀
  simp only [Nat.cast_one, neg_div] at hH₁
  have hSq : t ^ (-(κ / 2)) ≤ t ^ (-((1 + κ) / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans hT₁) (by linarith)
  have hCube : (t ^ (-(κ / 2))) ^ 3 ≤ t ^ (-((1 + κ) / 2)) := by
    rw [← Real.rpow_mul_natCast ht.1.le]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans hT₁) (by norm_num; linarith)
  refine h.trans ?_
  calc
    _ ≤ D * (M * (P * t ^ (-((1 + κ) / 2))) + M ^ 2 * (P * t ^ (-(κ / 2))) +
        (P * t ^ (-(κ / 2))) ^ 3) := by gcongr
    _ = D * (M * P * t ^ (-((1 + κ) / 2)) + M ^ 2 * P * t ^ (-(κ / 2)) +
        P ^ 3 * (t ^ (-(κ / 2))) ^ 3) := by ring
    _ ≤ D * (M * P * t ^ (-((1 + κ) / 2)) + M ^ 2 * P * t ^ (-((1 + κ) / 2)) +
        P ^ 3 * t ^ (-((1 + κ) / 2))) := by gcongr
    _ = _ := by ring

private theorem continuityNorm_le_four_mul_linearHiggsNorm (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → V}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) :
    deterministicContinuityNorm (higgsAct S) B T κ u ≤
      4 * deterministicLinearHiggsNorm S B T κ u := by
  refine ((deterministicContinuityNorm_compare_pointwise_jets (a := κ)
    (higgsAct S) hT hB.1 hu).2).trans (mul_le_mul' le_rfl ?_)
  refine iSup_le fun j => iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_
  let p := t ^ ((((j : ℕ) : ℝ) + κ) / 2)
  have hp : 0 ≤ p := Real.rpow_nonneg ht.1.le _
  let N (w : List (Fin 2)) := ‖covariantDerivativeWord (higgsAct S) (B t) (u t) w x‖
  let W (w : List (Fin 2)) := ⨆ s ∈ Ioc (0 : ℝ) T,
    ENNReal.ofReal (s ^ ((((j : ℕ) : ℝ) + κ) / 2)) *
      ⨆ y : Torus2, ‖covariantDerivativeWord (higgsAct S) (B s) (u s) w y‖ₑ
  have hW (w : List (Fin 2)) : ENNReal.ofReal (p * N w) ≤ W w := by
    rw [ENNReal.ofReal_mul hp, show ENNReal.ofReal (N w) = _ from ofReal_norm _]
    exact le_iSup_of_le t (le_iSup_of_le ht (mul_le_mul' le_rfl
      (le_iSup (fun y => ‖covariantDerivativeWord (higgsAct S) (B t) (u t) w y‖ₑ) x)))
  have hSum (words : List (List (Fin 2))) :
      ENNReal.ofReal (p * (words.map N).sum) ≤ (words.map W).sum := by
    induction words with
    | nil => simp
    | cons w words ih =>
      have hn : 0 ≤ (words.map N).sum := List.sum_nonneg (by
        intro y hy
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
        exact norm_nonneg _)
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [ENNReal.ofReal_add (mul_nonneg hp (show 0 ≤ N w from norm_nonneg _)) (mul_nonneg hp hn)]
      exact add_le_add (hW w) ih
  exact (hSum (covariantDerivativeWords j)).trans (le_iSup
    (fun i : Fin 3 => ((covariantDerivativeWords (i : ℕ)).map fun w =>
      ⨆ s ∈ Ioc (0 : ℝ) T, ENNReal.ofReal (s ^ ((((i : ℕ) : ℝ) + κ) / 2)) *
        ⨆ y : Torus2, ‖covariantDerivativeWord (higgsAct S) (B s) (u s) w y‖ₑ).sum) j)

private theorem linearHiggsNorm_le_four_mul_of_jet_bound (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → V} {D : ℝ≥0∞}
    (h : ∀ (j : Fin 3) (t : ℝ), t ∈ Ioc 0 T → ∀ x : Torus2,
      ENNReal.ofReal (t ^ ((((j : ℕ) : ℝ) + κ) / 2) *
        deterministicForceJetSize (higgsAct S) (B t) (u t) x j) ≤ D) :
    deterministicLinearHiggsNorm S B T κ u ≤ 4 * D := by
  unfold deterministicLinearHiggsNorm
  refine iSup_le fun j => (List.sum_le_sum (g := fun _ => D) fun w hw => ?_).trans ?_
  · refine iSup_le fun t => iSup_le fun ht => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
      (Real.rpow_nonneg ht.1.le _))).trans (h j t ht x)
    apply List.single_le_sum _ _ (List.mem_map_of_mem hw)
    intro y hy
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    exact norm_nonneg _
  · have hLength : (covariantDerivativeWords (j : ℕ)).length ≤ 4 := by
      fin_cases j <;> decide
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    exact mul_le_mul' (by exact_mod_cast hLength) le_rfl

/-- Internal (L6877–6915). Subtract the two homogeneous Higgs propagations,
bound the resulting forcing by its terminal profile, and add the regular propagation. -/
theorem exists_regularHiggsContinuityNorm_le (S : YMHSetting n 𝔤 V) {κ r : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hr : 1 ≤ r) (hκr : 1 / r ≤ κ / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
        {H L Lreg : ℝ → Torus2 → V} {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
      IsDeterministicBackground S κ T B₀ B → IsDeterministicSystemSol S T B C H H₀ →
      IsHiggsDataSplit r H₀ h₀ Hrough₀ →
      IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ L →
      IsCovHeatPropagation (higgsAct S) κ T B (H₀ - Hrough₀) Lreg →
      deterministicContinuityNorm (higgsAct S) B T κ L < ⊤ →
      let F := fun t => curvature S (B t)
      let M := deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C
      let P := deterministicContinuityNorm (higgsAct S) B T κ H
      M < ⊤ → P < ⊤ →
      deterministicContinuityNorm (higgsAct S) B T κ (regularHiggs H L) ≤
        ENNReal.ofReal K * (1 + curvNorm S B F 0 T 1) ^ 2 *
          (ENNReal.ofReal (T ^ (κ / 2 - 1 / r)) * eLpNorm h₀ (ENNReal.ofReal r) volume +
            P * ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * M *
              (1 + ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * M) +
            ENNReal.ofReal (T ^ (1 - κ)) * P ^ 3) := by
  obtain ⟨Kreg, hKreg, hRegular⟩ := exists_deterministicLinearHiggsNorm_regular_le S
  obtain ⟨Kword, hKword, hWords⟩ := exists_scalar_zeroTrace_terminal_words_le S
  obtain ⟨Kforce, hKforce, hForce⟩ := exists_deterministicTerminalForces_le S hκ hκ'
  let K := 4 * (Kreg + 4 * (Kword * Kforce))
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro T hT hT₁ B₀ B C H L Lreg H₀ Hrough₀ h₀ hB hSol hSplit hL hLreg _ F M P hM hP
  have hFlow := hB.1.2.1
  obtain ⟨_, hC, hH, _, hHtrace⟩ := (isDeterministicSystemSol_iff_isExpanded S hFlow).mp hSol
  let act := higgsAct S
  let G (t : ℝ) := deterministicHiggsForce S (B t) (C t) (H t)
  let u := regularHiggs H L - Lreg
  have hR := forcedHiggs_sub_propagation S hFlow (G := G) hH hL.1
  have hu := forcedHiggs_sub_propagation S hFlow hR hLreg.1
  have hUsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ) := hu.1
  have hG := contDiffOn_deterministicHiggsForce S hFlow.1 hC.1 hH.1
  have hκ₂ : κ ≤ 2 := by linarith
  have huTrace : HasWeakInitialTrace T u (0 : TestDual V) := by
    have hTrace := weakTrace_higgs_sub (weakTrace_higgs_sub hHtrace
      (weakTrace_of_higgsPropagation S hκ hκ₂ hT hL) hH.1 hL.1.1)
      (weakTrace_of_higgsPropagation S hκ hκ₂ hT hLreg) hR.1 hLreg.1.1
    simpa only [u, regularHiggs, sub_self] using hTrace
  have hSmooth (t : ℝ) (ht : t ∈ Ioc 0 T) : ContDiff ℝ 1 (B t ∘ torusProj) ∧
      ContDiff ℝ 2 (C t ∘ torusProj) ∧ ContDiff ℝ 2 (H t ∘ torusProj) :=
    ⟨contDiff_torusLift_slice (hFlow.1.of_le (by simp)) ht,
      contDiff_torusLift_slice (hC.1.of_le (by simp)) ht,
      contDiff_torusLift_slice (hH.1.of_le (by simp)) ht⟩
  have hJets (j : ℕ) (hj : j ≤ 2) (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      deterministicForceJetSize (oneFormAct S.bracket) (B t) (C t) x j ≤
        M.toReal * t ^ (-(j : ℝ) / 2) ∧
      deterministicForceJetSize act (B t) (H t) x j ≤ P.toReal * t ^ (-((j : ℝ) + κ) / 2) := by
    refine ⟨?_, deterministicJet_le_of_continuityNorm_ne_top act hT hFlow.1 hH.1 hP.ne hj ht x⟩
    simpa only [add_zero] using
      deterministicJet_le_of_continuityNorm_ne_top (oneFormAct S.bracket) hT hFlow.1 hC.1
        hM.ne hj ht x
  have huSize : ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Ioc 0 T, ∀ x, ‖u t x‖ ≤ D * t ^ (-(κ / 2)) := by
    obtain ⟨A, hA⟩ := hL.2.2
    obtain ⟨D, hD⟩ := hLreg.2.2
    refine ⟨P.toReal + (max A 0 + max D 0), by positivity, fun t ht x => ?_⟩
    have hHt : ‖H t x‖ ≤ P.toReal * t ^ (-(κ / 2)) := by
      simpa only [Nat.cast_zero, zero_add, neg_div, forceJetSize_at_zero] using
        (hJets 0 (by decide) t ht x).2
    have hLt := le_rpow_unweight ht.1 ((hA t ht x).trans (le_max_left A 0))
    have hLrt := le_rpow_unweight ht.1 ((hD t ht x).trans (le_max_left D 0))
    exact ((norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add hHt hLt)) hLrt)).trans_eq (by ring)
  obtain ⟨D, hD, hSize⟩ := huSize
  obtain ⟨A, hA, hGsize⟩ := exists_higgsForce_size_le S hκ hκ' hT₁
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hSmooth hJets
  obtain ⟨E, _, hDecay⟩ := exists_deterministicForcedHiggs_uniformDecay_of_weakZero S
    hκ hκ' hT hT₁ (β := (1 + κ) / 2) (by linarith) (by linarith) hD hA
    hB hu hG huTrace hSize hGsize
  have huZero := uniformZeroTrace_of_higgsDecay (lt_min (by linarith) (by linarith)) hDecay
  have hTerminal := hWords hT hT₁ hFlow hu hG huZero
    (background_curvNorm_one_lt_top S hκ' hT hT₁ hB)
  let Q := (1 + curvNorm S B F 0 T 1) ^ 2
  let Rreg := ENNReal.ofReal (T ^ (κ / 2 - 1 / r)) * eLpNorm h₀ (ENNReal.ofReal r) volume
  let Rforce := P * ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * M *
      (1 + ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * M) + ENNReal.ofReal (T ^ (1 - κ)) * P ^ 3
  have hForcing (b : ℝ) (hb : b ∈ Ioc 0 T) :
      ENNReal.ofReal (b ^ (κ / 2)) * terminalForcingNorm act B G 0 b 2 ≤
        ENNReal.ofReal Kforce * Rforce := by
    have hb₀ := hb.1
    have hSlab : Ioo (0 : ℝ) b ⊆ Ioc 0 T := fun _ ht => ⟨ht.1, ht.2.le.trans hb.2⟩
    have hBound := (hForce (a := 0) (b := b) (M := M.toReal) (P := P.toReal) le_rfl hb₀
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg (fun t ht => hSmooth t (hSlab ht))
      (fun j hj t ht x => hJets j hj t (hSlab ht) x)).2
    let profile (t : ℝ) := P.toReal * t ^ (1 / 2 : ℝ) * M.toReal *
      (1 + t ^ (1 / 2 : ℝ) * M.toReal) + t ^ (1 - κ) * P.toReal ^ 3
    have hProfile : ENNReal.ofReal (profile T) = Rforce := by
      simp (disch := positivity) only [profile, Rforce, ENNReal.ofReal_mul, ENNReal.ofReal_add,
        ENNReal.ofReal_pow, ENNReal.ofReal_toReal hM.ne, ENNReal.ofReal_toReal hP.ne,
        ENNReal.ofReal_one]
    refine (mul_le_mul' le_rfl hBound).trans ?_
    rw [← hProfile, ENNReal.ofReal_mul hKforce.le, ← mul_left_comm,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hb₀.le _)]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have hHalf : b ^ (κ / 2) * b ^ ((1 - κ) / 2) = b ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hb₀, show κ / 2 + (1 - κ) / 2 = 1 / 2 by ring]
    have hOne : b ^ (κ / 2) * b ^ (1 - κ / 2) = b := by
      rw [← Real.rpow_add hb₀, show κ / 2 + (1 - κ / 2) = 1 by ring, Real.rpow_one]
    have hCubic : b ^ (κ / 2) * b ^ (1 - 3 * κ / 2) = b ^ (1 - κ) := by
      rw [← Real.rpow_add hb₀, show κ / 2 + (1 - 3 * κ / 2) = 1 - κ by ring]
    have hSquare : b ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) = b := by
      rw [← Real.rpow_add hb₀, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    calc
      _ = profile b := by
        dsimp only [profile]
        linear_combination
          M.toReal * P.toReal * hHalf + M.toReal ^ 2 * P.toReal * (hOne - hSquare) +
            P.toReal ^ 3 * hCubic
      _ ≤ profile T := by
        have hp := Real.rpow_le_rpow hb₀.le hb.2 (show 0 ≤ (1 / 2 : ℝ) by norm_num)
        have hq := Real.rpow_le_rpow hb₀.le hb.2 (show 0 ≤ 1 - κ by linarith)
        dsimp only [profile]
        gcongr
  have hRemainder : deterministicLinearHiggsNorm S B T κ u ≤
      4 * (ENNReal.ofReal Kword * Q * (ENNReal.ofReal Kforce * Rforce)) := by
    refine linearHiggsNorm_le_four_mul_of_jet_bound S fun j b hb x => ?_
    have hj := hTerminal b hb 2 (by decide) j (Nat.le_of_lt_succ j.isLt) x
    rw [add_div, Real.rpow_add hb.1, mul_comm (b ^ (((j : ℕ) : ℝ) / 2)) (b ^ (κ / 2)),
      mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg hb.1.le (κ / 2))]
    calc
      _ ≤ ENNReal.ofReal (b ^ (κ / 2)) *
          (ENNReal.ofReal Kword * Q * terminalForcingNorm act B G 0 b 2) :=
        mul_le_mul' le_rfl hj
      _ = ENNReal.ofReal Kword * Q *
          (ENNReal.ofReal (b ^ (κ / 2)) * terminalForcingNorm act B G 0 b 2) := by ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl (hForcing b hb)
  have hRegBound : deterministicLinearHiggsNorm S B T κ Lreg ≤ ENNReal.ofReal Kreg * Q * Rreg := by
    have he := hRegular hκ hκ' hT hT₁ hr hκr hFlow (exists_background_weighted_covDiv_le S hB)
      hSplit.1 hSplit.2.1 hLreg
    refine he.trans_eq ?_
    rw [ENNReal.ofReal_mul hKreg.le]
    dsimp only [Q, Rreg]
    ac_rfl
  have hAdd := deterministicLinearHiggsNorm_add_le (κ := κ) S hT hFlow hLreg.1.1 hUsmooth
  have hEq : Lreg + u = regularHiggs H L := by dsimp only [u]; abel
  rw [hEq] at hAdd
  simp only [add_assoc]
  change deterministicContinuityNorm act B T κ (regularHiggs H L) ≤
    ENNReal.ofReal K * Q * (Rreg + Rforce)
  calc
    _ ≤ 4 * deterministicLinearHiggsNorm S B T κ (regularHiggs H L) :=
      continuityNorm_le_four_mul_linearHiggsNorm S hT hFlow hR.1
    _ ≤ 4 * (ENNReal.ofReal Kreg * Q * Rreg +
        4 * (ENNReal.ofReal Kword * Q * (ENNReal.ofReal Kforce * Rforce))) :=
      mul_le_mul' le_rfl (hAdd.trans (add_le_add hRegBound hRemainder))
    _ ≤ _ := by
      simp (disch := positivity) only [K, ENNReal.ofReal_mul, ENNReal.ofReal_add,
        ENNReal.ofReal_ofNat]
      calc
        _ = 4 * (Q * (ENNReal.ofReal Kreg * Rreg +
            (4 * (ENNReal.ofReal Kword * ENNReal.ofReal Kforce)) * Rforce)) := by ring
        _ ≤ 4 * (Q * ((ENNReal.ofReal Kreg + 4 *
            (ENNReal.ofReal Kword * ENNReal.ofReal Kforce)) * (Rreg + Rforce))) := by
          refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
          rw [mul_add _ Rreg Rforce]
          exact add_le_add (mul_le_mul' le_self_add le_rfl) (mul_le_mul' le_add_self le_rfl)
        _ = _ := by ring

end RegularHiggs

open MeasureTheory

/-- Internal. Finiteness of the full losses follows from the background, including at zero data. -/
theorem deterministicBackground_losses_lt_top (S : YMHSetting n 𝔤 V)
    {C₀ κ T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hB : IsDeterministicBackground S κ T B₀ B) :
    let F := fun t => curvature S (B t)
    (∀ k : ℕ, curvNorm S B F 0 T k < ⊤) ∧
      (∀ k : ℕ, gronwallPertLoss S C₀ T B k < ⊤) := by
  intro F
  let _ := hκ
  have h₀ : curvNorm S B F 0 T 0 < ⊤ :=
    (curvNorm_mono_k S B F 0 T (by decide : 0 ≤ 1)).trans_lt
      (background_curvNorm_one_lt_top S hκ' hT hT₁ hB)
  have hCurv (k : ℕ) : curvNorm S B F 0 T k < ⊤ := by
    induction k with
    | zero => exact h₀
    | succ k ih =>
      obtain ⟨D, _, hD⟩ := exists_curvNorm_curvature_succ_le S k
      refine (hD hT hT₁ hB.1.2.1).trans_lt ?_
      finiteness
  refine ⟨hCurv, fun k => ?_⟩
  have hF := ((twoFormL1LinfNorm_le_curvNorm S B F 0 T 0).trans_lt h₀).ne
  have h₂ := hCurv 2
  unfold gronwallPertLoss gronwallFactor
  rw [ennrealExpMul_of_ne_top C₀ hF]
  finiteness

/-- Internal (L6837–6839). Transfer the rough linear estimate to the mixed word norm. -/
theorem exists_roughLinearHiggsContinuityNorm_le (S : YMHSetting n 𝔤 V) :
    ∃ K : ℝ, 0 < K ∧ ∀ {κ T : ℝ}, 0 < κ → κ < 1 / 2 → 0 < T → T ≤ 1 →
      ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
        {Hrough₀ : TestDual V} {L : ℝ → Torus2 → V},
      IsDeterministicBackground S κ T B₀ B →
      IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ L →
      deterministicContinuityNorm (higgsAct S) B T κ L ≤
        ENNReal.ofReal K * (1 + curvNorm S B (fun t => curvature S (B t)) 0 T 1 ^ 2) *
          covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀ := by
  obtain ⟨K, hK, hLinear⟩ := exists_deterministicLinearHiggsNorm_rough_le S
  refine ⟨4 * K, by positivity, ?_⟩
  intro κ T hκ hκ' hT hT₁ B₀ B Hrough₀ L hB hL
  have hFlow := hB.1.2.1
  refine (continuityNorm_le_four_mul_linearHiggsNorm S hT hFlow hL.1.1).trans
    ((mul_le_mul' le_rfl (hLinear hκ hκ' hT hT₁ hFlow
      (exists_background_weighted_covDiv_le S hB) hL)).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
  simp only [higgsAct]
  ring

/-- Internal (L6898–6901). Transfer the regular linear estimate to the mixed word norm. -/
theorem exists_regularLinearHiggsContinuityNorm_le (S : YMHSetting n 𝔤 V) :
    ∃ K : ℝ, 0 < K ∧ ∀ {κ r T : ℝ}, 0 < κ → κ < 1 / 2 → 1 ≤ r → 1 / r ≤ κ / 2 →
      0 < T → T ≤ 1 →
      ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
        {D₀ : TestDual V} {h₀ : Torus2 → V} {Lreg : ℝ → Torus2 → V},
      IsDeterministicBackground S κ T B₀ B →
      MemLp h₀ (ENNReal.ofReal r) volume → IsRepresentedBy D₀ h₀ →
      IsCovHeatPropagation (higgsAct S) κ T B D₀ Lreg →
      deterministicContinuityNorm (higgsAct S) B T κ Lreg ≤
        ENNReal.ofReal K * (1 + curvNorm S B (fun t => curvature S (B t)) 0 T 1) ^ 2 *
          ENNReal.ofReal (T ^ (κ / 2 - 1 / r)) * eLpNorm h₀ (ENNReal.ofReal r) volume := by
  obtain ⟨K, hK, hLinear⟩ := exists_deterministicLinearHiggsNorm_regular_le S
  refine ⟨4 * K, by positivity, ?_⟩
  intro κ r T hκ hκ' hr hκr hT hT₁ B₀ B D₀ h₀ Lreg hB hh₀ hD₀ hLreg
  have hFlow := hB.1.2.1
  refine (continuityNorm_le_four_mul_linearHiggsNorm S hT hFlow hLreg.1.1).trans
    ((mul_le_mul' le_rfl (hLinear hκ hκ' hT hT₁ hr hκr hFlow
      (exists_background_weighted_covDiv_le S hB) hh₀ hD₀ hLreg)).trans_eq ?_)
  rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ENNReal.ofReal_ofNat]
  ring

omit [FiniteDimensional ℝ 𝔤] in
private theorem eLpNorm_top_restrict_eq_biSup {X E : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [ContinuousENorm E]
    {μ : Measure X} [μ.IsOpenPosMeasure] {s : Set X} {f : X → E}
    (hs : MeasurableSet s) (hd : s ⊆ closure (interior s)) (hf : ContinuousOn f s) :
    eLpNorm f ⊤ (μ.restrict s) = ⨆ x ∈ s, ‖f x‖ₑ := by
  rw [eLpNorm_exponent_top (hf.aestronglyMeasurable hs)]
  refine le_antisymm (eLpNormEssSup_le_of_ae_enorm_bound ?_) ?_
  · exact (ae_restrict_mem hs).mono fun x hx =>
      le_iSup_of_le x (le_iSup (fun _ : x ∈ s => ‖f x‖ₑ) hx)
  · set c := eLpNormEssSup f (μ.restrict s)
    have heq : (fun x => min ‖f x‖ₑ c) =ᵐ[μ.restrict s] (fun x => ‖f x‖ₑ) :=
      (ae_le_eLpNormEssSup (f := f)).mono fun _ hx => min_eq_left hx
    exact iSup_le fun x => iSup_le fun hx => min_eq_left_iff.mp
      (Measure.eqOn_of_ae_eq heq (hf.enorm.inf continuousOn_const) hf.enorm hd hx)

private theorem continuousOn_weightedCovariantWord
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) (w : List (Fin 2)) :
    Continuous (fun z : Ioc 0 T × Torus2 =>
      (z.1 : ℝ) ^ b • covariantDerivativeWord act (B z.1) (u z.1) w z.2) := by
  apply continuous_torusLift_slab (f := fun t x =>
    t ^ b • covariantDerivativeWord act (B t) (u t) w x)
  refine (continuousOn_fst.rpow_const
    (s := Ioc 0 T ×ˢ (univ : Set (Fin 2 → ℝ))) fun _ hz => Or.inl hz.1.1.ne').smul ?_
  apply continuousOn_of_locally_continuousOn
  intro z hz
  have ha : z.1 / 2 < z.1 := half_lt_self hz.1.1
  have hsub : Icc (z.1 / 2) T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (fun _ ht => ⟨(half_pos hz.1.1).trans_le ht.1, ht.2⟩) Subset.rfl
  refine ⟨Ioi (z.1 / 2) ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨ha, mem_univ _⟩, ?_⟩
  exact (contDiffOn_covariantDerivativeWord act (ha.trans_le hz.1.2)
    (hB.mono hsub) (hu.mono hsub) w).continuousOn.mono
      (fun _ ht => ⟨⟨ht.2.1.le, ht.1.1.2⟩, ht.1.2⟩)

omit [FiniteDimensional ℝ 𝔤] in
private theorem weightedWordMixedNorm_top_eq_biSup
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T : ℝ} (hT : 0 < T) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (u : ℝ → Torus2 → E) (weight : ℝ → ℝ) (w : List (Fin 2))
    (hf : Continuous (fun z : Ioc 0 T × Torus2 =>
      weight z.1 • covariantDerivativeWord act (B z.1) (u z.1) w z.2)) :
    weightedWordMixedNorm act B T ⊤ ⊤ weight u w =
      ⨆ (t ∈ Ioc 0 T) (x : Torus2), ‖weight t • covariantDerivativeWord act (B t) (u t) w x‖ₑ := by
  let f (t : ℝ) (x : Torus2) := weight t • covariantDerivativeWord act (B t) (u t) w x
  let g (t : ℝ) := eLpNorm (f t) ⊤ volume
  let F : C(Ioc 0 T × Torus2, E) := ⟨_, hf⟩
  have hg (t : ℝ) (ht : t ∈ Ioc 0 T) : g t = ⨆ x : Torus2, ‖f t x‖ₑ := by
    have hc : Continuous (f t) := (F.curry ⟨t, ht⟩).continuous
    simpa only [g, Measure.restrict_univ, mem_univ, iSup_pos] using
      eLpNorm_top_restrict_eq_biSup (μ := (volume : Measure Torus2)) MeasurableSet.univ
        (by simp) hc.continuousOn
  have hgc : ContinuousOn g (Ioc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_enorm.comp F.curry.continuous).congr fun t => by
      change ‖F.curry t‖ₑ = g t
      rw [ContinuousMap.enorm_eq_iSup_enorm, hg t t.property]
      rfl
  have hd : Ioc (0 : ℝ) T ⊆ closure (interior (Ioc 0 T)) := by
    rw [interior_Ioc, closure_Ioo hT.ne]
    exact Ioc_subset_Icc_self
  change eLpNorm g ⊤ _ = _
  rw [eLpNorm_top_restrict_eq_biSup (μ := (volume : Measure ℝ)) measurableSet_Ioc hd hgc]
  simp only [enorm_eq_self]
  exact iSup_congr fun t => iSup_congr fun ht => hg t ht

/-- Internal (L6841–6844). Add the rough linear field to the regular part on the same horizon. -/
theorem deterministicHiggsContinuityNorm_le_regular_add_rough (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {H L : ℝ → Torus2 → V}
    (hT : 0 < T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => H z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hL : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => L z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) :
    deterministicContinuityNorm (higgsAct S) B T κ H ≤
      deterministicContinuityNorm (higgsAct S) B T κ (regularHiggs H L) +
        deterministicContinuityNorm (higgsAct S) B T κ L := by
  let R := regularHiggs H L
  let act := higgsAct S
  let p (j : Fin 3) (t : ℝ) := t ^ ((((j : ℕ) : ℝ) + κ) / 2)
  let W (u : ℝ → Torus2 → V) (j : Fin 3) (w : List (Fin 2)) :=
    weightedWordMixedNorm act B T ⊤ ⊤ (p j) u w
  have hR : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => R z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := hH.sub hL
  have hAdd (t : ℝ) (ht : t ∈ Ioc 0 T) (w : List (Fin 2)) :
      covariantDerivativeWord act (B t) (H t) w =
        covariantDerivativeWord act (B t) (R t) w + covariantDerivativeWord act (B t) (L t) w := by
    have hSmooth {f : Torus2 → V} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj))
        (l : List (Fin 2)) :
        ContDiff ℝ (⊤ : ℕ∞) (covariantDerivativeWord act (B t) f l ∘ torusProj) := by
      induction l with
      | nil => exact hf
      | cons i l ih => exact contDiff_covD_comp_torusProj act (contDiff_torusLift_slice hB ht) ih i
    induction w with
    | nil => exact (sub_add_cancel (H t) (L t)).symm
    | cons i w ih =>
      rw [covariantDerivativeWord, ih]
      exact funext (covD_add_of_differentiable act (B t)
        ((hSmooth (contDiff_torusLift_slice hR ht) w).differentiable (by simp))
        ((hSmooth (contDiff_torusLift_slice hL ht) w).differentiable (by simp)) i)
  have hW (j : Fin 3) (w : List (Fin 2)) : W H j w ≤ W R j w + W L j w := by
    dsimp only [W]
    rw [weightedWordMixedNorm_top_eq_biSup act hT B H _ w
        (continuousOn_weightedCovariantWord act hB hH w),
      weightedWordMixedNorm_top_eq_biSup act hT B R _ w
        (continuousOn_weightedCovariantWord act hB hR w),
      weightedWordMixedNorm_top_eq_biSup act hT B L _ w
        (continuousOn_weightedCovariantWord act hB hL w)]
    refine iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_
    rw [hAdd t ht w, Pi.add_apply, smul_add]
    exact (enorm_add_le _ _).trans (add_le_add
      (le_iSup_of_le t (le_iSup_of_le ht (le_iSup (fun y =>
        ‖p j t • covariantDerivativeWord act (B t) (R t) w y‖ₑ) x)))
      (le_iSup_of_le t (le_iSup_of_le ht (le_iSup (fun y =>
        ‖p j t • covariantDerivativeWord act (B t) (L t) w y‖ₑ) x))))
  change (⨆ j : Fin 3, ((covariantDerivativeWords j).map (W H j)).sum) ≤
    (⨆ j : Fin 3, ((covariantDerivativeWords j).map (W R j)).sum) +
      (⨆ j : Fin 3, ((covariantDerivativeWords j).map (W L j)).sum)
  refine iSup_le fun j =>
    (List.sum_le_sum (g := fun w => W R j w + W L j w) fun w _ => hW j w).trans ?_
  rw [List.sum_map_add]
  exact add_le_add (le_iSup (fun k : Fin 3 => ((covariantDerivativeWords k).map (W R k)).sum) j)
    (le_iSup (fun k : Fin 3 => ((covariantDerivativeWords k).map (W L k)).sum) j)

private theorem continuousOn_running_upperBound {T : ℝ} {g R : ℝ → ℝ}
    (hg : ContinuousOn g (Ioc 0 T))
    (hR : ∀ t ∈ Ioc 0 T, ∀ c : ℝ, R t ≤ c ↔ ∀ s ∈ Ioc 0 t, g s ≤ c) :
    ContinuousOn R (Ioc 0 T) := by
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨d, hd, hnear⟩ := Metric.continuousWithinAt_iff.mp (hg t ht) (ε / 3) (by positivity)
  refine ⟨d, hd, fun r hr hrnear => ?_⟩
  have hnear' (s : ℝ) (hs : s ∈ Ioc 0 T) (hsd : |s - t| < d) :
      |g s - g t| < ε / 3 := by
    simpa only [Real.dist_eq] using hnear hs (by simpa only [Real.dist_eq] using hsd)
  have hrnear' : |r - t| < d := by simpa only [Real.dist_eq] using hrnear
  have hforward : R r ≤ R t + ε / 3 := by
    apply (hR r hr _).mpr
    intro s hs
    by_cases hst : s ≤ t
    · have := (hR t ht _).mp le_rfl s ⟨hs.1, hst⟩
      linarith
    · have hs' := (hnear' s ⟨hs.1, hs.2.trans hr.2⟩ (by
        rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hst))]
        linarith [hs.2, (abs_lt.mp hrnear').2])).le
      have := (hR t ht _).mp le_rfl t ⟨ht.1, le_rfl⟩
      linarith [le_abs_self (g s - g t)]
  have hback : R t ≤ R r + 2 * (ε / 3) := by
    apply (hR t ht _).mpr
    intro s hs
    by_cases hsr : s ≤ r
    · have := (hR r hr _).mp le_rfl s ⟨hs.1, hsr⟩
      linarith
    · have hs' := abs_lt.mp (hnear' s ⟨hs.1, hs.2.trans ht.2⟩ (by
        rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
        linarith [lt_of_not_ge hsr, (abs_lt.mp hrnear').1]))
      have := (hR r hr _).mp le_rfl r ⟨hr.1, le_rfl⟩
      linarith [(abs_lt.mp (hnear' r hr hrnear')).1]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Internal (L6921). Finite running norms are continuous away from zero.
A positive time power gives a continuous extension with value zero at the initial face. -/
theorem continuousOn_scaled_deterministicContinuityNorm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T a δ : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hT : 0 < T) (hδ : 0 < δ)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hfin : deterministicContinuityNorm act B T a u < ⊤) :
    ContinuousOn (fun t => t ^ δ * (deterministicContinuityNorm act B t a u).toReal)
      (Icc 0 T) := by
  let _ := hT
  let N (t : ℝ) := deterministicContinuityNorm act B t a u
  let p (j : Fin 3) (t : ℝ) := t ^ ((((j : ℕ) : ℝ) + a) / 2)
  let W (j : Fin 3) (w : List (Fin 2)) (t : ℝ) :=
    weightedWordMixedNorm act B t ⊤ ⊤ (p j) u w
  let A (j : Fin 3) (t : ℝ) := ((covariantDerivativeWords j).map (fun w => W j w t)).sum
  have hN (t : ℝ) : N t = ⨆ j : Fin 3, A j t := rfl
  have hWmono (j : Fin 3) (w : List (Fin 2)) : Monotone (W j w) := by
    intro s t hst
    exact eLpNorm_mono_measure _ (Measure.restrict_mono (Ioc_subset_Ioc_right hst) le_rfl)
  have hNmono : Monotone N := by
    intro s t hst
    rw [hN, hN]
    exact iSup_mono fun j => List.sum_le_sum fun w _ => hWmono j w hst
  have hWc (j : Fin 3) (w : List (Fin 2)) (hw : w ∈ covariantDerivativeWords j) :
      ContinuousOn (W j w) (Ioc 0 T) := by
    have hWfin (t : ℝ) (ht : t ∈ Ioc 0 T) : W j w t ≠ ⊤ :=
      ((List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map_of_mem hw)).trans_lt
        ((le_iSup (fun i => A i t) j).trans_lt
          (by rw [← hN]; exact (hNmono ht.2).trans_lt hfin))).ne
    let f (t : ℝ) (x : Torus2) := p j t • covariantDerivativeWord act (B t) (u t) w x
    let F : C(Ioc 0 T × Torus2, E) :=
      ⟨fun z => f z.1 z.2, continuousOn_weightedCovariantWord act (b := _) hB hu w⟩
    let g (s : ℝ) := ⨆ x : Torus2, ‖f s x‖
    have hg (s : Ioc 0 T) : ‖F.curry s‖ = g s := ContinuousMap.norm_eq_iSup_norm _
    have hgc : ContinuousOn g (Ioc 0 T) :=
      continuousOn_iff_continuous_domRestrict.mpr (F.curry.continuous.norm.congr hg)
    have hR := continuousOn_running_upperBound (R := fun t => (W j w t).toReal) hgc
    refine (ENNReal.continuous_ofReal.comp_continuousOn (hR ?_)).congr
      (fun t ht => (ENNReal.ofReal_toReal (hWfin t ht)).symm)
    intro t ht c
    have hsup : W j w t = ⨆ s ∈ Ioc 0 t, ENNReal.ofReal (g s) := by
      have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
      have hi : Continuous (fun s : Ioc 0 t => (⟨s, hsub s.property⟩ : Ioc 0 T)) :=
        continuous_subtype_val.subtype_mk _
      rw [show W j w t = weightedWordMixedNorm act B t ⊤ ⊤ (p j) u w from rfl,
        weightedWordMixedNorm_top_eq_biSup act ht.1 B u _ w
          (F.continuous.comp (hi.prodMap continuous_id))]
      refine iSup_congr fun s => iSup_congr fun hs => ?_
      rw [← hg ⟨s, hsub hs⟩, ofReal_norm, ContinuousMap.enorm_eq_iSup_enorm]
      rfl
    constructor
    · intro hc s hs
      have hle : ENNReal.ofReal (g s) ≤ W j w t := by
        rw [hsup]
        exact le_iSup_of_le s (le_iSup (fun _ : s ∈ Ioc 0 t => ENNReal.ofReal (g s)) hs)
      exact ((ENNReal.ofReal_le_iff_le_toReal (hWfin t ht)).mp hle).trans hc
    · intro hc
      have hc₀ : 0 ≤ c := (Real.iSup_nonneg fun _ => norm_nonneg _).trans (hc t ⟨ht.1, le_rfl⟩)
      have hle : W j w t ≤ ENNReal.ofReal c := by
        rw [hsup]
        exact iSup_le fun s => iSup_le fun hs => ENNReal.ofReal_le_ofReal (hc s hs)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hc₀)
  have hAc (j : Fin 3) : ContinuousOn (A j) (Ioc 0 T) := by
    have hList (words : List (List (Fin 2)))
        (hw : ∀ w ∈ words, w ∈ covariantDerivativeWords j) :
        ContinuousOn (fun t => (words.map (fun w => W j w t)).sum) (Ioc 0 T) := by
      induction words with
      | nil => exact continuousOn_const
      | cons w words ih =>
        exact (hWc j w (hw w List.mem_cons_self)).add
          (ih fun v hv => hw v (List.mem_cons_of_mem _ hv))
    exact hList _ fun _ hw => hw
  have hNc : ContinuousOn N (Ioc 0 T) := by
    refine (((hAc 0).sup (hAc 1)).sup (hAc 2)).congr fun t _ => ?_
    rw [hN, iSup_fin_three]
  have hp : Continuous (fun t : ℝ => t ^ δ) := Real.continuous_rpow_const hδ.le
  intro t ht
  by_cases ht₀ : t = 0
  · subst t
    change Tendsto (fun s => s ^ δ * (N s).toReal) (𝓝[Icc 0 T] (0 : ℝ))
      (𝓝 ((0 : ℝ) ^ δ * (N 0).toReal))
    simp only [Real.zero_rpow hδ.ne', zero_mul]
    refine squeeze_zero' (g := fun s => s ^ δ * (N T).toReal) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_nonneg (Real.rpow_nonneg hs.1 _) ENNReal.toReal_nonneg
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin.ne (hNmono hs.2))
        (Real.rpow_nonneg hs.1 _)
    · simpa only [ContinuousWithinAt, Real.zero_rpow hδ.ne', zero_mul] using
        (hp.continuousAt.continuousWithinAt.mul_const (N T).toReal
          (x := (0 : ℝ)) (s := Icc 0 T))
  · have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht₀)
    have hn : Ioc 0 T ∈ 𝓝[Icc 0 T] t := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hpos)] with s hs hs₀
      exact ⟨hs₀, hs.2⟩
    have hnfin := ((hNmono ht.2).trans_lt hfin).ne
    exact hp.continuousAt.continuousWithinAt.mul
      (((ENNReal.continuousAt_toReal hnfin).comp_continuousWithinAt
        (hNc t ⟨hpos, ht.2⟩)).mono_of_mem_nhdsWithin hn)

private theorem continuousOn_torus_eLpNorm_two {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} {f : ℝ → Torus2 → E}
    (hf : Continuous (fun z : Ioc 0 T × Torus2 => f z.1 z.2)) :
    ContinuousOn (fun t => eLpNorm (f t) 2 volume) (Ioc 0 T) := by
  let F : C(Ioc 0 T × Torus2, E) := ⟨_, hf⟩
  let L := ContinuousMap.toLp (E := E) 2 (volume : Measure Torus2) ℝ
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_enorm.comp (L.continuous.comp F.curry.continuous)).congr fun t => ?_
  change ‖L (F.curry t)‖ₑ = eLpNorm (f t) 2 volume
  rw [Lp.enorm_def]
  exact eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := 2) volume (F.curry t))

private theorem mixedL2_lt_top_of_rpow_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T a c : ℝ} {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp : p ≠ ⊤) (ha : -1 < a * p.toReal) (hc : 0 ≤ c)
    {f : ℝ → Torus2 → E} (hf : Continuous (fun z : Ioc 0 T × Torus2 => f z.1 z.2))
    (hbound : ∀ s ∈ Ioc 0 T, ∀ x, ‖f s x‖ ≤ c * s ^ a) :
    eLpNorm (fun s => eLpNorm (f s) 2 volume) p (volume.restrict (Ioc 0 T)) < ⊤ := by
  let v := ((volume : Measure Torus2) univ) ^ (1 / (2 : ℝ))
  have hv : v ≠ ⊤ := by dsimp only [v]; finiteness
  let d := v.toReal * c
  have hd : 0 ≤ d := mul_nonneg ENNReal.toReal_nonneg hc
  let g (s : ℝ) := d * s ^ a
  have hg : ContinuousOn g (Ioc 0 T) := continuousOn_const.mul
    (continuousOn_id.rpow_const fun _ hs => Or.inl hs.1.ne')
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  have hAE {P : ℝ → Prop} (h : ∀ s ∈ Ioc 0 T, P s) : ∀ᵐ s ∂μ, P s :=
    ae_restrict_of_forall_mem measurableSet_Ioc h
  have hGM := hg.aestronglyMeasurable (μ := volume) measurableSet_Ioc
  have hInt : IntegrableOn (fun s : ℝ => d ^ p.toReal * s ^ (a * p.toReal)) (Ioc 0 T) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) ha).const_mul (d ^ p.toReal)).1
  have hG : eLpNorm g p μ < ⊤ := by
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp₀ hp hGM).mpr
    rw [lintegral_congr_ae (hAE fun s hs => ?_)]
    · exact (hasFiniteIntegral_iff_ofReal (hAE fun s hs => mul_nonneg
        (Real.rpow_nonneg hd _) (Real.rpow_nonneg hs.1.le _))).mp hInt.2
    · have hsg := mul_nonneg hd (Real.rpow_nonneg hs.1.le a)
      rw [← ofReal_norm, Real.norm_of_nonneg hsg,
        ENNReal.ofReal_rpow_of_nonneg hsg ENNReal.toReal_nonneg]
      simp only [Real.mul_rpow hd (Real.rpow_nonneg hs.1.le _), Real.rpow_mul hs.1.le]
  refine (eLpNorm_mono_enorm_ae
    ((continuousOn_torus_eLpNorm_two hf).aestronglyMeasurable measurableSet_Ioc)
    (hAE fun s hs => ?_)).trans_lt hG
  have hfs : Continuous (f s) := hf.comp
    ((continuous_const (y := (⟨s, hs⟩ : Ioc 0 T))).prodMk continuous_id)
  rw [enorm_eq_self, ← ofReal_norm,
    Real.norm_of_nonneg (mul_nonneg hd (Real.rpow_nonneg hs.1.le _))]
  refine (eLpNorm_le_of_ae_bound hfs.aestronglyMeasurable (ae_of_all _ (hbound s hs))).trans_eq ?_
  rw [ENNReal.toReal_ofNat, inv_eq_one_div]
  rw [show ((volume : Measure Torus2) univ) ^ (1 / (2 : ℝ)) = v from rfl,
    ← ENNReal.ofReal_toReal hv, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  congr 1
  dsimp only [g, d]
  ring

private theorem continuousOn_system_zeroTrace {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} (hT : 0 ≤ T) {u : ℝ → Torus2 → E} (h₀ : u 0 = 0)
    (hu : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (htrace : HasUniformZeroInitialTrace T u) :
    ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2)) (Icc 0 T ×ˢ univ) := by
  have hsplit : Icc (0 : ℝ) T = {0} ∪ Ioc 0 T := by
    ext s
    simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
    exact ⟨fun hs => hs.1.eq_or_lt.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h, hs.2⟩),
      fun hs => hs.elim (fun h => by subst s; exact ⟨le_rfl, hT⟩)
        (fun h => ⟨h.1.le, h.2⟩)⟩
  rintro ⟨s, x⟩ ⟨hs, hx⟩
  by_cases hs₀ : s = 0
  · subst s
    rw [hsplit, union_prod, continuousWithinAt_union]
    constructor
    · apply (continuousWithinAt_const (b := (0 : E))).congr
      · rintro ⟨s, y⟩ ⟨hs, _⟩
        have hs₀ : s = 0 := hs
        exact hs₀ ▸ congrFun h₀ _
      · exact congrFun h₀ _
    · change Tendsto (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
        (𝓝[Ioc 0 T ×ˢ univ] (0, x)) (𝓝 (u 0 (torusProj x)))
      rw [h₀, Pi.zero_apply, tendsto_zero_iff_enorm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (htrace.comp (continuous_fst.continuousWithinAt.tendsto_nhdsWithin
          (fun _ h => h.1))) (Eventually.of_forall fun _ => zero_le) ?_
      exact Eventually.of_forall fun z => le_iSup (fun y => ‖u z.1 y‖ₑ) (torusProj z.2)
  · have hs' : s ∈ Ioc 0 T := ⟨lt_of_le_of_ne hs.1 (Ne.symm hs₀), hs.2⟩
    apply (hu (s, x) ⟨hs', hx⟩).mono_of_mem_nhdsWithin
    have hpos : ∀ᶠ z : ℝ × (Fin 2 → ℝ) in 𝓝 (s, x), 0 < z.1 :=
      continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hs'.1)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hpos] with z hz hz₀
    exact ⟨⟨hz₀, hz.1.2⟩, hz.2⟩

private theorem system_covD_oneForm_apply (S : YMHSetting n 𝔤 V) (B : Torus2 → OneFormVal 𝔤)
    {C : Torus2 → OneFormVal 𝔤} (hC : ContDiff ℝ 1 (C ∘ torusProj))
    (i j : Fin 2) (x : Torus2) :
    covD (oneFormAct S.bracket) B i C x j = covD S.bracket B i (fun y => C y j) x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hC' := hC.differentiable one_ne_zero y
  have hP := P.hasFDerivAt.comp y hC'.hasFDerivAt
  change HasFDerivAt ((fun z => C z j) ∘ torusProj) _ y at hP
  change torusPartial i C (torusProj y) j + _ = torusPartial i (fun z => C z j) (torusProj y) + _
  rw [torusPartial_torusProj hC', torusPartial_torusProj hP.differentiableAt, hP.fderiv]
  rfl

omit [FiniteDimensional ℝ 𝔤] in
private theorem norm_covD_le_system_jet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : Torus2 → OneFormVal 𝔤) (u : Torus2 → E)
    (x : Torus2) (i : Fin 2) :
    ‖covD act B i u x‖ ≤ deterministicForceJetSize act B u x 1 := by
  fin_cases i <;>
    simp [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord]

private theorem contDiffOn_system_higgsCurrent (S : YMHSetting n 𝔤 V)
    {T : ℝ} {A : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => A z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => H z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      deterministicHiggsCurrent S (A z.1) (H z.1) (torusProj z.2)) (Ioc 0 T ×ˢ univ) := by
  apply contDiffOn_of_locally_contDiffOn
  intro z hz
  have ha : z.1 / 2 < z.1 := half_lt_self hz.1.1
  have hsub : Icc (z.1 / 2) T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (fun _ ht => ⟨(half_pos hz.1.1).trans_le ht.1, ht.2⟩) Subset.rfl
  refine ⟨Ioi (z.1 / 2) ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨ha, mem_univ _⟩, ?_⟩
  refine ContDiffOn.mono (s := Icc (z.1 / 2) T ×ˢ univ) ?_
    (fun _ ht => ⟨⟨ht.2.1.le, ht.1.1.2⟩, ht.1.2⟩)
  apply contDiffOn_piLp'
  intro i
  let bilinear := ((TensorProduct.mk ℝ V V).compr₂ (bil S)).toContinuousBilinearMap
  exact (bilinear.contDiff.comp_contDiffOn (hH.mono hsub)).clm_apply
    (contDiffOn_covD_torusLift (higgsAct S) (ha.trans_le hz.1.2) (m := (⊤ : ℕ∞))
      (hA.mono hsub) (by simpa using hH.mono hsub) i)

/-- Internal (L6735–6736, L6967–6991). Lift finite continuity norms and the absorption
margin to the weighted L² bound for the actual current. -/
theorem eventually_exists_deterministicSystem_energy_le_of_small (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ E K : ℝ, 0 < E ∧ 0 < K ∧
      ∀ {κ T : ℝ}, 0 < κ → κ < 1 / 2 → 0 < T → T ≤ 1 →
      ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
        {H : ℝ → Torus2 → V} {H₀ : TestDual V},
      IsDeterministicBackground S κ T B₀ B → IsDeterministicSystemSol S T B C H H₀ →
      C 0 = 0 →
      let M := deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C
      let P := deterministicContinuityNorm (higgsAct S) B T κ H
      let q := ENNReal.ofReal (Real.sqrt T) * M
      let F := fun s => curvature S (B s)
      let G := gronwallFactor C₀ F 0 T
      M < ⊤ → P < ⊤ → ENNReal.ofReal E * (q + q ^ 2) * G ≤ 1 / 2 →
      higgsCurrentForceNorm S T B C H < ⊤ ∧
        connectionEnergyNorm S T B C ≤
          ENNReal.ofReal K * G * (1 + curvNorm S B F 0 T 0) * higgsCurrentForceNorm S T B C H := by
  filter_upwards [eventually_exists_deterministicConnection_weightedL2_le_of_small S] with C₀ hD07
  obtain ⟨K, hK, hD07⟩ := hD07
  refine ⟨K, 2 * K, hK, by positivity, ?_⟩
  intro κ T hκ hκ' hT hT₁ B₀ B C H H₀ hB hSol hzero M P q F G hM hP hsmall
  obtain ⟨_, hC, hH, hTrace, _⟩ := hSol
  let act := oneFormAct S.bracket
  let J (s : ℝ) := deterministicHiggsCurrent S (B s + C s) (H s)
  let m := M.toReal
  let p := P.toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hp : 0 ≤ p := ENNReal.toReal_nonneg
  have hFlow := hB.1.2.1
  have hJ := contDiffOn_system_higgsCurrent S (A := B + C) (hFlow.1.add hC.1) hH.1
  have hJc : Continuous (fun z : Ioc 0 T × Torus2 => J z.1 z.2) :=
    continuous_torusLift_slab (f := J) hJ.continuousOn
  have hC₀ := continuousOn_system_zeroTrace hT.le hzero hC.1.continuousOn hTrace
  have hCF (s : ℝ) (hs : s ∈ Ioc 0 T) : ContDiff ℝ 1 (C s ∘ torusProj) :=
    contDiff_torusLift_slice (hC.1.of_le (by simp)) hs
  have hSizeC (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) : ‖C s x‖ ≤ m ∧
      ∀ i : Fin 2, ‖covD act (B s) i (C s) x‖ ≤ m * s ^ (-(1 / 2 : ℝ)) := by
    have hJet (j : ℕ) (hj : j ≤ 2) :=
      deterministicJet_le_of_continuityNorm_ne_top act hT hFlow.1 hC.1 hM.ne hj hs x
    refine ⟨?_, fun i => (norm_covD_le_system_jet act (B s) (C s) x i).trans ?_⟩
    · simpa only [forceJetSize_at_zero, Nat.cast_zero, add_zero, neg_zero, zero_div,
        Real.rpow_zero, mul_one] using hJet 0 (by decide)
    · simpa only [Nat.cast_one, add_zero, neg_div] using hJet 1 (by decide)
  have hEnv (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) : ‖C s x‖ ≤ m ∧
      ∀ i j : Fin 2, Real.sqrt s * ‖covD S.bracket (B s) i (fun y => C s y j) x‖ ≤ m := by
    refine ⟨(hSizeC s hs x).1, fun i j => ?_⟩
    rw [← system_covD_oneForm_apply S (B s) (hCF s hs) i j x, Real.sqrt_eq_rpow]
    refine (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ j).trans
      ((hSizeC s hs x).2 i)) (Real.rpow_nonneg hs.1.le _)).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add hs.1, add_neg_cancel, Real.rpow_zero, mul_one]
  let d := 2 * symhBilConst S * (1 + symhRhoConst S * m) * p ^ 2
  have hb := symhBilConst_nonneg S
  have hρ := symhRhoConst_nonneg S
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hJbound (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) : ‖J s x‖ ≤ d * s ^ (-(1 / 2 + κ)) := by
    let a := higgsAct S
    have hJet (j : ℕ) (hj : j ≤ 2) :=
      deterministicJet_le_of_continuityNorm_ne_top a hT hFlow.1 hH.1 hP.ne hj hs x
    have hV : ‖H s x‖ ≤ p * s ^ (-(κ / 2)) := by
      simpa only [forceJetSize_at_zero, Nat.cast_zero, zero_add, neg_div] using
        hJet 0 (by decide)
    have hG' (i : Fin 2) : ‖covD a (B s + C s) i (H s) x‖ ≤
        (1 + symhRhoConst S * m) * (p * s ^ (-((1 + κ) / 2))) := by
      have hGrad := (norm_covD_le_system_jet a (B s) (H s) x i).trans
        (by simpa only [Nat.cast_one, neg_div] using hJet 1 (by decide))
      have hPow := Real.rpow_le_rpow_of_exponent_ge hs.1 (hs.2.trans hT₁)
        (show -((1 + κ) / 2) ≤ -(κ / 2) by linarith)
      have hRep : ‖a (C s x i) (H s x)‖ ≤
          symhRhoConst S * m * (p * s ^ (-((1 + κ) / 2))) := by
        refine (norm_symhRhoStar_le S _ _).trans ?_
        gcongr
        · exact (PiLp.norm_apply_le _ i).trans (hSizeC s hs x).1
        · exact hV.trans (mul_le_mul_of_nonneg_left hPow hp)
      rw [covD_add_connection]
      exact (norm_add_le _ _).trans ((add_le_add hGrad hRep).trans_eq (by ring))
    have hi (i : Fin 2) : ‖J s x i‖ ≤
        symhBilConst S * (p * s ^ (-(κ / 2))) *
          ((1 + symhRhoConst S * m) * (p * s ^ (-((1 + κ) / 2)))) := by
      refine (norm_symhBil_tmul_le S _ _).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left hV hb) (hG' i) (norm_nonneg _)
        (mul_nonneg hb (mul_nonneg hp (Real.rpow_nonneg hs.1.le _)))
    calc
      ‖J s x‖ ≤ ‖J s x 0‖ + ‖J s x 1‖ := norm_oneFormVal_le _
      _ ≤ _ := (add_le_add (hi 0) (hi 1)).trans_eq (by
        dsimp only [d]
        rw [show -(1 / 2 + κ) = -(κ / 2) + -((1 + κ) / 2) by ring, Real.rpow_add hs.1]
        ring)
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  let A := eLpNorm (fun s => eLpNorm (J s) 2 volume) 1 μ
  let D := eLpNorm (fun s => eLpNorm (fun x => Real.sqrt s • J s x) 2 volume) 2 μ
  have hA : A < ⊤ := mixedL2_lt_top_of_rpow_bound one_ne_zero ENNReal.one_ne_top
    (by simp; linarith) hd hJc hJbound
  have hD : D < ⊤ := by
    refine mixedL2_lt_top_of_rpow_bound (a := -κ) (by norm_num) ENNReal.ofNat_ne_top
      (by norm_num; linarith) hd ((Real.continuous_sqrt.comp
        (continuous_subtype_val.comp continuous_fst)).smul hJc) fun s hs x => ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]
    refine (mul_le_mul_of_nonneg_left (hJbound s hs x) (Real.rpow_nonneg hs.1.le _)).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add hs.1, show 1 / 2 + -(1 / 2 + κ) = -κ by ring]
  have hCurrent : higgsCurrentForceNorm S T B C H = A + D := by
    simp [higgsCurrentForceNorm, weightedDerivativeMixedNorm, weightedWordMixedNorm,
      covariantDerivativeWords, covariantDerivativeWord, J, A, D, μ, Real.sqrt_eq_rpow]
  have hAbsorb : ENNReal.ofReal (K * (Real.sqrt T * m + T * m ^ 2)) * G ≤ 1 / 2 := by
    have hq : ENNReal.ofReal (Real.sqrt T * m) = q := by
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_toReal hM.ne]
    rw [show T * m ^ 2 = (Real.sqrt T * m) ^ 2 by rw [mul_pow, Real.sq_sqrt hT.le],
      ENNReal.ofReal_mul hK.le, ENNReal.ofReal_add (by positivity) (sq_nonneg _),
      ENNReal.ofReal_pow (by positivity), hq]
    exact hsmall
  have hFin := (deterministicBackground_losses_lt_top (C₀ := C₀) S hκ hκ' hT hT₁ hB).1 0
  have hEnergy := hD07 hT hFlow hFin (J := J) (show IsClassicalSolOn _ (Ioc 0 T) C from hC)
    (hJ.of_le (by simp)) hC₀ hzero hm hEnv hAbsorb hA hD
  let U := ENNReal.ofReal K * G * (1 + curvNorm S B F 0 T 0) * (A + D)
  have hTop {f : ℝ → Torus2 → OneFormVal 𝔤}
      (hf : Continuous (fun z : Ioc 0 T × Torus2 => f z.1 z.2))
      (h : ∀ s ∈ Ioc 0 T, eLpNorm (f s) 2 volume ≤ U) :
      eLpNorm (fun s => eLpNorm (f s) 2 volume) ⊤ μ ≤ U := by
    rw [eLpNorm_exponent_top ((continuousOn_torus_eLpNorm_two hf).aestronglyMeasurable
      measurableSet_Ioc)]
    exact eLpNormEssSup_le_of_ae_enorm_bound (ae_restrict_of_forall_mem measurableSet_Ioc
      (fun s hs => by simpa only [enorm_eq_self] using h s hs))
  have h₀ : weightedWordMixedNorm act B T ⊤ 2 (fun _ => 1) C [] ≤ U := by
    simpa [weightedWordMixedNorm, covariantDerivativeWord, μ] using
      hTop (continuous_torusLift_slab (f := C) hC.1.continuousOn)
        (fun s hs => le_add_right le_rfl |>.trans (hEnergy s hs))
  have h₁ (i : Fin 2) : weightedWordMixedNorm act B T ⊤ 2 (fun s => s ^ (1 / 2 : ℝ)) C [i] ≤ U := by
    let f (s : ℝ) (x : Torus2) := s ^ (1 / 2 : ℝ) • covD act (B s) i (C s) x
    have hf : Continuous (fun z : Ioc 0 T × Torus2 => f z.1 z.2) :=
      continuousOn_weightedCovariantWord act (b := 1 / 2) hFlow.1 hC.1 [i]
    refine hTop hf fun s hs => ?_
    have hfs : Continuous (f s) := hf.comp
      ((continuous_const (y := (⟨s, hs⟩ : Ioc 0 T))).prodMk continuous_id)
    refine (eLpNorm_mono_ae hfs.aestronglyMeasurable (ae_of_all _ fun x => ?_)).trans
      ((le_add_left le_rfl).trans (hEnergy s hs))
    rw [show f s x = Real.sqrt s • covD act (B s) i (C s) x by simp only [f, Real.sqrt_eq_rpow],
      norm_smul, norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    let W := covariantGradientOneForm S.bracket (B s) (C s) x
    rw [PiLp.norm_sq_eq_of_L2 _ (covD act (B s) i (C s) x), PiLp.norm_sq_eq_of_L2 _ W]
    exact Finset.sum_le_sum fun j _ => by
      rw [system_covD_oneForm_apply S (B s) (hCF s hs) i j x]
      exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (W j) i) 2
  rw [hCurrent]
  refine ⟨ENNReal.add_lt_top.mpr ⟨hA, hD⟩, ?_⟩
  have hBound : connectionEnergyNorm S T B C ≤ U + U := by
    refine iSup_le fun j => ?_
    fin_cases j
    · simpa [weightedDerivativeMixedNorm, covariantDerivativeWords] using
        h₀.trans (le_add_right le_rfl : U ≤ U + U)
    · simpa [weightedDerivativeMixedNorm, covariantDerivativeWords] using add_le_add (h₁ 0) (h₁ 1)
  refine hBound.trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  dsimp only [U]
  ring

/-- Internal (L6921, L7054–7057). The affine remainder `H − L − Lreg` of a finite-norm §5 solution
has uniform zero initial trace. -/
theorem deterministicHiggs_affineRemainder_hasUniformZeroInitialTrace (S : YMHSetting n 𝔤 V) :
    ∀ {κ T : ℝ}, 0 < κ → κ < 1 / 2 → 0 < T → T ≤ 1 →
    ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
      {H L Lreg : ℝ → Torus2 → V} {H₀ Hrough₀ : TestDual V},
    IsDeterministicBackground S κ T B₀ B →
    IsDeterministicSystemSol S T B C H H₀ →
    IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ L →
    IsCovHeatPropagation (higgsAct S) κ T B (H₀ - Hrough₀) Lreg →
    deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ →
    deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ →
    HasUniformZeroInitialTrace T (higgsRemainder H L Lreg) := by
  intro κ T hκ hκ' hT hT₁ B₀ B C H L Lreg H₀ Hrough₀ hB hSol hL hLreg hM hP
  have hFlow := hB.1.2.1
  obtain ⟨_, hC, hH, _, hHtrace⟩ := (isDeterministicSystemSol_iff_isExpanded S hFlow).mp hSol
  let G (t : ℝ) := deterministicHiggsForce S (B t) (C t) (H t)
  have hR := forcedHiggs_sub_propagation S hFlow (G := G) hH hL.1
  have hu := forcedHiggs_sub_propagation S hFlow hR hLreg.1
  have hκ₂ : κ ≤ 2 := by linarith
  have hTrace : HasWeakInitialTrace T (higgsRemainder H L Lreg) (0 : TestDual V) := by
    have hTraceR := weakTrace_higgs_sub hHtrace
      (weakTrace_of_higgsPropagation S hκ hκ₂ hT hL) hH.1 hL.1.1
    simpa only [higgsRemainder, regularHiggs, sub_self] using
      weakTrace_higgs_sub hTraceR (weakTrace_of_higgsPropagation S hκ hκ₂ hT hLreg) hR.1 hLreg.1.1
  let M := (deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C).toReal
  let P := (deterministicContinuityNorm (higgsAct S) B T κ H).toReal
  have hSmooth (t : ℝ) (ht : t ∈ Ioc 0 T) : ContDiff ℝ 1 (B t ∘ torusProj) ∧
      ContDiff ℝ 2 (C t ∘ torusProj) ∧ ContDiff ℝ 2 (H t ∘ torusProj) :=
    ⟨contDiff_torusLift_slice (hFlow.1.of_le (by simp)) ht,
      contDiff_torusLift_slice (hC.1.of_le (by simp)) ht,
      contDiff_torusLift_slice (hH.1.of_le (by simp)) ht⟩
  have hJets (j : ℕ) (hj : j ≤ 2) (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      deterministicForceJetSize (oneFormAct S.bracket) (B t) (C t) x j ≤ M * t ^ (-(j : ℝ) / 2) ∧
      deterministicForceJetSize (higgsAct S) (B t) (H t) x j ≤
        P * t ^ (-((j : ℝ) + κ) / 2) := by
    refine ⟨?_, deterministicJet_le_of_continuityNorm_ne_top (higgsAct S) hT hFlow.1 hH.1
      hP.ne hj ht x⟩
    simpa only [add_zero] using
      deterministicJet_le_of_continuityNorm_ne_top (oneFormAct S.bracket) hT hFlow.1 hC.1
        hM.ne hj ht x
  obtain ⟨A, hA, hGsize⟩ := exists_higgsForce_size_le S hκ hκ' hT₁
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hSmooth hJets
  obtain ⟨K, hK⟩ := hL.2.2
  obtain ⟨Kreg, hKreg⟩ := hLreg.2.2
  let D := P + max K 0 + max Kreg 0
  have hSize (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      ‖higgsRemainder H L Lreg t x‖ ≤ D * t ^ (-(κ / 2)) := by
    have hHt : ‖H t x‖ ≤ P * t ^ (-(κ / 2)) := by
      simpa only [Nat.cast_zero, zero_add, neg_div, forceJetSize_at_zero] using
        (hJets 0 (by decide) t ht x).2
    have hLt := le_rpow_unweight ht.1 ((hK t ht x).trans (le_max_left K 0))
    have hLrt := le_rpow_unweight ht.1 ((hKreg t ht x).trans (le_max_left Kreg 0))
    change ‖H t x - L t x - Lreg t x‖ ≤ _
    simpa only [D, add_mul] using
      (norm_sub_le (H t x - L t x) (Lreg t x)).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add hHt hLt)) hLrt)
  obtain ⟨_, _, hDecay⟩ := exists_deterministicForcedHiggs_uniformDecay_of_weakZero S
    hκ hκ' hT hT₁ (β := (1 + κ) / 2) (by linarith) (by linarith) (by positivity) hA
    hB hu (contDiffOn_deterministicHiggsForce S hFlow.1 hC.1 hH.1) hTrace hSize hGsize
  exact uniformZeroTrace_of_higgsDecay (lt_min (by linarith) (by linarith)) hDecay

end YangMillsGlobal.Proofs

end
