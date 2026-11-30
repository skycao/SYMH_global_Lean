/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedContracts

import YangMillsGlobal.Deterministic.SystemShortTimeRegularity
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagationCurv
import YangMillsGlobal.Frozen.Section5.DeterministicSystemExistence
import YangMillsGlobal.Frozen.Section5.DeterministicSystemUniqueness
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Global.OneStepEstimates
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvaturePropagationKernelPairing
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.Stochastic.CylindricalLollipopCurvatureUniform
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.RoughComparison
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Curvature bounds for the modified midpoint transfer -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

open Proofs

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

omit [FiniteDimensional ℝ 𝔤] in
private theorem componentContDiff {A : Torus2 → Conn} {k : ℕ∞}
    (hA : ContDiff ℝ k (A ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ k ((fun x => A x j) ∘ torusProj) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hA

private theorem covD_oneFormAct_apply (S : YMHSetting n 𝔤 V)
    (B : Torus2 → Conn) {v : Torus2 → Conn} (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (i j : Fin 2) (x : Torus2) :
    covD (oneFormAct S.bracket) B i v x j = covD S.bracket B i (fun y => v y j) x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hv' := hv.differentiable one_ne_zero y
  have hp := p.hasFDerivAt.comp y hv'.hasFDerivAt
  change HasFDerivAt ((fun z => v z j) ∘ torusProj) _ y at hp
  change torusPartial i v (torusProj y) j + _ =
    torusPartial i (fun z => v z j) (torusProj y) + _
  rw [torusPartial_torusProj hv', torusPartial_torusProj hp.differentiableAt, hp.fderiv]
  rfl

private theorem background_of_initialClass (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    {A₀ : TestDual Conn} {B : ℝ → Torus2 → Conn}
    (hB : IsInitialClassFlow S κ T A₀ B) : IsDeterministicBackground S κ T A₀ B := by
  obtain ⟨hFlow, ⟨M, hM⟩, N, hN⟩ := hB
  refine ⟨hFlow, ?_, ?_⟩
  · apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := M))
    refine iSup₂_le fun t ht => iSup_le fun x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [twoFormNorm_curvature_eq_norm] using hM t ht x
  · apply ENNReal.sum_lt_top.mpr
    intro i _
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := N))
    refine iSup₂_le fun t ht => iSup_le fun x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
      show 1 + κ / 2 = (2 + κ) / 2 by ring]
    apply ENNReal.ofReal_le_ofReal
    have h := hN t ht x
    rw [Proofs.norm_covDivCurvature_eq_norm_covariantGradient_curvature01] at h
    exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _)
      (Real.rpow_nonneg ht.1.le _)).trans h

private theorem carrierBounds (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∀ {γ₀ : ℝ},
      0 < 1 / 2 - (rOf ϰ)⁻¹ - γ₀⁻¹ - deltaLossOf ϰ →
      0 < (1 - kappaOf ϰ) / 2 - γ₀⁻¹ - deltaLossOf ϰ →
      2 / rOf ϰ ≤ kappaOf ϰ → deltaLossOf ϰ ∈ Icc 0 1 →
      ∃ e > (0 : ℝ), ∃ M > (0 : ℝ),
        ∀ {a : ℝ} {T : ℝ≥0} {z : Split 𝔤 V} {d : Prepared S},
          0 < (T : ℝ) → (T : ℝ) ≤ 1 → (T : ℝ) ≤ e →
          IsPrepared S ϰ T z d → PreparedSlabBounds S C₀ ϰ a γ₀ T z d →
          (∀ x, ‖d.C T x‖ ≤ M * (T : ℝ) ^ (-1 / 2 : ℝ)) ∧
          (∀ x, ‖curvature S (d.B T + d.C T) x 0 1‖ ≤ M * (T : ℝ) ^ (-2 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), exists_deterministicSystemSol_with_estimates S]
    with C₀ hC₀ hExist
  filter_upwards [hExist, deterministicSystemSol_eqOn_of_continuityNorm_lt_top S]
    with ϰ hExist hUnique
  intro γ₀ hSmallA hSmallR hr hδ
  obtain ⟨c, hc, K, hK, hExist⟩ := hExist
  obtain ⟨e, he, hSmall⟩ := AdmissibleRestart.exists_higgs_smallness_threshold
    hc.1 hSmallA hSmallR
  let b := ‖S.bracket.toContinuousBilinearMap‖
  let M := 1 + 4 * K + b * (2 * K) ^ 2
  have hM : 0 < M := by dsimp [M, b]; positivity
  refine ⟨e, he, M, hM, ?_⟩
  intro a T z d hT hT₁ hTe hP hSlab
  let t : ℝ := T
  have ht : t ∈ Ioc 0 t := ⟨hT, le_rfl⟩
  obtain ⟨_, _, _, _, _, _, _, _, hB, _, _, _, hSol, hNC, hNH, _⟩ := hP
  obtain ⟨_, hLoss, hSplit, hData, _⟩ := hSlab
  have hTen := AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ t d.B
  have hLoss' := hTen.trans hLoss
  have hBg := background_of_initialClass S hB
  have hA := (le_max_left _ _).trans hData
  have hR := (le_max_right _ _).trans hData
  have hSmallness : deterministicSmallness S C₀ (kappaOf ϰ) (rOf ϰ) t d.B
      (fun x => S.ρ (d.g 0 x) (z.Hplus x)) d.Hrough ≤ ENNReal.ofReal c := by
    simpa only [deterministicSmallness, one_div] using hSmall hT hTe hLoss' hA hR
  obtain ⟨C, H, hSol', _, _, hC, hH, _⟩ := hExist hT hT₁ hBg hSplit hSmallness
  have hCfin := hC.trans_lt (by
    apply ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (hLoss'.trans_lt ENNReal.ofReal_lt_top))
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.pow_lt_top (hA.trans_lt ENNReal.ofReal_lt_top)),
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.pow_lt_top (hR.trans_lt ENNReal.ofReal_lt_top))⟩)
  let F := fun s => curvature S (d.B s)
  have hCurv (j : ℕ) (hj : j ≤ 2) (k : ℕ) (hk : k ≤ 10) :
      (1 + curvNorm S d.B F 0 t j) ^ k ≤ gronwallPertLoss S C₀ t d.B 10 :=
    (pow_le_pow_left' (add_le_add_right (curvNorm_mono_k S d.B F 0 t hj) 1) k).trans
      ((pow_le_pow_right₀ le_self_add hk).trans
        (le_mul_of_one_le_left' (one_le_gronwallFactor hC₀ F 0 t)))
  have hHfin := hH.trans_lt (by
    apply ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (((hCurv 1 (by decide) 2 (by decide)).trans hLoss').trans_lt ENNReal.ofReal_lt_top))
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hA.trans_lt ENNReal.ofReal_lt_top),
        hR.trans_lt ENNReal.ofReal_lt_top⟩)
  have hEq := hUnique hT hT₁ hBg hSol hSol' hNC hCfin hNH hHfin t ht
  have hN : deterministicContinuityNorm (oneFormAct S.bracket) d.B t 0 C ≤
      ENNReal.ofReal (2 * K * t ^ (-1 / 2 : ℝ)) := by
    have hpow : ENNReal.ofReal (t ^ (1 / 2 - 2 / rOf ϰ)) ≤
        ENNReal.ofReal (t ^ (1 / 2 - kappaOf ϰ)) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith))
    have hMul (p q : ℝ) :
        ENNReal.ofReal (t ^ p) * ENNReal.ofReal (t ^ q) = ENNReal.ofReal (t ^ (p + q)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT]
    have hSq : ENNReal.ofReal (t ^ (-γ₀⁻¹)) ^ (2 : ℕ) =
        ENNReal.ofReal (t ^ (-2 * γ₀⁻¹)) := by
      rw [pow_two, hMul]
      congr 2
      ring
    refine hC.trans ((mul_le_mul' (mul_le_mul' le_rfl hLoss') (add_le_add
      (mul_le_mul' hpow ((pow_le_pow_left' hA 2).trans_eq hSq))
      (mul_le_mul' le_rfl ((pow_le_pow_left' hR 2).trans_eq hSq)))).trans ?_)
    rw [hMul, ← two_mul, show ∀ x y z : ℝ≥0∞, x * y * (2 * z) = (2 * x) * (y * z) by
      intros; ac_rfl, hMul, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith [hδ.1])) (by positivity))
  have hFlow := hB.1.2.1
  have hBs := contDiff_torusLift_slice hFlow.1 ht
  have hCs := contDiff_torusLift_slice hSol'.2.1.1 ht
  have hSize (x : Torus2) : ‖C t x‖ ≤ 2 * K * t ^ (-1 / 2 : ℝ) := by
    have hJet := Proofs.shortTime_weightedForceJet_le_of_continuityNorm (oneFormAct S.bracket) hT
      hFlow.1 hSol'.2.1.1 hCfin t ht x 0
    have hValue := hJet.trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top hN)
    simpa (disch := positivity) [deterministicForceJetSize, covariantDerivativeWords,
      covariantDerivativeWord, ENNReal.toReal_ofReal] using hValue
  have hGrad (i j : Fin 2) (x : Torus2) :
      ‖covD S.bracket (d.B t) i (fun y => C t y j) x‖ ≤ 2 * K * t ^ (-1 : ℝ) := by
    have hJet := Proofs.shortTime_weightedForceJet_le_of_continuityNorm (oneFormAct S.bracket) hT
      hFlow.1 hSol'.2.1.1 hCfin t ht x 1
    have hWord : ‖covD (oneFormAct S.bracket) (d.B t) i (C t) x‖ ≤
        deterministicForceJetSize (oneFormAct S.bracket) (d.B t) (C t) x 1 := by
      unfold deterministicForceJetSize
      refine List.single_le_sum (fun _ hm => ?_) _
        (List.mem_map.mpr ⟨[i], mem_covariantDerivativeWords_iff.mpr rfl, rfl⟩)
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
      exact norm_nonneg _
    have hWeighted := (mul_le_mul_of_nonneg_left hWord (Real.rpow_nonneg hT.le (1 / 2))).trans
      (show t ^ (1 / 2 : ℝ) * _ ≤ _ from by
        simpa only [Fin.val_one, Nat.cast_one, add_zero] using hJet)
    rw [← covD_oneFormAct_apply S (d.B t) (hCs.of_le (by simp))]
    apply (PiLp.norm_apply_le _ j).trans
    rw [← show (-1 / 2 : ℝ) - (1 / 2) = -1 by norm_num, Real.rpow_sub hT, ← mul_div_assoc]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hT _)).mpr
    rw [mul_comm]
    exact hWeighted.trans (hN |> ENNReal.toReal_mono ENNReal.ofReal_ne_top |>.trans_eq
      (ENNReal.toReal_ofReal (by positivity)))
  have hBase (x : Torus2) : twoFormNorm (curvature S (d.B t) x) ≤ t ^ (-2 : ℝ) := by
    have hZero : 1 + curvNorm S d.B F 0 t 0 ≤ gronwallPertLoss S C₀ t d.B 10 := by
      simpa only [pow_one] using hCurv 0 (by decide) 1 (by decide)
    have hCurv₀ := le_add_self.trans (hZero.trans hLoss')
    refine ((ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hT.le _)).mp ?_)
    calc
      _ ≤ ENNReal.ofReal t⁻¹ * curvNorm S d.B F 0 t 0 :=
        (le_iSup (fun y => ENNReal.ofReal (twoFormNorm (curvature S (d.B t) y))) x).trans
          (iSup_twoFormNorm_curvature_le_inv_mul_curvNorm S hFlow ht)
      _ ≤ ENNReal.ofReal t⁻¹ * ENNReal.ofReal (t ^ (-deltaLossOf ϰ)) :=
        mul_le_mul' le_rfl hCurv₀
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hT.le), ← Real.rpow_neg_one t,
          ← Real.rpow_add hT]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT hT₁
          (by linarith [hδ.2]))
  have hone : t ^ (-1 : ℝ) ≤ t ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by norm_num)
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [hEq.1]
    have hKM : 2 * K ≤ M := by
      dsimp only [M]
      linarith [mul_nonneg (show 0 ≤ b from norm_nonneg S.bracket.toContinuousBilinearMap)
        (sq_nonneg (2 * K))]
    exact (hSize x).trans (mul_le_mul_of_nonneg_right hKM (by positivity))
  · rw [hEq.1, ← twoFormNorm_curvature_eq_norm]
    refine (twoFormNorm_curvature_add_le S
      (fun j => (componentContDiff hBs j).differentiable (by simp))
      (fun j => (componentContDiff hCs j).differentiable (by simp)) (hSize x)
      (fun i j => hGrad i j x)).trans ?_
    rw [mul_pow, ← Real.rpow_natCast (t ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul hT.le,
      show (-1 / 2 : ℝ) * (↑(2 : ℕ) : ℝ) = -1 by norm_num]
    calc
      _ ≤ t ^ (-2 : ℝ) + 2 * (2 * K * t ^ (-2 : ℝ)) + b * ((2 * K) ^ 2 * t ^ (-2 : ℝ)) :=
        add_le_add (add_le_add (hBase x) (by gcongr))
          (by dsimp [b]; gcongr)
      _ = _ := by dsimp only [M]; ring

private theorem linearLimit_conn_eq (S : YMHSetting n 𝔤 V) {ϰ T : ℝ}
    (hκ : 0 < kappaOf ϰ) (hκ₂ : kappaOf ϰ ≤ 2)
    {χ ρ : ℝ → ℝ} {d : Prepared S} {w : ℝ → TestDual Noise}
    {U U' : ℝ → TestDual Conn} {Z Z' : ℝ → TestDual V}
    (h : IsLinearLimit ϰ T χ ρ d.q d.p w U Z)
    (h' : IsLinearLimit ϰ T χ ρ d.q d.p w U' Z') {s : ℝ} (hs : s ∈ Ioc 0 T) :
    U s = U' s := by
  obtain ⟨_, _, _, _, A, _, hRep, hA, _⟩ := h
  obtain ⟨_, _, _, _, A', _, hRep', hA', _⟩ := h'
  apply LinearMap.ext
  intro φ
  have hs' : s ∈ Icc 0 T := Ioc_subset_Icc_self hs
  refine tendsto_nhds_unique (tendsto_apply_of_negHolderUniformLimit hκ hκ₂ hs' hA φ)
    ((tendsto_apply_of_negHolderUniformLimit hκ hκ₂ hs' hA' φ).congr fun m => ?_)
  exact congrArg (fun a => a φ)
    ((hRep' m).2.2.2.2 s hs |>.1.testDual_eq ((hRep m).2.2.2.2 s hs).1)

private theorem halfDelay_eq_half_of_ne_zero {ε δ Cchange Dec : ℝ} {T : ℝ≥0}
    (h : halfDelay ε δ Cchange Dec T ≠ 0) :
    (halfDelay ε δ Cchange Dec T : ℝ) = (T : ℝ) / 2 := by
  unfold halfDelay at h ⊢
  split_ifs at h ⊢
  · simp
  · exact (h rfl).elim

private theorem midpointJet (S : YMHSetting n 𝔤 V) {ϰ : ℝ} {T : ℝ≥0}
    (hT : 0 < (T : ℝ)) (hT₁ : (T : ℝ) ≤ 1) (hκ : 0 < kappaOf ϰ)
    (hκ' : kappaOf ϰ < 1 / 2)
    {C₀ : ℝ} {z : Split 𝔤 V} {d : Prepared S} {Bext : ℝ → Torus2 → Conn}
    (hPrep : IsCapPreparation S C₀ ϰ T z d Bext)
    {χ ρ : ℝ → ℝ} {w : ℝ → TestDual Noise} {U Uhalf : ℝ → TestDual Conn}
    {Z : ℝ → TestDual V} {v : C(Torus2, Conn)}
    (hCert : certifiedAt S ϰ T T χ ρ d Bext w)
    (hWin : ModWindowData S ϰ T ((T : ℝ) / 2) χ ρ d w U Z Uhalf v) :
    let p := kappaOf ϰ / 2 + lambda1Of ϰ
    (∀ x, ‖v x‖ ≤ (T : ℝ) ^ (-p)) ∧
    (∀ (i : Fin 2) (x : Torus2),
      ‖covDOneForm S.bracket (d.B T) i v x‖ ≤ (T : ℝ) ^ (-1 / 2 - p)) := by
  intro p
  let t : ℝ := T
  let s : ℝ := t / 2
  have hs : s ∈ Ioc 0 t := ⟨half_pos hT, half_le_self hT.le⟩
  have hts : t - s = s := by dsimp only [s]; ring
  have hsum : s + s = t := by dsimp only [s]; ring
  obtain ⟨f, hf, hfv⟩ := (hWin.2.2 hs.1).2
  change IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) (t - s)
    (fun r => d.B (s + r)) (U s) f at hf
  change f (t - s) = ⇑v at hfv
  rw [hts] at hf hfv
  obtain ⟨_, Uc, Zc, hUc, hTest⟩ := hCert
  have hNoise := linearLimit_conn_eq S hκ (by linarith) hWin.1 hUc hs
  rw [hNoise] at hf
  obtain ⟨A, hA, hA₀, _⟩ := hf.2.1
  have hu : Uc s ∈ negHolderSpace (-kappaOf ϰ) := hA₀ ▸ hA.1 0 ⟨le_rfl, hs.1.le⟩
  have hExt : IsYMFlowOn S (Ioc 0 (2 * t)) Bext := hPrep.2.2.1.1.2.1
  have hFlow : IsYMFlowOn S (Icc 0 t) (fun r => Bext (s + r)) :=
    (hExt.comp_const_add s).mono fun r hr =>
      ⟨add_pos_of_pos_of_nonneg hs.1 hr.1, by dsimp only [s]; linarith [hr.2]⟩
  obtain ⟨B₀, _, hInitial⟩ := hFlow.exists_isInitialClassFlow_of_Icc hκ hT hT₁
  obtain ⟨Ab, hab, _, hAb⟩ := hInitial.1.2.2
  obtain ⟨g, hg⟩ := (existsUnique_isCovHeatPropagationCurv S hκ hκ' hT hInitial.1.2.1
    ⟨Ab, hab, hAb⟩ hInitial.2.1 hInitial.2.2 hu).1
  have hBaseEq (r : ℝ) (hr : r ∈ Icc 0 s) : Bext (s + r) = d.B (s + r) :=
    hPrep.2.1 ⟨add_pos_of_pos_of_nonneg hs.1 hr.1, by linarith [hr.2]⟩
  have hf' : IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) s
      (fun r => Bext (s + r)) (Uc s) f := by
    refine ⟨⟨hf.1.1, fun r hr x => ?_⟩, hf.2⟩
    change HasDerivAt (fun a => f a x) (covLapCurv S S.bracket (Bext (s + r)) (f r) x) r
    rw [hBaseEq r (Ioc_subset_Icc_self (interior_subset hr))]
    exact hf.1.2 r hr x
  have hShort := hInitial.mono_horizon hs.1 hs.2
  obtain ⟨As, has, _, hAs⟩ := hShort.1.2.2
  have hEq := (existsUnique_isCovHeatPropagationCurv S hκ hκ' hs.1 hShort.1.2.1
    ⟨As, has, hAs⟩ hShort.2.1 hShort.2.2 hu).2 f g hf'
    (isPropagationFrom_of_horizon_le hs.2 hg) s ⟨hs.1, le_rfl⟩
  have hBend : Bext t = d.B t := hPrep.2.1 ⟨hT, le_rfl⟩
  have hScale (q : ℝ) (hq : -1 ≤ q) :
      s ^ q * (t ^ (-lambda1Of ϰ) / 2) ≤ t ^ (q - lambda1Of ϰ) := by
    have hhalf : (1 / 2 : ℝ) ^ q ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hq).trans_eq
        (by rw [Real.rpow_neg_one]; norm_num)
    rw [show s = t * (1 / 2) by dsimp only [s]; ring,
      Real.mul_rpow hT.le (by norm_num), sub_eq_add_neg, Real.rpow_add hT]
    calc
      _ ≤ (t ^ q * 2) * (t ^ (-lambda1Of ϰ) / 2) := by gcongr
      _ = _ := by ring
  have hPoint (i : Fin 2) (x : Torus2) :=
    transferJet_internal S hT hT₁ hκ hκ' ⟨B₀, hInitial⟩
      ((le_max_left _ _).trans hTest) hg i x
  constructor
  · intro x
    rw [← hfv, hEq]
    have hPower : -kappaOf ϰ / 2 - lambda1Of ϰ = -p := by dsimp only [p]; ring
    simpa only [hPower] using (hPoint 0 x).1.trans (hScale _ (by linarith))
  · intro i x
    rw [← hfv, hEq, ← hBend]
    have hPower : -(1 + kappaOf ϰ) / 2 - lambda1Of ϰ = -1 / 2 - p := by
      dsimp only [p]
      ring
    simpa only [hPower] using (hPoint i x).2.trans (hScale _ (by linarith))

private theorem transferCurlBracket (S : YMHSetting n 𝔤 V) {T p M : ℝ}
    (hT : 0 < T) (hM : 0 ≤ M)
    {B C v : Torus2 → Conn}
    (hC : ∀ x, ‖C x‖ ≤ M * T ^ (-1 / 2 : ℝ))
    (hv : ∀ x, ‖v x‖ ≤ T ^ (-p))
    (hDv : ∀ i : Fin 2, ∀ x, ‖covDOneForm S.bracket B i v x‖ ≤ T ^ (-1 / 2 - p)) :
    let b := ‖S.bracket.toContinuousBilinearMap‖
    (∀ x, ‖covariantCurl S (B + C) v x‖ ≤ 2 * (1 + b * M) * T ^ (-1 / 2 - p)) ∧
    ∀ x, ‖S.bracket (v x 0) (v x 1)‖ ≤ b * T ^ (-2 * p) := by
  intro b
  have hb : 0 ≤ b := norm_nonneg S.bracket.toContinuousBilinearMap
  have hV (x : Torus2) (i : Fin 2) : ‖v x i‖ ≤ T ^ (-p) :=
    (PiLp.norm_apply_le _ i).trans (hv x)
  have hD (i j : Fin 2) (x : Torus2) :
      ‖covD S.bracket (B + C) i (fun y => v y j) x‖ ≤ (1 + b * M) * T ^ (-1 / 2 - p) := by
    rw [covD_add_connection]
    have hBase : ‖covD S.bracket B i (fun y => v y j) x‖ ≤ T ^ (-1 / 2 - p) :=
      (PiLp.norm_apply_le (covDOneForm S.bracket B i v x) j).trans (hDv i x)
    have hPerturb : ‖S.bracket (C x i) (v x j)‖ ≤
        b * (M * T ^ (-1 / 2 : ℝ)) * T ^ (-p) := by
      refine (S.bracket.toContinuousBilinearMap.le_opNorm₂ _ _).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ i).trans (hC x)) hb)
        (hV x j) (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans ((add_le_add hBase hPerturb).trans_eq ?_)
    rw [← mul_assoc b M, mul_assoc (b * M), ← Real.rpow_add hT,
      show (-1 / 2 : ℝ) + -p = -1 / 2 - p by ring]
    ring
  constructor
  · intro x
    unfold covariantCurl
    exact (norm_sub_le _ _).trans ((add_le_add (hD 0 1 x) (hD 1 0 x)).trans_eq (by ring))
  · intro x
    refine (S.bracket.toContinuousBilinearMap.le_opNorm₂ _ _).trans ?_
    calc
      _ ≤ b * T ^ (-p) * T ^ (-p) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hV x 0) hb) (hV x 1)
          (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hT, show -p + -p = -2 * p by ring]

private theorem curvatureSquare_eq_integral (S : YMHSetting n 𝔤 V)
    {A : Torus2 → Conn} (hA : ContDiff ℝ 1 (A ∘ torusProj)) :
    curvatureL2 S A ^ 2 = ∫ x, ‖curvature S A x 0 1‖ ^ 2 := by
  rw [curvatureL2, ← ENNReal.toReal_pow,
    eLpNorm_twoFormNorm_curvature_sq S ((continuous_curvature_zero_one S hA).norm.pow 2),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

private theorem integral_le_uniform {f : Torus2 → ℝ} (hf : Continuous f)
    {K : ℝ} (hK : ∀ x, f x ≤ K) : ∫ x, f x ≤ volume.real (univ : Set Torus2) * K := by
  calc
    (∫ x, f x) ≤ ∫ _ : Torus2, K :=
      integral_mono (integrable_of_continuous_torus hf) (integrable_const _) hK
    _ = _ := by rw [integral_const, smul_eq_mul]

/-- Internal (#98; TeX L14555–14558). The crude curvature-square row follows directly
from pointwise bounds on the carrier curvature, covariant curl and quadratic bracket. -/
theorem transferCrudeCurvature_internal (S : YMHSetting n 𝔤 V) {T p M J Q : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hp : p ≤ 1 / 2)
    (hJ : 0 ≤ J) (hQ : 0 ≤ Q)
    {A v : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (hF : ∀ x, ‖curvature S A x 0 1‖ ≤ M * T ^ (-2 : ℝ))
    (hCurl : ∀ x, ‖covariantCurl S A v x‖ ≤ J * T ^ (-1 / 2 - p))
    (hBracket : ∀ x, ‖S.bracket (v x 0) (v x 1)‖ ≤ Q * T ^ (-2 * p)) :
    curvatureL2 S (A + v) ^ 2 ≤
      (volume.real (univ : Set Torus2) * (M + J + Q) ^ 2) * T ^ (-4 : ℝ) := by
  have hAv : ContDiff ℝ 1 ((A + v) ∘ torusProj) := hA.add hv
  rw [curvatureSquare_eq_integral S hAv]
  have hNew (x : Torus2) :
      ‖curvature S (A + v) x 0 1‖ ≤ (M + J + Q) * T ^ (-2 : ℝ) := by
    rw [curvature_add_connection S
      (fun j => (componentContDiff hA j).differentiable one_ne_zero)
      (fun j => (componentContDiff hv j).differentiable one_ne_zero)]
    have hCurlPower : T ^ (-1 / 2 - p) ≤ T ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith)
    have hBracketPower : T ^ (-2 * p) ≤ T ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith)
    calc
      _ ≤ M * T ^ (-2 : ℝ) + J * T ^ (-2 : ℝ) + Q * T ^ (-2 : ℝ) :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          (hF x) ((hCurl x).trans (mul_le_mul_of_nonneg_left hCurlPower hJ))))
          ((hBracket x).trans (mul_le_mul_of_nonneg_left hBracketPower hQ)))
      _ = _ := by ring
  refine (integral_le_uniform ((continuous_curvature_zero_one S hAv).norm.pow 2)
    (fun x => pow_le_pow_left₀ (norm_nonneg _) (hNew x) 2)).trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast (T ^ (-2 : ℝ)) 2, ← Real.rpow_mul hT.le,
    show (-2 : ℝ) * (↑(2 : ℕ) : ℝ) = -4 by norm_num, mul_assoc]

private theorem transferExpansionBound (S : YMHSetting n 𝔤 V) {T p J Q : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hp : p ≤ 1 / 2) (hJ : 0 ≤ J)
    {A v : Torus2 → Conn}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hv : ContDiff ℝ (⊤ : ℕ∞) (v ∘ torusProj))
    (hCurl : ∀ x, ‖covariantCurl S A v x‖ ≤ J * T ^ (-1 / 2 - p))
    (hBracket : ∀ x, ‖S.bracket (v x 0) (v x 1)‖ ≤ Q * T ^ (-2 * p)) :
    curvatureL2 S (A + v) ^ 2 ≤ curvatureL2 S A ^ 2 + transferAddedTerms S A v +
      (volume.real (univ : Set Torus2) * (2 * (J * Q) + Q ^ 2)) * T ^ (-1 / 2 - 3 * p) := by
  let j := covariantCurl S A v
  let q (x : Torus2) := S.bracket (v x 0) (v x 1)
  let vol := (volume : Measure Torus2).real univ
  have hA₁ : ContDiff ℝ 1 (A ∘ torusProj) := hA.of_le (by simp)
  have hv₁ : ContDiff ℝ 1 (v ∘ torusProj) := hv.of_le (by simp)
  have hj : Continuous j := (continuous_covD_bracket S hA₁ (componentContDiff hv₁ 1) 0).sub
    (continuous_covD_bracket S hA₁ (componentContDiff hv₁ 0) 1)
  have hvC := continuous_of_continuous_comp_torusProj hv.continuous
  have hComp (i : Fin 2) : Continuous (fun x => v x i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous.comp hvC
  have hq : Continuous q :=
    (S.bracket.toContinuousBilinearMap.continuous.comp (hComp 0)).clm_apply (hComp 1)
  have hPair : (∫ x, inner ℝ (j x) (q x)) ≤ vol * ((J * Q) * T ^ (-1 / 2 - 3 * p)) := by
    apply integral_le_uniform (hj.inner hq)
    intro x
    refine (real_inner_le_norm _ _).trans ((mul_le_mul (hCurl x) (hBracket x)
      (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [mul_mul_mul_comm, ← Real.rpow_add hT, show -1 / 2 - p + -2 * p = -1 / 2 - 3 * p by ring]
  have hSq : (∫ x, ‖q x‖ ^ 2) ≤ vol * (Q ^ 2 * T ^ (-1 / 2 - 3 * p)) := by
    apply integral_le_uniform (hq.norm.pow 2)
    intro x
    have hPower : (T ^ (-2 * p)) ^ (2 : ℕ) = T ^ (-4 * p) := by
      rw [← Real.rpow_natCast (T ^ (-2 * p)) 2, ← Real.rpow_mul hT.le]
      congr 1
      push_cast
      ring
    refine (pow_le_pow_left₀ (norm_nonneg _) (hBracket x) 2).trans ?_
    rw [mul_pow, hPower]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith))
      (sq_nonneg _)
  rw [transferCurvatureIdentity_internal S A v hA hv]
  change curvatureL2 S A ^ 2 + transferAddedTerms S A v +
    2 * (∫ x, inner ℝ (j x) (q x)) + (∫ x, ‖q x‖ ^ 2) ≤ _
  linarith only [hPair, hSq]

/-- Internal (#98; TeX L14526–14558). On active completion the midpoint transfer gives the
signed curvature expansion and a uniform crude curvature-square bound. -/
theorem transferExpansionGoal_internal_thm (S : YMHSetting n 𝔤 V) :
    transferExpansionGoal.{uLaw, _, _} S := by
  unfold transferExpansionGoal ForModifiedRuns
  intro χ _
  filter_upwards [carrierBounds S] with C₀ hCarrier
  filter_upwards [Ioo_mem_nhdsGT (show (2 : ℝ) < 3 by norm_num)] with γ₀ hγ₀
  have hγInv : γ₀⁻¹ < 1 / 2 := by
    simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hγ₀.1
  let gap := 1 / 2 - γ₀⁻¹
  have hGap : 0 < gap := sub_pos.mpr hγInv
  apply Eventually.of_forall
  intro γ₁
  apply Eventually.of_forall
  intro a
  filter_upwards [hCarrier, Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 4)
    (show 0 < gap / 4 by positivity))] with ϰ hCarrier hϰ
  have hϰ₁ : ϰ < 1 / 4 := hϰ.2.trans_le (min_le_left _ _)
  have hϰg : ϰ < gap / 4 := hϰ.2.trans_le (min_le_right _ _)
  have hPow (j : ℕ) (hj : j ≠ 0) : ϰ ^ j ≤ ϰ :=
    pow_le_of_le_one hϰ.1.le (by linarith) hj
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκϰ : kappaOf ϰ ≤ ϰ := hPow 64 (by decide)
  have hκ' : kappaOf ϰ < 1 / 2 := by linarith
  have hδ : deltaLossOf ϰ ∈ Icc 0 1 :=
    ⟨pow_nonneg hϰ.1.le _, (hPow 256 (by decide)).trans (by linarith)⟩
  have hδϰ : deltaLossOf ϰ ≤ ϰ := hPow 256 (by decide)
  have hLambda : lambda1Of ϰ ≤ ϰ := hPow 2 (by decide)
  have hp : kappaOf ϰ / 2 + lambda1Of ϰ ≤ 1 / 2 := by linarith
  have hrInv : (rOf ϰ)⁻¹ = ϰ ^ (128 : ℕ) := by
    unfold rOf
    rw [zpow_neg, inv_inv]
    rfl
  have hrϰ : (rOf ϰ)⁻¹ ≤ ϰ := hrInv.le.trans (hPow 128 (by decide))
  have hr : 2 / rOf ϰ ≤ kappaOf ϰ := by
    rw [div_eq_mul_inv, hrInv, show (128 : ℕ) = 64 + 64 by decide, pow_add]
    change 2 * (ϰ ^ (64 : ℕ) * ϰ ^ (64 : ℕ)) ≤ ϰ ^ (64 : ℕ)
    have hTwice : 2 * ϰ ^ (64 : ℕ) ≤ 1 := by
      change 2 * kappaOf ϰ ≤ 1
      linarith
    calc
      _ = (2 * ϰ ^ (64 : ℕ)) * ϰ ^ (64 : ℕ) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hTwice (pow_nonneg hϰ.1.le 64)).trans_eq
        (one_mul _)
  have hA : 0 < 1 / 2 - (rOf ϰ)⁻¹ - γ₀⁻¹ - deltaLossOf ϰ := by
    dsimp only [gap] at hϰg
    linarith
  have hR : 0 < (1 - kappaOf ϰ) / 2 - γ₀⁻¹ - deltaLossOf ϰ := by
    dsimp only [gap] at hϰg
    linarith
  obtain ⟨e, he, M, hM, hCarrier⟩ := hCarrier hA hR hr hδ
  let b := ‖S.bracket.toContinuousBilinearMap‖
  let J := 2 * (1 + b * M)
  let vol := (volume : Measure Torus2).real univ
  let Cexp := vol * (2 * (J * b) + b ^ 2)
  let Ccrude := vol * (M + J + b) ^ 2
  let C := 1 + max Cexp Ccrude
  have hb : 0 ≤ b := norm_nonneg S.bracket.toContinuousBilinearMap
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hCcrude : 0 ≤ Ccrude := by dsimp [Ccrude, vol]; positivity
  have hMax : 0 ≤ max Cexp Ccrude := hCcrude.trans (le_max_right _ _)
  have hC : 0 < C := by dsimp only [C]; linarith
  let ε₀ := min e (10 ^ (-10 : ℤ))
  have hε₀ : ε₀ ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)) :=
    ⟨lt_min he (by norm_num), min_le_right _ _⟩
  refine ⟨1, 1, zero_lt_one, zero_lt_one, fun c₄ _ cᵣ _ Krough _ =>
    ⟨1, zero_lt_one, fun Kmid _ => ⟨ε₀, hε₀, fun ε hε =>
      ⟨1, zero_lt_one, fun Cchange _ => ?_⟩⟩⟩⟩
  let k : Coefficients := ⟨γ₁, c₄, cᵣ, Kmid, Cchange⟩
  refine ⟨1, zero_lt_one, C, ?_⟩
  intro ρ _ δ _ D E hOrd Ω mΩ P hProb 𝓕 hRC W _ _ L₀ _ z hz _ _ R hRun
  have hPrepare := hOrd.2.2.2.1
  refine ⟨hC, fun m => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, hSmooth, _⟩ := hRun.2.1 m
  filter_upwards [hRun.1.2.2.2.2 m, hSmooth] with x hx hs
  dsimp only
  intro hActive hWhole
  let i := R.runInput W m x
  let T := R.TNN (m + 1) x
  let t : ℝ := T
  let d := D.base.plan i.1
  let A := d.B t + d.C t
  let v := D.transfer i
  have hEqT : R.τNN D W (m + 1) x = T := hWhole
  obtain ⟨hPos, _, _, hCert, _, hWin, _, _, _, _, _, _⟩ := hx
  rw [hEqT] at hPos hCert
  have hT : 0 < t := NNReal.coe_pos.mpr hPos
  have hTeps : t ≤ ε := by
    change (stateCap S ϰ a ε δ γ₀ i.1 : ℝ) ≤ ε
    rw [stateCap, capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    exact AdmissibleRestart.restartHorizon_le_eps S δ (rOf ϰ) γ₀ _ hε.1.le _ _
  have hT₁ : t ≤ 1 := hTeps.trans (hε.2.trans (hε₀.2.trans (by norm_num)))
  obtain ⟨hPrep, hSlab, _, _, hI⟩ := hPrepare i.1
  have hHalfNZ : plannedHalf D k i.1 ≠ 0 := hActive
  have hHalf : (plannedHalf D k i.1 : ℝ) = t / 2 :=
    halfDelay_eq_half_of_ne_zero hHalfNZ
  unfold WindowData at hWin
  rw [hHalf] at hWin
  obtain ⟨hV, hDv⟩ := midpointJet S hT hT₁ hκ hκ' hPrep hCert hWin
  obtain ⟨hCorr, hF⟩ := hCarrier hT hT₁ (hTeps.trans (hε.2.trans (min_le_left _ _)))
    hPrep.1 hSlab
  obtain ⟨hCurl, hBracket⟩ := transferCurlBracket S hT hM.le hCorr hV hDv
  have hSol : IsDeterministicSystemSol S t d.B d.C d.H d.H₀ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hSol, _⟩ := hPrep.1
    exact hSol
  have ht : t ∈ Ioc 0 t := ⟨hT, le_rfl⟩
  have hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) :=
    (contDiff_torusLift_slice hI.1.2.1.1 ht).add
      (contDiff_torusLift_slice hSol.2.1.1 ht)
  have hPlanned : R.plannedPlus D W (m + 1) x = A + ⇑v := rfl
  have hv : ContDiff ℝ (⊤ : ℕ∞) ((⇑v : Torus2 → Conn) ∘ torusProj) := by
    have h := hs.2.1
    rw [hPlanned] at h
    convert h.sub hA using 1
    funext y
    change v (torusProj y) = A (torusProj y) + v (torusProj y) - A (torusProj y)
    abel
  have hSecond : R.second D k W (m + 1) x = transferAddedTerms S A v := by
    classical
    change (if x ∈ R.active D k (m + 1) then _ else _) = _
    rw [ite_eq_left hActive]
    rfl
  rw [hPlanned, hSecond]
  constructor
  · have hExp := transferExpansionBound S hT hT₁ hp hJ hA hv hCurl hBracket
    rw [show -1 / 2 - 3 * (kappaOf ϰ / 2 + lambda1Of ϰ) =
      -1 / 2 - 3 * kappaOf ϰ / 2 - 3 * lambda1Of ϰ by ring] at hExp
    refine hExp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg hT.le _)))
    exact (le_max_left Cexp Ccrude).trans (by dsimp only [C]; linarith)
  · have hCrude := transferCrudeCurvature_internal S hT hT₁ hp hJ hb
      (hA.of_le (by simp)) (hv.of_le (by simp)) hF hCurl hBracket
    refine hCrude.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hT.le _))
    exact (le_max_right Cexp Ccrude).trans (by dsimp only [C]; linarith)

end YangMillsGlobal.Modified

end
