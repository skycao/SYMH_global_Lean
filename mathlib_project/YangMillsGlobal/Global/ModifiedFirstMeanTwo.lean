/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedFirstMean

import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Global.Admissibility
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.MeasurableKernels
import YangMillsGlobal.Global.ModifiedCompletedKernels
import YangMillsGlobal.Global.ModifiedForecastMomentsTwo
import YangMillsGlobal.Global.ModifiedIterationWindowMaps
import YangMillsGlobal.Global.ModifiedTransferExpansion
import YangMillsGlobal.Global.OrdinaryForecastMajorant
import YangMillsGlobal.Global.OrdinaryForecastMajorantThree
import YangMillsGlobal.Global.OrdinaryForecastMajorantFour
import YangMillsGlobal.Global.OrdinaryRoughJump
import YangMillsGlobal.Global.OrdinaryCertificateSize
import YangMillsGlobal.Global.RestartEndpoints
import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.Heat.CurvaturePropagationKernelPairing
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.ScalarClosedSourceKernel
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.Noise.PartialHistory
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.Stochastic.ClosedSourceCurvatureBounds
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Uniform geometry for the signed modified forecast -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
local notation "Paths" => TestedWienerPath Conn × TestedWienerPath V

/-- Internal (#98; G). On the capped range, the earlier duration pays for the
factor of ε in the next time scale. The adjacent comparison constant can therefore
be selected before ε. -/
theorem firstForecast_adjacentScale_uniform_internal (S : YMHSetting n 𝔤 V)
    {ϰ γ₀ γ₁ K : ℝ} (hγ₀ : γ₀ ∈ Ioo (2 : ℝ) 3) (hK : 0 < K) :
    ∃ C > (0 : ℝ), ∀ {ε δ t : ℝ} {A : Torus2 → Conn} {H : Torus2 → V},
      t ∈ Ioc 0 (min ε δ) → t ≤ 1 →
      covEnergy S (rOf ϰ) γ₁ 3 A H ≤ ENNReal.ofReal (K * t ^ (-4 : ℝ)) →
      t ≤ C * (min (timeScale1 S ε δ (rOf ϰ) γ₀ A H)
        (timeScale2 S ε A)).toReal ^ (1 / 10 : ℝ) := by
  let M := K + 1
  let d := min (1 / 2 : ℝ) (min ((2 * M)⁻¹) (min (Real.log 2 / M) (M ^ (-γ₀ / 3))))
  have hM : 0 < M := by dsimp [M]; linarith
  have hd : 0 < d := by
    dsimp only [d]
    exact lt_min (by norm_num) (lt_min (by positivity)
      (lt_min (div_pos (Real.log_pos (by norm_num)) hM) (Real.rpow_pos_of_pos hM _)))
  refine ⟨d ^ (-(1 / 10) : ℝ), Real.rpow_pos_of_pos hd _, ?_⟩
  intro ε δ t A H ht ht₁ hE
  have hε : 0 < ε := ht.1.trans_le (ht.2.trans (min_le_left _ _))
  have hdhalf : d ≤ 1 / 2 := min_le_left _ _
  have hd₂ : d ≤ (2 * M)⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hdF : d ≤ Real.log 2 / M := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hdH : d ≤ M ^ (-γ₀ / 3) := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  let F := eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume
  let R := eLpNorm H (ENNReal.ofReal (rOf ϰ)) volume
  have hF : F ^ 2 ≤ ENNReal.ofReal (K * t ^ (-4 : ℝ)) := by
    refine le_trans ?_ hE
    unfold covEnergy
    exact (le_self_add.trans le_self_add).trans le_self_add
  have hR : R ^ (3 : ℝ) ≤ ENNReal.ofReal (K * t ^ (-4 : ℝ)) := by
    refine le_trans ?_ hE
    unfold covEnergy
    exact le_add_self.trans le_self_add
  have ht₄ : 1 ≤ t ^ (-4 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_ge ht.1 ht₁ (by norm_num : (-4 : ℝ) ≤ 0)).trans_eq'
      (Real.rpow_zero t)
  have hMt : 0 < M * t ^ (-4 : ℝ) := mul_pos hM (Real.rpow_pos_of_pos ht.1 _)
  have hKM : K * t ^ (-4 : ℝ) + 1 ≤ M * t ^ (-4 : ℝ) := by
    simpa only [M, add_mul, one_mul] using add_le_add_right ht₄ (K * t ^ (-4 : ℝ))
  have hFreal : F.toReal ≤ M * t ^ (-4 : ℝ) := by
    have hsq := ENNReal.toReal_mono ENNReal.ofReal_ne_top hF
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal
      (mul_nonneg hK.le (Real.rpow_nonneg ht.1.le _))] at hsq
    exact (show F.toReal ≤ K * t ^ (-4 : ℝ) + 1 by
      nlinarith [sq_nonneg (F.toReal - 1)]).trans hKM
  have ht₅ : t ^ (10 : ℝ) ≤ ε * t ^ (4 : ℝ) := calc
    _ ≤ t ^ (5 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht.1 ht₁ (by norm_num)
    _ = t * t ^ (4 : ℝ) := by
      rw [show (5 : ℝ) = 1 + 4 by norm_num, Real.rpow_add ht.1, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (ht.2.trans (min_le_left _ _)) (Real.rpow_nonneg ht.1.le _)
  have hdt : d * t ^ (10 : ℝ) ≤ t :=
    (mul_le_of_le_one_left (Real.rpow_nonneg ht.1.le _) (hdhalf.trans (by norm_num))).trans
      ((Real.rpow_le_rpow_of_exponent_ge ht.1 ht₁ (show (1 : ℝ) ≤ 10 by norm_num)).trans_eq
        (Real.rpow_one t))
  have h1 : ENNReal.ofReal (d * t ^ (10 : ℝ)) ≤ timeScale1 S ε δ (rOf ϰ) γ₀ A H := by
    unfold timeScale1
    apply le_min
    · change ENNReal.ofReal _ ≤ if F = 0 then ⊤ else
        ENNReal.ofReal (ε * F.toReal⁻¹ * Real.log (max F.toReal 2))
      split_ifs with hF₀
      · exact le_top
      · have hFfin : F ≠ ⊤ := by
          intro htop
          simp [htop] at hF
        have hFpos := ENNReal.toReal_pos hF₀ hFfin
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ (Real.log 2 / M) * (ε * t ^ (4 : ℝ)) :=
            mul_le_mul hdF ht₅ (Real.rpow_nonneg ht.1.le _)
              (div_nonneg (Real.log_nonneg (by norm_num)) hM.le)
          _ = ε * (M * t ^ (-4 : ℝ))⁻¹ * Real.log 2 := by
            rw [mul_inv, Real.rpow_neg ht.1.le, inv_inv]
            ring
          _ ≤ _ := mul_le_mul
            (mul_le_mul_of_nonneg_left ((inv_le_inv₀ hMt hFpos).2 hFreal) hε.le)
            (Real.log_le_log (by norm_num) (le_max_right _ _)) (by positivity) (by positivity)
    · have hδ' := ENNReal.ofReal_le_ofReal (hdt.trans (ht.2.trans (min_le_right ε δ)))
      have hε' := ENNReal.ofReal_le_ofReal (hdt.trans (ht.2.trans (min_le_left ε δ)))
      refine le_min ?_ (le_min hδ' hε')
      change ENNReal.ofReal _ ≤ if R = 0 then ⊤ else R ^ (-γ₀)
      split_ifs
      · exact le_top
      · have hR' : R ≤ (ENNReal.ofReal (M * t ^ (-4 : ℝ))) ^ (3 : ℝ)⁻¹ :=
          (ENNReal.le_rpow_inv_iff (by norm_num)).2
            (hR.trans (ENNReal.ofReal_le_ofReal (by linarith only [hKM])))
        have hpow : (ENNReal.ofReal (M * t ^ (-4 : ℝ))) ^ (-γ₀ / 3) ≤ R ^ (-γ₀) := by
          rw [show -γ₀ / 3 = (3 : ℝ)⁻¹ * -γ₀ by ring, ENNReal.rpow_mul]
          rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
          exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hR' (by linarith [hγ₀.1]))
        refine le_trans ?_ hpow
        rw [ENNReal.ofReal_rpow_of_pos hMt, Real.mul_rpow hM.le (Real.rpow_nonneg ht.1.le _),
          ← Real.rpow_mul ht.1.le]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul hdH
          (Real.rpow_le_rpow_of_exponent_ge ht.1 ht₁ (by linarith [hγ₀.2]))
          (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg hM.le _))
  have h2 : ENNReal.ofReal (d * t ^ (10 : ℝ)) ≤ timeScale2 S ε A := by
    refine (ENNReal.ofReal_le_ofReal (le_min ?_ ?_)).trans
      (le_timeScale2_of_energy_le S hε (mul_nonneg hK.le (Real.rpow_nonneg ht.1.le _)) hF)
    · exact (mul_le_of_le_one_right hd.le
        (Real.rpow_le_one ht.1.le ht₁ (by norm_num))).trans hdhalf
    · calc
        _ ≤ (2 * M)⁻¹ * (ε * t ^ (4 : ℝ)) :=
          mul_le_mul hd₂ ht₅ (Real.rpow_nonneg ht.1.le _) (by positivity)
        _ = ε / (2 * (M * t ^ (-4 : ℝ))) := by
          simp only [Real.rpow_neg ht.1.le, div_eq_mul_inv, mul_inv, inv_inv]
          ring
        _ ≤ _ := div_le_div_of_nonneg_left hε.le (by positivity)
          (mul_le_mul_of_nonneg_left hKM (by norm_num))
  have hmin := ENNReal.toReal_mono
    (AdmissibleRestart.min_timeScale_ne_top S ε δ (rOf ϰ) γ₀ A H) (le_min h1 h2)
  have hn := mul_nonneg hd.le (Real.rpow_nonneg ht.1.le (10 : ℝ))
  rw [ENNReal.toReal_ofReal hn] at hmin
  have hroot := Real.rpow_le_rpow hn hmin (show 0 ≤ (1 / 10 : ℝ) by norm_num)
  rw [Real.mul_rpow hd.le (Real.rpow_nonneg ht.1.le _), ← Real.rpow_mul ht.1.le,
    show (10 : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] at hroot
  calc
    t = d ^ (-(1 / 10) : ℝ) * (d ^ (1 / 10 : ℝ) * t) := by
      rw [← mul_assoc, ← Real.rpow_add hd, neg_add_cancel, Real.rpow_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hroot (by positivity)

private theorem firstMean_linearConnection_eq (S : YMHSetting n 𝔤 V) {ϰ T : ℝ}
    (hκ : 0 < kappaOf ϰ) (hκ₂ : kappaOf ϰ ≤ 2)
    {χ ρ : ℝ → ℝ} {d : Prepared S} {w : ℝ → TestDual Noise}
    {U U' : ℝ → TestDual Conn} {Z Z' : ℝ → TestDual V}
    (h : IsLinearLimit ϰ T χ ρ d.q d.p w U Z)
    (h' : IsLinearLimit ϰ T χ ρ d.q d.p w U' Z') {s : ℝ} (hs : s ∈ Ioc 0 T) :
    U s = U' s := by
  obtain ⟨_, _, _, _, F, _, hF, hLim, _⟩ := h
  obtain ⟨_, _, _, _, F', _, hF', hLim', _⟩ := h'
  apply LinearMap.ext
  intro φ
  have hs' : s ∈ Icc 0 T := Ioc_subset_Icc_self hs
  refine tendsto_nhds_unique (tendsto_apply_of_negHolderUniformLimit hκ hκ₂ hs' hLim φ)
    ((tendsto_apply_of_negHolderUniformLimit hκ hκ₂ hs' hLim' φ).congr fun j => ?_)
  exact congrArg (fun f => f φ) (((hF' j).2.2.2.2 s hs).1.testDual_eq ((hF j).2.2.2.2 s hs).1)

private theorem firstMean_transferJet_of_certificate (S : YMHSetting n 𝔤 V)
    {ϰ T s C₀ : ℝ} (hT : T ∈ Ioc 0 1)
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (hs : s = 0 ∨ s = T / 2)
    {χ ρ : ℝ → ℝ} {z : Split 𝔤 V} {d : Prepared S} {Bext : ℝ → Torus2 → Conn}
    (hPrep : IsCapPreparation S C₀ ϰ T.toNNReal z d Bext)
    {w : ℝ → TestDual Noise} {U U' : ℝ → TestDual Conn} {Z : ℝ → TestDual V}
    {v : C(Torus2, Conn)}
    (hCert : certifiedAt S ϰ T.toNNReal T.toNNReal χ ρ d Bext w)
    (hWin : ModWindowData S ϰ T s χ ρ d w U Z U' v) :
    let p := kappaOf ϰ / 2 + lambda1Of ϰ
    (∀ y, ‖v y‖ ≤ T ^ (-p)) ∧
    (∀ i y, ‖covDOneForm S.bracket (d.B T) i v y‖ ≤ T ^ (-1 / 2 - p)) := by
  intro p
  rcases hs with rfl | rfl
  · have h0 := hWin.2.1 rfl
    constructor
    · intro y
      simpa only [h0, ContinuousMap.zero_apply, norm_zero] using
        Real.rpow_nonneg hT.1.le (-p)
    · intro i y
      rw [h0]
      have hZero : covDOneForm S.bracket (d.B T) i (0 : Torus2 → Conn) = 0 := by
        funext x
        ext j
        simp only [covDOneForm, covD, Pi.zero_apply, PiLp.zero_apply, map_zero, add_zero]
        obtain ⟨ξ, rfl⟩ := torusProj_surjective x
        rw [torusPartial_torusProj (show DifferentiableAt ℝ
          ((fun _ : Torus2 => (0 : 𝔤)) ∘ torusProj) ξ from differentiableAt_const _)]
        change fderiv ℝ (fun _ : Fin 2 → ℝ => (0 : 𝔤)) ξ (Pi.single i 1) = 0
        simp
      change ‖covDOneForm S.bracket (d.B T) i (0 : Torus2 → Conn) y‖ ≤ _
      rw [hZero, Pi.zero_apply, norm_zero]
      exact Real.rpow_nonneg hT.1.le _
  have hb : T / 2 ∈ Ioc 0 T := ⟨half_pos hT.1, half_le_self hT.1.le⟩
  obtain ⟨f, hf, hfv⟩ := (hWin.2.2 hb.1).2
  obtain ⟨_, U₀, Z₀, hLin, hTest⟩ := hCert
  rw [Real.coe_toNNReal T hT.1.le] at hLin hTest
  rw [firstMean_linearConnection_eq S hκ (by linarith) hWin.1 hLin hb] at hf
  have hExt := hPrep.2.2.1.1.2.1
  have hEq := hPrep.2.1
  rw [Real.coe_toNNReal T hT.1.le] at hExt hEq
  have hTest' := (le_max_left _ _).trans hTest
  have hJet := midpointTransfer_weightedJet_le_internal S hT hκ hκ' hExt hEq hf
  have hUnweight (q X : ℝ) (hq : q ≤ 1)
      (h : ENNReal.ofReal ((T / 2) ^ q) * ENNReal.ofReal X ≤
        ENNReal.ofReal (T ^ (-lambda1Of ϰ) / 2)) : X ≤ T ^ (-q - lambda1Of ϰ) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hb.1.le _)] at h
    have hhalf : 1 ≤ 2 * (1 / 2 : ℝ) ^ q := by
      have he := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) hq
      rw [Real.rpow_one] at he
      linarith
    have he := (ENNReal.ofReal_le_ofReal_iff
      (div_nonneg (Real.rpow_nonneg hT.1.le _) (by norm_num))).1 h
    apply le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hb.1 q)
    calc
      (T / 2) ^ q * X ≤ T ^ (-lambda1Of ϰ) / 2 := he
      _ ≤ T ^ (-lambda1Of ϰ) * (1 / 2 : ℝ) ^ q := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hT.1.le _)
      _ = (T / 2) ^ q * T ^ (-q - lambda1Of ϰ) := by
        rw [div_eq_mul_inv T, Real.mul_rpow hT.1.le (by norm_num)]
        rw [mul_right_comm, ← Real.rpow_add hT.1]
        rw [show q + (-q - lambda1Of ϰ) = -lambda1Of ϰ by ring, one_div]
  constructor
  · intro y
    have h := (hJet 0 y).1.trans hTest'
    rw [hfv, ← ofReal_norm] at h
    exact hUnweight _ _ (by linarith) h |>.trans_eq (by
      congr 1
      dsimp only [p]
      ring)
  · intro i y
    have h := (hJet i y).2.trans hTest'
    rw [hfv, ← ofReal_norm] at h
    exact hUnweight _ _ (by linarith) h |>.trans_eq (by
      congr 1
      dsimp only [p]
      ring)

private theorem firstMean_curvature_of_jet (S : YMHSetting n 𝔤 V)
    {T p M : ℝ} (hT : T ∈ Ioc 0 1) (hp : p ≤ 1 / 2) (hM : 0 ≤ M)
    {B C v : Torus2 → Conn}
    (hA : ContDiff ℝ 1 ((B + C) ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (hC : ∀ y, ‖C y‖ ≤ M * T ^ (-1 / 2 : ℝ))
    (hF : ∀ y, twoFormNorm (curvature S (B + C) y) ≤ M * T ^ (-2 : ℝ))
    (hV : ∀ y, ‖v y‖ ≤ T ^ (-p))
    (hDv : ∀ i y, ‖covDOneForm S.bracket B i v y‖ ≤ T ^ (-1 / 2 - p)) :
    let b := ‖S.bracket.toContinuousBilinearMap‖
    ∀ y, twoFormNorm (curvature S (B + C + v) y) ≤
      (M + 2 * (1 + b * M) + b) * T ^ (-2 : ℝ) := by
  intro b
  have hb : 0 ≤ b := norm_nonneg S.bracket.toContinuousBilinearMap
  have hDV (i j : Fin 2) (y : Torus2) :
      ‖covD S.bracket (B + C) i (fun z => v z j) y‖ ≤ (1 + b * M) * T ^ (-1 / 2 - p) := by
    rw [covD_add_connection]
    have hBase := (PiLp.norm_apply_le (covDOneForm S.bracket B i v y) j).trans (hDv i y)
    have hPerturb : ‖S.bracket (C y i) (v y j)‖ ≤ b * (M * T ^ (-1 / 2 : ℝ)) * T ^ (-p) :=
      (S.bracket.toContinuousBilinearMap.le_opNorm₂ _ _).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ i).trans (hC y)) hb)
          ((PiLp.norm_apply_le _ j).trans (hV y)) (norm_nonneg _)
          (mul_nonneg hb (mul_nonneg hM (Real.rpow_nonneg hT.1.le _))))
    refine (norm_add_le _ _).trans ((add_le_add hBase hPerturb).trans_eq ?_)
    rw [← mul_assoc b M, mul_assoc (b * M), ← Real.rpow_add hT.1,
      show (-1 / 2 : ℝ) + -p = -1 / 2 - p by ring]
    ring
  have hComp {A : Torus2 → Conn} (h : ContDiff ℝ 1 (A ∘ torusProj)) (i : Fin 2) :
      Differentiable ℝ ((fun x => A x i) ∘ torusProj) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).differentiable.comp
      (h.differentiable one_ne_zero))
  have hInv {q : ℝ} (hq : (-2 : ℝ) ≤ q) : T ^ q ≤ T ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2 hq
  intro y
  refine (twoFormNorm_curvature_add_le S (hComp hA) (hComp hv) (hV y)
    (fun i j => hDV i j y)).trans ?_
  have hSq : (T ^ (-p)) ^ (2 : ℕ) = T ^ (-2 * p) := by
    rw [pow_two, ← Real.rpow_add hT.1, show -p + -p = -2 * p by ring]
  rw [hSq]
  calc
    _ ≤ M * T ^ (-2 : ℝ) + 2 * ((1 + b * M) * T ^ (-2 : ℝ)) + b * T ^ (-2 : ℝ) :=
      add_le_add (add_le_add (hF y) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hInv (by linarith)) (by positivity)) (by norm_num)))
        (mul_le_mul_of_nonneg_left (hInv (by linarith)) hb)
    _ = _ := by ring

private theorem firstMean_spatial_bound {E : Type*} [NormedAddCommGroup E] {f : Torus2 → E}
    (hf : Continuous f) {q : ℝ≥0∞} (hq : 1 ≤ q) {M : ℝ} (hM : ∀ y, ‖f y‖ ≤ M) :
    eLpNorm f q volume ≤ ENNReal.ofReal (max 1 ((volume : Measure Torus2) univ).toReal * M) := by
  let v := (volume : Measure Torus2) univ
  have hv : v ≠ ⊤ := measure_ne_top _ _
  have hqInv : q.toReal⁻¹ ≤ 1 := by
    by_cases h : q = ⊤
    · simp [h]
    · apply inv_le_one_of_one_le₀
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono h hq
  have hVol : v ^ q.toReal⁻¹ ≤ max 1 v := by
    refine (ENNReal.rpow_le_rpow (le_max_right 1 v) (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans ?_
    simpa only [ENNReal.rpow_one] using
      ENNReal.rpow_le_rpow_of_exponent_le (le_max_left 1 v) hqInv
  refine (eLpNorm_le_of_ae_bound hf.aestronglyMeasurable (.of_forall hM)).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_max, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal hv]
  exact mul_le_mul' hVol le_rfl

private theorem firstMean_endpoint_energy (S : YMHSetting n 𝔤 V)
    {T p M r γ : ℝ} (hT : T ∈ Ioc 0 1) (hM : 0 < M)
    (hp : p ≤ 1 / 2) (hγ : γ ∈ Ioo (4 : ℝ) 5) (hr : 1 ≤ r)
    {A : Torus2 → Conn} {H : Torus2 → V} (hA : ContDiff ℝ 1 (A ∘ torusProj))
    (hH : Continuous H) (hF : ∀ y, twoFormNorm (curvature S A y) ≤ M * T ^ (-2 : ℝ))
    (hPoint : ∀ y, ‖H y‖ ≤ M * T ^ (-p)) :
    let N := max 1 ((volume : Measure Torus2) univ).toReal * M
    covEnergy S r γ 3 A H ≤ ENNReal.ofReal ((N ^ 2 + N ^ γ + N ^ (3 : ℝ) + 10) * T ^ (-4 : ℝ)) := by
  intro N
  have hN : 0 < N := mul_pos (zero_lt_one.trans_le (le_max_left _ _)) hM
  have hFc : Continuous (fun y => twoFormNorm (curvature S A y)) := by
    simp only [twoFormNorm_curvature_eq_norm]
    exact (continuous_curvature_zero_one S hA).norm
  have hF' : eLpNorm (fun y => twoFormNorm (curvature S A y)) 2 volume ≤
      ENNReal.ofReal (N * T ^ (-2 : ℝ)) := by
    simp only [twoFormNorm_curvature_eq_norm] at hFc hF ⊢
    simpa only [N, mul_assoc, Real.norm_of_nonneg (norm_nonneg _)] using
      firstMean_spatial_bound hFc (q := 2) (by norm_num)
        (fun y => (Real.norm_of_nonneg (norm_nonneg _)).le.trans (hF y))
  have hR (q : ℝ≥0∞) (hq : 1 ≤ q) : eLpNorm H q volume ≤ ENNReal.ofReal (N * T ^ (-p)) := by
    simpa only [N, mul_assoc] using firstMean_spatial_bound hH hq hPoint
  have hPow {X : ℝ≥0∞} {q b : ℝ} (hq : 0 ≤ q) (hb : (-4 : ℝ) ≤ b * q)
      (hX : X ≤ ENNReal.ofReal (N * T ^ b)) :
      X ^ q ≤ ENNReal.ofReal (N ^ q * T ^ (-4 : ℝ)) := by
    refine (ENNReal.rpow_le_rpow hX hq).trans ?_
    rw [ENNReal.ofReal_rpow_of_pos (mul_pos hN (Real.rpow_pos_of_pos hT.1 _)),
      Real.mul_rpow hN.le (Real.rpow_nonneg hT.1.le _), ← Real.rpow_mul hT.1.le]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2 hb) (by positivity))
  have hCurv := hPow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (-4 : ℝ) ≤ -2 * 2) hF'
  have h4 := hPow (by linarith [hγ.1] : 0 ≤ γ)
    (show (-4 : ℝ) ≤ -p * γ by
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ γ by linarith [hγ.1]), hγ.2])
    (hR 4 (by norm_num))
  have h3 := hPow (by norm_num : (0 : ℝ) ≤ 3) (show (-4 : ℝ) ≤ -p * 3 by linarith)
    (hR (ENNReal.ofReal r) (by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hr))
  have hOne : 1 ≤ T ^ (-4 : ℝ) := by
    nth_rw 1 [← Real.rpow_zero T]
    exact Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2 (by norm_num)
  have hTen : (10 : ℝ≥0∞) ≤ ENNReal.ofReal (10 * T ^ (-4 : ℝ)) := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  unfold covEnergy
  rw [← ENNReal.rpow_two]
  refine (add_le_add (add_le_add (add_le_add hCurv h4) h3) hTen).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_two]
  ring_nf
  exact le_rfl

omit [FiniteDimensional ℝ 𝔤] in
private theorem firstMean_jump_bounds {T p α κ a r γ₀ M : ℝ}
    (hT : T ∈ Ioc 0 1) (hM : 0 < M)
    (hReg : -1 ≤ 1 - 4 / r - 4 / γ₀ - 2 * α)
    (hRough : -1 ≤ 1 - 2 * κ - 8 * a - 2 * α)
    (hp : 1 - 4 / r - 4 / γ₀ - 2 * α ≤ -2 * p)
    {C v : Torus2 → Conn} (hC : Continuous C)
    (hJump : (⨆ y, ‖C y‖) ^ 2 ≤
      M * T ^ (-2 * α) * (T ^ (1 - 4 / r - 4 / γ₀) + T ^ (1 - 2 * κ - 8 * a)))
    (hv : ∀ y, ‖v y‖ ≤ T ^ (-p)) :
    (∀ y, ‖C y‖ ≤ Real.sqrt (2 * M) * T ^ (-1 / 2 : ℝ)) ∧
      (⨆ y, ‖C y + v y‖) ^ 2 ≤
        (2 * M + 2) * T ^ (-2 * α) * (T ^ (1 - 4 / r - 4 / γ₀) + T ^ (1 - 2 * κ - 8 * a)) := by
  let J := T ^ (-2 * α) * (T ^ (1 - 4 / r - 4 / γ₀) + T ^ (1 - 2 * κ - 8 * a))
  let X := ⨆ y, ‖C y‖
  have hX : 0 ≤ X := Real.iSup_nonneg fun _ => norm_nonneg _
  have hCX (y : Torus2) : ‖C y‖ ≤ X :=
    le_ciSup ((isCompact_range hC.norm).bddAbove) y
  have hJ₁ : J ≤ 2 * T ^ (-1 : ℝ) := by
    dsimp only [J]
    rw [mul_add, ← Real.rpow_add hT.1, ← Real.rpow_add hT.1]
    calc
      _ ≤ T ^ (-1 : ℝ) + T ^ (-1 : ℝ) := add_le_add
        (Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2 (by linarith))
        (Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2 (by linarith))
      _ = _ := (two_mul _).symm
  have hV₂ : (T ^ (-p)) ^ (2 : ℕ) ≤ J := by
    rw [pow_two, ← Real.rpow_add hT.1]
    refine (Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2
      (show -2 * α + (1 - 4 / r - 4 / γ₀) ≤ -p + -p by linarith)).trans ?_
    rw [Real.rpow_add hT.1]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hT.1.le _))
      (Real.rpow_nonneg hT.1.le _)
  have hX₂ : X ^ 2 ≤ M * J := by simpa only [J, mul_assoc] using hJump
  constructor
  · intro y
    refine (hCX y).trans ((sq_le_sq₀ hX
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hT.1.le _))).1 ?_)
    have hR : (T ^ (-1 / 2 : ℝ)) ^ (2 : ℕ) = T ^ (-1 : ℝ) := by
      rw [← Real.rpow_natCast (T ^ (-1 / 2 : ℝ)), ← Real.rpow_mul hT.1.le]
      norm_num
    rw [mul_pow, Real.sq_sqrt (by positivity), hR]
    exact hX₂.trans ((mul_le_mul_of_nonneg_left hJ₁ hM.le).trans_eq (by ring))
  · have hS : (⨆ y, ‖C y + v y‖) ≤ X + T ^ (-p) :=
      ciSup_le fun y => (norm_add_le _ _).trans (add_le_add (hCX y) (hv y))
    calc
      _ ≤ (X + T ^ (-p)) ^ 2 := pow_le_pow_left₀ (Real.iSup_nonneg fun _ => norm_nonneg _) hS 2
      _ ≤ 2 * (X ^ 2 + (T ^ (-p)) ^ 2) := by nlinarith [sq_nonneg (X - T ^ (-p))]
      _ ≤ 2 * (M * J + J) := mul_le_mul_of_nonneg_left (add_le_add hX₂ hV₂) (by norm_num)
      _ = _ := by dsimp only [J]; ring

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

/-- Internal (#98; G). At every completed incoming window, the prepared endpoint and
the certificate control the jump and the two-star geometry with coefficients chosen
before ε, the trigger and the mollifier. -/
theorem firstForecast_incomingGeometry_uniform_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ γ₁ : ℝ in 𝓝[>] 4,
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ e > (0 : ℝ), ∃ M > (0 : ℝ), ∃ J > (0 : ℝ),
      ∀ {ε δ Krough : ℝ} {D : ModifiedData S ϰ a ε δ γ₀}
        {k : Coefficients} {χ ρ : ℝ → ℝ} {E : Set (Input S ϰ a ε δ γ₀)},
      ε ∈ Ioc 0 e → 0 < δ → k.γ₁ = γ₁ → OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E →
      ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
        {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
        {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕} {b₀ : RestartState S ϰ a ε δ γ₀},
      RunData D k χ ρ P 𝓕 W b₀ R → PartialData D k P 𝓕 W R →
      ∀ m : ℕ, ∀ᵐ x ∂P, x ∈ R.whole D W (m + 1) →
        let T := R.T (m + 1) x
        let d := D.base.plan (R.state m x)
        let A := R.plannedPlus D W (m + 1) x
        let H := R.plannedHiggs D (m + 1) x
        let u := (min (timeScale1 S ε δ (rOf ϰ) γ₀ A H) (timeScale2 S ε A)).toReal
        T ≤ J * u ^ (1 / 10 : ℝ) ∧
        (∀ y, ‖H y‖ ≤ M * T ^ (-(γ₀⁻¹ + (rOf ϰ)⁻¹ + deltaLossOf ϰ))) ∧
        (⨆ y, ‖A y - d.B T y‖) ^ 2 ≤
          M * T ^ (-2 * deltaLossOf ϰ) *
            (T ^ (1 - 4 / rOf ϰ - 4 / γ₀) + T ^ (1 - 2 * kappaOf ϰ - 8 * a)) := by
  filter_upwards [ordinaryForecastEndpoint_internal_thm S,
    forecastWeakConnectionJump_internal_thm S]
    with C₀ hEnd hJump
  filter_upwards [hEnd, hJump, Ioo_mem_nhdsGT (by norm_num : (2 : ℝ) < 5 / 2)]
    with γ₀ hEnd hJump hγ₀
  have hγinv : (2 / 5 : ℝ) < γ₀⁻¹ :=
    (show (2 / 5 : ℝ) = (5 / 2 : ℝ)⁻¹ by norm_num) ▸
      inv_strictAnti₀ (by linarith [hγ₀.1]) hγ₀.2
  let gap := 2 - 4 / γ₀
  have hGap : 0 < gap := by
    dsimp only [gap]
    exact sub_pos.mpr ((div_lt_iff₀ (by linarith [hγ₀.1])).2 (by linarith [hγ₀.1]))
  filter_upwards [hEnd] with γ₁ hEnd
  filter_upwards [hEnd, hJump, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 64)]
    with a hEnd hJump ha
  filter_upwards [hEnd, hJump,
    Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 16) (show 0 < gap / 16 by positivity))]
    with ϰ hEnd hJump hϰ
  obtain ⟨_, _, _, hr, hp, hγ₁, _, e, he, F, hF, hEnd⟩ := hEnd
  obtain ⟨e', he', M₀, hM₀, hJump⟩ := hJump
  have hϰ₁ : ϰ < 1 / 16 := hϰ.2.trans_le (min_le_left _ _)
  have hϰg : ϰ < gap / 16 := hϰ.2.trans_le (min_le_right _ _)
  have hPow (j : ℕ) (hj : j ≠ 0) : ϰ ^ j ≤ ϰ :=
    pow_le_of_le_one hϰ.1.le (by linarith) hj
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκϰ : kappaOf ϰ ≤ ϰ := hPow 64 (by decide)
  have hκ₂ : kappaOf ϰ < 1 / 2 := by linarith
  have hαϰ : deltaLossOf ϰ ≤ ϰ := hPow 256 (by decide)
  have hα₀ : 0 ≤ deltaLossOf ϰ := pow_nonneg hϰ.1.le _
  have hLambda : lambda1Of ϰ ≤ ϰ := hPow 2 (by decide)
  have hRinv : 1 / rOf ϰ = ϰ ^ (128 : ℕ) := by
    rw [one_div, rOf, zpow_neg, inv_inv]
    rfl
  have hRϰ : 1 / rOf ϰ ≤ ϰ := hRinv.le.trans (hPow 128 (by decide))
  have hR₀ : 0 ≤ 1 / rOf ϰ := by rw [hRinv]; positivity
  have hReg : -1 ≤ 1 - 4 / rOf ϰ - 4 / γ₀ - 2 * deltaLossOf ϰ := by
    dsimp only [gap] at hϰg
    rw [show 4 / rOf ϰ = 4 * (1 / rOf ϰ) by ring]
    linarith
  have hRough : -1 ≤ 1 - 2 * kappaOf ϰ - 8 * a - 2 * deltaLossOf ϰ := by linarith [ha.2]
  let p := kappaOf ϰ / 2 + lambda1Of ϰ
  have hp₂ : p ≤ 1 / 2 := by dsimp only [p]; linarith
  have hTransferExp : 1 - 4 / rOf ϰ - 4 / γ₀ - 2 * deltaLossOf ϰ ≤ -2 * p := by
    rw [show 4 / rOf ϰ = 4 * (1 / rOf ϰ) by ring, show 4 / γ₀ = 4 * γ₀⁻¹ by ring]
    dsimp only [p]
    linarith
  let M := F + Real.sqrt (2 * M₀) + (2 * M₀ + 2)
  let b := ‖S.bracket.toContinuousBilinearMap‖
  let M' := M + 2 * (1 + b * M) + b
  let N := max 1 ((volume : Measure Torus2) univ).toReal * M'
  let K := N ^ 2 + N ^ γ₁ + N ^ (3 : ℝ) + 10
  have hM : 0 < M := by dsimp only [M]; positivity
  have hb : 0 ≤ b := norm_nonneg S.bracket.toContinuousBilinearMap
  have hM' : 0 < M' := by dsimp only [M']; positivity
  obtain ⟨J, hJ, hScale⟩ := firstForecast_adjacentScale_uniform_internal S (ϰ := ϰ) (γ₁ := γ₁)
    (K := K) ⟨hγ₀.1, hγ₀.2.trans (by norm_num)⟩ (by dsimp only [K, N]; positivity)
  refine ⟨min e (min e' 1), lt_min he (lt_min he' zero_lt_one), M, hM, J, hJ, ?_⟩
  intro ε δ Krough D k χ ρ E hε hδ _hγ hOrd Ω mΩ P 𝓕 W R b₀ hRun hPartial m
  obtain ⟨_, _, _, _, _, _, _, _, hSm, _⟩ := hPartial m
  filter_upwards [hRun.2.2.2.2 m, hSm] with x hStep hS hWhole
  dsimp only
  let i := R.runInput W m x
  let T := R.TNN (m + 1) x
  let t : ℝ := T
  let d := D.base.plan i.1
  let A := R.plannedPlus D W (m + 1) x
  let H := R.plannedHiggs D (m + 1) x
  have hτ : R.τNN D W (m + 1) x = T := hWhole
  obtain ⟨hPos, _, _, hCert, _, hWin, _⟩ := hStep
  rw [hτ] at hPos hCert
  have ht : 0 < t := NNReal.coe_pos.mpr hPos
  have htMin : t ≤ min ε δ := forecast_cap_le_min_internal S hε.1.le hδ.le _ _ _
  have hte : t ≤ e := (htMin.trans (min_le_left _ _)).trans (hε.2.trans (min_le_left _ _))
  have hte' : t ≤ e' := (htMin.trans (min_le_left _ _)).trans
    (hε.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht₁ : t ≤ 1 := (htMin.trans (min_le_left _ _)).trans
    (hε.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hPrep, hSlab, _, _, _⟩ := hOrd.2.2.2.1 i.1
  have hs : (plannedHalf D k i.1 : ℝ) = 0 ∨ (plannedHalf D k i.1 : ℝ) = t / 2 := by
    dsimp only [plannedHalf, halfDelay]
    split
    · exact Or.inr (NNReal.coe_div _ _)
    · exact Or.inl NNReal.coe_zero
  have htNN : t.toNNReal = T := Real.toNNReal_coe
  have hV := firstMean_transferJet_of_certificate S ⟨ht, ht₁⟩ hκ hκ₂ hs
    (d := d) (by rw [htNN]; exact hPrep) (by rw [htNN]; exact hCert) hWin
  let v := D.transfer i
  obtain ⟨hAS, _, hFB, hHB⟩ := hEnd hPos hte hPrep.1 hSlab
  have hJump0 := hJump T i.1.val.1 d ⟨ht, hte'⟩ hPrep.1 hSlab
  have hA : A = d.B t + d.C t + ⇑v := rfl
  have hVsm : ContDiff ℝ (⊤ : ℕ∞) ((⇑v : Torus2 → Conn) ∘ torusProj) := by
    have ha : ContDiff ℝ (⊤ : ℕ∞)
        (fun y => A (torusProj y) - (d.B t + d.C t) (torusProj y)) := hS.2.1.sub hAS
    rw [hA] at ha
    convert ha using 1
    funext y
    change v (torusProj y) = (d.B t + d.C t) (torusProj y) + v (torusProj y) -
      (d.B t + d.C t) (torusProj y)
    abel
  have hCs : Continuous (d.C t) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hSol, _⟩ := hPrep.1
    exact continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hSol.2.1.1
      (show t ∈ Ioc 0 t from ⟨ht, le_rfl⟩)).continuous
  obtain ⟨hC, hJ'⟩ := firstMean_jump_bounds ⟨ht, ht₁⟩ hM₀ hReg hRough hTransferExp
    hCs hJump0 hV.1
  have hFM : F ≤ M := by
    dsimp only [M]
    linarith [Real.sqrt_nonneg (2 * M₀)]
  have hMM' : M ≤ M' := by
    dsimp only [M']
    linarith [mul_nonneg hb hM.le]
  have hFC : ∀ y, twoFormNorm (curvature S A y) ≤ M' * t ^ (-2 : ℝ) := by
    rw [hA]
    apply firstMean_curvature_of_jet S ⟨ht, ht₁⟩ hp₂ hM.le
      (hAS.of_le (by simp)) (hVsm.of_le (by simp))
    · intro y
      have hCM : Real.sqrt (2 * M₀) ≤ M := by dsimp only [M]; linarith
      exact (hC y).trans (mul_le_mul_of_nonneg_right hCM (Real.rpow_nonneg ht.le _))
    · intro y
      exact (hFB y).trans (mul_le_mul_of_nonneg_right hFM (Real.rpow_nonneg ht.le _))
    · exact hV.1
    · exact hV.2
  have hHP : ∀ y, ‖H y‖ ≤ M * t ^ (-(γ₀⁻¹ + (rOf ϰ)⁻¹ + deltaLossOf ϰ)) := fun y =>
    (hHB y).trans (mul_le_mul_of_nonneg_right hFM (Real.rpow_nonneg ht.le _))
  have hH' : ∀ y, ‖H y‖ ≤ M' * t ^ (-(γ₀⁻¹ + (rOf ϰ)⁻¹ + deltaLossOf ϰ)) := fun y =>
    (hHP y).trans (mul_le_mul_of_nonneg_right hMM' (Real.rpow_nonneg ht.le _))
  have hEnergy := firstMean_endpoint_energy S (r := rOf ϰ) ⟨ht, ht₁⟩ hM' hp hγ₁ (by linarith)
    (hS.2.1.of_le (by simp)) (continuous_of_continuous_comp_torusProj hS.2.2.1.continuous) hFC hH'
  have hAJ : (fun y => A y - d.B t y) = fun y => d.C t y + v y := by
    funext y
    rw [hA]
    change d.B t y + d.C t y + v y - d.B t y = _
    abel
  refine ⟨hScale ⟨ht, htMin⟩ ht₁ hEnergy, hHP, ?_⟩
  change (⨆ y, ‖A y - d.B t y‖) ^ 2 ≤ _
  simp only [congrFun hAJ]
  refine hJ'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg ht.le _)) (add_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht.le _)))
  dsimp only [M]
  linarith [Real.sqrt_nonneg (2 * M₀)]

private theorem firstMean_cap_le_uncapped (S : YMHSetting n 𝔤 V)
    {ε δ r γ₀ : ℝ} (A : Torus2 → Conn) (H : Torus2 → V) (L : ℕ) :
    (capOf S ε δ r γ₀ A H L : ℝ) ≤
      (min (timeScale1 S ε δ r γ₀ A H) (timeScale2 S ε A)).toReal := by
  rw [capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono (AdmissibleRestart.min_timeScale_ne_top S ε δ r γ₀ A H)
    (min_le_left _ _)

private theorem firstMean_cap_one_eq_uncapped (S : YMHSetting n 𝔤 V)
    {ε δ r γ₀ : ℝ} (hε : ε ≤ 1) (A : Torus2 → Conn) (H : Torus2 → V) :
    (capOf S ε δ r γ₀ A H 1 : ℝ) =
      (min (timeScale1 S ε δ r γ₀ A H) (timeScale2 S ε A)).toReal := by
  rw [capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg, min_eq_left]
  refine (min_le_left _ _).trans
    ((AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ r γ₀ A H).trans ?_)
  exact ENNReal.ofReal_le_ofReal (by simpa using hε)

private theorem firstMean_dissipation_integrable (S : YMHSetting n 𝔤 V)
    {H : ℝ} (hH : 0 < H) {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Icc 0 H) B) :
    IntervalIntegrable (fun s => ∫ y, ‖covDivCurvature S (B s) y‖ ^ 2) volume 0 H := by
  apply ContinuousOn.intervalIntegrable_of_Icc hH.le
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun s : Icc (0 : ℝ) H => ∫ y, ‖covDivCurvature S (B s) y‖ ^ 2)
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ)
    (f := fun (s : Icc (0 : ℝ) H) y => ‖covDivCurvature S (B s) y‖ ^ 2)
    (hB.continuous_energy_densities S hH).2 isCompact_univ

/-- Internal (#98; G). Both smooth dissipation bounds come directly from the two
caps. This version retains the uncapped outgoing scale for the cross term. -/
theorem firstForecast_dissipation_of_caps_internal (S : YMHSetting n 𝔤 V)
    {ε δ γ₀ ϰ : ℝ} (hε : ε ∈ Icc 0 1) (hα : 0 < deltaLossOf ϰ)
    {A A' : Torus2 → Conn} {H H' : Torus2 → V}
    {B B' : ℝ → Torus2 → Conn} (hB : IsSmoothYMFlowFrom S A B)
    (hB' : IsSmoothYMFlowFrom S A' B') {T t : ℝ} {L L' : ℕ}
    (hT : 0 < T) (ht : 0 < t)
    (hCap : T ≤ (capOf S ε δ (rOf ϰ) γ₀ A H L : ℝ))
    (hCap' : t ≤ (capOf S ε δ (rOf ϰ) γ₀ A' H' L' : ℝ)) :
    let α := deltaLossOf ϰ
    let u := (min (timeScale1 S ε δ (rOf ϰ) γ₀ A' H') (timeScale2 S ε A')).toReal
    let M := (2 * (2 * α))⁻¹
    (∫ s in (0 : ℝ)..T, ∫ y, ‖covDivCurvature S (B s) y‖ ^ 2) ≤ M * T ^ (-1 - 2 * α) ∧
    (∫ s in (0 : ℝ)..t, ∫ y, ‖covDivCurvature S (B' s) y‖ ^ 2) ≤ M * t ^ (-1 - 2 * α) ∧
    Real.sqrt (∫ s in (0 : ℝ)..t, ∫ y, ‖covDivCurvature S (B' s) y‖ ^ 2) ≤
      Real.sqrt M * u ^ (-1 / 2 - α) := by
  intro α u M
  have htu : t ≤ u := hCap'.trans (firstMean_cap_le_uncapped S A' H' L')
  have hu : 0 < u := ht.trans_le htu
  have hCaps := firstMean_cap_one_eq_uncapped S hε.2 (δ := δ) (r := rOf ϰ) (γ₀ := γ₀) A' H'
  have hCore := roughJump_smooth_dissipation_internal S hB' hε hu (η := 2 * α)
    (by dsimp only [α]; positivity) hCaps.ge
  refine ⟨roughJump_smooth_dissipation_internal S hB hε hT (by dsimp only [α]; positivity) hCap,
    roughJump_smooth_dissipation_internal S hB' hε ht (by dsimp only [α]; positivity) hCap', ?_⟩
  have hD := intervalIntegral.integral_mono_interval le_rfl ht.le htu
    (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    (firstMean_dissipation_integrable S hu (hB'.1.mono Icc_subset_Ici_self))
  refine (Real.sqrt_le_sqrt (hD.trans hCore)).trans_eq ?_
  rw [Real.sqrt_mul (by dsimp only [M, α]; positivity), Real.sqrt_eq_rpow (u ^ (-1 - 2 * α)),
    ← Real.rpow_mul hu.le, show (-1 - 2 * α) * (1 / 2) = -1 / 2 - α by ring]

/-- Internal (#98; G). The two connection windows have the same inverse-cap square
bound under the modified jump budget and the ordinary dissipation bounds. -/
theorem firstForecast_connection_squares_uniform_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ _γ₁ : ℝ in 𝓝[>] 4,
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ e > (0 : ℝ), ∀ Krough > (0 : ℝ), ∀ M > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {ε δ : ℝ}, ε ∈ Ioc 0 e → 0 < δ →
      ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
        {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
        {W : Ω → ℝ → TestDual Noise}, IsCylindricalWiener 𝓕 P W →
      ∀ {χ ρ : ℝ → ℝ}, χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass →
      ∀ {T t s : ℝ} {L L' : ℕ} {z : Split 𝔤 V} {d : Prepared S}
        {A : Torus2 → Conn} {H : Torus2 → V} {Bext Bp : ℝ → Torus2 → Conn},
      T ∈ Ioc 0 (1 / 128) → t ∈ Ioc 0 (1 / 128) → s ∈ Icc 0 (T / 2) →
      T ≤ (capOf S ε δ (rOf ϰ) γ₀ z.Aplus z.Hplus L : ℝ) →
      t ≤ (capOf S ε δ (rOf ϰ) γ₀ A H L' : ℝ) →
      IsLAdmissible S ϰ a ε δ γ₀ L z →
      IsCapPreparation S C₀ ϰ T.toNNReal z d Bext →
      HasIterationWitness S C₀ ϰ a Krough T z d → IsSmoothYMFlowFrom S A Bp →
      (⨆ y, ‖A y - d.B T y‖) ^ 2 ≤ M * T ^ (-2 * deltaLossOf ϰ) *
        (T ^ (1 - 4 / rOf ϰ - 4 / γ₀) + T ^ (1 - 2 * kappaOf ϰ - 8 * a)) →
      ∀ (U : Ω → TestDual Conn) (u : Ω → ℝ → Torus2 → Conn),
      (∀ᵐ x ∂P, ∃ (F : ℝ → TestDual Conn) (Z : ℝ → TestDual V),
        IsLinearLimit ϰ (T - s) χ ρ (modWindowQ d s) (modWindowP d s)
          (modWindowNoise (W x) s) F Z ∧ U x = F (T - s) ∧
        IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) t Bp (U x) (u x)) →
      let q x := ∫ y, ‖covariantCurl S (Bp t) (u x t) y‖ ^ 2
      let v x := ∫ y, ‖covCodiff S.bracket (Bp t) (u x t) y‖ ^ 2
      Integrable q P ∧ Integrable v P ∧ (∫ x, q x + v x ∂P) ≤ C * t⁻¹ := by
  filter_upwards [roughJumpForecastSquare_uniform_internal_thm.{uLaw, _, _} S]
    with C₀ hSq
  filter_upwards [hSq, Ioo_mem_nhdsGT (by norm_num : (2 : ℝ) < 3)] with γ₀ hSq hγ₀
  have hγ : 2 < γ₀ := hγ₀.1
  let gap := 2 - 4 / γ₀
  have hGap : 0 < gap :=
    sub_pos.mpr ((div_lt_iff₀ (by linarith)).2 (by linarith))
  filter_upwards [hSq] with γ₁ hSq
  filter_upwards [hSq, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 128)] with a hSq ha
  filter_upwards [hSq,
    Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 128) (show 0 < gap / 16 by positivity))]
    with ϰ hSq hϰ
  let α := deltaLossOf ϰ
  let κ := kappaOf ϰ
  have hϰ₁ : ϰ < 1 / 128 := hϰ.2.trans_le (min_le_left _ _)
  have hϰg : ϰ < gap / 16 := hϰ.2.trans_le (min_le_right _ _)
  have hPow (i : ℕ) (hi : i ≠ 0) : ϰ ^ i ≤ ϰ :=
    pow_le_of_le_one hϰ.1.le (by linarith) hi
  have hκ : κ ≤ ϰ := hPow 64 (by decide)
  have hκ₀ : 0 ≤ κ := pow_nonneg hϰ.1.le _
  have hα : α ≤ ϰ := hPow 256 (by decide)
  have hα₀ : 0 < α := pow_pos hϰ.1 _
  have hr : 4 / rOf ϰ ≤ 4 * ϰ := by
    rw [div_eq_mul_inv, rOf, zpow_neg, inv_inv]
    exact mul_le_mul_of_nonneg_left (hPow 128 (by decide)) (by norm_num)
  have hReg : 0 ≤ 2 - 4 * α - κ - 4 / rOf ϰ - 4 / γ₀ := by
    dsimp only [gap] at hϰg
    linarith
  obtain ⟨e, he, hSq⟩ := hSq
  refine ⟨min e 1, lt_min he zero_lt_one, fun Krough hKrough M hM => ?_⟩
  obtain ⟨Csq, hCsq, hSq⟩ := hSq Krough hKrough
  let D := max M (2 * (2 * α))⁻¹
  have hD : 0 < D := hM.trans_le (le_max_left _ _)
  refine ⟨Csq * (3 + 4 * D), by positivity, ?_⟩
  intro ε δ hε hδ Ω mΩ P hProb 𝓕 W hW χ ρ hχ hρ T t s L L' z d A H Bext Bp hT ht hs
    hCap hCap' hAd hPrep hWitness hBp hJ U u hU
  have hε₁ : ε ∈ Icc 0 1 := ⟨hε.1.le, hε.2.trans (min_le_right _ _)⟩
  obtain ⟨hf, hg, hM⟩ := hSq ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ δ hδ
    P 𝓕 W hW χ hχ ρ hρ T t s z L L' d A H Bext Bp hT ht hs hCap hCap' hAd
    hPrep hWitness hBp U u hU
  obtain ⟨_, _, _, _, hBs, _⟩ := hPrep.1
  obtain ⟨hIn, hOut, _⟩ := firstForecast_dissipation_of_caps_internal S hε₁ hα₀ hBs hBp
    hT.1 ht.1 hCap hCap'
  have hT₁ : T ≤ 1 := hT.2.trans (by norm_num)
  have hL : (L : ℝ) ≤ T⁻¹ := by
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (Nat.zero_lt_of_lt hAd.1)
    have he : (capOf S ε δ (rOf ϰ) γ₀ z.Aplus z.Hplus L : ℝ) ≤ (L : ℝ)⁻¹ := by
      rw [capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)).trans_eq
        (ENNReal.toReal_ofReal (inv_nonneg.mpr hLpos.le))
    exact (le_inv_comm₀ hLpos hT.1).2 (hCap.trans he)
  have hJ' : (⨆ y, ‖A y - d.B T y‖) ^ 2 ≤ D * T ^ (-2 * α) *
      (T ^ (1 - 4 / rOf ϰ - 4 / γ₀) + T ^ (1 - 2 * κ) * (T⁻¹) ^ (4 * (2 * a))) := by
    rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add hT.1,
      show 1 - 2 * κ + -(4 * (2 * a)) = 1 - 2 * κ - 8 * a by ring]
    exact hJ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hT.1.le _))
      (add_nonneg (Real.rpow_nonneg hT.1.le _) (Real.rpow_nonneg hT.1.le _)))
  have hBudget := forecastJump_budget_le_internal (a := 2 * a) (L := T⁻¹)
    ⟨hT.1, hT.2.trans (by norm_num)⟩ ⟨ht.1, ht.2.trans (by norm_num)⟩
    (inv_nonneg.mpr hT.1.le) le_rfl (by linarith [ha.1]) hκ₀ (by linarith)
    (by linarith) hD.le hReg (by linarith [ha.2]) (by linarith [ha.2]) (by linarith [ha.2])
    (hIn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hT.1.le _)))
    (hOut.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.1.le _))) hJ'
  have hLevel (p : ℝ) (hp : 0 ≤ p) : (L : ℝ) ^ p ≤ (T⁻¹) ^ (2 * p) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hL hp).trans
      (Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ hT.1).2 hT₁) (by linarith))
  refine ⟨hf, hg, hM.trans ?_⟩
  rw [mul_assoc Csq (3 + 4 * D)]
  apply mul_le_mul_of_nonneg_left _ hCsq.le
  refine le_trans ?_ hBudget
  have hA : 0 ≤ a := ha.1.le
  have hT₀ : 0 ≤ T := hT.1.le
  have ht₀ : 0 ≤ t := ht.1.le
  gcongr
  · exact hLevel (2 * a) (by positivity)
  · simpa only [show 2 * (4 * a) = 4 * (2 * a) by ring] using hLevel (4 * a) (by positivity)

/-- Internal (#98; G). Retaining only the selected connection window does not
change the inverse-cap cross bound, uniformly in both cap parameters. -/
theorem firstForecast_cross_uniform_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0, ∃ e > (0 : ℝ),
      ∀ J > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {ε δ γ₀ : ℝ}, ε ∈ Ioc 0 e →
      ∀ {T t s : ℝ} {L L' : ℕ} {z : Split 𝔤 V} {d : Prepared S}
        {A : Torus2 → Conn} {H : Torus2 → V} {Bext Bp : ℝ → Torus2 → Conn},
      T ∈ Ioc 0 1 → 0 < t → s ∈ Icc 0 T →
      T ≤ (capOf S ε δ (rOf ϰ) γ₀ z.Aplus z.Hplus L : ℝ) →
      t ≤ (capOf S ε δ (rOf ϰ) γ₀ A H L' : ℝ) →
      IsCapPreparation S C₀ ϰ T.toNNReal z d Bext → IsSmoothYMFlowFrom S A Bp →
      let u := (min (timeScale1 S ε δ (rOf ϰ) γ₀ A H) (timeScale2 S ε A)).toReal
      T ≤ J * u ^ (1 / 10 : ℝ) →
      let curvSup (B : ℝ → Torus2 → Conn) r := ⨆ y, ‖curvature S (B r) y 0 1‖
      let growth := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
        ((∫ r in s..T, curvSup d.B r) + ∫ r in (0 : ℝ)..t, curvSup Bp r))
      4 * growth * Real.sqrt (T - s) * Real.sqrt (∫ y, ‖covDivCurvature S (Bp t) y‖ ^ 2) ≤
        C * t⁻¹ := by
  let N := 2 * ‖S.bracket.toContinuousBilinearMap‖
  have hN : 0 ≤ N := mul_nonneg (by norm_num) (norm_nonneg S.bracket.toContinuousBilinearMap)
  filter_upwards [eventually_ge_atTop N] with C₀ hC₀
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 128)] with ϰ hϰ
  let α := deltaLossOf ϰ
  have hα : 0 < α := pow_pos hϰ.1 _
  have hα₁ : α ≤ 1 / 128 :=
    (pow_le_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num)) (by decide : (256 : ℕ) ≠ 0)).trans
      hϰ.2.le
  have hκ : kappaOf ϰ < 1 := pow_lt_one₀ hϰ.1.le (hϰ.2.trans (by norm_num)) (by decide)
  obtain ⟨e, he, hLoss⟩ :=
    IsSmoothYMFlowFrom.exists_lossFactor_le_rpow_neg_of_le_restartHorizon S (hN.trans hC₀) hϰ.1 hα
  refine ⟨min e (1 / 2), lt_min he (by norm_num), fun J hJ => ?_⟩
  let M := Real.sqrt ((2 * (2 * α))⁻¹)
  refine ⟨4 * (1 + N) * M * J ^ (1 / 4 : ℝ), by dsimp only [M]; positivity, ?_⟩
  intro ε δ γ₀ hε T t s L L' z d A H Bext Bp hT ht hs hCap hCap' hPrep hBp u hScale
  have hε₁ : ε ≤ 1 := hε.2.trans ((min_le_right _ _).trans (by norm_num))
  have htu : t ≤ u := hCap'.trans (firstMean_cap_le_uncapped S A H L')
  have hu₁ : u ≤ 1 := by
    have hm := (min_le_left _ (timeScale2 S ε A)).trans
      (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ (rOf ϰ) γ₀ A H)
    exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq
      (ENNReal.toReal_ofReal hε.1.le)).trans hε₁
  have hOut : lossFactor S C₀ ϰ t Bp ≤ ENNReal.ofReal (t ^ (-α)) := by
    refine hLoss (δ := δ) (r := rOf ϰ) (γ₀ := γ₀) (L := L') (Φ := H) hBp hε.1
      (hε.2.trans (min_le_left _ _)) (hε.2.trans (min_le_right _ _)) ht ?_
    simpa only [capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg] using hCap'
  have hIn := hPrep.2.2.2
  rw [Real.coe_toNNReal _ hT.1.le] at hIn
  obtain ⟨_, _, _, _, hBs, _, _, _, hInit, _⟩ := hPrep.1
  have hInit' : IsInitialClassFlow S (kappaOf ϰ) T d.A₀ d.B := by
    simpa only [Real.coe_toNNReal _ hT.1.le] using hInit
  obtain ⟨_, hInt, _⟩ := hInit'.exists_integral_curvatureSup_le hκ
  obtain ⟨_, _, hDiss⟩ := firstForecast_dissipation_of_caps_internal S ⟨hε.1.le, hε₁⟩ hα
    hBs hBp hT.1 ht hCap hCap'
  exact firstForecast_cross_prefactor_of_budgets_internal S hC₀ hT ht hs
    htu hu₁ (Real.sqrt_nonneg _) hJ.le hα₁ hScale
    (hBp.1.mono Icc_subset_Ici_self) hInt hIn hOut hDiss

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Internal (#98; G). The exact full-window Higgs pairing moment gives the
inverse-cap bound for its contribution to the majorant. -/
theorem firstForecast_higgs_bound_of_pairingMoment_internal (S : YMHSetting n 𝔤 V)
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Torus2 → V} (hH : Continuous H)
    {γ₀ γ₁ r p K M T t : ℝ} (hγ₀ : 0 < γ₀) (hγ₁ : 4 < γ₁)
    (hγ : γ₁ - 2 ≤ γ₀) (hr : 4 ≤ r) (hp : p ≤ 1 / 2) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hT : T ∈ Ioc 0 1) (ht : t ∈ Ioc 0 1)
    {ε δ : ℝ} {A : Torus2 → Conn} {L : ℕ}
    (hCap : t ≤ (capOf S ε δ r γ₀ A H L : ℝ))
    (v : Ω → TransferRows 𝔤 V)
    (hMoment :
      let X x := ∫ y, ‖(v x).hplus t y‖ ^ 2 * inner ℝ ((v x).hplus t y) ((v x).hminus t y)
      MemLp X 2 P ∧ eLpNorm X 2 P ≤
        ENNReal.ofReal (2 * Real.sqrt T * (M * T ^ (-p))) * eLpNorm H 4 volume ^ (2 : ℕ)) :
    let h x := K * (eLpNorm H 4 volume).toReal ^ (γ₁ - 4) *
      |∫ y, ‖(v x).hplus t y‖ ^ 2 * inner ℝ ((v x).hplus t y) ((v x).hminus t y)|
    let F := max 1 ((volume : Measure Torus2) univ).toReal
    Integrable h P ∧ (∫ x, h x ∂P) ≤ (2 * K * M * max 1 (F ^ γ₀)) * t⁻¹ := by
  intro h F
  let X (x : Ω) := ∫ y, ‖(v x).hplus t y‖ ^ 2 * inner ℝ ((v x).hplus t y) ((v x).hminus t y)
  let Q := (eLpNorm H 4 volume).toReal
  let R := (eLpNorm H (ENNReal.ofReal r) volume).toReal
  let V₀ : ℝ≥0∞ := (volume : Measure Torus2) univ
  have hF : 0 < F := zero_lt_one.trans_le (le_max_left _ _)
  have hR : eLpNorm H (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (t ^ (-γ₀⁻¹)) :=
    AdmissibleRestart.eLpNorm_le_of_le_timeScale1 S hγ₀ ht.1
      (hCap.trans (forecast_cap_timeScale1_internal S A H L))
  have hfinR := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR
  have hRpow : R ^ γ₀ ≤ t⁻¹ := by
    have he := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hR).trans_eq
      (ENNReal.toReal_ofReal (Real.rpow_nonneg ht.1.le _))
    refine (Real.rpow_le_rpow ENNReal.toReal_nonneg he hγ₀.le).trans_eq ?_
    rw [← Real.rpow_mul ht.1.le, neg_mul, inv_mul_cancel₀ hγ₀.ne', Real.rpow_neg_one]
  have hVR : V₀ ^ (1 / (4 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal r).toReal) ≤ ENNReal.ofReal F := by
    have hr' : 0 < r := by linarith
    have h₀ : 0 ≤ (1 / 4 : ℝ) - 1 / r :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hr)
    have h₁ : (1 / 4 : ℝ) - 1 / r ≤ 1 := by linarith [one_div_nonneg.mpr hr'.le]
    rw [ENNReal.toReal_ofReal hr'.le, ENNReal.toReal_ofNat]
    refine (ENNReal.rpow_le_rpow (le_max_right 1 V₀) h₀).trans ?_
    change max 1 V₀ ^ (1 / 4 - 1 / r) ≤ ENNReal.ofReal (max 1 V₀.toReal)
    rw [ENNReal.ofReal_max, ENNReal.ofReal_one, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le
      (le_max_left 1 V₀) h₁
  have hQR : eLpNorm H 4 volume ≤ ENNReal.ofReal F * eLpNorm H (ENNReal.ofReal r) volume := by
    have hq : (4 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal hr
    exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hH.aestronglyMeasurable).trans
      ((mul_le_mul_right hVR _).trans_eq (mul_comm _ _))
  have hFQR : ENNReal.ofReal F * eLpNorm H (ENNReal.ofReal r) volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinR
  have hfinQ : eLpNorm H 4 volume ≠ ⊤ := ne_top_of_le_ne_top hFQR hQR
  have hQRreal : Q ≤ F * R := by
    simpa only [Q, R, ENNReal.toReal_mul, ENNReal.toReal_ofReal hF.le] using
      ENNReal.toReal_mono hFQR hQR
  have hQpow := forecastHiggs_budget_le_internal ht ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    hF.le hQRreal (show 0 ≤ γ₁ - 2 by linarith) hγ hRpow
  have hAbsorb : 2 * Real.sqrt T * (M * T ^ (-p)) ≤ 2 * M := by
    rw [show 2 * Real.sqrt T * (M * T ^ (-p)) = (2 * M) * (Real.sqrt T * T ^ (-p)) by ring,
      Real.sqrt_eq_rpow, ← Real.rpow_add hT.1]
    exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hT.1.le hT.2 (by linarith))
  have hX : eLpNorm X 2 P ≤ ENNReal.ofReal (2 * M * Q ^ (2 : ℕ)) := by
    refine hMoment.2.trans ?_
    have hScale₀ : 0 ≤ 2 * Real.sqrt T * (M * T ^ (-p)) :=
      mul_nonneg (by positivity) (mul_nonneg hM (Real.rpow_nonneg hT.1.le _))
    rw [← ENNReal.ofReal_toReal hfinQ, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul hScale₀]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAbsorb (sq_nonneg Q))
  obtain ⟨hi, hMean⟩ :=
    forecastMeanAbs_le_internal hMoment.1.aestronglyMeasurable (by positivity) hX
  refine ⟨hi.abs.const_mul _, ?_⟩
  change (∫ x, (K * Q ^ (γ₁ - 4)) * |X x| ∂P) ≤ _
  rw [integral_const_mul]
  calc
    _ ≤ K * Q ^ (γ₁ - 4) * (2 * M * Q ^ (2 : ℕ)) :=
      mul_le_mul_of_nonneg_left hMean (by positivity)
    _ = (2 * K * M) * Q ^ (γ₁ - 2) := by
      rw [show K * Q ^ (γ₁ - 4) * (2 * M * Q ^ (2 : ℕ)) =
        (2 * K * M) * (Q ^ (γ₁ - 4) * Q ^ (2 : ℕ)) by ring,
        ← Real.rpow_natCast, ← Real.rpow_add' ENNReal.toReal_nonneg (by linarith),
        show γ₁ - 4 + (↑(2 : ℕ) : ℝ) = γ₁ - 2 by push_cast; ring]
    _ ≤ _ := by
      rw [mul_assoc (2 * K * M)]
      exact mul_le_mul_of_nonneg_left hQpow (by positivity)

private theorem firstMean_measurable_observables (S : YMHSetting n 𝔤 V)
    {X : Type*} [MeasurableSpace X] {A U : X → Torus2 → Conn}
    {H Hplus Hminus : X → Torus2 → V}
    (hA : Measurable[_, borel Conn] (Function.uncurry A))
    (hU : Measurable[_, borel Conn] (Function.uncurry U))
    (hH : Measurable[_, borel V] (Function.uncurry H))
    (hPlus : Measurable[_, borel V] (Function.uncurry Hplus))
    (hMinus : Measurable[_, borel V] (Function.uncurry Hminus))
    {γ K : ℝ} (hγ : 4 < γ) :
    ∃ Y M : X → ℝ, Measurable Y ∧ Measurable M ∧
      ∀ x, ContDiff ℝ 1 (A x ∘ torusProj) → ContDiff ℝ 1 (U x ∘ torusProj) →
        let v : TransferRows 𝔤 V := ⟨fun _ => U x, fun _ => Hplus x, fun _ => Hminus x⟩
        Y x = iterationTerms S γ K 0 (fun _ => A x) (H x) v ∧
          M x = forecastMajorant S γ K 0 (fun _ => A x) (H x) v := by
  borelize 𝔤 Conn V
  let P := X × Torus2
  let pr (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  let B := CertificateSize.Field.deterministic (Y := Unit) (fun x (_ : ℝ) => A x)
    (hA.comp (measurable_fst.prodMk measurable_snd.snd))
  let a := CertificateSize.Field.deterministic (Y := Unit) (fun x (_ : ℝ) => U x)
    (hU.comp (measurable_fst.prodMk measurable_snd.snd))
  let D (F : CertificateSize.Field X Unit Conn) (i j : Fin 2) :=
    (((F.mapContinuous (pr j) (pr j).continuous).partial i).value)
  let lift (p : P) : (X × TestedWienerPath Unit) × ℝ × Torus2 :=
    ((p.1, fun _ => 0), 0, p.2)
  have hLift : Measurable lift :=
    (measurable_fst.prodMk measurable_const).prodMk (measurable_const.prodMk measurable_snd)
  let DB (i j : Fin 2) (p : P) := D B i j (lift p).1 0 p.2
  let Da (i j : Fin 2) (p : P) := D a i j (lift p).1 0 p.2
  have hDB (i j : Fin 2) : Measurable (DB i j) :=
    ((B.mapContinuous (pr j) (pr j).continuous).partial i).measured.comp hLift
  have hDa (i j : Fin 2) : Measurable (Da i j) :=
    ((a.mapContinuous (pr j) (pr j).continuous).partial i).measured.comp hLift
  have hB₀ (j : Fin 2) : Measurable (fun p : P => A p.1 p.2 j) :=
    (pr j).continuous.measurable.comp hA
  have ha₀ (j : Fin 2) : Measurable (fun p : P => U p.1 p.2 j) :=
    (pr j).continuous.measurable.comp hU
  have hbr {f g : P → 𝔤} (hf : Measurable f) (hg : Measurable g) :
      Measurable (fun p => S.bracket (f p) (g p)) :=
    S.bracket.toContinuousBilinearMap.continuous₂.measurable.comp (hf.prodMk hg)
  let deriv (j k : Fin 2) (p : P) := Da j k p + S.bracket (A p.1 p.2 j) (U p.1 p.2 k)
  have hDeriv (j k : Fin 2) : Measurable (deriv j k) := (hDa j k).add (hbr (hB₀ j) (ha₀ k))
  let F (p : P) := DB 0 1 p - DB 1 0 p + S.bracket (A p.1 p.2 0) (A p.1 p.2 1)
  let J (p : P) := deriv 0 1 p - deriv 1 0 p
  let div (p : P) := -(∑ j, deriv j j p)
  have hF : Measurable F := ((hDB 0 1).sub (hDB 1 0)).add (hbr (hB₀ 0) (hB₀ 1))
  have hJ : Measurable J := (hDeriv 0 1).sub (hDeriv 1 0)
  have hDiv : Measurable div := (Finset.measurable_sum _ fun j _ => hDeriv j j).neg
  have hI {f : P → ℝ} (hf : Measurable f) : Measurable (fun x : X => ∫ y, f (x, y)) :=
    hf.stronglyMeasurable.integral_prod_right'.measurable
  have hQ : Measurable (fun x => (eLpNorm (H x) 4 volume).toReal) := by
    apply ENNReal.measurable_toReal.comp
    have hae (x : X) : AEStronglyMeasurable (H x) volume :=
      (hH.comp (measurable_const.prodMk measurable_id) : Measurable (H x)).aestronglyMeasurable
    simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top (hae _)]
    exact ENNReal.continuous_rpow_const.measurable.comp
      ((ENNReal.continuous_rpow_const.measurable.comp hH.enorm).lintegral_prod_right' (ν := volume))
  let sq (x : X) := ∫ y, ‖J (x, y)‖ ^ 2
  let cross (x : X) := 2 * ∫ y, inner ℝ (F (x, y)) (J (x, y))
  let bracket (x : X) := 2 * ∫ y, inner ℝ (F (x, y)) (S.bracket (U x y 0) (U x y 1))
  let higgs (x : X) := K * (eLpNorm (H x) 4 volume).toReal ^ (γ - 4) *
    |∫ y, ‖Hplus x y‖ ^ 2 * inner ℝ (Hplus x y) (Hminus x y)|
  have hInner {f g : P → 𝔤} (hf : Measurable f) (hg : Measurable g) :
      Measurable (fun p => inner ℝ (f p) (g p)) :=
    continuous_inner.measurable.comp (hf.prodMk hg)
  have hInnerH : Measurable (fun p : P => inner ℝ (Hplus p.1 p.2) (Hminus p.1 p.2)) :=
    continuous_inner.measurable.comp (hPlus.prodMk hMinus)
  have hHiggs : Measurable higgs :=
    (measurable_const.mul ((Real.continuous_rpow_const (by linarith)).measurable.comp hQ)).mul
      (continuous_abs.measurable.comp (hI (f := fun p =>
        ‖Hplus p.1 p.2‖ ^ 2 * inner ℝ (Hplus p.1 p.2) (Hminus p.1 p.2))
        ((hPlus.norm.pow_const (2 : ℕ)).mul hInnerH)))
  have hSq : Measurable sq := hI (hJ.norm.pow_const 2)
  have hCross : Measurable cross := (measurable_const (a := (2 : ℝ))).mul (hI (hInner hF hJ))
  have hBracket : Measurable bracket :=
    (measurable_const (a := (2 : ℝ))).mul (hI (hInner hF (hbr (ha₀ 0) (ha₀ 1))))
  refine ⟨fun x => sq x + cross x + bracket x + higgs x,
    fun x => 2 * sq x + |cross x| + (∫ y, ‖div (x, y)‖ ^ 2) + higgs x,
    ((hSq.add hCross).add hBracket).add hHiggs,
    (((measurable_const.mul hSq).add (continuous_abs.measurable.comp hCross)).add
      (hI (hDiv.norm.pow_const 2))).add hHiggs, ?_⟩
  intro x hAs hUs v
  have hDB' (i j : Fin 2) (y : Torus2) :
      DB i j (x, y) = torusPartial i (fun z => A x z j) y :=
    (B.mapContinuous (pr j) (pr j).continuous).partial_eq rfl i y
      (CertificateSize.differentiableAt_torusLine ((pr j).contDiff.comp hAs) i y)
  have hDa' (i j : Fin 2) (y : Torus2) :
      Da i j (x, y) = torusPartial i (fun z => U x z j) y :=
    (a.mapContinuous (pr j) (pr j).continuous).partial_eq rfl i y
      (CertificateSize.differentiableAt_torusLine ((pr j).contDiff.comp hUs) i y)
  simp only [iterationTerms, forecastMajorant, v, sq, cross, bracket, higgs, F, J, div, deriv,
    hDB', hDa', curvature, covariantCurl, covCodiff, covD, Fin.sum_univ_two, and_self]

private theorem firstMean_closed_source_tendsto {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r t : ℝ} (hr : 0 < r) {K : Kernel E} {x : Torus2} {J : ℝ → Torus2 → E →L[ℝ] E}
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => J z.1 (torusProj z.2))
      (Icc 0 r ×ˢ univ)) (he : ∀ b ∈ Ioc 0 r, ∀ y, J b y = K b y t x) (y : Torus2) :
    Tendsto (fun b => K b y t x) (𝓝[>] 0) (𝓝 (J 0 y)) := by
  have hc : ContinuousOn (fun b => J b y) (Icc 0 r) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    exact hJ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun b hb => ⟨hb, mem_univ _⟩)
  have hn : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 r] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hr]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  refine ((hc 0 ⟨le_rfl, hr.le⟩).mono_left hn).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hr] with b hb
  exact he b hb y

/-- Internal (#98; G). Fixed tests of the incoming rough traces and the
measurable smooth carrier determine both outgoing energy observables. -/
theorem firstForecast_measurable_of_endpointTests_internal (S : YMHSetting n 𝔤 V)
    {X : Type*} [MeasurableSpace X] {κ γ K : ℝ} (hκ : 0 < κ) (hκ' : κ < 1)
    (hγ : 4 < γ) (t : X → ℝ) (ht : Measurable t) (ht₀ : ∀ x, 0 < t x)
    (B : X → ℝ → Torus2 → Conn) (hB : ∀ x, IsYMFlowOn S (Icc 0 (t x)) (B x))
    (hBm : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2))
    (H : X → Torus2 → V) (hH : Measurable[_, borel V] (Function.uncurry H))
    (u : X → TestedWienerPath Conn) (z : X → TestedWienerPath V)
    (hu : Measurable u) (hz : Measurable z) :
    ∃ Y M : X → ℝ, Measurable Y ∧ Measurable M ∧
      ∀ x (Hp Z : TestDual V) (U : TestDual Conn) (v : TransferRows 𝔤 V),
        IsRepresentedBy Hp (H x) → IsTransfer S κ (t x) (B x) Hp U Z v →
        (∀ φ e, u x (0, φ, e) = inner ℝ (U φ) e) →
        (∀ φ e, z x (0, φ, e) = inner ℝ (Z φ) e) →
        Y x = iterationTerms S γ K (t x) (B x) (H x) v ∧
          M x = forecastMajorant S γ K (t x) (B x) (H x) v := by
  borelize Conn V
  have hPos (x : X) : IsYMFlowOn S (Ioc 0 (t x)) (B x) := (hB x).mono Ioc_subset_Icc_self
  obtain ⟨Q, _, P, hKP, hQm, hPm⟩ := measurable_preparationKernels_internal S t B ht
    (fun x => ⟨ht₀ x, hPos x⟩) hBm
  have hSrcQ (x : X) (a : ℝ) (ha : a ∈ Ioc 0 (t x)) (y : Torus2) :
      ∃ J : ℝ → Torus2 → Conn →L[ℝ] Conn,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => J p.1 (torusProj p.2))
          (Icc 0 (a / 2) ×ˢ univ) ∧
        ∀ b ∈ Ioc 0 (a / 2), ∀ w, J b w = Q x b w a y := by
    obtain ⟨J, hJ, he, _, _⟩ := exists_curvatureKernel_closed_source_slice_bracket S
      (half_pos ha.1) (half_lt_self ha.1) ha.2 (hB x) (hKP x).1 y
    exact ⟨J, hJ, he⟩
  have hSrcP (x : X) (a : ℝ) (ha : a ∈ Ioc 0 (t x)) (y : Torus2) :
      ∃ J : ℝ → Torus2 → V →L[ℝ] V,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => J p.1 (torusProj p.2))
          (Icc 0 (a / 2) ×ˢ univ) ∧
        ∀ b ∈ Ioc 0 (a / 2), ∀ w, J b w = P x b w a y := by
    obtain ⟨J, hJ, he, _⟩ := exists_covHeatKernel_closed_source_joint (higgsAct S)
      S.inner_rhoStar_left (half_pos ha.1) (half_lt_self ha.1) ha.2
      ((hB x).1.mono (prod_mono_left (Icc_subset_Icc_right ha.2))) (hKP x).2.2
    obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    refine ⟨fun b w => J b w (torusProj ξ), ?_, fun b hb w => he b hb w _⟩
    exact hJ.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      (fun _ hb => ⟨hb.1, mem_univ _⟩)
  have hSourceP (x : X) (a : ℝ) (ha : a ∈ Ioc 0 (t x)) (y : Torus2) :
      ∃ J : Torus2 → V →L[ℝ] V, ContDiff ℝ (⊤ : ℕ∞) (J ∘ torusProj) ∧
        ∀ w, Tendsto (fun b => P x b w a y) (𝓝[>] 0) (𝓝 (J w)) := by
    obtain ⟨J, hJ, he⟩ := hSrcP x a ha y
    exact Exists.intro (J 0)
      (And.intro (contDiff_torusLift_slice hJ ⟨le_rfl, (half_pos ha.1).le⟩)
        (firstMean_closed_source_tendsto (half_pos ha.1) hJ he))
  let vH (x : X) : TestedWienerPath V := fun l =>
    inner ℝ (∫ y, (l.2.1 : Torus2 → ℝ) y • H x y) l.2.2
  have hvH : Measurable vH := by
    apply Measurable.of_eval
    intro l
    apply (continuous_id.inner (𝕜 := ℝ) continuous_const).measurable.comp
    exact (((continuous_testFunction l.2.1).measurable.comp measurable_snd).smul
      hH).stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨a, ha, haId⟩ := exists_measurable_completedPairKernel_internal t ht Q u
    (hQm Q (Or.inl rfl)) hu (by
      intro x b hb y
      obtain ⟨J, hJ, he⟩ := hSrcQ x b hb y
      exact ⟨J 0, contDiff_torusLift_slice hJ ⟨le_rfl, (half_pos hb.1).le⟩,
        firstMean_closed_source_tendsto (half_pos hb.1) hJ he⟩)
  obtain ⟨p, hp, hpId⟩ := exists_measurable_completedPairKernel_internal t ht P vH hPm hvH hSourceP
  obtain ⟨q, hq, hqId⟩ := exists_measurable_completedPairKernel_internal t ht P z hPm hz hSourceP
  have hEval : Measurable (fun w : X × Torus2 => (w.1, t w.1, w.2)) :=
    measurable_fst.prodMk ((ht.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨Y, M, hY, hM, hId⟩ := firstMean_measurable_observables S
    (A := fun x => B x (t x)) (U := fun x => a x (t x))
    (Hplus := fun x => p x (t x)) (Hminus := fun x => q x (t x))
    (hBm.comp hEval) (ha.comp hEval) hH (hp.comp hEval) (hq.comp hEval) (K := K) hγ
  refine ⟨Y, M, hY, hM, ?_⟩
  intro x Hp Z U v hRep hv hu' hz'
  have htx : t x ∈ Ioc 0 (t x) := ⟨ht₀ x, le_rfl⟩
  have hU : IsDistribution U := by
    obtain ⟨w, hw, h0, _⟩ := hv.1.2.1
    exact h0 ▸ (hw.1 0 ⟨le_rfl, (ht₀ x).le⟩).1
  have hDist (L : TestDual V) (f : ℝ → Torus2 → V)
      (hf : IsCovHeatPropagation (higgsAct S) κ (t x) (B x) L f) : IsDistribution L := by
    obtain ⟨w, hw, h0, _⟩ := hf.2.1
    exact h0 ▸ (hw.1 0 ⟨le_rfl, (ht₀ x).le⟩).1
  have hAeq : a x (t x) = v.a (t x) := by
    funext y
    obtain ⟨J, hJ, he⟩ := hSrcQ x (t x) htx y
    have hLim := firstMean_closed_source_tendsto (half_pos htx.1) hJ he
    exact (haId x _ htx U hU hu' y (J 0) hLim).trans
      (IsCovHeatPropagationCurv.apply_eq_pairKernel_sourceSlice (hB x) (hKP x).1
        hκ (by linarith) hv.1 htx.1 htx.2 hLim).symm
  have hScalar (L : TestDual V) (f : ℝ → Torus2 → V)
      (hf : IsCovHeatPropagation (higgsAct S) κ (t x) (B x) L f)
      (F : Torus2 → V)
      (hF : ∀ y J, (∀ w, Tendsto (fun b => P x b w (t x) y) (𝓝[>] 0) (𝓝 (J w))) →
        F y = pairKernel L J) : F = f (t x) := by
    funext y
    obtain ⟨J, hJ, he⟩ := hSrcP x (t x) htx y
    exact (hF y (J 0) (firstMean_closed_source_tendsto (half_pos htx.1) hJ he)).trans
      (completed_scalar_pair_internal S hκ hκ' (half_pos htx.1) (half_lt_self htx.1)
        htx.2 (hPos x) (hKP x).2.2 hf y hJ he).symm
  have hP' : p x (t x) = v.hplus (t x) :=
    hScalar Hp v.hplus hv.2.1 _ (hpId x _ htx Hp (hDist _ _ hv.2.1)
      (fun φ e => by dsimp only [vH]; rw [hRep φ]))
  have hQ' : q x (t x) = v.hminus (t x) :=
    hScalar Z v.hminus hv.2.2 _ (hqId x _ htx Z (hDist _ _ hv.2.2) hz')
  have hSmooth : ContDiff ℝ 1 (a x (t x) ∘ torusProj) := by
    rw [hAeq]
    exact (contDiff_torusLift_slice hv.1.1.1 htx).of_le (by simp)
  have h := hId x
    ((contDiff_torusLift_slice (hPos x).1 htx).of_le (by simp)) hSmooth
  simpa only [iterationTerms, forecastMajorant, hAeq, hP', hQ'] using h

section RunKernels

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {D : ModifiedData S ϰ a ε δ γ₀}
  {k : Coefficients} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}

omit [IsProbabilityMeasure P] in
private theorem firstMean_run_kernels {W : Ω → ℝ → TestDual Noise}
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hγ : 4 < k.γ₁) (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N)
    (hPartial : PartialData D k P 𝓕 W R) (m : ℕ)
    (u : Ω × Paths → TestedWienerPath Conn) (z : Ω × Paths → TestedWienerPath V)
    (hu : Measurable[(R.H D k W (m + 1)).prod inferInstance] u)
    (hz : Measurable[(R.H D k W (m + 1)).prod inferInstance] z) :
    ∃ Y M : Ω × Paths → ℝ,
      Measurable[(R.H D k W (m + 1)).prod inferInstance] Y ∧
      Measurable[(R.H D k W (m + 1)).prod inferInstance] M ∧
      ∀ᵐ x ∂P, ∀ w (Hp Z : TestDual V) (U : TestDual Conn) (v : TransferRows 𝔤 V),
        let t := R.T₂ D k W (m + 1) x
        let B := R.forecastFlow (m + 1) x
        let H := R.plannedHiggs D (m + 1) x
        IsRepresentedBy Hp H → IsTransfer S (kappaOf ϰ) t B Hp U Z v →
        (∀ φ e, u (x, w) (0, φ, e) = inner ℝ (U φ) e) →
        (∀ φ e, z (x, w) (0, φ, e) = inner ℝ (Z φ) e) →
        Y (x, w) = iterationTerms S k.γ₁ k.Kmid t B H v ∧
          M (x, w) = forecastMajorant S k.γ₁ k.Kmid t B H v := by
  let B := R.forecastFlow (m + 1)
  let H := R.plannedHiggs D (m + 1)
  let t := R.T₂ D k W (m + 1)
  let G : Set Ω := {x | 0 < t x ∧ Continuous (H x) ∧
    IsSmoothYMFlowFrom S (R.plannedPlus D W (m + 1) x) (B x)}
  obtain ⟨hPrev, _, _, hHm, _, hTm, _, hBm, hSmooth, _⟩ := hPartial m
  have hGood : ∀ᵐ x ∂P, x ∈ G := hSmooth.mono fun _ hx =>
    ⟨NNReal.coe_pos.mpr hx.1, continuous_of_continuous_comp_torusProj hx.2.2.1.continuous, hx.2.2.2⟩
  have hLift : (𝓕 0 : MeasurableSpace Ω) ≤ (R.G m : MeasurableSpace Ω) :=
    (R.stop m).le_measurableSpace_of_const_le (fun _ => zero_le)
  have hG : MeasurableSet[R.H D k W (m + 1)] G :=
    MeasurableSet.of_compl ((hLift.trans hPrev) _ (hNull _ (ae_iff.1 hGood)))
  let : MeasurableSpace Ω := R.H D k W (m + 1)
  let ι (p : G × Paths) : Ω × Paths := (p.1, p.2)
  have hι : MeasurableEmbedding ι :=
    (MeasurableEmbedding.subtype_coe hG).prodMap MeasurableEmbedding.id
  have hProj : Measurable (fun p : G × Paths => (p.1 : Ω)) :=
    measurable_subtype_coe.comp measurable_fst
  let t' (p : G × Paths) := t p.1
  let B' (p : G × Paths) := B p.1
  let H' (p : G × Paths) := H p.1
  have hB' (p : G × Paths) : IsYMFlowOn S (Icc 0 (t' p)) (B' p) :=
    p.1.property.2.2.1.mono Icc_subset_Ici_self
  have hB'm : Measurable[_, borel Conn] (fun p : (G × Paths) × ℝ × Torus2 =>
      B' p.1 p.2.1 p.2.2) :=
    hBm.comp ((hProj.comp measurable_fst).prodMk measurable_snd)
  borelize V
  have hH'm : Measurable (Function.uncurry H') :=
    (measurable_uncurry_of_continuous_of_measurable
      (u := fun y (p : G × Paths) => H' p y) (fun p => p.1.property.2.1)
      (fun y => (hHm y).2.comp hProj)).comp measurable_swap
  obtain ⟨Y, M, hY, hM, hId⟩ := firstForecast_measurable_of_endpointTests_internal S
    hκ hκ₁ hγ t' (hTm.coe_nnreal_real.comp hProj) (fun p => p.1.property.1)
    B' hB' hB'm H' hH'm (u ∘ ι) (z ∘ ι) (hu.comp hι.measurable) (hz.comp hι.measurable)
  obtain ⟨Y', hY', hEqY⟩ := hι.exists_measurable_extend hY (fun _ => ⟨0⟩)
  obtain ⟨M', hM', hEqM⟩ := hι.exists_measurable_extend hM (fun _ => ⟨0⟩)
  let : MeasurableSpace Ω := mΩ
  refine ⟨Y', M', hY', hM', ?_⟩
  filter_upwards [hGood] with x hx
  intro w Hp Z U v t B H hRep hv hU hZ
  let p : G × Paths := (⟨x, hx⟩, w)
  exact ⟨(congrFun hEqY p).trans (hId p Hp Z U v hRep hv hU hZ).1,
    (congrFun hEqM p).trans (hId p Hp Z U v hRep hv hU hZ).2⟩

private theorem firstMean_fixed_paths {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W) (s : ℝ≥0) :
    let w := shiftNoise W (fun _ => (s : WithTop ℝ≥0))
    let N (y : Ω) : Paths := (testedConnectionPath w y, testedHiggsPath W y)
    Measurable N ∧ P.map N =
      (P.map (testedConnectionPath W)).prod (P.map (testedHiggsPath W)) := by
  intro w N
  let σ (_ : Ω) : WithTop ℝ≥0 := 0
  have hσ : IsStoppingTime 𝓕 σ := isStoppingTime_const 𝓕 _
  have hbase : shiftNoise W σ = W := by
    funext y r
    rw [shiftNoise_apply_of_eq_coe (show σ y = (↑(0 : ℝ≥0) : WithTop ℝ≥0) from rfl),
      NNReal.coe_zero, zero_add, hW.zero y, sub_zero]
  have htime : (fun y : Ω => σ y + (s : WithTop ℝ≥0)) = fun _ => (s : WithTop ℝ≥0) :=
    funext fun _ => zero_add _
  have hLaw := hW.map_restrict_testedComponentPaths_partialHistory hσ
    (Eventually.of_forall fun _ => WithTop.zero_ne_top) (d := fun _ => s) measurable_const
    (MeasurableSet.univ)
  rw [Measure.restrict_univ, measure_univ, one_smul, hbase, htime] at hLaw
  borelize Conn V Noise
  have hs : IsStoppingTime 𝓕 (fun _ : Ω => (s : WithTop ℝ≥0)) := isStoppingTime_const 𝓕 _
  have hA : Measurable (testedConnectionPath w) := by
    apply Measurable.of_eval
    intro j
    exact ((WithLp.continuous_fst 2 Conn V).inner (𝕜 := ℝ) continuous_const).measurable.comp
      (hW.measurable_shiftNoise hs j.1 j.2.1)
  have hH : Measurable (testedHiggsPath W) := by
    rw [← hbase]
    apply Measurable.of_eval
    intro j
    exact ((WithLp.continuous_snd 2 Conn V).inner (𝕜 := ℝ) continuous_const).measurable.comp
      (hW.measurable_shiftNoise hσ j.1 j.2.1)
  exact ⟨hA.prodMk hH, hLaw⟩

omit [IsProbabilityMeasure P] in
private theorem firstMean_rows_map {X : Type*} [MeasurableSpace X]
    {N : Ω → X} (hN : Measurable N) {Y M : X → ℝ}
    (hY : Measurable Y) (hM : Measurable M) {C C' : ℝ} (hC : C ≤ C')
    {f g : Ω → ℝ} (hf : Y ∘ N =ᵐ[P] f) (hg : M ∘ N =ᵐ[P] g)
    (h : ForecastRowsBound P f g C) : ForecastRowsBound (P.map N) Y M C' := by
  obtain ⟨hFi, hGi, hLe, hInt⟩ := h
  refine ⟨(integrable_map_measure hY.aestronglyMeasurable hN.aemeasurable).2 (hFi.congr hf.symm),
    (integrable_map_measure hM.aestronglyMeasurable hN.aemeasurable).2 (hGi.congr hg.symm), ?_, ?_⟩
  · apply (ae_map_iff hN.aemeasurable
      ((measurableSet_le hY hM).inter (measurableSet_le measurable_const hM))).2
    filter_upwards [hf, hg, hLe] with y hy hz hw
    exact ⟨hy.trans_le (hw.1.trans_eq hz.symm), hw.2.trans_eq hz.symm⟩
  · rw [integral_map hN.aemeasurable hM.aestronglyMeasurable]
    change (∫ x, (M ∘ N) x ∂P) ≤ C'
    rw [integral_congr_ae hg]
    exact hInt.trans hC

omit [IsProbabilityMeasure P] in
private theorem firstMean_window_limits {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W)
    {T : ℝ} {s : ℝ≥0} {χ ρ : ℝ → ℝ} {d : Prepared S} {y : Ω}
    {U U' : ℝ → TestDual Conn} {Z : ℝ → TestDual V} {v : C(Torus2, Conn)}
    (h : ModWindowData S ϰ T s χ ρ d (W y) U Z U' v) :
    ∃ F Z', IsLinearLimit ϰ (T - s) χ ρ (modWindowQ d s) (modWindowP d s)
      (shiftNoise W (fun _ => (s : WithTop ℝ≥0)) y) F Z' := by
  have hShift : shiftNoise W (fun _ => (s : WithTop ℝ≥0)) y = modWindowNoise (W y) s :=
    funext (shiftNoise_apply_of_eq_coe rfl)
  rw [hShift]
  by_cases hs : s = 0
  · subst s
    have hq : modWindowQ d 0 = d.q := by funext r x a z; simp only [modWindowQ, zero_add]
    have hp : modWindowP d 0 = d.p := by funext r x a z; simp only [modWindowP, zero_add]
    have hw : modWindowNoise (W y) 0 = W y := by
      funext r
      simp only [modWindowNoise, zero_add, hW.zero y, sub_zero]
    rw [NNReal.coe_zero, sub_zero, hq, hp, hw]
    exact ⟨U, Z, h.1⟩
  · obtain ⟨Z', hZ'⟩ := (h.2.2 (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs))).1
    exact ⟨U', Z', hZ'⟩

omit [IsProbabilityMeasure P] in
private theorem firstMean_exists_rows {W : Ω → ℝ → TestDual Noise}
    {T t : ℝ} {s : ℝ≥0} {χ ρ : ℝ → ℝ} {d : Prepared S}
    {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn} {H : Torus2 → V}
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1 / 2) (ht : t ∈ Ioc 0 1)
    (hT : 0 < T) (hs : (s : ℝ) < T) (hB : IsSmoothYMFlowFrom S A B) (hH : Continuous H)
    (hLin : ∀ᵐ y ∂P, ∃ (F U : ℝ → TestDual Conn) (Q Z : ℝ → TestDual V),
      IsLinearLimit ϰ (T - s) χ ρ (modWindowQ d s) (modWindowP d s)
        (shiftNoise W (fun _ => (s : WithTop ℝ≥0)) y) F Q ∧
      IsLinearLimit ϰ T χ ρ d.q d.p (W y) U Z) :
    ∃ (F U : Ω → ℝ → TestDual Conn) (Q Z : Ω → ℝ → TestDual V)
      (v : Ω → TransferRows 𝔤 V) (Hp : TestDual V),
      IsRepresentedBy Hp H ∧ ∀ᵐ y ∂P,
        IsLinearLimit ϰ (T - s) χ ρ (modWindowQ d s) (modWindowP d s)
          (shiftNoise W (fun _ => (s : WithTop ℝ≥0)) y) (F y) (Q y) ∧
        IsLinearLimit ϰ T χ ρ d.q d.p (W y) (U y) (Z y) ∧
        IsTransfer S (kappaOf ϰ) t B Hp (F y (T - s)) (Z y T) (v y) := by
  classical
  let Hc : C(Torus2, V) := ⟨H, hH⟩
  let Hp := torusContinuousTestDual Hc
  have hRep : IsRepresentedBy Hp H := isRepresentedBy_torusContinuousTestDual Hc
  have hSlab : IsYMFlowOn S (Icc 0 t) B := hB.1.mono Icc_subset_Ici_self
  obtain ⟨vplus, hvplus⟩ :=
    (completed_smooth_scalar_propagation_internal S hκ hκ₁ ht hSlab
      (IsRepresentedBy.mem_negHolderSpace (neg_lt_zero.mpr hκ) Hc hRep)).1
  let Good (y : Ω) (F U : ℝ → TestDual Conn) (Q Z : ℝ → TestDual V)
      (v : TransferRows 𝔤 V) :=
    IsLinearLimit ϰ (T - s) χ ρ (modWindowQ d s) (modWindowP d s)
        (shiftNoise W (fun _ => (s : WithTop ℝ≥0)) y) F Q ∧
      IsLinearLimit ϰ T χ ρ d.q d.p (W y) U Z ∧
      IsTransfer S (kappaOf ϰ) t B Hp (F (T - s)) (Z T) v
  let G (y : Ω) := ∃ F U Q Z v, Good y F U Q Z v
  have hev : ∀ᵐ y ∂P, G y := by
    filter_upwards [hLin] with y ⟨F, U, Q, Z, hF, hZ⟩
    obtain ⟨⟨vA, hvA⟩, _⟩ := existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc
      S hκ hκ₁ ht.1 ht.2 hSlab (hF.1.1 _ ⟨(sub_pos.mpr hs).le, le_rfl⟩)
    obtain ⟨vminus, hvminus⟩ := (completed_smooth_scalar_propagation_internal S hκ hκ₁ ht hSlab
      (hZ.2.2.1.1 _ ⟨hT.le, le_rfl⟩)).1
    exact ⟨F, U, Q, Z, ⟨vA, vplus, vminus⟩, hF, hZ, hvA, hvplus, hvminus⟩
  let _ : Inhabited (TransferRows 𝔤 V) := ⟨⟨0, 0, 0⟩⟩
  choose! F U Q Z v hv using (show ∀ y, G y → ∃ F U Q Z v, Good y F U Q Z v from fun _ h => h)
  exact ⟨F, U, Q, Z, v, Hp, hRep, hev.mono hv⟩

end RunKernels

/-- Internal (#98; G). The first-group observable agrees with its forecast on
agreement and has the signed partial-history mean bound at the shared coefficient. -/
theorem firstMeanGoal_internal_thm (S : YMHSetting n 𝔤 V) : firstMeanGoal.{uLaw, _, _} S := by
  intro χ hχ
  filter_upwards [firstForecast_incomingGeometry_uniform_internal.{uLaw, _, _} S,
    firstForecast_connection_squares_uniform_internal.{uLaw, _, _} S,
    firstForecast_cross_uniform_internal S, ordinaryForecastEndpoint_internal_thm S]
    with C₀ hGeometry hSq hCross hEnd
  filter_upwards [hGeometry, hSq, hEnd] with γ₀ hGeometry hSq hEnd
  filter_upwards [hGeometry, hSq, hEnd] with γ₁ hGeometry hSq hEnd
  filter_upwards [hGeometry, hSq, hEnd] with a hGeometry hSq hEnd
  filter_upwards [hGeometry, hSq, hCross, hEnd,
    exists_forecastTransfer_kernel_internal.{uLaw} S χ hχ,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)]
    with ϰ hGeometry hSq hCross hEnd hWindows hϰ
  obtain ⟨_, _, _, hr, hp, hγ₁, hγ, _, _, _, _, _⟩ := hEnd
  obtain ⟨eG, heG, M, hM, J, hJ, hGeometry⟩ := hGeometry
  obtain ⟨eSq, heSq, hSq⟩ := hSq
  obtain ⟨eCross, heCross, hCross⟩ := hCross
  obtain ⟨eW, heW, hWindows⟩ := hWindows
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ₂ : kappaOf ϰ < 1 / 2 := (pow_le_of_le_one hϰ.1.le
    (hϰ.2.le.trans (by norm_num)) (by decide : (64 : ℕ) ≠ 0)).trans_lt hϰ.2
  have hκ₁ : kappaOf ϰ < 1 := hκ₂.trans (by norm_num)
  obtain ⟨Ccross, hCcross, hCross⟩ := hCross J hJ
  let e := min (10 ^ (-10 : ℤ) : ℝ) (min eG (min eSq (min eCross eW)))
  have he : e ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)) :=
    ⟨lt_min (by positivity) (lt_min heG (lt_min heSq (lt_min heCross heW.1))), min_le_left _ _⟩
  refine ⟨1, 1, zero_lt_one, zero_lt_one, fun c₄ _ cᵣ _ Krough hKrough => ?_⟩
  obtain ⟨Csq, hCsq, hSq⟩ := hSq Krough hKrough M hM
  refine ⟨1, zero_lt_one, fun Kmid hKmid => ⟨e, he, fun ε hε => ?_⟩⟩
  let Pvol := max 1 ((volume : Measure Torus2) univ).toReal
  let Ch := 2 * Kmid * M * max 1 (Pvol ^ γ₀)
  have hK : 0 < Kmid := zero_lt_one.trans_le hKmid
  have hCh : 0 ≤ Ch := by dsimp only [Ch, Pvol]; positivity
  have hC : 0 < 2 * Csq + Ccross + Ch := by linarith
  refine ⟨2 * Csq + Ccross + Ch, hC, fun Cchange hChange => ?_⟩
  have hεG : ε ∈ Ioc 0 eG := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hεSq : ε ∈ Ioc 0 eSq :=
    ⟨hε.1, hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hεCW : ε ≤ min eCross eW :=
    hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hεCross : ε ∈ Ioc 0 eCross := ⟨hε.1, hεCW.trans (min_le_left _ _)⟩
  have hεW : ε ∈ Ioc 0 eW := ⟨hε.1, hεCW.trans (min_le_right _ _)⟩
  have hεsmall : ε ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)) := ⟨hε.1, hε.2.trans he.2⟩
  have hεtiny : ε ≤ 1 / 128 := hεsmall.2.trans (by norm_num)
  intro k
  refine ⟨1, zero_lt_one, (), ?_⟩
  intro ρ hρ δ hδ D E hOrd Ω mΩ P hP 𝓕 hRC W hW hNull L₀ hL₀ z₀ hz₀ hA₀ hH₀ R hRun
  obtain ⟨vmap, _, hWindows⟩ := hWindows ρ hρ hεW hOrd
  obtain ⟨hWindows, _⟩ := hWindows hW
  apply firstMeanAt_of_fixedForecastRows_internal hW hOrd hRun (hC.le.trans hChange)
  intro m
  obtain ⟨u, z, hu, hz, hActual, hFixed⟩ :=
    firstForecast_endpointTests_internal hOrd hκ hκ₁ hεsmall hχ hρ hW hRun.1 hRun.2.1 m
  obtain ⟨Y, M', hY, hM', hId⟩ :=
    firstMean_run_kernels hκ hκ₁ hγ₁.1 hNull hRun.2.1 m u z hu hz
  obtain ⟨_, hForecast, _⟩ := hRun.2.2.2.2 m
  obtain ⟨_, _, _, _, _, _, _, _, hSmooth, _⟩ := hRun.2.1 m
  refine ⟨Y, M', hY, hM', ?_⟩
  filter_upwards [hActual, hId, hForecast, hSmooth,
    hGeometry hεG hδ.1 rfl hOrd hRun.1 hRun.2.1 m]
    with x hAct hId hFore hSmooth hGeom hx
  let b := R.state m x
  let d := D.base.plan b
  let T := R.T (m + 1) x
  let t := R.T₂ D k W (m + 1) x
  let s := plannedHalf D k b
  let A := R.plannedPlus D W (m + 1) x
  let H := R.plannedHiggs D (m + 1) x
  let B := R.forecastFlow (m + 1) x
  obtain ⟨Hp, hHp, hvActual⟩ := hFore
  have hActual := hId _ Hp _ _ _ hHp hvActual hAct.2.2.1 hAct.2.2.2
  refine ⟨hActual.1.symm, ?_⟩
  obtain ⟨hScale, hPoint, hJump⟩ := hGeom hx.1.1
  obtain ⟨hPrep, _, hIter, _, hInit⟩ := hOrd.2.2.2.1 b
  have hTcap : T ≤ (capOf S ε δ (rOf ϰ) γ₀ b.val.1.Aplus b.val.1.Hplus b.val.2 : ℝ) := le_rfl
  have htcap : t ≤ (capOf S ε δ (rOf ϰ) γ₀ A H (R.forecastLevel D k W (m + 1) x) : ℝ) := le_rfl
  have hT₀ : 0 < T := hInit.1.1
  have ht₀ : 0 < t := NNReal.coe_pos.mpr hSmooth.1
  have hTt : T ≤ 1 / 128 := hTcap.trans
    ((forecast_cap_le_min_internal S hε.1.le hδ.1.le _ _ _).trans
      ((min_le_left _ _).trans hεtiny))
  have htt : t ≤ 1 / 128 := htcap.trans
    ((forecast_cap_le_min_internal S hε.1.le hδ.1.le _ _ _).trans
      ((min_le_left _ _).trans hεtiny))
  have hTsmall : T ∈ Ioc 0 (1 / 128) := ⟨hT₀, hTt⟩
  have htsmall : t ∈ Ioc 0 (1 / 128) := ⟨ht₀, htt⟩
  have hT₁ : T ∈ Ioc 0 1 := ⟨hT₀, hTt.trans (by norm_num)⟩
  have ht₁ : t ∈ Ioc 0 1 := ⟨ht₀, htt.trans (by norm_num)⟩
  have hs : (s : ℝ) ∈ Icc 0 (T / 2) := by
    refine ⟨s.coe_nonneg, ?_⟩
    dsimp only [s, T, ModifiedRun.T, ModifiedRun.TNN, plannedHalf, halfDelay]
    split
    · rw [NNReal.coe_div, NNReal.coe_ofNat]
      exact le_rfl
    · exact div_nonneg (NNReal.coe_nonneg _) (by norm_num)
  have hsT := hs.2.trans_lt (half_lt_self hT₀)
  have hsEq : min s (stateCap S ϰ a ε δ γ₀ b / 2) = s := min_eq_left
    (NNReal.coe_le_coe.mp (by rw [NNReal.coe_div, NNReal.coe_ofNat]; exact hs.2))
  have hLin : ∀ᵐ y ∂P, ∃ (F U : ℝ → TestDual Conn) (Q Z : ℝ → TestDual V),
      IsLinearLimit ϰ (T - s) χ ρ (modWindowQ d s) (modWindowP d s)
        (shiftNoise W (fun _ => (s : WithTop ℝ≥0)) y) F Q ∧
      IsLinearLimit ϰ T χ ρ d.q d.p (W y) U Z := (hWindows b s).mono fun y ⟨U, Z, U', hw⟩ => by
    rw [hsEq] at hw
    obtain ⟨F, Q, hF⟩ := firstMean_window_limits hW hw
    exact ⟨F, U, Q, Z, hF, hw.1⟩
  have hH : Continuous H := continuous_of_continuous_comp_torusProj hSmooth.2.2.1.continuous
  have hB : IsSmoothYMFlowFrom S A B := hSmooth.2.2.2
  obtain ⟨F, U, Q, Z, v, Hp, hHp, hv⟩ :=
    firstMean_exists_rows hκ hκ₂ ht₁ hT₀ hsT hB hH hLin
  have hWin : ∀ᵐ y ∂P, ∃ (f : ℝ → TestDual Conn) (g : ℝ → TestDual V),
      IsLinearLimit ϰ (T - s) χ ρ (modWindowQ d s) (modWindowP d s)
        (modWindowNoise (W y) s) f g ∧ F y (T - s) = f (T - s) ∧
      IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) t B (F y (T - s)) (v y).a := by
    filter_upwards [hv] with y hy
    have he : shiftNoise W (fun _ => (s : WithTop ℝ≥0)) y = modWindowNoise (W y) s :=
      funext (shiftNoise_apply_of_eq_coe rfl)
    exact ⟨F y, Q y, he ▸ hy.1, rfl, hy.2.2.1⟩
  have hPr : IsCapPreparation S C₀ ϰ T.toNNReal b.val.1 d (D.base.continuation b) := by
    simpa only [T, ModifiedRun.T, ModifiedRun.TNN, Real.toNNReal_coe, Function.comp_apply, b, d]
      using hPrep
  have hSq' := hSq hεSq hδ.1 hW hχ hρ hTsmall htsmall hs hTcap htcap b.property hPr
    hIter hB hJump (fun y => F y (T - s)) (fun y => (v y).a) hWin
  have hCross' := hCross hεCross hT₁ ht₀
    (show (s : ℝ) ∈ Icc 0 T from ⟨hs.1, hsT.le⟩) hTcap htcap hPr hB hScale
  have hHiggsMom := firstForecast_higgs_window_moments_internal S hW hκ hκ₁ hTsmall ht₀
    hPr.1 hB hχ hρ hH (mul_nonneg hM.le (Real.rpow_nonneg hT₀.le _)) hPoint v
    (hv.mono fun y hy => ⟨U y, Z y, Hp, hy.2.1, hHp, hy.2.2.2⟩)
  have hHiggs := firstForecast_higgs_bound_of_pairingMoment_internal S hH
    (show 0 < γ₀ by linarith [hγ₁.1]) hγ₁.1 hγ hr hp hK.le hM.le hT₁ ht₁ htcap v hHiggsMom
  have hRows := firstForecast_rowsBound_of_moments_internal S hW hκ hκ₁ hTsmall htsmall hs.1 hsT
    hPr.1 hB hχ hρ hK.le (fun y => F y (T - s)) v hWin hSq' hCross' hHiggs
  obtain ⟨hN, hLaw⟩ := firstMean_fixed_paths hW s
  let N (y : Ω) : Paths :=
    (testedConnectionPath (shiftNoise W (fun _ => (s : WithTop ℝ≥0))) y, testedHiggsPath W y)
  have hEq : ∀ᵐ y ∂P,
      Y (x, N y) = iterationTerms S k.γ₁ k.Kmid t B H (v y) ∧
      M' (x, N y) = forecastMajorant S k.γ₁ k.Kmid t B H (v y) := by
    filter_upwards [hFixed x, hv] with y hTests hy
    obtain ⟨hu, hz⟩ := hTests (F y) (U y) (Q y) (Z y) hy.1 hy.2.1
    exact hId (N y) Hp (Z y T) (F y (T - s)) (v y) hHp hy.2.2 hu hz
  rw [← hLaw]
  apply firstMean_rows_map hN (hY.comp measurable_prodMk_left) (hM'.comp measurable_prodMk_left)
    _ (hEq.mono fun _ h => h.1) (hEq.mono fun _ h => h.2) hRows
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hChange (inv_nonneg.mpr ht₀.le)

end YangMillsGlobal.Modified
