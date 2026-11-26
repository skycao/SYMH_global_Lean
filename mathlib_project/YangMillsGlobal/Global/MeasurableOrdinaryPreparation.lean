module

public import YangMillsGlobal.Global.OrdinaryPreparation
public import YangMillsGlobal.Global.Admissibility
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNorm
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNormCurv

import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Frozen.Section5.DeterministicSmallness
import YangMillsGlobal.Gauge.HiggsActionLimit
import YangMillsGlobal.Gauge.MatrixRepresentation
import YangMillsGlobal.Global.AdmissibleRestartHiggs
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Global.AdmissibleRoughLoss
import YangMillsGlobal.Global.MeasurableDeterministicPairGraph
import YangMillsGlobal.Global.MeasurableKernels
import YangMillsGlobal.Global.MeasurableSmoothFlow
import YangMillsGlobal.Global.MeasurableTerminalGauge
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCurvatureKernelGradients
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.InvNorm.GaugeInvariance
import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck
import YangMillsGlobal.InvNorm.RelativeGaugeTemporal
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.Gauge.ChartUniqueness
import YangMillsGlobal.YMFlow.GlobalSmooth
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureBounds
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.RoughBackgroundInitialClass
import YangMillsGlobal.YMFlow.RoughBackgroundLinearJetBounds
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import YangMillsGlobal.YMFlow.SmoothUniqueness
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Measurable deterministic preparation of an ordinary restart -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Kernel" F => (ℝ → Torus2 → ℝ → Torus2 → F →L[ℝ] F)

/-- Internal (#100; H7). A smooth and rough split at admissibility level `L`. -/
@[expose] def IsLAdmissible (S : YMHSetting n 𝔤 V) (ϰ a ε δ γ₀ : ℝ)
    (L : ℕ) (z : Split 𝔤 V) : Prop :=
  1 ≤ L ∧ ContDiff ℝ (⊤ : ℕ∞) (z.Aplus ∘ torusProj) ∧
  ContDiff ℝ (⊤ : ℕ∞) (z.Hplus ∘ torusProj) ∧
  globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ) ε δ
      (rOf ϰ) γ₀ z.Aplus z.Aminus ≤ (L : ℝ≥0∞) ^ a ∧
  globalCovHolderNorm S (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) ε δ
      (rOf ϰ) γ₀ z.Aplus z.Hminus ≤ (L : ℝ≥0∞) ^ a

/-- Internal (#100; H7). Measurable deterministic preparation at the exact admissible cap. -/
@[expose] def measurable_deterministic_preparation_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ a : ℝ in 𝓝[>] 0,
    ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ ε > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀,
    ∀ {X : Type*} [MeasurableSpace X] (z : X → Split 𝔤 V) (L : X → ℕ),
      Measurable L →
      (∀ x, IsLAdmissible S ϰ a ε δ γ₀ (L x) (z x)) →
      (∀ y, Measurable[_, borel Conn] (fun x => (z x).Aplus y) ∧
        Measurable[_, borel V] (fun x => (z x).Hplus y)) →
      (∀ φ, Measurable[_, borel Conn] (fun x => (z x).Aminus φ) ∧
        Measurable[_, borel V] (fun x => (z x).Hminus φ)) →
      let cap := fun x => capOf S ε δ (rOf ϰ) γ₀ (z x).Aplus (z x).Hplus (L x)
      Measurable cap ∧ ∃ (d : X → Prepared S) (Bext : X → ℝ → Torus2 → Conn),
        (∀ x, IsPrepared S ϰ (cap x) (z x) (d x) ∧
          EqOn (Bext x) (d x).B (Ioc 0 (cap x : ℝ)) ∧
          IsInitialClassFlow S (kappaOf ϰ) (2 * (cap x : ℝ)) (d x).A₀ (Bext x) ∧
          lossFactor S C₀ ϰ (cap x) (d x).B ≤
            ENNReal.ofReal ((cap x : ℝ) ^ (-deltaLossOf ϰ))) ∧
        (∀ φ, Measurable[_, borel Conn] (fun x => (d x).A₀ φ) ∧
          Measurable[_, borel V] (fun x => (d x).H₀ φ)) ∧
        (∀ D : Prepared S → ℝ → Torus2 → Conn,
          D = Prepared.Bplus ∨ D = Prepared.B ∨ D = Prepared.C →
          Measurable[_, borel Conn] (fun y : X × ℝ × Torus2 => D (d y.1) y.2.1 y.2.2)) ∧
        Measurable[_, borel V] (fun y : X × ℝ × Torus2 => (d y.1).H y.2.1 y.2.2) ∧
        Measurable[_, borel Conn] (fun y : X × ℝ × Torus2 => Bext y.1 y.2.1 y.2.2) ∧
        Measurable[_, borel _] (fun y : X × ℝ × Torus2 =>
          gaugeMatrix S ((d y.1).g y.2.1) y.2.2) ∧
        (∀ D : Prepared S → Kernel Conn, D = Prepared.q ∨ D = Prepared.p' →
          Measurable[_, borel _] (fun y : X × ℝ × Torus2 × ℝ × Torus2 =>
            D (d y.1) y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)) ∧
        Measurable[_, borel _] (fun y : X × ℝ × Torus2 × ℝ × Torus2 =>
          (d y.1).p y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)

/-- Internal (#100; H7). Choose the smooth forecast and measure the resulting cap. -/
private theorem measurable_preparation_cap_internal (S : YMHSetting n 𝔤 V)
    {ε δ r γ₀ : ℝ} (hε : 0 ≤ ε) {X : Type*} [MeasurableSpace X]
    (z : X → Split 𝔤 V) (L : X → ℕ) (hLm : Measurable L)
    (hA : ∀ x, ContDiff ℝ (⊤ : ℕ∞) ((z x).Aplus ∘ torusProj))
    (hH : ∀ x, ContDiff ℝ (⊤ : ℕ∞) ((z x).Hplus ∘ torusProj))
    (hm : ∀ y, Measurable[_, borel Conn] (fun x => (z x).Aplus y) ∧
      Measurable[_, borel V] (fun x => (z x).Hplus y)) :
    Measurable (fun x => capOf S ε δ r γ₀ (z x).Aplus (z x).Hplus (L x)) ∧
    ∃ Bs : X → ℝ → Torus2 → Conn, (∀ x, IsSmoothYMFlowFrom S (z x).Aplus (Bs x)) ∧
      Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => Bs p.1 p.2.1 p.2.2) := by
  obtain ⟨Bs, hBs, hBsm⟩ := measurable_smoothYMFlow_internal S _ hA (fun y => (hm y).1)
  have h₁ := measurable_timeScale1_internal S ε δ r γ₀ _ _ hA hH
    (fun y => (hm y).1) (fun y => (hm y).2)
  have h₂ := measurable_timeScale2_of_smooth_family_internal S ε hε _ Bs hBs hBsm
  exact ⟨measurable_capOf_of_timeScales_internal S ε δ r γ₀ _ _ L h₁ h₂ hLm, Bs, hBs, hBsm⟩

/-- Internal (#100; H7). The admissible cap is positive for smooth forecast data. -/
private theorem preparation_cap_pos_internal (S : YMHSetting n 𝔤 V)
    {ε δ r γ₀ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {L : ℕ} (hL : 1 ≤ L)
    {z : Split 𝔤 V} (hA : ContDiff ℝ (⊤ : ℕ∞) (z.Aplus ∘ torusProj))
    (hH : Continuous z.Hplus) :
    0 < (capOf S ε δ r γ₀ z.Aplus z.Hplus L : ℝ) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLp := hH.memLp_of_hasCompactSupport (μ := volume) (p := ENNReal.ofReal r)
    (HasCompactSupport.of_compactSpace _)
  rw [capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
  exact AdmissibleRestart.restartHorizon_pos S r γ₀ hε hδ (zero_lt_one.trans_le hL') hA
    hLp.eLpNorm_lt_top.ne

/-- Internal (#100; H7). Curvature loss controls the order-zero curvature norm. -/
private theorem preparation_curvature_zero_le_loss_internal (S : YMHSetting n 𝔤 V)
    {C₀ ϰ T : ℝ} (hC₀ : 0 ≤ C₀) (B : ℝ → Torus2 → Conn) :
    1 + curvNorm S B (fun t => curvature S (B t)) 0 T 0 ≤ lossFactor S C₀ ϰ T B := by
  let F := fun t => curvature S (B t)
  let Q := 1 + curvNorm S B F 0 T 2
  have hQ : 1 ≤ Q := le_self_add
  calc
    _ ≤ Q := add_le_add_right (curvNorm_mono_k S B F 0 T (by decide : (0 : ℕ) ≤ 2)) _
    _ ≤ Q ^ 10 := by
      simpa only [pow_one] using pow_le_pow_right₀ hQ (show (1 : ℕ) ≤ 10 by decide)
    _ ≤ gronwallPertLoss S C₀ T B 10 :=
      le_mul_of_one_le_left' (one_le_gronwallFactor hC₀ F 0 T)
    _ ≤ _ := AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T B

/-- Internal (#100; H7). Extend the initial-class bounds to a chosen smooth continuation. -/
private theorem preparation_initialClass_extend_internal (S : YMHSetting n 𝔤 V)
    {κ T T' : ℝ} (hκ : 0 < κ) (hTT' : T ≤ T') {A₀ : TestDual Conn}
    {B Bext : ℝ → Torus2 → Conn} (hB : IsInitialClassFlow S κ T A₀ B)
    (hext : IsYMFlowOn S (Ioc 0 T') Bext) (hEq : EqOn Bext B (Ioc 0 T)) :
    IsInitialClassFlow S κ T' A₀ Bext := by
  obtain ⟨U, hU, hUeq⟩ := hB.exists_extend S hκ hTT'
  have hTU : Icc T T' ⊆ Ioc 0 T' := fun _ ht => ⟨hB.1.1.trans_le ht.1, ht.2⟩
  have hAgree := isYMFlowOn_Icc_unique S
    (S.isYMFlowOn_mono_chart hext hTU) (S.isYMFlowOn_mono_chart hU.1.2.1 hTU)
    ((hEq (show T ∈ Ioc 0 T from ⟨hB.1.1, le_rfl⟩)).trans
      (hUeq (show T ∈ Ioc 0 T from ⟨hB.1.1, le_rfl⟩)).symm)
  have hSame : EqOn Bext U (Ioc 0 T') := fun t ht => by
    by_cases h : t ≤ T
    · exact (hEq ⟨ht.1, h⟩).trans (hUeq ⟨ht.1, h⟩).symm
    · exact hAgree t ⟨(lt_of_not_ge h).le, ht.2⟩
  obtain ⟨⟨hT', _, W, hW, hW₀, hRep⟩, ⟨M, hM⟩, N, hN⟩ := hU
  exact ⟨⟨hT', hext, W, hW, hW₀, fun t ht => hSame ht ▸ hRep t ht⟩,
    ⟨M, fun t ht => hSame ht ▸ hM t ht⟩, N, fun t ht => hSame ht ▸ hN t ht⟩

/-- Internal (#100; H7). Convert initial-class curvature weights to the deterministic weights. -/
private theorem preparation_deterministicBackground_internal (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {A₀ : TestDual Conn} {B : ℝ → Torus2 → Conn}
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
    exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le
      (covariantGradient S.bracket (B t) (fun y => curvature S (B t) y 0 1) x) i)
      (Real.rpow_nonneg ht.1.le _)).trans h

/-- Internal (#100; H7). The linear jet and the order-two remainder bound the rough jets. -/
private theorem preparation_rough_jets_internal (S : YMHSetting n 𝔤 V)
    {κ C₀ T K C : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (hT : T ∈ Ioc 0 1) (hK : 0 ≤ K) (hC : 0 ≤ C)
    {Bs B U v : ℝ → Torus2 → Conn} {u₀ : TestDual Conn} {g : ℝ → Torus2 → S.G}
    (hBs : IsYMFlowOn S (Icc 0 T) Bs) (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (hW : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U v g (g 0))
    (hDatum : covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal K)
    (hSmall : gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K) ≤ 1) :
    ∀ t ∈ Ioc 0 T, ∀ x,
      t ^ (κ / 2) * ‖U t x‖ ≤ (1 + C) * K ∧
      (∀ i j : Fin 2, t ^ ((1 + κ) / 2) *
        ‖covD S.bracket (Bs t) i (fun y => U t y j) x‖ ≤ (1 + C) * K) ∧
      ∀ i j k : Fin 2, t ^ ((2 + κ) / 2) *
        ‖covD S.bracket (Bs t) i (covD S.bracket (Bs t) j (fun y => U t y k)) x‖ ≤
          (1 + C) * K := by
  obtain ⟨_, _, _, _, _, _, hU, _, hv, hR, _⟩ := hW
  rw [covariantHeatJetOrderTwoNormCurv_eq_of_isCovHeatPropagationCurv
    S hκ hκ' hT.1 hT.2 hBs hu₀ hv] at hDatum
  have hL := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le
    S hκ.le hT.2 hK hDatum
  have hJ := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le S hκ.le hT.2
    (mul_nonneg hC hK) ((hR T ⟨hT.1, le_rfl⟩).trans (by
      calc
        _ = ENNReal.ofReal (C * K) *
            (gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K)) := by
          rw [show C * K ^ 2 * T ^ ((1 - κ) / 2) =
            (C * K) * (T ^ ((1 - κ) / 2) * K) by ring,
            ENNReal.ofReal_mul (mul_nonneg hC hK), ← mul_assoc]
          exact mul_right_comm _ _ _
        _ ≤ _ := mul_le_of_le_one_right' hSmall))
  intro t ht x
  have hs := contDiff_torusLift_slice hBs.1 (Ioc_subset_Icc_self ht)
  have hu := contDiff_torusLift_slice hU ht
  have hv' := contDiff_torusLift_slice hv.1.1 ht
  have hcombine {p : ℝ} {u w r : 𝔤} (he : r = u - w)
      (hr : t ^ p * ‖r‖ ≤ C * K) (hw : t ^ p * ‖w‖ ≤ K) :
      t ^ p * ‖u‖ ≤ (1 + C) * K := by
    have h := mul_le_mul_of_nonneg_left (norm_add_le r w) (Real.rpow_nonneg ht.1.le p)
    rw [he, sub_add_cancel, mul_add] at h
    rw [he] at hr
    linarith
  have hsub (i j : Fin 2) :
      covD S.bracket (Bs t) i (fun y => (U - v) t y j) =
        covD S.bracket (Bs t) i (fun y => U t y j) -
          covD S.bracket (Bs t) i (fun y => v t y j) := by
    let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
    exact covD_sub_of_contDiff S.bracket (Bs t)
      (proj.contDiff.comp (hu.of_le (by simp))) (proj.contDiff.comp (hv'.of_le (by simp))) i
  have hsub₂ (i j k : Fin 2) :
      covD S.bracket (Bs t) i (covD S.bracket (Bs t) j (fun y => (U - v) t y k)) =
        covD S.bracket (Bs t) i (covD S.bracket (Bs t) j (fun y => U t y k)) -
          covD S.bracket (Bs t) i (covD S.bracket (Bs t) j (fun y => v t y k)) := by
    rw [hsub]
    let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k
    have hdiff {f : Torus2 → Conn} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) :
        ContDiff ℝ 1 (covD S.bracket (Bs t) j (fun y => f y k) ∘ torusProj) :=
      contDiff_covD_comp_torusProj S.bracket (hs.of_le (by simp))
        (proj.contDiff.comp (hf.of_le (by simp))) j
    exact covD_sub_of_contDiff S.bracket (Bs t) (hdiff hu) (hdiff hv') i
  have hgrad (f : Torus2 → Conn) (i j : Fin 2) :
      ‖covD S.bracket (Bs t) i (fun y => f y j) x‖ ≤
        ‖covariantGradientOneForm S.bracket (Bs t) f x‖ :=
    (PiLp.norm_apply_le (covariantGradientOneForm S.bracket (Bs t) f x j) i).trans
      (PiLp.norm_apply_le (covariantGradientOneForm S.bracket (Bs t) f x) j)
  have hhess (f : Torus2 → Conn) (i j k : Fin 2) :
      ‖covD S.bracket (Bs t) i (covD S.bracket (Bs t) j (fun y => f y k)) x‖ ≤
        ‖covariantHessianOneForm S.bracket (Bs t) f x‖ := by
    let H := covariantHessianOneForm S.bracket (Bs t) f x
    exact (PiLp.norm_apply_le (H k j) i).trans
      ((PiLp.norm_apply_le (H k) j).trans (PiLp.norm_apply_le H k))
  refine ⟨?_, fun i j => ?_, fun i j k => ?_⟩
  · have h := mul_le_mul_of_nonneg_left (norm_add_le (U t x - v t x) (v t x))
      (Real.rpow_nonneg ht.1.le (κ / 2))
    rw [sub_add_cancel, mul_add] at h
    have h₁ := (hL t ht x).1
    have h₂ := (hJ t ht x).1
    change t ^ (κ / 2) * ‖U t x - v t x‖ ≤ C * K at h₂
    linarith
  · exact hcombine (congrFun (hsub i j) x)
      ((mul_le_mul_of_nonneg_left (hgrad ((U - v) t) i j)
        (Real.rpow_nonneg ht.1.le _)).trans (hJ t ht x).2.1)
      ((mul_le_mul_of_nonneg_left (hgrad (v t) i j)
        (Real.rpow_nonneg ht.1.le _)).trans (hL t ht x).2.1)
  · rw [show (2 + κ) / 2 = 1 + κ / 2 by ring]
    exact hcombine (congrFun (hsub₂ i j k) x)
      ((mul_le_mul_of_nonneg_left (hhess ((U - v) t) i j k)
        (Real.rpow_nonneg ht.1.le _)).trans (hJ t ht x).2.2)
      ((mul_le_mul_of_nonneg_left (hhess (v t) i j k)
        (Real.rpow_nonneg ht.1.le _)).trans (hL t ht x).2.2)

/-- Internal (#100; H7). Recover the forward matrix action from the witness's inverse action. -/
private theorem preparation_matrixGauge_eq_internal (S : YMHSetting n 𝔤 V)
    {B A : Torus2 → Conn} {g : Torus2 → S.G} (hg : IsSmoothGauge S g)
    (h : IsSmoothGaugeActionConn S g⁻¹ B A) :
    S.matrixGaugeActionConn g A = B := by
  have heq : A = S.matrixGaugeActionConn g⁻¹ B := by
    funext y
    refine PiLp.ext fun j => S.ι_injective ?_
    exact (h.2 y j).trans (S.isSmoothGaugeActionConn_matrixGaugeActionConn _ h.1 B |>.2 y j).symm
  rw [heq]
  exact S.matrixGaugeActionConn_inv (S.isSmoothGauge_inv hg) B

/-- Internal (#100; H7). Transfer the curvature and gradient bounds in the chosen gauge. -/
private theorem preparation_pointwise_curvature_internal (S : YMHSetting n 𝔤 V)
    {κ t K : ℝ} (ht : 0 < t) (hK : 0 ≤ K) (hSmall : t ^ ((1 - κ) / 2) * K ≤ 1)
    {Bs U B : Torus2 → Conn} {g : Torus2 → S.G} (hg : IsSmoothGauge S g)
    (hA : IsSmoothGaugeActionConn S g⁻¹ B (Bs + U))
    (hBs : ContDiff ℝ 2 (Bs ∘ torusProj)) (hU : ContDiff ℝ 2 (U ∘ torusProj))
    (x : Torus2) (h₀ : t ^ (κ / 2) * ‖U x‖ ≤ K)
    (h₁ : ∀ i j, t ^ ((1 + κ) / 2) * ‖covD S.bracket Bs i (fun y => U y j) x‖ ≤ K)
    (h₂ : ∀ i j k, t ^ ((2 + κ) / 2) *
      ‖covD S.bracket Bs i (covD S.bracket Bs j (fun y => U y k)) x‖ ≤ K) :
    let c := ‖S.bracket.toContinuousBilinearMap‖
    ‖curvature S B x 0 1‖ ≤ ‖curvature S Bs x 0 1‖ + (2 + c) * (K * t ^ (-((1 + κ) / 2))) ∧
    ‖covariantGradient S.bracket B (fun y => curvature S B y 0 1) x‖ ≤
      ‖covariantGradient S.bracket Bs (fun y => curvature S Bs y 0 1) x‖ +
        2 * ((2 + 4 * c + c ^ 2) * (K * t ^ (-((2 + κ) / 2)))) +
        2 * (c * (K * t ^ (-(κ / 2)))) * ‖curvature S Bs x 0 1‖ := by
  intro c
  obtain ⟨hF, hD⟩ := weighted_curvature_gradient_add_comparison S hBs hU ht hK hSmall h₀ h₁ h₂
  have hB := preparation_matrixGauge_eq_internal S hg hA
  have hsum : ContDiff ℝ 2 ((Bs + U) ∘ torusProj) := hBs.add hU
  constructor
  · rw [← twoFormNorm_curvature_eq_norm S B x, ← hB,
      S.twoFormNorm_curvature_matrixGaugeActionConn _ hg (hsum.differentiable (by simp))]
    simpa only [twoFormNorm_curvature_eq_norm S Bs x] using hF
  · rw [← hB, S.norm_covariantGradient_curvature_matrixGaugeActionConn _ hg hsum]
    simpa only [twoFormNorm_curvature_eq_norm S Bs x, mul_add, mul_assoc, add_assoc] using hD

/-- Internal (#100; H7). Choose exponents for the cap, the rough jets, and the Higgs smallness. -/
private theorem preparation_parameter_bounds_internal :
    ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, 0 < γ₀ ∧
    ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ 2 * a < γ₀⁻¹ ∧
    ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      0 < kappaOf ϰ ∧ kappaOf ϰ < 1 / 2 ∧ kappaOf ϰ < roughDataWeightOf ϰ ∧
      roughDataWeightOf ϰ < 1 ∧ 0 < deltaLossOf ϰ ∧ deltaLossOf ϰ < a ∧
      0 < (1 - kappaOf ϰ) / 2 - 3 * a ∧
      0 < 1 / 2 - (rOf ϰ)⁻¹ - γ₀⁻¹ - deltaLossOf ϰ ∧
      0 < (1 - kappaOf ϰ) / 2 - γ₀⁻¹ - deltaLossOf ϰ := by
  have hγ : ∀ᶠ γ : ℝ in 𝓝[>] 2, 2 < γ := self_mem_nhdsWithin
  filter_upwards [hγ] with γ₀ hγ₀
  have hγpos : 0 < γ₀ := by linarith
  have hInv : γ₀⁻¹ < 1 / 2 := by
    simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hγ₀
  refine ⟨hγpos, ?_⟩
  have ha : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have haCap : ∀ᶠ a : ℝ in 𝓝[>] 0, a < min (1 / 12) (γ₀⁻¹ / 2) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (by norm_num) (half_pos (inv_pos.mpr hγpos))))
  filter_upwards [ha, haCap] with a ha haCap
  obtain ⟨ha₁, ha₂⟩ := lt_min_iff.mp haCap
  refine ⟨ha, by linarith, ?_⟩
  have hϰ : ∀ᶠ ϰ : ℝ in 𝓝[>] 0, 0 < ϰ := self_mem_nhdsWithin
  have hϰCap : ∀ᶠ ϰ : ℝ in 𝓝[>] 0, ϰ < min a (min (1 / 2) ((1 / 2 - γ₀⁻¹) / 3)) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min ha (lt_min (by norm_num) (by linarith))))
  filter_upwards [hϰ, hϰCap] with ϰ hϰ hϰCap
  obtain ⟨hϰa, hϰ₁, hϰ₂⟩ := lt_min_iff.mp hϰCap |>.imp_right lt_min_iff.mp
  have hpow (m : ℕ) (hm : m ≠ 0) : ϰ ^ m ≤ ϰ :=
    pow_le_of_le_one hϰ.le (by linarith) hm
  have hκ₀ : 0 < kappaOf ϰ := pow_pos hϰ _
  have hκ : kappaOf ϰ ≤ ϰ := hpow 64 (by decide)
  have hw : roughDataWeightOf ϰ = 2 * kappaOf ϰ := rfl
  have hδ₀ : 0 < deltaLossOf ϰ := pow_pos hϰ _
  have hδ : deltaLossOf ϰ ≤ ϰ := hpow 256 (by decide)
  have hInvR : (rOf ϰ)⁻¹ = ϰ ^ (128 : ℕ) := by
    unfold rOf
    rw [zpow_neg, inv_inv]
    rfl
  have hr : (rOf ϰ)⁻¹ ≤ ϰ := hInvR.le.trans (hpow 128 (by decide))
  exact ⟨hκ₀, hκ.trans_lt hϰ₁, by rw [hw]; linarith, by rw [hw]; linarith,
    hδ₀, hδ.trans_lt hϰa, by linarith, by linarith, by linarith⟩

omit [FiniteDimensional ℝ V] in
/-- Internal (#100; H7). Adding a smooth representative preserves little Hölder membership. -/
private theorem preparation_add_smooth_internal {κ : ℝ} {U : TestDual V} {f : C(Torus2, V)}
    (hU : U ∈ negHolderSpace (-κ)) (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) :
    torusContinuousTestDual f + U ∈ negHolderSpace (-κ) := by
  obtain ⟨hD, fSeq, vSeq, hfv, hLim⟩ := hU
  refine ⟨(isDistribution_torusContinuousTestDual f).add hD, fun k => ⇑f + fSeq k,
    fun k => torusContinuousTestDual f + vSeq k, fun k => ⟨hf.add (hfv k).1, ?_⟩, ?_⟩
  · let F : C(Torus2, V) := ⟨fSeq k,
      continuous_of_continuous_comp_torusProj (hfv k).1.continuous⟩
    change IsRepresentedBy (torusContinuousTestDual f + vSeq k) (⇑f + fSeq k)
    rw [(hfv k).2.testDual_eq (isRepresentedBy_torusContinuousTestDual F), ← map_add]
    exact isRepresentedBy_torusContinuousTestDual (f + F)
  · exact hLim.congr fun k => by rw [add_sub_add_left_eq_sub]

/-- Internal (#100; H7). Little Hölder convergence implies convergence of each tested value. -/
private theorem preparation_tendsto_test_internal {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    {U : ℕ → TestDual V} {u : TestDual V}
    (h : Tendsto (fun k => negHolderNorm (-κ) (U k - u)) atTop (𝓝 0)) (φ : testFunctions) :
    Tendsto (fun k => U k φ) atTop (𝓝 (u φ)) := by
  have hFin : ∀ᶠ k in atTop, negHolderNorm (-κ) (U k - u) ≠ ⊤ :=
    (h.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < ⊤ by simp))).mono fun _ hk => hk.ne
  have hR : Tendsto (fun k => (negHolderNorm (-κ) (U k - u)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  have hEval : Tendsto (fun k => (U k - u) φ) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun k =>
      negNormOrderConst * (negHolderNorm (-κ) (U k - u)).toReal * cNorm 6 φ)
    · exact hFin.mono fun _ hk => norm_apply_le_negHolderNorm_mul_cNorm hκ hκ₂ hk φ
    · simpa only [mul_zero, zero_mul] using
        (hR.const_mul negNormOrderConst).mul_const (cNorm 6 φ)
  simpa only [LinearMap.sub_apply, sub_add_cancel, zero_add] using
    hEval.add (tendsto_const_nhds (x := u φ))

/-- Internal (#100; H7). At a fixed Hölder gauge, apply the action by testing continuous
approximants of the datum and taking the limit. -/
private theorem preparation_gaugeHiggs_test_internal (S : YMHSetting n 𝔤 V)
    {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) {g : Torus2 → S.G}
    {u w : TestDual V} (hAct : IsGaugeActionHiggs S κ g u w)
    {f : ℕ → C(Torus2, V)} {F : ℕ → TestDual V}
    (hF : ∀ k, IsRepresentedBy (F k) (f k))
    (hLim : Tendsto (fun k => negHolderNorm (-κ) (F k - u)) atTop (𝓝 0))
    (φ : testFunctions) :
    Tendsto (fun k => ∫ y, (φ : Torus2 → ℝ) y • S.ρ (g y) (f k y))
      atTop (𝓝 (w φ)) := by
  have he : 0 < 1 - κ := by linarith [hAct.1.1]
  obtain ⟨M, hM⟩ := S.exists_holderWith_representationOperator hAct.1
  have hc : Continuous (fun y => S.representationOperator (g y)) :=
    hM.continuous (Real.toNNReal_pos.mpr he)
  have hg : Tendsto (fun _ : ℕ =>
      holderNormLtOne (1 - κ) (gaugeMatrix S g - gaugeMatrix S g)) atTop (𝓝 0) := by
    simp [holderNormLtOne, he, hAct.1.2.1]
  have h := tendsto_negHolderNorm_gaugeActionHiggs_of_tendsto S hAct
    (fun _ => g) (fun _ => hc) hg f F hF hLim
  exact preparation_tendsto_test_internal hκ hκ₂ h φ

/-- Internal (#100; H7). The measured initial gauge acts measurably on both pieces of the Higgs
datum and their sum, and the gauged regular representative remains the difference of the traces. -/
private theorem preparation_gaugedHiggs_internal (S : YMHSetting n 𝔤 V)
    {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) {X : Type*} [mX : MeasurableSpace X]
    (g : X → Torus2 → S.G) (hg : ∀ x, IsHolderGauge S (1 - κ) (g x))
    (hgm : Measurable[_, borel _] (fun p : X × Torus2 => gaugeMatrix S (g p.1) p.2))
    (f : X → C(Torus2, V)) (hf : ∀ x, ContDiff ℝ (⊤ : ℕ∞) (f x ∘ torusProj))
    (hfm : Measurable[_, borel V] (fun p : X × Torus2 => f p.1 p.2))
    (u w : X → TestDual V) (hu : ∀ x, u x ∈ negHolderSpace (-κ))
    (hum : ∀ φ, Measurable[mX, borel V] fun x => u x φ)
    (hw : ∀ x, IsGaugeActionHiggs S κ (g x) (u x) (w x)) :
    ∃ H₀ : X → TestDual V,
      (∀ x, IsGaugeActionHiggs S κ (g x) (torusContinuousTestDual (f x) + u x) (H₀ x) ∧
        IsRepresentedBy (H₀ x - w x) (fun y => S.ρ (g x y) (f x y))) ∧
      (∀ φ, Measurable[mX, borel V] (fun x => H₀ x φ) ∧
        Measurable[mX, borel V] (fun x => w x φ)) ∧
      Measurable[_, borel V] (fun p : X × Torus2 => S.ρ (g p.1 p.2) (f p.1 p.2)) := by
  borelize V
  let : MeasurableSpace S.G := borel S.G
  let : BorelSpace S.G := ⟨rfl⟩
  let g' (p : X × Torus2) := g p.1 p.2
  have hgm' : Measurable[_, borel S.G] g' := by
    rw [S.isInducing_matrixOf.eq_induced, borel_comap, measurable_comap_iff]
    exact hgm
  have hactm (F : X × Torus2 → V) (hF : Measurable[_, borel V] F) :
      Measurable[_, borel V] (fun p => S.ρ (g' p) (F p)) := by
    exact (S.continuous_ρ.comp continuous_fst |>.clm_apply continuous_snd).measurable.comp
      (hgm'.prodMk hF)
  have hfm' := hactm _ hfm
  choose H₀ hH₀ _ using fun x => exists_isGaugeActionHiggs_and_mem_negHolderSpace S
    (hg x) (preparation_add_smooth_internal (hu x) (hf x))
  choose U hU hU₀ F _ hFR using fun x =>
    exists_contNegHolderOn_flatHeatTrace hκ zero_le_one le_rfl (hu x)
  let t (k : ℕ) := 1 / ((k : ℝ) + 1)
  have ht (k : ℕ) : t k ∈ Ioc (0 : ℝ) 1 := by
    dsimp [t]
    exact ⟨by positivity,
      (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg k))⟩
  have hTime : Tendsto t atTop (𝓝[Icc (0 : ℝ) 1] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => Ioc_subset_Icc_self (ht k)⟩
  have hLim (x : X) :
      Tendsto (fun k => negHolderNorm (-κ) (U x (t k) - u x)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hU₀] using ((hU x).2 0 (by simp)).comp hTime
  have hW (x : X) (φ : testFunctions) := preparation_gaugeHiggs_test_internal S hκ hκ₂
    (hw x) (fun k => (hFR x (t k) (ht k)).2) (hLim x) φ
  have hTot (x : X) (φ : testFunctions) :
      Tendsto (fun k => ∫ y, (φ : Torus2 → ℝ) y •
        S.ρ (g x y) ((f x + F x (t k)) y)) atTop (𝓝 (H₀ x φ)) := by
    apply preparation_gaugeHiggs_test_internal S hκ hκ₂ (hH₀ x)
      (F := fun k => torusContinuousTestDual (f x) + U x (t k))
    · intro k
      rw [(hFR x (t k) (ht k)).2.testDual_eq (isRepresentedBy_torusContinuousTestDual _), ← map_add]
      exact isRepresentedBy_torusContinuousTestDual _
    · simpa only [add_sub_add_left_eq_sub] using hLim x
  have hSplit (x : X) : IsRepresentedBy (H₀ x - w x) (fun y => S.ρ (g x y) (f x y)) := by
    intro φ
    have he : 0 < 1 - κ := by linarith [(hg x).1]
    obtain ⟨M, hM⟩ := S.exists_holderWith_representationOperator (hg x)
    have hc : Continuous (fun y => S.representationOperator (g x y)) :=
      hM.continuous (Real.toNNReal_pos.mpr he)
    have hi (v : C(Torus2, V)) :
        Integrable (fun y => (φ : Torus2 → ℝ) y • S.ρ (g x y) (v y)) :=
      integrable_of_continuous_torus ((continuous_testFunction φ).smul
        (hc.clm_apply v.continuous))
    have h := (hW x φ).const_add (∫ y, (φ : Torus2 → ℝ) y • S.ρ (g x y) (f x y))
    have hh := h.congr (f₂ := fun k => ∫ y, (φ : Torus2 → ℝ) y •
        S.ρ (g x y) ((f x + F x (t k)) y)) (fun k => by
      simp only [ContinuousMap.add_apply, map_add, smul_add]
      exact (integral_add (hi (f x)) (hi (F x (t k)))).symm)
    have heq := tendsto_nhds_unique (hTot x φ) hh
    rw [LinearMap.sub_apply, heq, add_sub_cancel_right]
  have hHeatm (k : ℕ) (y : Torus2) :
      Measurable[mX, borel V] (fun x => heatFlow (t k) (u x) y) := by
    unfold heatFlow
    apply Measurable.const_smul
    apply Measurable.tsum
    intro j
    exact (((hum (trigCos j)).const_smul _).add ((hum (trigSin j)).const_smul _)).const_smul _
  have hFm (k : ℕ) : Measurable[_, borel V] (fun p : X × Torus2 => F p.1 (t k) p.2) := by
    have h := measurable_uncurry_of_continuous_of_measurable (u := fun y x => F x (t k) y)
      (fun x => (F x (t k)).continuous) (fun y => by
        convert hHeatm k y using 1
        funext x
        exact (hFR x (t k) (ht k)).1 y)
    exact h.comp (measurable_snd.prodMk measurable_fst)
  refine ⟨H₀, fun x => ⟨hH₀ x, hSplit x⟩, fun φ => ⟨?_, ?_⟩, hfm'⟩
  · have hMeas (k : ℕ) : Measurable[mX, borel V] (fun x => ∫ y, (φ : Torus2 → ℝ) y •
        S.ρ (g x y) ((f x + F x (t k)) y)) :=
      (((continuous_testFunction φ).measurable.comp measurable_snd).smul
        (hactm _ (hfm.add (hFm k)))).stronglyMeasurable.integral_prod_right'.measurable
    exact measurable_of_tendsto_metrizable hMeas (tendsto_pi_nhds.mpr fun x => hTot x φ)
  · have hMeas (k : ℕ) :
        Measurable[mX, borel V] (fun x => ∫ y, (φ : Torus2 → ℝ) y • S.ρ (g x y) (F x (t k) y)) :=
      (((continuous_testFunction φ).measurable.comp measurable_snd).smul
        (hactm _ (hFm k))).stronglyMeasurable.integral_prod_right'.measurable
    exact measurable_of_tendsto_metrizable hMeas (tendsto_pi_nhds.mpr fun x => hW x φ)

/-- Internal (#100; H7). The zero-order curvature norm depends only on the positive slab. -/
private theorem preparation_curvNorm_congr_internal (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B B' : ℝ → Torus2 → Conn} (h : EqOn B B' (Ioc 0 T)) :
    curvNorm S B (fun t => curvature S (B t)) 0 T 0 =
      curvNorm S B' (fun t => curvature S (B' t)) 0 T 0 := by
  have hSup (t : ℝ) (ht : t ∈ Ioc 0 T) (w : List (Fin 2)) (c : ℝ) :
      weightedTwoFormSup S B (fun t => curvature S (B t)) w c 0 t =
        weightedTwoFormSup S B' (fun t => curvature S (B' t)) w c 0 t := by
    have hw (x : Torus2) : twoFormDerivativeWord S B (fun t => curvature S (B t)) w t x =
        twoFormDerivativeWord S B' (fun t => curvature S (B' t)) w t x := by
      funext i j
      change covariantDerivativeWord S.bracket (B t) (fun z => curvature S (B t) z i j) w x =
        covariantDerivativeWord S.bracket (B' t) (fun z => curvature S (B' t) z i j) w x
      rw [h ht]
    simp only [weightedTwoFormSup, hw]
  rw [curvNorm_eq_Ioc, curvNorm_eq_Ioc]
  refine Finset.sum_congr rfl fun j _ => congrArg List.sum (List.map_congr_left fun w _ => ?_)
  refine congrArg₂ (· + ·) (congrArg (fun a : ℝ≥0∞ => a ^ (1 / 2 : ℝ)) ?_) ?_
  · exact setLIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [hSup t ht]
  · exact setLIntegral_congr_fun measurableSet_Ioc fun t ht => hSup t ht w _

/-- Internal (#100; H7). The Higgs norm depends only on the positive slab. -/
private theorem preparation_covHolderNorm_congr_internal (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B B' : ℝ → Torus2 → Conn} (h : EqOn B B' (Ioc 0 T)) (u : TestDual V) :
    covHolderNorm (higgsAct S) κ (-κ) T B u = covHolderNorm (higgsAct S) κ (-κ) T B' u := by
  have hle (B₁ B₂ : ℝ → Torus2 → Conn) (he : EqOn B₁ B₂ (Ioc 0 T)) :
      covHolderNorm (higgsAct S) κ (-κ) T B₂ u ≤ covHolderNorm (higgsAct S) κ (-κ) T B₁ u := by
    unfold covHolderNorm
    refine le_iInf fun v => le_iInf fun hv => ?_
    have hv' : IsCovHeatPropagation (higgsAct S) κ T B₂ u v :=
      ⟨⟨hv.1.1, fun t ht x => by
        change HasDerivAt _ (covLap (higgsAct S) (B₂ t) (v t) x) t
        rw [← he (interior_subset ht)]
        exact hv.1.2 t ht x⟩, hv.2⟩
    refine iInf_le_of_le v (iInf_le_of_le hv' ?_)
    unfold covHolderNormOf
    apply le_of_eq
    congr 1
    refine iSup_congr fun t => iSup_congr fun ht => ?_
    simp only [he ht]
  exact le_antisymm (hle B' B h.symm) (hle B B' h)

/-- Internal (#100; H7). A sufficiently small cap absorbs a fixed coefficient into a power. -/
private theorem preparation_power_threshold_internal {C a b : ℝ}
    (hC : 0 < C) (hab : a < b) :
    ∃ ε > (0 : ℝ), ∀ {T : ℝ}, 0 < T → T ≤ ε → C * T ^ (-a) ≤ T ^ (-b) := by
  let d := b - a
  have hd : 0 < d := sub_pos.mpr hab
  let ε := (C⁻¹) ^ d⁻¹
  have hCi := inv_pos.mpr hC
  refine ⟨ε, Real.rpow_pos_of_pos hCi _, ?_⟩
  intro T hT hTε
  have hSmall := Real.rpow_le_rpow hT.le hTε hd.le
  rw [show ε ^ d = C⁻¹ from Real.rpow_inv_rpow hCi.le hd.ne'] at hSmall
  calc
    _ = (C * T ^ d) * T ^ (-b) := by
      rw [mul_assoc, ← Real.rpow_add hT, show d + -b = -a by dsimp [d]; ring]
    _ ≤ (C * C⁻¹) * T ^ (-b) := by gcongr
    _ = _ := by rw [mul_inv_cancel₀ hC.ne', one_mul]

/-- Internal (#100; H7). The order-two Gronwall expression bounds the order-one norm. -/
private theorem preparation_smooth_curvature_one_internal (S : YMHSetting n 𝔤 V)
    {C₀ T : ℝ} (hC₀ : 0 ≤ C₀) (B : ℝ → Torus2 → Conn) :
    1 + curvNorm S B (fun t => curvature S (B t)) 0 T 1 ≤ gronwallPertLoss S C₀ T B 2 := by
  let F := fun t => curvature S (B t)
  let Q := 1 + curvNorm S B F 0 T 2
  have hQ : 1 ≤ Q := le_self_add
  calc
    _ ≤ Q := add_le_add_right (curvNorm_mono_k S B F 0 T (by decide : (1 : ℕ) ≤ 2)) _
    _ ≤ Q ^ 2 := by
      simpa only [pow_one] using pow_le_pow_right₀ hQ (show (1 : ℕ) ≤ 2 by decide)
    _ ≤ _ := le_mul_of_one_le_left' (one_le_gronwallFactor hC₀ F 0 T)

/-- Internal (#100; H7). Prepare the complete family at the exact cap, including its continuation,
loss, deterministic pair, and kernels. -/
theorem measurable_deterministic_preparation_internal_thm (S : YMHSetting n 𝔤 V) :
    measurable_deterministic_preparation_internal S := by
  unfold measurable_deterministic_preparation_internal
  filter_upwards [eventually_ge_atTop (0 : ℝ), measurable_terminalRoughBackground_internal S,
    measurable_deterministicSystem_internal S] with C₀ hC₀ hTerminal hPair
  filter_upwards [preparation_parameter_bounds_internal] with γ₀ hγ₀
  obtain ⟨hγ₀, ha⟩ := hγ₀
  filter_upwards [ha] with a ha
  obtain ⟨ha, haγ, hϰ⟩ := ha
  filter_upwards [hϰ, hPair] with ϰ hϰ hPair
  obtain ⟨hκ, hκ', hκw, hw, hα, hαa, he, hs, hr⟩ := hϰ
  let κ := kappaOf ϰ
  let r := rOf ϰ
  let α := deltaLossOf ϰ
  obtain ⟨cR, hcR, D, hD, hTerminal⟩ := hTerminal κ hκ hκ'
  obtain ⟨cPair, hcPair, hPair⟩ := hPair
  obtain ⟨CH, cH, hCH, hcH, hTransfer⟩ := exists_covHolderNorm_gaugeHiggs_le_on_rough_flow S hκ hκ'
  obtain ⟨J, εJ, hJ, hεJ, hJet⟩ := exists_restartHorizon_smallness_with_power_bound
    S hκ hκ' ha he zero_lt_one
  have hJpos := zero_lt_one.trans_le hJ
  obtain ⟨εG, hεG, hGr⟩ :=
    IsSmoothYMFlowFrom.exists_gronwallPertLoss_toReal_le_rpow_neg_of_le_restartHorizon S hC₀ ha
  obtain ⟨εLoss, hεLoss, hLoss⟩ := exists_lossFactor_le_rpow_neg_of_admissible_comparison S
    (ϰ := ϰ) (a := a) (C := (1 + D) * J / 2) hκ hκ' hκw hw (by linarith only [he, ha])
    hC₀ hα (by positivity)
  obtain ⟨εH, hεH, hHiggsPower⟩ :=
    preparation_power_threshold_internal hCH (a := a + α) (b := γ₀⁻¹)
      (by dsimp [α]; linarith only [haγ, hαa])
  obtain ⟨εPair, hεPair, hSmallPair⟩ := AdmissibleRestart.exists_higgs_smallness_threshold
    hcPair.1 hs hr
  let c := min cR (min ((1 + D)⁻¹) (cH / (1 + D)))
  have hc : 0 < c := lt_min hcR.1 (lt_min (by positivity) (by positivity))
  have hc₁ : c ≤ 1 := (min_le_left ..).trans hcR.2
  let εT := (c / J) ^ ((1 - κ) / 2 - 3 * a)⁻¹
  have hεT : 0 < εT := Real.rpow_pos_of_pos (div_pos hc hJpos) _
  let ε := min εJ (min εG (min εLoss (min εH (min εPair (min εT (1 / 2))))))
  have hε : 0 < ε :=
    lt_min hεJ (lt_min hεG (lt_min hεLoss (lt_min hεH (lt_min hεPair (lt_min hεT (by norm_num))))))
  have hεtail₁ : ε ≤ min εG (min εLoss (min εH (min εPair (min εT (1 / 2))))) :=
    min_le_right ..
  have hεtail₂ := hεtail₁.trans (min_le_right ..)
  have hεtail₃ := hεtail₂.trans (min_le_right ..)
  have hεtail₄ := hεtail₃.trans (min_le_right ..)
  have hεtail₅ := hεtail₄.trans (min_le_right ..)
  have hεJ' : ε ≤ εJ := min_le_left ..
  have hεG' : ε ≤ εG := hεtail₁.trans (min_le_left ..)
  have hεLoss' : ε ≤ εLoss := hεtail₂.trans (min_le_left ..)
  have hεH' : ε ≤ εH := hεtail₃.trans (min_le_left ..)
  have hεPair' : ε ≤ εPair := hεtail₄.trans (min_le_left ..)
  have hεT' : ε ≤ εT := hεtail₅.trans (min_le_left ..)
  have hεhalf : ε ≤ 1 / 2 := hεtail₅.trans (min_le_right ..)
  refine ⟨ε, hε, 1, zero_lt_one, ?_⟩
  intro δ hδ X mX z L hLm hAdm hSm hRm
  let cap (x : X) := capOf S ε δ r γ₀ (z x).Aplus (z x).Hplus (L x)
  let T (x : X) : ℝ := cap x
  let Φ (x : X) : C(Torus2, V) := ⟨(z x).Hplus,
    continuous_of_continuous_comp_torusProj (hAdm x).2.2.1.continuous⟩
  have hL (x : X) : (1 : ℝ) ≤ L x := by exact_mod_cast (hAdm x).1
  have hT (x : X) : 0 < T x :=
    preparation_cap_pos_internal S hε hδ.1 (hAdm x).1 (hAdm x).2.1 (Φ x).continuous
  have hTH (x : X) : T x =
      (min (min (timeScale1 S ε δ r γ₀ (z x).Aplus (Φ x)) (timeScale2 S ε (z x).Aplus))
        (ENNReal.ofReal ((L x : ℝ)⁻¹))).toReal :=
    Real.coe_toNNReal _ ENNReal.toReal_nonneg
  have hTε (x : X) : T x ≤ ε := by
    rw [hTH x]
    exact AdmissibleRestart.restartHorizon_le_eps S δ r γ₀ (L x) hε.le _ _
  have hT₁ (x : X) : T x ∈ Ioc 0 1 :=
    ⟨hT x, (hTε x).trans (hεhalf.trans (by norm_num))⟩
  obtain ⟨hCapm, Bs, hBs, hBsm⟩ := measurable_preparation_cap_internal S (r := r) (δ := δ)
    (γ₀ := γ₀) hε.le z L hLm (fun x => (hAdm x).2.1) (fun x => (hAdm x).2.2.1) hSm
  refine ⟨hCapm, ?_⟩
  have hTm : Measurable T := measurable_coe_nnreal_real.comp hCapm
  have hWin (x : X) : IsYMFlowOn S (Icc 0 (T x)) (Bs x) :=
    S.isYMFlowOn_mono_chart (hBs x).1 Icc_subset_Ici_self
  have hLpow (x : X) : (L x : ℝ≥0∞) ^ a = ENNReal.ofReal ((L x : ℝ) ^ a) := by
    simpa only [ENNReal.ofReal_natCast] using
      (ENNReal.ofReal_rpow_of_pos (p := a) (zero_lt_one.trans_le (hL x)))
  have hA (x : X) := (hAdm x).2.2.2.1
  have hH (x : X) := (hAdm x).2.2.2.2
  have hAm (x : X) : (z x).Aminus ∈ negHolderSpace (-κ) :=
    mem_negHolderSpace_of_globalCovHolderNormCurv_ne_top S
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hA x).trans_eq (hLpow x)))
  have hHm (x : X) : (z x).Hminus ∈ negHolderSpace (-κ) :=
    mem_negHolderSpace_of_globalCovHolderNorm_ne_top S
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hH x).trans_eq (hLpow x)))
  let K (x : X) := J * T x ^ (-(2 * a))
  have hKm : Measurable K := (hTm.pow_const _).const_mul _
  have hJets (x : X) := hJet (hBs x) (hAm x) hε hεJ' (hL x) (hT x) (hTH x).le
    ((hA x).trans_eq (hLpow x))
  have hK (x : X) : 1 ≤ K x := (hJets x).2.2.1
  have hJetBound (x : X) :
      covariantHeatJetOrderTwoNormCurv S κ (-κ) (T x) (Bs x) (z x).Aminus ≤
        ENNReal.ofReal (K x) := (hJets x).2.2.2.1
  let G (x : X) := gronwallPertLoss S C₀ (T x) (Bs x) 2
  have hGfin (x : X) : G x ≠ ⊤ :=
    gronwallPertLoss_ne_top_of_isYMFlowOn S (hT x) (hWin x)
  have hGsmall (x : X) : (G x).toReal * T x ^ ((1 - κ) / 2) * K x ≤ c :=
    AdmissibleRestart.mul_rpow_mul_le_of_le (hT x) hJpos hc he
      (hGr (hBs x) hε hεG' hεhalf (hT x) (hTH x).le) ((hTε x).trans hεT')
  have hGsmall' (x : X) : G x * ENNReal.ofReal (T x ^ ((1 - κ) / 2) * K x) ≤ ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_toReal (hGfin x), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (hGsmall x)
  obtain ⟨B, U, v, g, hW, hBm, hgm⟩ := hTerminal T K Bs (fun x => (z x).Aminus) hTm hKm
    (fun x => ⟨hT₁ x, hWin x, hAm x, hK x,
      (hGsmall' x).trans (ENNReal.ofReal_le_ofReal (min_le_left ..)), hJetBound x⟩)
    hBsm (fun φ => (hRm φ).1)
  have hBmeas := hBm B (Or.inl rfl)
  have hgHolder (x : X) := (hW x).1.2.1
  have hgCont (x : X) := (hW x).1.2.2.1
  have hgSmooth (x : X) := (hW x).1.2.2.2.1
  have hgSlice (x : X) (t : ℝ) (ht : t ∈ Ioc 0 (T x)) : IsSmoothGauge S (g x t) :=
    contDiff_torus_slice (f := fun s => gaugeMatrix S (g x s)) (hgSmooth x) ht
  have hU (x : X) := (hW x).1.2.2.2.2.2.2.1
  have hgInv (x : X) := (hW x).1.2.2.2.2.2.2.2.1
  choose As A₀ hAs hA₀ hFlow using fun x => (hW x).1.2.2.2.2.2.1
  have hTrace (x : X) :
      ∃ W : ℝ → TestDual Conn, IsContNegHolderOn (-κ) (Icc 0 (T x)) W ∧
        W 0 = A₀ x ∧ ∀ t ∈ Ioc 0 (T x), IsRepresentedBy (W t) (B x t) := (hFlow x).2.2
  choose W hWcont hW₀ hWrep using hTrace
  have hA₀m (φ : testFunctions) : Measurable[_, borel Conn] (fun x => A₀ x φ) := by
    have hm := measurable_testedTrace_of_negHolder_internal hκ (by linarith) T hTm hT
      B hBmeas W hWcont hWrep φ
    simpa only [hW₀] using hm
  let P (x : X) := (1 + D) * K x
  have hP (x : X) : 0 ≤ P x := by dsimp [P]; positivity [hK x]
  have hRU (x : X) := preparation_rough_jets_internal S hκ hκ' (hT₁ x)
    (zero_le_one.trans (hK x)) hD.le (hWin x) (hAm x) (hW x).1 (hJetBound x)
    ((hGsmall' x).trans (by simpa using ENNReal.ofReal_le_ofReal hc₁))
  have hQ (x : X) := preparation_smooth_curvature_one_internal S (T := T x) hC₀ (Bs x)
  have hQfin (x : X) : curvNorm S (Bs x) (fun t => curvature S (Bs x t)) 0 (T x) 1 ≠ ⊤ :=
    ne_top_of_le_ne_top (hGfin x) ((le_add_self).trans (hQ x))
  have hQreal (x : X) : 1 + (curvNorm S (Bs x) (fun t => curvature S (Bs x t)) 0 (T x) 1).toReal
      ≤ (G x).toReal := by
    simpa only [ENNReal.toReal_add ENNReal.one_ne_top (hQfin x), ENNReal.toReal_one]
      using ENNReal.toReal_mono (hGfin x) (hQ x)
  have hPsmall (x : X) : T x ^ ((1 - κ) / 2) * P x ≤ 1 := by
    have hP' : T x ^ ((1 - κ) / 2) * K x ≤ c := by
      calc
        _ ≤ (G x).toReal * (T x ^ ((1 - κ) / 2) * K x) :=
          le_mul_of_one_le_left
            (mul_nonneg (Real.rpow_nonneg (hT x).le _) (zero_le_one.trans (hK x)))
            ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (hQreal x))
        _ = (G x).toReal * T x ^ ((1 - κ) / 2) * K x := (mul_assoc _ _ _).symm
        _ ≤ c := hGsmall x
    calc
      _ = (T x ^ ((1 - κ) / 2) * K x) * (1 + D) := by dsimp [P]; ring
      _ ≤ (1 + D)⁻¹ * (1 + D) :=
        mul_le_mul_of_nonneg_right (hP'.trans ((min_le_right ..).trans (min_le_left ..)))
          (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hCurv (x : X) (t : ℝ) (ht : t ∈ Ioc 0 (T x)) (y : Torus2) :=
    preparation_pointwise_curvature_internal S ht.1 (hP x)
      ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.1.le ht.2 (by linarith)) (hP x)).trans
        (hPsmall x)) (hgSlice x t ht) (hgInv x t ht)
      ((contDiff_torusLift_slice (hWin x).1 (Ioc_subset_Icc_self ht)).of_le (by simp))
      ((contDiff_torusLift_slice (hU x) ht).of_le (by simp)) y (hRU x t ht y).1
      (hRU x t ht y).2.1 (hRU x t ht y).2.2
  have hTwice (x : X) : 2 * (((1 + D) * J / 2) * T x ^ (-(2 * a))) = P x := by
    dsimp [P, K]
    ring
  have hInit (x : X) : IsInitialClassFlow S κ (T x) (A₀ x) (B x) := by
    apply isInitialClassFlow_of_rough_curvature_comparison S hκ (hT₁ x).2
      (K := P x / 2) (by positivity [hP x]) (hWin x) (hFlow x)
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hCurv x
  have hTmin (x : X) :
      T x ≤ (min (timeScale1 S ε δ r γ₀ (z x).Aplus (Φ x)) (timeScale2 S ε (z x).Aplus)).toReal :=
    (hTH x).le.trans (ENNReal.toReal_mono
      (AdmissibleRestart.min_timeScale_ne_top S ε δ r γ₀ _ _) (min_le_left _ _))
  have hLB (x : X) : lossFactor S C₀ ϰ (T x) (B x) ≤ ENNReal.ofReal (T x ^ (-α)) := by
    apply hLoss (hBs x) (hFlow x).2.1 hε hεLoss' (hT x) (hTε x) (hTmin x)
    simpa only [hTwice x] using hCurv x
  have hHiggs (x : X) :
      ∃ w : TestDual V, IsGaugeActionHiggs S κ (g x 0) (z x).Hminus w ∧
        w ∈ negHolderSpace (-κ) ∧
        covHolderNorm (higgsAct S) κ (-κ) (T x) (B x) w ≤ ENNReal.ofReal (T x ^ (-γ₀⁻¹)) := by
    let B' (t : ℝ) := S.matrixGaugeActionConn (g x t) (Bs x t + U x t)
    have hBe : EqOn B' (B x) (Ioc 0 (T x)) :=
      fun t ht => preparation_matrixGauge_eq_internal S (hgSlice x t ht) (hgInv x t ht)
    have hInitial : IsInitialClassFlow S κ (T x) (A₀ x) B' := by
      obtain ⟨⟨hpos, hflow, W', hW', hW'₀, hrep⟩, ⟨M, hM⟩, N, hN⟩ := hInit x
      have hFlow' : IsYMFlowOn S (Ioc 0 (T x)) B' := by
        apply IsYMFlowOn.of_locally_eqOn
        intro t _
        exact ⟨univ, isOpen_univ, mem_univ t, B x, by simpa only [inter_univ],
          by simpa only [inter_univ] using hBe⟩
      exact ⟨⟨hpos, hFlow', W', hW', hW'₀, fun t ht => hBe ht ▸ hrep t ht⟩,
        ⟨M, fun t ht => hBe ht ▸ hM t ht⟩, N, fun t ht => hBe ht ▸ hN t ht⟩
    let N := curvNorm S (B x) (fun t => curvature S (B x t)) 0 (T x) 0
    have hN : 1 + N ≤ ENNReal.ofReal (T x ^ (-α)) :=
      (preparation_curvature_zero_le_loss_internal S hC₀ (B x)).trans (hLB x)
    have hNfin : N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans hN)
    have hNreal : 1 + N.toReal ≤ T x ^ (-α) := by
      simpa only [ENNReal.toReal_add ENNReal.one_ne_top hNfin, ENNReal.toReal_one] using
        ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg (hT x).le _) hN
    have hNe := preparation_curvNorm_congr_internal S hBe
    let M := covHolderNorm (higgsAct S) κ (-κ) (T x) (Bs x) (z x).Hminus
    have hM : M ≤ ENNReal.ofReal ((L x : ℝ) ^ a) :=
      (covHolderNorm_le_globalCovHolderNorm_of_restartHorizon S (hBs x) (hTH x).le
        (z x).Hminus).trans ((hH x).trans_eq (hLpow x))
    have hMreal := ENNReal.toReal_le_of_le_ofReal
      (Real.rpow_nonneg (zero_lt_one.trans_le (hL x)).le a) hM
    have hP' : (1 + (curvNorm S (Bs x) (fun t => curvature S (Bs x t)) 0 (T x) 1).toReal) *
        (P x * T x ^ ((1 - κ) / 2)) ≤ cH := by
      calc
        _ ≤ (G x).toReal * (P x * T x ^ ((1 - κ) / 2)) :=
          mul_le_mul_of_nonneg_right (hQreal x) (by positivity [hP x, hT x])
        _ = ((G x).toReal * T x ^ ((1 - κ) / 2) * K x) * (1 + D) := by dsimp [P]; ring
        _ ≤ (cH / (1 + D)) * (1 + D) :=
          mul_le_mul_of_nonneg_right ((hGsmall x).trans ((min_le_right ..).trans (min_le_right ..)))
            (by positivity)
        _ = cH := div_mul_cancel₀ _ (by positivity)
    have unweight {t e m : ℝ} (ht : 0 < t) (hh : t ^ e * m ≤ P x) : m ≤ P x * t ^ (-e) := by
      rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht e), mul_comm]
      exact hh
    obtain ⟨w, hAct, hw, hwNorm⟩ := hTransfer (hT x) (hT₁ x).2 (hWin x) (hU x)
      (hgHolder x) (hgSmooth x) (hgCont x 0 ⟨le_rfl, (hT x).le⟩)
      (hW x).1.2.2.2.2.1 hInitial (hNe.trans_ne hNfin) (hHm x)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hM) (hP x)
      (fun t ht y => unweight ht.1 (hRU x t ht y).1)
      (fun t ht y j => unweight ht.1 ((hRU x t ht y).2.1 j j)) hP'
    refine ⟨w, hAct, hw, ?_⟩
    rw [← preparation_covHolderNorm_congr_internal S (κ := κ) hBe]
    refine hwNorm.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hNe]
    have hInv (x : X) : T x ≤ (L x : ℝ)⁻¹ := (hTH x).le.trans
      (AdmissibleRestart.toReal_min_ofReal_inv_le_inv _ (zero_le_one.trans (hL x)))
    exact (AdmissibleRestart.le_mul_rpow_neg_add_of_le_inv (hT x) (hInv x)
      ha.le hCH.le (by positivity : 0 ≤ 1 + N.toReal) hNreal hMreal le_rfl).trans
      (hHiggsPower (hT x) ((hTε x).trans hεH'))
  choose Hrough hActR hMemR hNormR using hHiggs
  have hΦm : Measurable[_, borel V] (fun p : X × Torus2 => Φ p.1 p.2) := by
    borelize V
    have h := measurable_uncurry_of_continuous_of_measurable (u := fun y x => Φ x y)
      (fun x => (Φ x).continuous) (fun y => (hSm y).2)
    exact h.comp (measurable_snd.prodMk measurable_fst)
  obtain ⟨H₀, hActH, hH₀m, hRegm⟩ := preparation_gaugedHiggs_internal S hκ (by linarith)
    (fun x => g x 0) (fun x => hgHolder x 0 ⟨le_rfl, (hT x).le⟩)
    (hgm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    Φ (fun x => (hAdm x).2.2.1) hΦm _ Hrough hHm (fun φ => (hRm φ).2) hActR
  let f (x : X) (y : Torus2) := S.ρ (g x 0 y) (Φ x y)
  have hReg (x : X) : eLpNorm (f x) (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (T x ^ (-γ₀⁻¹)) := by
    have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ r γ₀ (z x).Aplus (Φ x))
    rw [eLpNorm_rho_apply_comp_of_isHolderGauge S (hgHolder x 0 ⟨le_rfl, (hT x).le⟩)]
    exact AdmissibleRestart.eLpNorm_le_of_le_timeScale1 S hγ₀ (hT x)
      ((hTmin x).trans (ENNReal.toReal_mono hfin (min_le_left _ _)))
  have hSplit (x : X) : IsHiggsDataSplit r (H₀ x) (f x) (Hrough x) := by
    have hg₀ := hgHolder x 0 ⟨le_rfl, (hT x).le⟩
    obtain ⟨M, hM⟩ := S.exists_holderWith_representationOperator hg₀
    have hc : Continuous (f x) := (hM.continuous
      (Real.toNNReal_pos.mpr (by linarith : 0 < 1 - κ))).clm_apply (Φ x).continuous
    exact ⟨hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      (hActH x).2, (hMemR x).1⟩
  obtain ⟨C, H, hDet, hCm, hHm'⟩ := hPair T B A₀ H₀ Hrough f hTm
    (fun x => ⟨hT₁ x, preparation_deterministicBackground_internal S (hInit x), hSplit x, by
      simpa only [deterministicSmallness, one_div] using hSmallPair (hT x) ((hTε x).trans hεPair')
        ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ (T x) (B x)).trans (hLB x))
        (hReg x) (hNormR x)⟩) hBmeas hH₀m hRegm
  obtain ⟨Bext, hExt, hAgree, hExtm⟩ :=
    exists_measurable_roughYMFlow_extend_internal S T hTm hT B
      (fun x => (hFlow x).2.1) hBmeas
  obtain ⟨q, p', p, hKernels, hKernelsm, hpm⟩ := measurable_preparationKernels_internal S T B
    hTm (fun x => ⟨hT x, (hFlow x).2.1⟩) hBmeas
  let d (x : X) : Prepared S :=
    ⟨Bs x, B x, g x, A₀ x, H₀ x, Hrough x, C x, H x, q x, p' x, p x⟩
  refine ⟨d, Bext, ?_, fun φ => ⟨hA₀m φ, (hH₀m φ).1⟩, ?_, hHm', hExtm, hgm, ?_, hpm⟩
  · intro x
    have hAs' : IsRepresentedBy (As x) (z x).Aplus := by simpa only [(hBs x).2] using hAs x
    have hExtend := preparation_initialClass_extend_internal S hκ (by linarith [hT x])
      (hInit x) (hExt x) (hAgree x)
    exact ⟨⟨As x, torusContinuousTestDual (Φ x), hAs', isRepresentedBy_torusContinuousTestDual _,
      hBs x, hA₀ x, (hActH x).1, hActR x, hInit x, hgHolder x, hgSlice x, hgCont x,
      (hDet x).1, (hDet x).2.1, (hDet x).2.2, (hKernels x).1, (hKernels x).2.1, (hKernels x).2.2⟩,
      hAgree x, hExtend, hLB x⟩
  · rintro D' (rfl | rfl | rfl)
    · exact hBsm
    · exact hBmeas
    · exact hCm
  · rintro D' (rfl | rfl)
    · exact hKernelsm q (Or.inl rfl)
    · exact hKernelsm p' (Or.inr rfl)

end YangMillsGlobal

end
