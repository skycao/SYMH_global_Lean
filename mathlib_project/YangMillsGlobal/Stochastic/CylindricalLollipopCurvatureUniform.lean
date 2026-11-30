/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.SYMHEps.PairKernel
public import YangMillsGlobal.Stochastic.CylindricalLollipopCovariantNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvaturePropagationKernelPairing
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-! # The prescribed outgoing propagation of the curvature lollipop -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A smooth background on the closed terminal slab satisfies the initial-class
premises of the physical cutoff construction, with its own time-zero datum. -/
theorem IsYMFlowOn.exists_isInitialClassFlow_of_Icc
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T) (hT₁ : T ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) :
    ∃ A₀ : TestDual (OneFormVal 𝔤),
      IsRepresentedBy A₀ (B 0) ∧ IsInitialClassFlow S κ T A₀ B := by
  obtain ⟨A, hA, hRep⟩ := exists_contNegHolderOn_of_contDiffOn_torusLift
    (neg_neg_of_pos hκ) hB.1
  obtain ⟨M, N, _, _, hBounds⟩ :=
    exists_uniform_curvature_covDiv_bounds_of_isYMFlowOn_Icc S hT hB
  refine ⟨A 0, hRep 0 ⟨le_rfl, hT.le⟩, ?_⟩
  refine ⟨⟨hT, hB.mono Ioc_subset_Icc_self,
    ⟨A, hA, rfl, fun t ht => hRep t (Ioc_subset_Icc_self ht)⟩⟩, ⟨M, ?_⟩, ⟨N, ?_⟩⟩
  · intro t ht x
    have hF : 0 ≤ twoFormNorm (curvature S (B t) x) := Real.sqrt_nonneg _
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_one ht.1.le (ht.2.trans hT₁)
      (by positivity)) hF).trans ?_
    simpa only [one_mul] using (hBounds t (Ioc_subset_Icc_self ht) x).1
  · intro t ht x
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_one ht.1.le (ht.2.trans hT₁)
      (by positivity)) (norm_nonneg _)).trans ?_
    simpa only [one_mul] using (hBounds t (Ioc_subset_Icc_self ht) x).2

/-- At a positive base time the kernel's source-face limit for the shifted
flow is its ordinary source slice. This identifies the actual prescribed
propagation with the lollipop pairing even at the outgoing horizon. -/
theorem lollipop_propagation_eq_pairKernel
    {S : YMHSetting n 𝔤 V} {U b H κ : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 H) (fun t => B (b + t)))
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket U B q) (hb : 0 < b) (hbH : b + H ≤ U)
    (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    {u : TestDual (OneFormVal 𝔤)} {v : ℝ → Torus2 → OneFormVal 𝔤}
    (hv : IsCovHeatPropagationCurv S S.bracket κ H (fun t => B (b + t)) u v)
    {s : ℝ} (hs : s ∈ Ioc 0 H) (x : Torus2) :
    v s x = pairKernel u (fun y => q b y (b + s) x) := by
  have hH : H ≤ U - b := by linarith only [hbH]
  have hbU : b + s ≤ U := (add_le_add_right hs.2 b).trans hbH
  have hqShift := IsCovHeatKernelCurv.mono_horizon S S.bracket hH
    (IsCovHeatKernelCurv.comp_const_add S S.bracket hb.le hq)
  refine hv.apply_eq_pairKernel_sourceSlice hB hqShift hκ hκ₂ hs.1 hs.2 (fun y => ?_)
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  let D := Icc (0 : ℝ) (s / 2)
  have hhalf : 0 < s / 2 := half_pos hs.1
  have hContinuous : ContinuousOn
      (fun r : ℝ => q (b + r) (torusProj η) (b + s) (torusProj ξ)) D :=
    hq.1.continuousOn.comp ((continuous_const.add continuous_id).prodMk
      (continuous_const (y := (η, b + s, ξ)))).continuousOn (fun r hr => by
        change r ∈ Icc (0 : ℝ) (s / 2) at hr
        exact ⟨add_pos_of_pos_of_nonneg hb hr.1,
          add_lt_add_right (hr.2.trans_lt (half_lt_self hs.1)) b, hbU⟩)
  have hNhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[D] 0 := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT hhalf]
    exact nhdsWithin_mono _ Ioc_subset_Icc_self
  simpa only [add_zero] using (hContinuous 0 ⟨le_rfl, hhalf.le⟩).tendsto.mono_left hNhds

/-- The frozen norm of an outgoing datum is the norm of its kernel pairing
on the positive lag interval. -/
theorem covHolderNormCurv_eq_of_lollipop_pairKernel
    {S : YMHSetting n 𝔤 V} {U b H κ α : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 H) (fun t => B (b + t)))
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket U B q) (hb : 0 < b) (hbH : b + H ≤ U)
    (hκ : 0 < κ) (hκ₁ : κ < 1 / 2) (hH : 0 < H) (hH₁ : H ≤ 1)
    {u : TestDual (OneFormVal 𝔤)} (hu : u ∈ negHolderSpace (-κ)) :
    covHolderNormCurv S S.bracket κ α H (fun t => B (b + t)) u =
      covHolderNormOf (fun t i => covDOneForm S.bracket (B (b + t)) i) α H
        (fun s x => pairKernel u (fun y => q b y (b + s) x)) := by
  obtain ⟨⟨v, hv⟩, hUnique⟩ :=
    existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc S hκ hκ₁ hH hH₁ hB hu
  have hPair (s : ℝ) (hs : s ∈ Ioc 0 H) :
      v s = fun x => pairKernel u (fun y => q b y (b + s) x) :=
    funext (lollipop_propagation_eq_pairKernel hB hq hb hbH hκ
      (hκ₁.le.trans (by norm_num)) hv hs)
  rw [← covHolderNormOf_congr_Ioc _ α H hPair]
  unfold covHolderNormCurv
  exact le_antisymm (iInf_le_of_le v (iInf_le_of_le hv le_rfl))
    (le_iInf fun w => le_iInf fun hw =>
      (covHolderNormOf_congr_Ioc _ α H (hUnique v w hv hw)).le)

/-- Deterministic step of the uniform curvature lollipop estimate. A bound
on the actual weighted kernel pairings over the time slab controls the
frozen covariant Hölder norms over the same slab. Its loss is exactly a
half power of the background loss in TeX lines 11576–11599. -/
theorem eventually_exists_iSup_covHolderNormCurv_le_of_lollipop_pairKernel_bound
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ δ : ℝ}, 0 < κ → κ < 1 / 2 → 0 ≤ δ →
      ∃ C : ℝ, 0 < C ∧ ∀ {T H C_B : ℝ},
        0 < T → 0 < H → H ≤ 1 → 1 ≤ C_B →
        ∀ (ϰ : ℝ) {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsYMFlowOn S (Icc 0 (T + H)) B →
          lossFactor S C₀ ϰ (T + H) B ≤ ENNReal.ofReal (C_B * (T + H) ^ (-δ)) →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket (T + H) B q →
        ∀ {u : ℝ → TestDual (OneFormVal 𝔤)} {A : ℝ}, 0 ≤ A →
          IsContNegHolderOn (-κ) (Icc 0 T) u →
          (∀ b ∈ Ioc 0 T, ∀ s ∈ Ioc 0 H, ∀ x : Torus2,
            s ^ (κ / 2) * ‖pairKernel (u b) (fun y => q b y (b + s) x)‖ ≤ A) →
          (⨆ b ∈ Ioc 0 T, covHolderNormCurv S S.bracket κ (-κ) H (fun t => B (b + t)) (u b)) ≤
            ENNReal.ofReal (C * Real.sqrt C_B * H ^ (-(δ / 2)) * A) := by
  filter_upwards [eventually_exists_covHolderNormCurv_le_of_lollipop_value_bound S] with C₀ h
  intro κ δ hκ hκ₁ hδ
  obtain ⟨K, hK, hGrad⟩ := h
  let C := 1 + 2 * (K * (2 : ℝ) ^ (κ / 2))
  have hC₁ : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, zero_lt_one.trans_le hC₁, ?_⟩
  intro T H C_B hT hH hH₁ hCB ϰ B hB hLoss q hq u A hA hu hVal
  let U := T + H
  let M := gronwallPertLoss S C₀ U B 2
  let L := Real.sqrt C_B * H ^ (-(δ / 2))
  have hCB₀ : 0 ≤ C_B := zero_le_one.trans hCB
  have hU : H ≤ U := le_add_of_nonneg_left hT.le
  have hMle : M ≤ ENNReal.ofReal (C_B * U ^ (-δ)) :=
    (gronwallPertLoss_mono_k S C₀ U B (by decide : 2 ≤ 10)).trans
      ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ U B).trans hLoss)
  have hM : M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMle
  have hMreal : M.toReal ≤ C_B * H ^ (-δ) :=
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hMle).trans_eq
      (ENNReal.toReal_ofReal (by dsimp only [U]; positivity))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hH hU (by linarith only [hδ])) hCB₀)
  have hRoot : Real.sqrt M.toReal ≤ L := by
    refine (Real.sqrt_le_sqrt hMreal).trans_eq ?_
    have hPow : Real.sqrt (H ^ (-δ)) = H ^ (-(δ / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hH.le]
      congr 1
      ring
    rw [Real.sqrt_mul hCB₀, hPow]
  have hL₁ : 1 ≤ L :=
    one_le_mul_of_one_le_of_one_le (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hCB)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hH hH₁ (by linarith only [hδ]))
  have hCL : 1 ≤ C * L := one_le_mul_of_one_le_of_one_le hC₁ hL₁
  have hGradCoef : 2 * (K * (2 : ℝ) ^ (κ / 2) * Real.sqrt M.toReal) ≤ C * L := by
    calc
      _ = (2 * (K * (2 : ℝ) ^ (κ / 2))) * Real.sqrt M.toReal := by ring
      _ ≤ (2 * (K * (2 : ℝ) ^ (κ / 2))) * L := mul_le_mul_of_nonneg_left hRoot (by positivity)
      _ ≤ C * L := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (zero_le_one.trans hL₁)
  refine iSup₂_le fun b hb => ?_
  have hbH : b + H ≤ U := add_le_add_left hb.2 H
  have hShift : IsYMFlowOn S (Icc 0 H) (fun r => B (b + r)) :=
    (hB.comp_const_add b).mono fun r hr =>
      show b + r ∈ Icc 0 U from
        ⟨add_nonneg hb.1.le hr.1, (add_le_add_right hr.2 b).trans hbH⟩
  obtain ⟨v, hv⟩ := (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc S
    hκ hκ₁ hH hH₁ hShift (hu.1 b (Ioc_subset_Icc_self hb))).1
  have hvVal (s : ℝ) (hs : s ∈ Ioc 0 H) (x : Torus2) : s ^ (κ / 2) * ‖v s x‖ ≤ A := by
    rw [lollipop_propagation_eq_pairKernel hShift hq hb.1 hbH hκ
      (hκ₁.le.trans (by norm_num)) hv hs x]
    exact hVal b hb s hs x
  refine (hGrad (hB.mono Ioc_subset_Icc_self) hq hM hb.1.le hbH hH₁ hA hv hvVal).trans ?_
  rw [show C * Real.sqrt C_B * H ^ (-(δ / 2)) = C * L by dsimp only [L]; ring]
  apply max_le
  · exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hA hCL)
  · apply ENNReal.ofReal_le_ofReal
    calc
      _ = (2 * (K * (2 : ℝ) ^ (κ / 2) * Real.sqrt M.toReal)) * A := by ring
      _ ≤ (C * L) * A := mul_le_mul_of_nonneg_right hGradCoef hA

/-- The weighted dyadic value majorant also controls the normalized frozen
norm. The midpoint loses at most `δ / 2` of the dyadic gain, leaving enough
for the source's `H ^ (κ / 5)` normalization. -/
theorem eventually_exists_curvatureLollipop_uniformMajorant_of_pairKernel
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ δ : ℝ}, 0 < κ → κ < 1 / 2 → 0 ≤ δ → δ ≤ κ / 12 →
      ∃ C : ℝ, 0 < C ∧ ∀ {T H C_B : ℝ},
        0 < T → 0 < H → H ≤ 1 → 1 ≤ C_B →
        ∀ (ϰ : ℝ) {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsYMFlowOn S (Icc 0 (T + H)) B →
          lossFactor S C₀ ϰ (T + H) B ≤ ENNReal.ofReal (C_B * (T + H) ^ (-δ)) →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket (T + H) B q →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
          {u : Ω → ℝ → TestDual (OneFormVal 𝔤)} {Y : Ω → ℝ≥0∞} {K : ℝ},
          0 ≤ K → Measurable Y →
          (∀ p : ℝ, 2 ≤ p → eLpNorm Y (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (K * Real.sqrt p * H ^ (κ / 4 + κ / 100))) →
          (∀ᵐ ω ∂P, IsContNegHolderOn (-κ) (Icc 0 T) (u ω)) →
          (∀ᵐ ω ∂P, ∀ b ∈ Ioc 0 T, ∀ s ∈ Ioc 0 H, ∀ x : Torus2,
            ENNReal.ofReal (s ^ (κ / 2) * ‖pairKernel (u ω b) (fun y => q b y (b + s) x)‖)
              ≤ Y ω) →
          ∃ D : Ω → ℝ≥0∞, Measurable D ∧
            (∀ᵐ ω ∂P, ENNReal.ofReal (H ^ (-(κ / 5))) *
              (⨆ b ∈ Ioc 0 T,
                covHolderNormCurv S S.bracket κ (-κ) H (fun t => B (b + t)) (u ω b)) ≤ D ω) ∧
            ∀ p : ℝ, 2 ≤ p → eLpNorm D (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (C * Real.sqrt C_B * K * Real.sqrt p) := by
  filter_upwards [eventually_exists_iSup_covHolderNormCurv_le_of_lollipop_pairKernel_bound S]
    with C₀ h
  intro κ δ hκ hκ₁ hδ hδκ
  obtain ⟨C, hC, hNorm⟩ := h hκ hκ₁ hδ
  refine ⟨C, hC, ?_⟩
  intro T H C_B hT hH hH₁ hCB ϰ B hB hLoss q hq Ω _ P u Y K hK hY hMoment hU hVal
  let L := C * Real.sqrt C_B * H ^ (-(δ / 2))
  let a := H ^ (-(κ / 5))
  let D (ω : Ω) := ENNReal.ofReal (a * L) * Y ω
  have ha : 0 < a := Real.rpow_pos_of_pos hH _
  have hL : 0 < L := by
    dsimp only [L]
    exact mul_pos (mul_pos hC (Real.sqrt_pos.2 (zero_lt_one.trans_le hCB)))
      (Real.rpow_pos_of_pos hH _)
  refine ⟨D, measurable_const.mul hY, ?_, ?_⟩
  · filter_upwards [hU, hVal] with ω hu hval
    by_cases hfin : Y ω = ⊤
    · change _ ≤ ENNReal.ofReal (a * L) * Y ω
      rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos ha hL)).ne']
      exact le_top
    let A := (Y ω).toReal
    have hReal (b : ℝ) (hb : b ∈ Ioc 0 T) (s : ℝ) (hs : s ∈ Ioc 0 H) (x : Torus2) :
        s ^ (κ / 2) * ‖pairKernel (u ω b) (fun y => q b y (b + s) x)‖ ≤ A :=
      (ENNReal.ofReal_le_iff_le_toReal hfin).mp (hval b hb s hs x)
    have hSup := hNorm hT hH hH₁ hCB ϰ hB hLoss hq ENNReal.toReal_nonneg hu hReal
    change _ ≤ ENNReal.ofReal (a * L) * Y ω
    exact (mul_le_mul' le_rfl hSup).trans_eq (by
      change ENNReal.ofReal a * ENNReal.ofReal (L * A) = ENNReal.ofReal (a * L) * Y ω
      rw [ENNReal.ofReal_mul ha.le, ENNReal.ofReal_mul hL.le, ← mul_assoc,
        ENNReal.ofReal_toReal hfin])
  · intro p hp
    let e := κ / 4 + κ / 100 - κ / 5 - δ / 2
    have he : 0 ≤ e := by dsimp only [e]; linarith only [hκ, hδκ]
    change eLpNorm (fun ω => ENNReal.ofReal (a * L) * Y ω) (ENNReal.ofReal p) P ≤ _
    rw [eLpNorm_const_mul_ennreal hY.aemeasurable.aestronglyMeasurable]
    calc
      _ ≤ ENNReal.ofReal (a * L) * ENNReal.ofReal (K * Real.sqrt p * H ^ (κ / 4 + κ / 100)) :=
        mul_le_mul' le_rfl (hMoment p hp)
      _ = ENNReal.ofReal ((C * Real.sqrt C_B * K * Real.sqrt p) * H ^ e) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg ha.le hL.le)]
        congr 1
        have hPow : H ^ (-(κ / 5)) * H ^ (-(δ / 2)) * H ^ (κ / 4 + κ / 100) = H ^ e := by
          rw [← Real.rpow_add hH, ← Real.rpow_add hH]
          congr 1
          dsimp only [e]
          ring
        rw [← hPow]
        dsimp only [a, L]
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg (mul_nonneg hC.le (Real.sqrt_nonneg _)) hK) (Real.sqrt_nonneg p))
        (Real.rpow_le_one hH.le hH₁ he))

end YangMillsGlobal

end
