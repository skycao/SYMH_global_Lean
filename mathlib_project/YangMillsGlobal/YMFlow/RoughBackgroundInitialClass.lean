/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon

import YangMillsGlobal.Frozen.CurvNorm.TwoFormL1LinfNorm
import YangMillsGlobal.Frozen.Initial.ExistsUniqueSmoothYMFlowFrom
import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.Gauge.ChartUniqueness
import YangMillsGlobal.YMFlow.GlobalSmooth
import YangMillsGlobal.YMFlow.RoughBackgroundRemainderRunningHessian
import YangMillsGlobal.YMFlow.SmoothUniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Initial-class connection flows from arbitrary rough data -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The zero connection is a smooth Yang–Mills flow on every time slab. -/
theorem isYMFlowOn_zero (S : YMHSetting n 𝔤 V) (I : Set ℝ) :
    IsYMFlowOn S I (0 : ℝ → Torus2 → OneFormVal 𝔤) := by
  refine ⟨contDiffOn_const, fun t _ x => ?_⟩
  have hDiv : covDivCurvature S (0 : Torus2 → OneFormVal 𝔤) x = 0 := by
    apply PiLp.ext
    intro i
    simp [covDivCurvature, curvature, covD, torusPartial]
  simpa only [hDiv, neg_zero, Pi.zero_apply] using (hasDerivAt_const t (0 : OneFormVal 𝔤))

/-- The curvature loss of the flat zero connection is one. -/
theorem gronwallPertLoss_zero (S : YMHSetting n 𝔤 V) (C₀ T : ℝ) (k : ℕ) :
    gronwallPertLoss S C₀ T 0 k = 1 := by
  have hF : (fun (t : ℝ) => curvature S ((0 : ℝ → Torus2 → OneFormVal 𝔤) t)) = 0 := by
    funext t x i j
    simp [curvature, torusPartial]
  have hNorm : twoFormNorm (0 : Fin 2 → Fin 2 → 𝔤) = 0 := by
    simp [twoFormNorm]
  have hWord (w : List (Fin 2)) :
      covariantDerivativeWord S.bracket (0 : Torus2 → OneFormVal 𝔤) (0 : Torus2 → 𝔤) w = 0 := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [covariantDerivativeWord, ih]
      funext x
      simp [covD, torusPartial]
  have hDeriv (w : List (Fin 2)) (t : ℝ) (x : Torus2) :
      twoFormDerivativeWord S 0 0 w t x = 0 := by
    funext i j
    exact congrFun (hWord w) x
  have hW (w : List (Fin 2)) (c s t : ℝ) : weightedTwoFormSup S 0 0 w c s t = 0 := by
    simp only [weightedTwoFormSup, hDeriv, hNorm, ENNReal.ofReal_zero, iSup_const, mul_zero]
  have hL : twoFormL1LinfNorm (W := 𝔤) 0 0 T = 0 := by
    simp only [twoFormL1LinfNorm, Pi.zero_apply, hNorm, ENNReal.ofReal_zero, iSup_const,
      lintegral_zero]
  have hN : curvNorm S 0 0 0 T 2 = 0 := by
    simp [curvNorm, hW, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [gronwallPertLoss, hF, hN, gronwallFactor, hL]
  simp [ennrealExpMul]

/-- On a smooth closed slab of length at most one, the order-two covariant
Hölder norm of a rough datum is bounded by one constant on all shorter slabs. -/
theorem exists_uniform_covariantHeatJetOrderTwoNormCurv_le_of_isYMFlowOn_Icc
    (S : YMHSetting n 𝔤 V) {κ T : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (hT : 0 < T) (hT₁ : T ≤ 1) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) {u₀ : TestDual (OneFormVal 𝔤)}
    (hu₀ : u₀ ∈ negHolderSpace (-κ)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ τ ∈ Ioc 0 T,
      covariantHeatJetOrderTwoNormCurv S κ (-κ) τ B u₀ ≤ ENNReal.ofReal K := by
  obtain ⟨v, hv⟩ := (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc
    S hκ hκ' hT hT₁ hB hu₀).1
  obtain ⟨CG, CH, _, _, hPack⟩ :=
    exists_weighted_jetBounds_fullSlab_of_isCovHeatPropagationCurv
      (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨A, _, hJets⟩ := hPack S hκ.le hT hT₁ hB hv
  let g := CG * (2 : ℝ) ^ (κ / 2) * curvatureHeatGradientFactor S S.bracket B 0 T
  let h := CH * (2 : ℝ) ^ (κ / 2) * curvatureHeatHessianFactor S S.bracket B 0 T
  let R := max 1 (max A (max (g * A) (h * (A * max 1 (2 * g)))))
  have hR : 1 ≤ R := le_max_left _ _
  have hA : A ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hG : g * A ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hH : h * (A * max 1 (2 * g)) ≤ R :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨4 * R, by linarith, fun τ hτ => ?_⟩
  have hSub : Ioc (0 : ℝ) τ ⊆ Ioc 0 T := Ioc_subset_Ioc_right hτ.2
  have hvτ : IsCovHeatPropagationCurv S S.bracket κ τ B u₀ v := by
    obtain ⟨⟨hs, hd⟩, ⟨W, hW, hW₀, hRep⟩, R₀, hR₀⟩ := hv
    exact ⟨⟨hs.mono (prod_mono_left hSub), fun s hs => hd s (interior_mono hSub hs)⟩,
      ⟨W, isContNegHolderOn_mono_chart hW (Icc_subset_Icc_right hτ.2), hW₀,
        fun s hs => hRep s (hSub hs)⟩, R₀, fun s hs => hR₀ s (hSub hs)⟩
  have hNorm := covariantHeatJetOrderTwoNormOf_le_of_weighted_jets S
    (zero_le_one.trans hR) (B := B) (v := v) (κ := κ) (T := τ) fun s hs x => by
      obtain ⟨h₀, h₁, h₂⟩ := hJets s (hSub hs) x
      exact ⟨h₀.trans hA, h₁.trans hG, h₂.trans (by simpa only [g, h, mul_assoc] using hH)⟩
  unfold covariantHeatJetOrderTwoNormCurv
  exact iInf_le_of_le v (iInf_le_of_le hvτ hNorm)

/-- Any little negative Hölder connection datum admits an initial-class
Yang–Mills flow on a positive time interval after applying an initial gauge. -/
theorem YMHSetting.exists_isInitialClassFlow_after_gauge
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    {A₀ : TestDual (OneFormVal 𝔤)} (hA₀ : A₀ ∈ negHolderSpace (-κ)) :
    ∃ T ∈ Ioc (0 : ℝ) 1, ∃ g₀ : Torus2 → S.G,
    ∃ A : TestDual (OneFormVal 𝔤), ∃ B : ℝ → Torus2 → OneFormVal 𝔤,
      IsHolderGauge S (1 - κ) g₀ ∧ IsGaugeActionConn S κ g₀ A₀ A ∧
        IsInitialClassFlow S κ T A B := by
  obtain ⟨c₀, Cstar, Cenergy, hc₀, hc₁, _, _, hSolve⟩ :=
    S.exists_rough_yangMills_on_admissible_horizon hκ hκ'
  obtain ⟨K, hK₁, hNorm⟩ := exists_uniform_covariantHeatJetOrderTwoNormCurv_le_of_isYMFlowOn_Icc
    S hκ hκ' one_pos le_rfl (isYMFlowOn_zero S (Icc 0 1)) hA₀
  let C := ‖S.bracket.toContinuousBilinearMap‖
  let δ := (1 - κ) / 2
  let T := (c₀ / K) ^ δ⁻¹
  have hK : 0 < K := zero_lt_one.trans_le hK₁
  have hκ₁ : κ < 1 := hκ'.trans (by norm_num)
  have hδ : 0 < δ := half_pos (sub_pos.mpr hκ₁)
  have hq₀ : 0 < c₀ / K := div_pos hc₀ hK
  have hq₁ : c₀ / K ≤ 1 := (div_le_one hK).2 (hc₁.trans hK₁)
  have hT : 0 < T := Real.rpow_pos_of_pos hq₀ _
  have hT₁ : T ≤ 1 := Real.rpow_le_one hq₀.le hq₁ (inv_nonneg.mpr hδ.le)
  have hTp : T ^ δ = c₀ / K := Real.rpow_inv_rpow hq₀.le hδ.ne'
  have hSm : (gronwallPertLoss S (108 * C) T 0 2).toReal * T ^ δ * K ≤ c₀ := by
    rw [gronwallPertLoss_zero, ENNReal.toReal_one, one_mul, hTp, div_mul_cancel₀ _ hK.ne']
  obtain ⟨v, u, g, B₀, Z, hv, hu, hg, hEnd, hHolder, hCont, hYM, hB₀, hZ, hGauge, hRep,
    hRem, hRemNorm, hCurv, hDirs, hEnergy⟩ :=
    hSolve hT hT₁ (isYMFlowOn_zero S (Icc 0 T)) hA₀ (C₀ := 108 * C) le_rfl hK₁
      (hNorm T ⟨hT, hT₁⟩) hSm
  let B (t : ℝ) := S.matrixGaugeActionConn (g t) (0 + ⇑(u t))
  have hB₀' : B₀ = 0 := ContinuousMap.ext fun x => congrFun hB₀ x
  rw [hB₀', map_zero, zero_add] at hGauge
  have hWeight (t e a : ℝ) (ht : 0 < t) : t ^ e * (a * t ^ (-e)) = a := by
    rw [mul_comm a, ← mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul]
  have hF (x : Torus2) : curvature S (0 : Torus2 → OneFormVal 𝔤) x 0 1 = 0 := by
    simp [curvature, torusPartial]
  have hD (x : Torus2) :
      covariantGradient S.bracket 0 (fun y => curvature S 0 y 0 1) x = 0 := by
    apply PiLp.ext
    intro i
    change covD S.bracket 0 i (fun y => curvature S 0 y 0 1) x = 0
    simp [covD, hF, torusPartial]
  refine ⟨T, ⟨hT, hT₁⟩, g 0, Z 0, B, hHolder 0 ⟨le_rfl, hT.le⟩, hGauge,
    ⟨hT, hYM, Z, hZ, rfl, hRep⟩, ⟨(2 + C) * (2 * K), ?_⟩,
      ⟨2 * (2 + 4 * C + C ^ 2) * (2 * K), ?_⟩⟩
  · intro t ht x
    have hc := ((hCurv t ht).1 x).1
    change ‖curvature S (B t) x 0 1‖ ≤ ‖curvature S 0 x 0 1‖ +
      (2 + C) * ((2 * K) * t ^ (-((1 + κ) / 2))) at hc
    rw [hF, norm_zero, zero_add, ← mul_assoc] at hc
    rw [twoFormNorm_curvature_eq_norm]
    exact (mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg ht.1.le _)).trans_eq
      (hWeight t _ _ ht.1)
  · intro t ht x
    have hd := ((hCurv t ht).1 x).2
    change ‖covariantGradient S.bracket (B t) (fun y => curvature S (B t) y 0 1) x‖ ≤
      ‖covariantGradient S.bracket 0 (fun y => curvature S 0 y 0 1) x‖ +
        2 * ((2 + 4 * C + C ^ 2) * ((2 * K) * t ^ (-((2 + κ) / 2)))) +
        2 * (C * ((2 * K) * t ^ (-(κ / 2)))) * ‖curvature S 0 x 0 1‖ at hd
    rw [hD] at hd
    simp only [hF, norm_zero, zero_add, mul_zero, add_zero] at hd
    rw [Proofs.norm_covDivCurvature_eq_norm_covariantGradient_curvature01]
    refine (mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg ht.1.le _)).trans_eq ?_
    calc
      _ = t ^ ((2 + κ) / 2) *
          ((2 * (2 + 4 * C + C ^ 2) * (2 * K)) * t ^ (-((2 + κ) / 2))) := by ring
      _ = _ := hWeight t _ _ ht.1

omit [FiniteDimensional ℝ 𝔤] in
private theorem tendsto_negHolderNorm_sub_of_eqOn_of_eventually_mem
    {α t : ℝ} {I J : Set ℝ} {W Z : ℝ → TestDual (OneFormVal 𝔤)}
    (hZ : IsContNegHolderOn α J Z) (ht : t ∈ J) (hEq : EqOn W Z J)
    (hNear : ∀ᶠ s in 𝓝[I] t, s ∈ J) :
    Tendsto (fun s => negHolderNorm α (W s - W t)) (𝓝[I] t) (𝓝 0) := by
  have hfilter : 𝓝[I] t ≤ 𝓝[J] t :=
    le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hNear)
  apply ((hZ.2 t ht).mono_left hfilter).congr'
  filter_upwards [hNear] with s hs
  rw [hEq hs, hEq ht]

/-- An initial-class connection flow extends to any larger finite horizon.
The continuation restarts on an overlapping smooth interval and keeps the
original negative Hölder trace. -/
theorem IsInitialClassFlow.exists_extend (S : YMHSetting n 𝔤 V) {κ T T' : ℝ}
    (hκ : 0 < κ) {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsInitialClassFlow S κ T A₀ B) (hTT' : T ≤ T') :
    ∃ B' : ℝ → Torus2 → OneFormVal 𝔤,
      IsInitialClassFlow S κ T' A₀ B' ∧ EqOn B' B (Ioc 0 T) := by
  classical
  obtain ⟨⟨hT, hFlow, W, hW, hW₀, hWrep⟩, ⟨M₀, hM₀⟩, ⟨N₀, hN₀⟩⟩ := hB
  let τ := T / 2
  let d := T' - τ
  have hτ₀ : 0 < τ := half_pos hT
  have hτT : τ < T := half_lt_self hT
  have hτ : τ ∈ Ioc 0 T := ⟨hτ₀, hτT.le⟩
  have hT' : 0 < T' := hT.trans_le hTT'
  have hd : 0 < d := sub_pos.mpr (hτT.trans_le hTT')
  have hData : ContDiff ℝ ∞ (B τ ∘ torusProj) := contDiff_torusLift_slice hFlow.1 hτ
  obtain ⟨U, hU⟩ := (existsUnique_isSmoothYMFlowFrom S hData).1
  have hUslab : IsYMFlowOn S (Icc 0 d) U :=
    S.isYMFlowOn_mono_chart hU.1 (fun _ hs => hs.1)
  let L (t : ℝ) := U (t - τ)
  have hs : τ + d = T' := by dsimp only [d]; ring
  have hL : IsYMFlowOn S (Icc τ T') L := hs ▸ hUslab.timeShift_Icc τ
  have hstart : B τ = L τ := by simpa only [L, sub_self] using hU.2.symm
  have hAgree : EqOn B L (Icc τ T) :=
    isYMFlowOn_Icc_unique S
      (S.isYMFlowOn_mono_chart hFlow (fun t ht => ⟨hτ₀.trans_le ht.1, ht.2⟩))
      (S.isYMFlowOn_mono_chart hL (Icc_subset_Icc_right hTT')) hstart
  let B' (t : ℝ) := if t ≤ τ then B t else L t
  have hOld : EqOn B' B (Ioc 0 T) := by
    intro t ht
    by_cases htτ : t ≤ τ
    · exact ite_eq_left htτ
    · exact (ite_eq_right htτ).trans (hAgree ⟨le_of_not_ge htτ, ht.2⟩).symm
  have hLate : EqOn B' L (Icc τ T') := by
    intro t ht
    by_cases htτ : t ≤ τ
    · obtain rfl : t = τ := le_antisymm htτ ht.1
      exact (ite_eq_left le_rfl).trans hstart
    · exact ite_eq_right htτ
  have hFlow' : IsYMFlowOn S (Ioc 0 T') B' := by
    apply IsYMFlowOn.of_locally_eqOn
    intro t ht
    by_cases htT : t < T
    · have hsub : Ioc 0 T' ∩ Iio T ⊆ Ioc 0 T := fun s hs => ⟨hs.1.1, hs.2.le⟩
      exact ⟨Iio T, isOpen_Iio, htT, B, S.isYMFlowOn_mono_chart hFlow hsub, hOld.mono hsub⟩
    · have hsub : Ioc 0 T' ∩ Ioi τ ⊆ Icc τ T' := fun s hs => ⟨hs.2.le, hs.1.2⟩
      exact ⟨Ioi τ, isOpen_Ioi, hτT.trans_le (le_of_not_gt htT), L,
        S.isYMFlowOn_mono_chart hL hsub, hLate.mono hsub⟩
  obtain ⟨Z, hZ, hZrep⟩ := exists_contNegHolderOn_of_contDiffOn_torusLift
    (neg_neg_of_pos hκ) hL.1
  let W' (t : ℝ) := if t ≤ τ then W t else Z t
  have hWOld : EqOn W' W (Icc 0 T) := by
    intro t ht
    by_cases htτ : t ≤ τ
    · exact ite_eq_left htτ
    · rw [show W' t = Z t from ite_eq_right htτ]
      have ht' : τ ≤ t := le_of_not_ge htτ
      have hZrep' := hZrep t ⟨ht', ht.2.trans hTT'⟩
      rw [← hAgree ⟨ht', ht.2⟩] at hZrep'
      exact hZrep'.testDual_eq (hWrep t ⟨hτ₀.trans_le ht', ht.2⟩)
  have hWLate : EqOn W' Z (Icc τ T') := by
    intro t ht
    by_cases htτ : t ≤ τ
    · obtain rfl : t = τ := le_antisymm htτ ht.1
      rw [show W' τ = W τ from ite_eq_left le_rfl]
      exact (hWrep τ hτ).testDual_eq (by simpa only [← hstart] using hZrep τ ht)
    · exact ite_eq_right htτ
  have hW' : IsContNegHolderOn (-κ) (Icc 0 T') W' := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · by_cases htT : t ≤ T
      · rw [hWOld ⟨ht.1, htT⟩]
        exact hW.1 t ⟨ht.1, htT⟩
      · have ht' : t ∈ Icc τ T' := ⟨hτT.le.trans (le_of_not_ge htT), ht.2⟩
        rw [hWLate ht']
        exact hZ.1 t ht'
    · by_cases htT : t < T
      · have hNear : ∀ᶠ s in 𝓝[Icc 0 T'] t, s ∈ Icc 0 T := by
          filter_upwards [eventually_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htT)] with s hs hsT
          exact ⟨hs.1, hsT.le⟩
        exact tendsto_negHolderNorm_sub_of_eqOn_of_eventually_mem hW ⟨ht.1, htT.le⟩ hWOld hNear
      · have htτ : τ < t := hτT.trans_le (le_of_not_gt htT)
        have hNear : ∀ᶠ s in 𝓝[Icc 0 T'] t, s ∈ Icc τ T' := by
          filter_upwards [eventually_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds htτ)] with s hs hsτ
          exact ⟨hsτ.le, hs.2⟩
        exact tendsto_negHolderNorm_sub_of_eqOn_of_eventually_mem hZ ⟨htτ.le, ht.2⟩ hWLate hNear
  have hW'rep (t : ℝ) (ht : t ∈ Ioc 0 T') : IsRepresentedBy (W' t) (B' t) := by
    by_cases htT : t ≤ T
    · rw [hOld ⟨ht.1, htT⟩, hWOld ⟨ht.1.le, htT⟩]
      exact hWrep t ⟨ht.1, htT⟩
    · have ht' : t ∈ Icc τ T' := ⟨hτT.le.trans (le_of_not_ge htT), ht.2⟩
      rw [hLate ht', hWLate ht']
      exact hZrep t ht'
  obtain ⟨M, N, _, _, hLateBounds⟩ :=
    exists_uniform_curvature_covDiv_bounds_of_isYMFlowOn_Icc S hd hUslab
  have hBounds (t : ℝ) (ht : t ∈ Icc τ T') (x : Torus2) :
      twoFormNorm (curvature S (B' t) x) ≤ M ∧ ‖covDivCurvature S (B' t) x‖ ≤ N := by
    rw [hLate ht]
    exact hLateBounds (t - τ) ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 τ⟩ x
  have hWeighted {e a c : ℝ} {t : ℝ} (ht : t ∈ Ioc 0 T') (he : 0 ≤ e)
      (ha : 0 ≤ a) (h : a ≤ c) : t ^ e * a ≤ T' ^ e * c :=
    mul_le_mul (Real.rpow_le_rpow ht.1.le ht.2 he) h ha (Real.rpow_nonneg hT'.le _)
  refine ⟨B', ⟨⟨hT', hFlow', W', hW', (hWOld ⟨le_rfl, hT.le⟩).trans hW₀, hW'rep⟩,
    ⟨max M₀ (T' ^ ((1 + κ) / 2) * M), ?_⟩,
    ⟨max N₀ (T' ^ ((2 + κ) / 2) * N), ?_⟩⟩, hOld⟩
  · intro t ht x
    by_cases htT : t ≤ T
    · rw [hOld ⟨ht.1, htT⟩]
      exact (hM₀ t ⟨ht.1, htT⟩ x).trans (le_max_left _ _)
    · have ht' : t ∈ Icc τ T' := ⟨hτT.le.trans (le_of_not_ge htT), ht.2⟩
      have hf : 0 ≤ twoFormNorm (curvature S (B' t) x) := Real.sqrt_nonneg _
      exact (hWeighted ht (by positivity) hf (hBounds t ht' x).1).trans (le_max_right _ _)
  · intro t ht x
    by_cases htT : t ≤ T
    · rw [hOld ⟨ht.1, htT⟩]
      exact (hN₀ t ⟨ht.1, htT⟩ x).trans (le_max_left _ _)
    · have ht' : t ∈ Icc τ T' := ⟨hτT.le.trans (le_of_not_ge htT), ht.2⟩
      exact (hWeighted ht (by positivity) (norm_nonneg _) (hBounds t ht' x).2).trans
        (le_max_right _ _)

/-- Every little negative Hölder connection datum has a time-one
initial-class representative after an initial gauge transformation. -/
theorem YMHSetting.exists_isInitialClassFlow_one_after_gauge
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    {A₀ : TestDual (OneFormVal 𝔤)} (hA₀ : A₀ ∈ negHolderSpace (-κ)) :
    ∃ g₀ : Torus2 → S.G, ∃ A : TestDual (OneFormVal 𝔤),
    ∃ B : ℝ → Torus2 → OneFormVal 𝔤,
      IsHolderGauge S (1 - κ) g₀ ∧ IsGaugeActionConn S κ g₀ A₀ A ∧
        IsInitialClassFlow S κ 1 A B := by
  obtain ⟨T, hT, g₀, A, B, hg₀, hgauge, hB⟩ := S.exists_isInitialClassFlow_after_gauge hκ hκ' hA₀
  obtain ⟨B', hB', _⟩ := hB.exists_extend S hκ hT.2
  exact ⟨g₀, A, B', hg₀, hgauge, hB'⟩

end YangMillsGlobal

end
