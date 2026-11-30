/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import YangMillsGlobal.YMFlow.RoughBackgroundAdmissibleGeneral
public import YangMillsGlobal.YMFlow.RoughBackgroundAdjointCovariance

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import YangMillsGlobal.Deterministic.RestartJetComparison
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelCurvGeneralExistence
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.RoughBackgroundAdjointRepresentation
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundCurvedRowsGeneral
import YangMillsGlobal.YMFlow.RoughBackgroundLateHessianLimit
import YangMillsGlobal.YMFlow.RoughBackgroundLinearJetBounds
import YangMillsGlobal.YMFlow.RoughBackgroundRepresentationComparison
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothHeatComparison

/-!
# Curved adjoint comparison on a positive slab

The original construction gauge and the original perturbation bounds control the
comparison from a positive initial slice.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem shiftedCurved_perturbation_le (S : YMHSetting n 𝔤 V)
    {κ C₀ T K C : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : T ∈ Ioc 0 1)
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤} {u₀ : TestDual (OneFormVal 𝔤)}
    {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    (hA : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀)
    (hDatum : covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal K)
    (hSmall : gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K) ≤ 1) :
    ∀ t ∈ Ioc 0 T, ∀ x,
      ‖U t x‖ ≤ ((1 + C) * K) * t ^ (-(κ / 2)) ∧
      ∀ i j : Fin 2, ‖covD S.bracket (Bs t) i (fun y => U t y j) x‖ ≤
        ((1 + C) * K) * t ^ (-((1 + κ) / 2)) := by
  obtain ⟨_, _, _, _, _, _, hU, _, hL, hR, _⟩ := hA
  obtain ⟨W, hW, rfl, _⟩ := hL.2.1
  rw [covariantHeatJetOrderTwoNormCurv_eq_of_isCovHeatPropagationCurv
    S hκ hκ' hT.1 hT.2 hBs (hW.1 0 ⟨le_rfl, hT.1.le⟩) hL] at hDatum
  have hr : covariantHeatJetOrderTwoNormOf S (-κ) T Bs (U - L) ≤ ENNReal.ofReal (C * K) :=
    (hR T ⟨hT.1, le_rfl⟩).trans (calc
      _ = ENNReal.ofReal (C * K) *
          (gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K)) := by
        rw [show C * K ^ 2 * T ^ ((1 - κ) / 2) = (C * K) * (T ^ ((1 - κ) / 2) * K) by ring,
          ENNReal.ofReal_mul (mul_nonneg hC hK)]
        rw [← mul_assoc]
        exact mul_right_comm _ _ _
      _ ≤ _ := mul_le_of_le_one_right' hSmall)
  have hLjets := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le
    S hκ.le hT.2 hK hDatum
  have hRjets := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le
    S hκ.le hT.2 (mul_nonneg hC hK) hr
  intro t ht x
  have hcombine {e a b c : ℝ} (hc : c ≤ a + b) (ha : t ^ e * a ≤ C * K)
      (hb : t ^ e * b ≤ K) : c ≤ ((1 + C) * K) * t ^ (-e) := by
    rw [Real.rpow_neg ht.1.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht.1 e),
      mul_comm c, add_mul, one_mul]
    exact (mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg ht.1.le _)).trans
      (by rw [mul_add, add_comm K]; exact add_le_add ha hb)
  refine ⟨hcombine ?_ (hRjets t ht x).1 (hLjets t ht x).1, fun i j => ?_⟩
  · simpa only [Pi.sub_apply, sub_add_cancel] using norm_add_le (U t x - L t x) (L t x)
  have hu : ContDiff ℝ 1 (U t ∘ torusProj) := (contDiff_torusLift_slice hU ht).of_le (by simp)
  have hl : ContDiff ℝ 1 (L t ∘ torusProj) := (contDiff_torusLift_slice hL.1.1 ht).of_le (by simp)
  let grad := fun f => covariantGradientOneForm S.bracket (Bs t) f x
  have hsum : grad (U t) = grad ((U - L) t) + grad (L t) := by
    rw [show grad ((U - L) t) = grad (U t) - grad (L t) from
      covariantGradientOneForm_sub_of_contDiff S.bracket (Bs t) hu hl x, sub_add_cancel]
  have hEntry : ‖covD S.bracket (Bs t) i (fun y => U t y j) x‖ ≤ ‖grad (U t)‖ :=
    (PiLp.norm_apply_le (grad (U t) j) i).trans (PiLp.norm_apply_le (grad (U t)) j)
  apply hcombine (hEntry.trans _) (hRjets t ht x).2.1 (hLjets t ht x).2.1
  rw [hsum]
  exact norm_add_le _ _

private theorem shiftedCurved_generator (S : YMHSetting n 𝔤 V)
    {A U u v : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hU : ContDiff ℝ 1 (U ∘ torusProj))
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (hv : ContDiff ℝ 2 (v ∘ torusProj)) (x : Torus2) :
    covLapCurv S S.bracket (A + U) u x -
        oneFormAct S.bracket (backgroundCovDivergence S A U x) (u x) -
        covLapCurv S S.bracket A v x =
      covLapCurv S S.bracket A (u - v) x +
        roughCurvedDifferenceForcingGeneral S S.bracket A U u x := by
  have hAU : ContDiff ℝ 1 ((A + U) ∘ torusProj) := hA.add hU
  have hdiff := covLapCurv_sub_of_spatialContDiff S S.bracket hA hu hv x
  change covLapCurv S S.bracket A (u - v) x = _ at hdiff
  have hLap := covLap_add_connection_sub_act_backgroundCovDivergence S (oneFormAct S.bracket)
    (oneFormAct_bracket S S.bracket S.bracket_act) hA hU hu x
  have hcomp {f : Torus2 → OneFormVal 𝔤} (hf : ContDiff ℝ 1 (f ∘ torusProj)) (j : Fin 2) :
      Differentiable ℝ (fun y => f (torusProj y) j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).differentiable.comp
      (hf.differentiable (by simp))
  have hcurv : curvAct S S.bracket (A + U) x (u x) = curvAct S S.bracket A x (u x) +
      rotBlock (S.bracket (covariantCurl S A U x + S.bracket (U x 0) (U x 1))) (u x) := by
    rw [curvAct_eq_rotBlock, curvAct_eq_rotBlock,
      curvature_zero_one_add_covariantCurl S (hcomp hA) (hcomp hU)]
    refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simp only [PiLp.add_apply, rotBlock_apply_zero, map_add, LinearMap.add_apply]
      abel
    · simp only [PiLp.add_apply, rotBlock_apply_one, map_add, LinearMap.add_apply]
      abel
  rw [hdiff, roughCurvedDifferenceForcingGeneral_eq_on_gaugedConnection S S.bracket
    S.bracket_act hU (hu.of_le (by simp))]
  simp only [covLapCurv, ← covLap_oneFormAct_eq_covLapOneForm S.bracket hAU hu x,
    ← covLap_oneFormAct_eq_covLapOneForm S.bracket hA hu x, hcurv, smul_add]
  rw [add_sub_right_comm, hLap]
  simp only [covD_add_connection, map_add, Fin.sum_univ_two, two_smul ℝ]
  abel

open scoped Matrix.Norms.Elementwise in
private theorem shiftedCurved_classical (S : YMHSetting n 𝔤 V)
    {κ C₀ s T K C : ℝ} (hs : 0 < s) {Bs B U L v w : ℝ → Torus2 → OneFormVal 𝔤}
    {u₀ : TestDual (OneFormVal 𝔤)} {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hA : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀)
    (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    (hv : IsClassicalSolOn (fun t => covLapCurv S S.bracket (Bs t)) (Icc s T) v)
    (hw : IsClassicalSolOn (fun t => covLapCurv S S.bracket (B t)) (Icc s T) w) :
    let pull := fun t x => adjointOneFormOperator S (g t x)⁻¹ (w t x)
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => pull z.1 (torusProj z.2)) (Icc s T ×ˢ univ) ∧
    IsClassicalSolOn (fun t f x => covLapCurv S S.bracket (Bs t) f x +
      roughCurvedDifferenceForcingGeneral S S.bracket (Bs t) (U t) (pull t) x)
      (Icc s T) (pull - v) := by
  intro pull
  have hsub : Icc s T ⊆ Ioc 0 T := fun _ ht => ⟨hs.trans_le ht.1, ht.2⟩
  obtain ⟨_, _, _, hg, hODE, ⟨_, _, _, _, hB⟩, hU, hAction, _⟩ := hA
  have hp : ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin 2 → ℝ) => pull z.1 (torusProj z.2)) (Icc s T ×ˢ univ) :=
    contDiffOn_adjointOneForm_lift S (g := fun t x => (g t x)⁻¹)
      (S.contDiffOn_matrixOf_inv (f := fun z : ℝ × (Fin 2 → ℝ) => g z.1 (torusProj z.2))
        (hg.mono (prod_mono_left hsub))) hw.1
  refine ⟨hp, hp.sub hv.1, fun t ht x => ?_⟩
  have htc := interior_subset ht
  have htp := hsub htc
  have hB₁ : ContDiff ℝ 1 (B t ∘ torusProj) :=
    (contDiff_torusLift_slice hB.2.1.1 htp).of_le (by simp)
  have hBs₁ : ContDiff ℝ 1 (Bs t ∘ torusProj) :=
    (contDiff_torusLift_slice hBs.1 (Ioc_subset_Icc_self htp)).of_le (by simp)
  have hU₁ : ContDiff ℝ 1 (U t ∘ torusProj) := (contDiff_torusLift_slice hU htp).of_le (by simp)
  have hw₂ : ContDiff ℝ 2 (w t ∘ torusProj) := (contDiff_torusLift_slice hw.1 htc).of_le (by simp)
  have hv₂ : ContDiff ℝ 2 (v t ∘ torusProj) := (contDiff_torusLift_slice hv.1 htc).of_le (by simp)
  have hp₂ : ContDiff ℝ 2 (pull t ∘ torusProj) := (contDiff_torusLift_slice hp htc).of_le (by simp)
  have hNhds : Ioc 0 T ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp (interior_mono hsub ht)
  have hd := hasDerivAt_adjointOneForm_gaugeInv_covLapCurv S hNhds (hAction t htp)
    hB₁ (hBs₁.add hU₁) hw₂ x (hODE t htp x) (hw.2 t ht x)
  dsimp only at hd
  simp only [sub_self, map_zero, add_zero] at hd
  exact (hd.sub (hv.2 t ht x)).congr_deriv (shiftedCurved_generator S hBs₁ hU₁ hp₂ hv₂ x)

private theorem shiftedCurved_rot_smooth (S : YMHSetting n 𝔤 V)
    {J : Set (ℝ × (Fin 2 → ℝ))} {X : ℝ × (Fin 2 → ℝ) → 𝔤}
    {u : ℝ × (Fin 2 → ℝ) → OneFormVal 𝔤}
    (hX : ContDiffOn ℝ ∞ X J) (hu : ContDiffOn ℝ ∞ u J) :
    ContDiffOn ℝ ∞ (fun z => rotBlock (S.bracket (X z)) (u z)) J := by
  have h (i : Fin 2) := (S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn hX).clm_apply
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn hu)
  apply (contDiffOn_piLp 2).2
  intro i
  fin_cases i
  · exact h 1
  · exact (h 0).neg

private theorem shiftedCurved_force_smooth (S : YMHSetting n 𝔤 V) {s T : ℝ} (hs : s < T)
    {Bs U : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → OneFormVal 𝔤}
    (hBs : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => Bs z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => U z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) :
    (∀ j, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      roughCurvedDifferenceFluxGeneral S.bracket (U z.1) (u z.1) j (torusProj z.2))
      (Icc s T ×ˢ univ)) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      roughCurvedDifferenceLowerOrderGeneral S S.bracket (Bs z.1) (U z.1) (u z.1) (torusProj z.2))
      (Icc s T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      roughCurvedDifferenceForcingGeneral S S.bracket (Bs z.1) (U z.1) (u z.1) (torusProj z.2))
      (Icc s T ×ˢ univ) := by
  let act := oneFormAct S.bracket
  have hUj (j : Fin 2) : ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin 2 → ℝ) => U z.1 (torusProj z.2) j) (Icc s T ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hU
  have hD (i j : Fin 2) := contDiffOn_covD_torusLift S.bracket hs (m := (⊤ : ℕ∞)) hBs
    (u := fun r y => U r y j) (by simpa only [ENat.coe_top_add_one] using hUj j) i
  have hDiv : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      backgroundCovDivergence S (Bs z.1) (U z.1) (torusProj z.2)) (Icc s T ×ˢ univ) :=
    ContDiffOn.sum fun j _ => hD j j
  have hCurl : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      covariantCurl S (Bs z.1) (U z.1) (torusProj z.2) +
        S.bracket (U z.1 (torusProj z.2) 0) (U z.1 (torusProj z.2) 1)) (Icc s T ×ˢ univ) :=
    ((hD 0 1).sub (hD 1 0)).add
      ((S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn (hUj 0)).clm_apply (hUj 1))
  have hOp (j : Fin 2) := act.toContinuousBilinearMap.contDiff.comp_contDiffOn (hUj j)
  have hFlux (j : Fin 2) :
      ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
        roughCurvedDifferenceFluxGeneral S.bracket (U z.1) (u z.1) j (torusProj z.2))
        (Icc s T ×ˢ univ) :=
    ((hOp j).clm_apply hu).const_smul (2 : ℝ)
  have hQ := ContDiffOn.sum (s := Finset.univ) fun j _ =>
    (hOp j).clm_apply ((hOp j).clm_apply hu)
  have hLo : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      roughCurvedDifferenceLowerOrderGeneral S S.bracket (Bs z.1) (U z.1) (u z.1) (torusProj z.2))
      (Icc s T ×ˢ univ) :=
    ((((act.toContinuousBilinearMap.contDiff.comp_contDiffOn hDiv).clm_apply hu).const_smul
      (2 : ℝ)).neg.add hQ).add ((shiftedCurved_rot_smooth S hCurl hu).const_smul (2 : ℝ))
  have hFluxDiv (j : Fin 2) := contDiffOn_covD_torusLift act hs (m := (⊤ : ℕ∞)) hBs
    (u := fun r => roughCurvedDifferenceFluxGeneral S.bracket (U r) (u r) j)
    (by simpa only [ENat.coe_top_add_one] using hFlux j) j
  exact ⟨hFlux, hLo, (ContDiffOn.sum fun j _ => hFluxDiv j).add hLo⟩

private theorem shiftedCurved_generator_continuous (S : YMHSetting n 𝔤 V) {s T : ℝ} (hs : s < T)
    {Bs : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → OneFormVal 𝔤}
    (hBs : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => Bs z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) :
    Continuous (fun z : Icc s T × Torus2 => covLapCurv S S.bracket (Bs z.1) (u z.1) z.2) := by
  let act := oneFormAct S.bracket
  have hD (j : Fin 2) := contDiffOn_covD_torusLift act hs (m := (⊤ : ℕ∞)) hBs
    (u := u) (by simpa only [ENat.coe_top_add_one] using hu) j
  have hDD (j : Fin 2) := contDiffOn_covD_torusLift act hs (m := (⊤ : ℕ∞)) hBs
    (u := fun t => covD act (Bs t) j (u t)) (by simpa only [ENat.coe_top_add_one] using hD j) j
  have hLap : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
      covLap act (Bs z.1) (u z.1) (torusProj z.2)) (Icc s T ×ˢ univ) :=
    ContDiffOn.sum fun j _ => hDD j
  have hF := contDiffOn_curvature_torusLift S hs (m := (⊤ : ℕ∞))
    (by simpa only [ENat.coe_top_add_one] using hBs) 0 1
  let P (t : ℝ) (x : Torus2) := covLap act (Bs t) (u t) x +
    (2 : ℝ) • rotBlock (S.bracket (curvature S (Bs t) x 0 1)) (u t x)
  refine (continuous_torusLift_slab (f := P)
    (hLap.add ((shiftedCurved_rot_smooth S hF hu).const_smul (2 : ℝ))).continuousOn).congr ?_
  intro z
  have hB₁ : ContDiff ℝ 1 (Bs z.1 ∘ torusProj) :=
    (contDiff_torusLift_slice hBs z.1.property).of_le (by simp)
  have hu₂ : ContDiff ℝ 2 (u z.1 ∘ torusProj) :=
    (contDiff_torusLift_slice hu z.1.property).of_le (by simp)
  change P z.1 z.2 = covLapCurv S S.bracket (Bs z.1) (u z.1) z.2
  dsimp only [P]
  rw [covLapCurv, ← covLap_oneFormAct_eq_covLapOneForm S.bracket hB₁ hu₂, curvAct_eq_rotBlock]

private theorem shiftedCurved_exists_continuousField {E : Type*} [NormedAddCommGroup E]
    {s T : ℝ} (hs : s ≤ T) {f : ℝ → Torus2 → E}
    (hf : Continuous (fun z : Icc s T × Torus2 => f z.1 z.2)) :
    ∃ F : ℝ → C(Torus2, E), Continuous F ∧ ∀ t ∈ Icc s T, ∀ x, F t x = f t x := by
  let c : C(Icc s T × Torus2, E) := ⟨_, hf⟩
  exact ⟨IccExtend hs c.curry, c.curry.continuous.Icc_extend', fun t ht x =>
    congrArg (fun u : C(Torus2, E) => u x) (IccExtend_of_mem hs c.curry ht)⟩

private theorem shiftedCurved_hasDerivAt_field {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s T : ℝ} {f D : ℝ → C(Torus2, E)}
    (hf : ContinuousOn f (Icc s T)) (hD : Continuous D)
    (h : ∀ t ∈ Ioo s T, ∀ x, HasDerivAt (fun r => f r x) (D t x) t)
    {t : ℝ} (ht : t ∈ Ioo s T) : HasDerivAt f (D t) t := by
  have hd := intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable s t)
    hD.aestronglyMeasurable.stronglyMeasurableAtFilter hD.continuousAt
  refine (hd.const_add (f s)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  ext x
  let ev : C(Torus2, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ x
  have hc := ev.continuous.comp_continuousOn (hf.mono (Icc_subset_Icc_right hr.2.le))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1.le hc
    (fun q hq => h q ⟨hq.1, hq.2.trans hr.2⟩ x)
    ((ev.continuous.comp hD).intervalIntegrable s r)
  change (∫ q in s..r, ev (D q)) = f r x - f s x at hi
  rw [ev.intervalIntegral_comp_comm (hD.intervalIntegrable s r)] at hi
  change f r x = f s x + ev (∫ q in s..r, D q)
  rw [hi]
  abel

private theorem shiftedCurved_duhamel (S : YMHSetting n 𝔤 V) {s T : ℝ} (hs : s ∈ Ioo 0 T)
    {Bs : ℝ → Torus2 → OneFormVal 𝔤} (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    {q : OperatorKernel (OneFormVal 𝔤)} (hq : IsCovHeatKernelCurv S S.bracket T Bs q)
    {ψ F : ℝ → Torus2 → OneFormVal 𝔤}
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => F z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (hψ : IsClassicalSolOn (fun t f x => covLapCurv S S.bracket (Bs t) f x + F t x)
      (Icc s T) ψ) (hzero : ψ s = 0) :
    ∀ t ∈ Ioc s T, ∀ x, ψ t x = ∫ r in s..t, ∫ y, q r y t x (F r y) := by
  let fieldComplete : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  obtain ⟨G, hGc, hG⟩ := shiftedCurved_exists_continuousField hs.2.le
    (continuous_torusLift_slab hF.continuousOn)
  obtain ⟨u, huc, hu⟩ := shiftedCurved_exists_continuousField hs.2.le
    (continuous_torusLift_slab hψ.1.continuousOn)
  let P := fun t => covLapCurv S S.bracket (Bs t) (ψ t)
  obtain ⟨Q, hQc, hQ⟩ := shiftedCurved_exists_continuousField hs.2.le (f := P)
    (shiftedCurved_generator_continuous S hs.2
      (hBs.1.mono (prod_mono_left (Icc_subset_Icc_left hs.1.le))) hψ.1)
  have heq (r : ℝ) (hr : r ∈ Ioo s T) (x : Torus2) :
      HasDerivAt (fun t => u t x) ((Q r + G r) x) r := by
    have hr' := Ioo_subset_Icc_self hr
    rw [ContinuousMap.add_apply, hQ r hr' x, hG r hr' x]
    have hd := hψ.2 r (by simpa only [interior_Icc] using hr) x
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    exact hu t (Ioo_subset_Icc_self ht) x
  intro t ht x
  have hSub : Icc s t ⊆ Icc s T := Icc_subset_Icc_right ht.2
  have hEq := covariantCurvature_variationOfConstants S S.bracket S.inner_bracket_left
    hs.1 ht.1 ht.2 hBs hq u G huc.continuousOn hGc.continuousOn
    (fun r hr => by
      have hr' := hSub (Ioo_subset_Icc_self hr)
      rw [show (u r : Torus2 → OneFormVal 𝔤) = ψ r from funext (hu r hr')]
      exact (contDiff_torusLift_slice hψ.1 hr').of_le (by simp))
    (fun r hr => by
      have hrT : r ∈ Ioo s T := ⟨hr.1, hr.2.trans_le ht.2⟩
      have hr' := Ioo_subset_Icc_self hrT
      refine ⟨Q r, shiftedCurved_hasDerivAt_field huc.continuousOn (hQc.add hGc) heq hrT,
        fun y => ?_⟩
      rw [hQ r hr' y, show (u r : Torus2 → OneFormVal 𝔤) = ψ r from funext (hu r hr')]) x
  have hu₀ (y : Torus2) : u s y = 0 := by
    rw [hu s ⟨le_rfl, hs.2.le⟩, hzero, Pi.zero_apply]
  rw [hu t ⟨ht.1.le, ht.2⟩ x] at hEq
  simp only [hu₀, map_zero, integral_zero, zero_add] at hEq
  refine hEq.trans (intervalIntegral.integral_congr_Ioo_of_le ht.1.le fun r hr => ?_)
  exact integral_congr_ae (Eventually.of_forall fun y =>
    congrArg (q r y t x) (hG r (hSub (Ioo_subset_Icc_self hr)) y))

private theorem shiftedCurved_continuousOn_uncurry {E : Type*} [TopologicalSpace E]
    {I : Set ℝ} {f : ℝ → Torus2 → E} (hf : Continuous (fun z : I × Torus2 => f z.1 z.2)) :
    ContinuousOn (Function.uncurry f) (I ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let J := ↑(I ×ˢ (univ : Set Torus2))
  have ht : Continuous (fun z : J => (⟨z.1.1, z.2.1⟩ : I)) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hx : Continuous (fun z : J => z.1.2) := continuous_snd.comp continuous_subtype_val
  exact hf.comp (ht.prodMk hx)

private theorem shiftedCurved_row_data (S : YMHSetting n 𝔤 V)
    {κ C₀ s T K C : ℝ} (hs : s ∈ Ioo 0 T) {Bs B U L v w : ℝ → Torus2 → OneFormVal 𝔤}
    {u₀ : TestDual (OneFormVal 𝔤)} {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hA : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀)
    (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    (hv : IsClassicalSolOn (fun t => covLapCurv S S.bracket (Bs t)) (Icc s T) v)
    (hw : IsClassicalSolOn (fun t => covLapCurv S S.bracket (B t)) (Icc s T) w)
    (hPair : ∀ x, w s x = adjointOneFormOperator S (g s x) (v s x)) :
    let τ := T - s
    let pull := fun t x => adjointOneFormOperator S (g t x)⁻¹ (w t x)
    let ψ := pull - v
    let flux (i : Fin 2) (r : ℝ) :=
      roughCurvedDifferenceFluxGeneral S.bracket (U (s + r)) (pull (s + r)) i
    let lower (r : ℝ) :=
      roughCurvedDifferenceLowerOrderGeneral S S.bracket (Bs (s + r)) (U (s + r)) (pull (s + r))
    let F (t : ℝ) := roughCurvedDifferenceForcingGeneral S S.bracket (Bs t) (U t) (pull t)
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => ψ z.1 (torusProj z.2)) (Icc s T ×ˢ univ) ∧
    ψ s = 0 ∧
    ∃ q : OperatorKernel (OneFormVal 𝔤),
      IsCovHeatKernelCurv S S.bracket τ (fun r => Bs (s + r)) q ∧
      (∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => flux i z.1 (torusProj z.2))
        (Ioc 0 τ ×ˢ univ)) ∧
      ContinuousOn (Function.uncurry lower) (Ioc 0 τ ×ˢ univ) ∧
      ∀ r ∈ Ioc 0 τ, ∀ x, ψ (s + r) x = ∫ l in 0..r, ∫ y, q l y r x (F (s + l) y) := by
  intro τ pull ψ flux lower F
  have hzero : ψ s = 0 := by
    funext x
    change adjointOneFormOperator S (g s x)⁻¹ (w s x) - v s x = 0
    rw [hPair x, sub_eq_zero]
    apply PiLp.ext
    intro i
    simp only [adjointOneFormOperator_apply, ← S.matrixAdjointOperator_mul, inv_mul_cancel]
    apply S.ι_injective
    rw [S.iota_matrixAdjointOperator, inv_one]
    change S.matrixOf 1 * S.ι (v s x i) * S.matrixOf 1 = _
    rw [S.matrixOf_one, one_mul, mul_one]
  obtain ⟨hPull, hClass⟩ := shiftedCurved_classical S hs.1 hA hBs hv hw
  change IsClassicalSolOn (fun t f x => covLapCurv S S.bracket (Bs t) f x + F t x)
    (Icc s T) ψ at hClass
  have hslab : Icc s T ⊆ Ioc 0 T := fun _ hr => ⟨hs.1.trans_le hr.1, hr.2⟩
  have hUs := hA.2.2.2.2.2.2.1.mono (prod_mono_left hslab)
  obtain ⟨hFlux, hLower, hF⟩ := shiftedCurved_force_smooth S hs.2 (u := pull)
    (hBs.1.mono (prod_mono_left (Icc_subset_Icc_left hs.1.le))) hUs hPull
  obtain ⟨q, hq⟩ := (exists_isCovHeatKernelCurv_and_unique_on_of_smooth_skewAction
    S S.bracket S.inner_bracket_left (hBs.1.mono (prod_mono_left Ioc_subset_Icc_self))).1
  have hDuhamel := shiftedCurved_duhamel S hs hBs hq hF hClass hzero
  let shift (z : ℝ × (Fin 2 → ℝ)) := (s + z.1, z.2)
  have hShift : ContDiff ℝ ∞ shift := (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have hmaps : MapsTo shift (Ioc 0 τ ×ˢ univ) (Icc s T ×ˢ univ) := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
  refine ⟨hClass.1, hzero, fun l y r x => q (s + l) y (s + r) x,
    IsCovHeatKernelCurv.comp_const_add S S.bracket hs.1.le hq,
    fun i => (hFlux i).comp hShift.contDiffOn hmaps, ?_, ?_⟩
  · exact shiftedCurved_continuousOn_uncurry (f := lower)
      (continuous_torusLift_slab (f := lower) (hLower.comp hShift.contDiffOn hmaps).continuousOn)
  · intro r hr x
    let row (l : ℝ) := ∫ y, q l y (s + r) x (F l y)
    change ψ (s + r) x = ∫ l in 0..r, row (s + l)
    rw [intervalIntegral.integral_comp_add_left, add_zero]
    exact hDuhamel (s + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩ x

private theorem shiftedCurved_slabNorm_ne_top {E : Type*} [NormedAddCommGroup E]
    {s T : ℝ} {f : ℝ → Torus2 → E} (p : ℝ≥0∞)
    (hf : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2)) (Icc s T ×ˢ univ)) :
    (⨆ t ∈ Icc s T, eLpNorm (f t) p volume) ≠ ⊤ := by
  obtain ⟨M, _, hM⟩ := exists_bound_torusLift_slab hf
  let μp := (volume (univ : Set Torus2)) ^ p.toReal⁻¹
  have hμp : μp ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  refine ne_top_of_le_ne_top (b := μp * ENNReal.ofReal M)
    (ENNReal.mul_ne_top hμp ENNReal.ofReal_ne_top) ?_
  refine iSup₂_le fun t ht => eLpNorm_le_of_ae_bound ?_ (Eventually.of_forall (hM t ht))
  exact ((continuous_torusLift_slab hf).comp
    ((continuous_const (y := (⟨t, ht⟩ : Icc s T))).prodMk continuous_id)).aestronglyMeasurable

private theorem shiftedCurved_absorb {X Y A : ℝ≥0∞} (hX : X ≠ ⊤) (hY : Y ≠ ⊤)
    (hA : A ≤ ENNReal.ofReal (1 / 2)) (h : X ≤ A * (X + Y)) : X ≤ 2 * A * Y := by
  have hAfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA
  have hx := ENNReal.toReal_mono (ENNReal.mul_ne_top hAfin (ENNReal.add_ne_top.2 ⟨hX, hY⟩)) h
  have ha := ENNReal.toReal_mono ENNReal.ofReal_ne_top hA
  rw [ENNReal.toReal_mul, ENNReal.toReal_add hX hY] at hx
  rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ha
  apply (ENNReal.toReal_le_toReal hX
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hAfin) hY)).mp
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  have hs := mul_le_mul_of_nonneg_right ha (ENNReal.toReal_nonneg (a := X))
  nlinarith only [hx, hs]

private theorem shiftedCurved_slab_absorb {𝔤 : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    {s T : ℝ} {p A : ℝ≥0∞} (hp : 1 ≤ p) (hA : A ≤ ENNReal.ofReal (1 / 2))
    {u v : ℝ → Torus2 → OneFormVal 𝔤}
    (hψ : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => (u - v) z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (hv : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => v z.1 (torusProj z.2)) (Icc s T ×ˢ univ))
    (hzero : (u - v) s = 0)
    (hStep : ∀ t ∈ Ioc s T, ∀ {M : ℝ}, 0 ≤ M →
      (∀ r ∈ Ioo s t, eLpNorm (u r) p volume ≤ ENNReal.ofReal M) →
      eLpNorm ((u - v) t) p volume ≤ A * ENNReal.ofReal M) :
    let N := fun f : ℝ → Torus2 → OneFormVal 𝔤 => ⨆ t ∈ Icc s T, eLpNorm (f t) p volume
    N (u - v) ≤ 2 * A * N v := by
  intro N
  let ψ := u - v
  have hDiffFin : N ψ ≠ ⊤ := shiftedCurved_slabNorm_ne_top p hψ
  have hVFin : N v ≠ ⊤ := shiftedCurved_slabNorm_ne_top p hv
  let M := (N ψ + N v).toReal
  have hM : ENNReal.ofReal M = N ψ + N v :=
    ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨hDiffFin, hVFin⟩)
  apply shiftedCurved_absorb hDiffFin hVFin hA
  rw [← hM]
  refine iSup₂_le fun t ht => ?_
  rcases ht.1.eq_or_lt with rfl | hst
  · change eLpNorm ((u - v) s) p volume ≤ _
    rw [hzero, eLpNorm_zero]
    exact bot_le
  apply hStep t ⟨hst, ht.2⟩ ENNReal.toReal_nonneg
  intro r hr
  have hr' : r ∈ Icc s T := ⟨hr.1.le, hr.2.le.trans ht.2⟩
  rw [hM, show u r = ψ r + v r by funext x; exact (sub_add_cancel _ _).symm]
  exact (eLpNorm_add_le hp).trans (add_le_add
    (le_iSup_of_le r (le_iSup_of_le hr' le_rfl))
    (le_iSup_of_le r (le_iSup_of_le hr' le_rfl)))

/-- Internal (L6343–6365 used at L13119–13128). The curved Ad comparison of
`le:B-YMHFsmooth-heat-comparison` from a positive start time `s`, on the original admissible
witness: a classical solution `v` on `[s, T]` for the smooth background and a classical solution
`w` for the rough background with gauge-paired data at time `s`. -/
theorem eventually_exists_roughCurvedSameGaugeComparison_on_positive_slab (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ : ℝ}, 0 < κ → κ < 1 / 2 → ∀ {C : ℝ}, 0 ≤ C →
    ∃ c₀ ∈ Ioc (0 : ℝ) 1, ∃ D : ℝ, 0 < D ∧
      ∀ {T : ℝ}, T ∈ Ioc (0 : ℝ) 1 →
      ∀ {Bs : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) Bs →
      ∀ {K : ℝ}, 1 ≤ K →
      gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K) ≤ ENNReal.ofReal c₀ →
      ∀ {u₀ : TestDual (OneFormVal 𝔤)},
      covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal K →
      ∀ {B U L : ℝ → Torus2 → OneFormVal 𝔤} {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G},
      RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀ →
      ∀ s ∈ Ioo (0 : ℝ) T, ∀ p : ℝ≥0∞, 1 ≤ p →
      ∀ {v w : ℝ → Torus2 → OneFormVal 𝔤},
      IsClassicalSolOn (fun t => covLapCurv S S.bracket (Bs t)) (Icc s T) v →
      IsClassicalSolOn (fun t => covLapCurv S S.bracket (B t)) (Icc s T) w →
      (∀ x, w s x = adjointOneFormOperator S (g s x) (v s x)) →
      let N := fun f : ℝ → Torus2 → OneFormVal 𝔤 => ⨆ t ∈ Icc s T, eLpNorm (f t) p volume
      let pull := fun t x => adjointOneFormOperator S (g t x)⁻¹ (w t x)
      N (pull - v) ≤ ENNReal.ofReal D * gronwallPertLoss S C₀ T Bs 1 *
        ENNReal.ofReal ((T - s) ^ ((1 - κ) / 2) * K) * N v := by
  let R := S.withRepresentation (adjointRepresentation S) (continuous_adjointRepresentation S)
    (adjointRepresentationDeriv S) (adjointRepresentation_exp S)
  filter_upwards [eventually_ge_atTop (0 : ℝ), sameGauge_curvedDuhamelLp_general_of_duhamel R]
    with C₀ hC₀ hEstimate
  intro κ hκ hκ' C hC
  obtain ⟨D, hD, hEstimate⟩ := hEstimate hκ' hC
  let c₀ := (2 * (1 + D))⁻¹
  have hc₀ : 0 < c₀ := inv_pos.mpr (by positivity)
  have hc₁ : c₀ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨c₀, ⟨hc₀, hc₁⟩, 2 * D, by positivity, ?_⟩
  intro T hT Bs hBs K hK hSmall u₀ hDatum B U L g g₀ hWitness s hs p hp v w hv hw hPair N pull
  let τ := T - s
  let a := (1 - κ) / 2
  let Z (r : ℝ) := ENNReal.ofReal (r ^ a * K)
  let loss (k : ℕ) := gronwallPertLoss S C₀ T Bs k
  let A := ENNReal.ofReal D * loss 1 * Z τ
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hτ : 0 < τ := sub_pos.mpr hs.2
  have hτT : τ ≤ T := sub_le_self _ hs.1.le
  have hZ {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) : Z r ≤ Z t :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr hrt ha) hK₀)
  have hSmall₁ : loss 2 * Z T ≤ 1 := hSmall.trans (ENNReal.ofReal_le_one.mpr hc₁)
  have hKSmall (r : ℝ) (hr : r ∈ Ioc 0 τ) : K * r ^ a ≤ 1 := by
    rw [mul_comm]
    apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
    rw [ENNReal.ofReal_one]
    have hLoss : 1 ≤ loss 2 := (one_le_gronwallFactor hC₀ _ _ _).trans
      (gronwallFactor_le_gronwallPertLoss S C₀ T Bs 2)
    exact (hZ hr.1.le (hr.2.trans hτT)).trans
      ((le_mul_of_one_le_left' hLoss).trans hSmall₁)
  have hA : A ≤ ENNReal.ofReal (1 / 2) := by
    calc
      A ≤ ENNReal.ofReal D * (loss 2 * Z T) := by
        dsimp only [A]
        rw [mul_assoc]
        exact mul_le_mul' le_rfl (mul_le_mul'
          (gronwallPertLoss_mono_k S C₀ T Bs (by decide)) (hZ hτ.le hτT))
      _ ≤ ENNReal.ofReal D * ENNReal.ofReal c₀ := mul_le_mul' le_rfl hSmall
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hD.le]
        apply ENNReal.ofReal_le_ofReal
        dsimp only [c₀]
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < 2 * (1 + D))]
        linarith
  have hU := shiftedCurved_perturbation_le S hκ hκ' hT hK₀ hC hBs hWitness hDatum hSmall₁
  have hUshift (r : ℝ) (hr : r ∈ Ioc 0 τ) (x : Torus2) :
      ‖U (s + r) x‖ ≤ (1 + C) * K * r ^ (-(κ / 2)) ∧
      ∀ i j : Fin 2, ‖covD S.bracket (Bs (s + r)) i (fun y => U (s + r) y j) x‖ ≤
        (1 + C) * K * r ^ (-((1 + κ) / 2)) := by
    have hr' : s + r ∈ Ioc 0 T := ⟨by linarith [hs.1, hr.1], by linarith [hr.2]⟩
    have hPow {e : ℝ} (he : e ≤ 0) : (s + r) ^ e ≤ r ^ e :=
      Real.rpow_le_rpow_of_nonpos hr.1 (le_add_of_nonneg_left hs.1.le) he
    obtain ⟨hVal, hGrad⟩ := hU (s + r) hr' x
    exact ⟨hVal.trans (mul_le_mul_of_nonneg_left (hPow (by linarith)) (by positivity)),
      fun i j => (hGrad i j).trans
        (mul_le_mul_of_nonneg_left (hPow (by linarith)) (by positivity))⟩
  obtain ⟨hψ, hzero, q, hq, hFlux, hLower, hRep⟩ :=
    shiftedCurved_row_data S hs hWitness hBs hv hw hPair
  have hBsShift : IsYMFlowOn R (Icc 0 τ) (fun r => Bs (s + r)) :=
    (hBs.comp_const_add s).mono fun _ hr => ⟨by linarith [hs.1, hr.1], by linarith [hr.2]⟩
  let ψ := pull - v
  have hSlice (t : ℝ) (ht : t ∈ Ioc s T) {M : ℝ} (hM : 0 ≤ M)
      (hBound : ∀ l ∈ Ioo s t, eLpNorm (pull l) p volume ≤ ENNReal.ofReal M) :
      eLpNorm (ψ t) p volume ≤ A * ENNReal.ofReal M := by
    let r := t - s
    have hr : r ∈ Ioc 0 τ := ⟨sub_pos.mpr ht.1, sub_le_sub_right ht.2 s⟩
    have hsr : s + r = t := by dsimp only [r]; ring
    have hRow := hEstimate (U := fun l => U (s + l)) (u := fun l => pull (s + l))
      (ψ := fun l => ψ (s + l)) hK₀ (hτT.trans hT.2) hBsShift hq hKSmall hUshift
      hFlux hLower hRep r hr (γ := 0) ⟨le_rfl, by norm_num⟩ hp hM (fun l hl => by
        simpa only [zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul] using
          hBound (s + l) ⟨by linarith [hl.1], by linarith only [hl.2, hsr]⟩)
    have hLoss : gronwallPertLoss R C₀ τ (fun l => Bs (s + l)) 1 =
        gronwallPertLoss S C₀ τ (fun l => Bs (s + l)) 1 :=
      gronwallPertLoss_withRepresentation S (adjointRepresentation S)
        (continuous_adjointRepresentation S) (adjointRepresentationDeriv S)
        (adjointRepresentation_exp S) C₀ τ _ 1
    refine (by
      simpa only [zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul, hsr, hLoss] using hRow :
      eLpNorm (ψ t) p volume ≤ ENNReal.ofReal D *
        gronwallPertLoss S C₀ τ (fun l => Bs (s + l)) 1 * Z r * ENNReal.ofReal M).trans ?_
    exact mul_le_mul' (mul_le_mul'
      (mul_le_mul' le_rfl (gronwallPertLoss_restart_le S hC₀ hs.1.le hτ (by dsimp [τ]; linarith)
        Bs 1)) (hZ hr.1.le hr.2)) le_rfl
  have hAbsorbed : N ψ ≤ 2 * A * N v :=
    shiftedCurved_slab_absorb hp hA hψ.continuousOn hv.1.continuousOn hzero hSlice
  change N ψ ≤ ENNReal.ofReal (2 * D) * loss 1 * Z τ * N v
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  simpa only [A, mul_assoc] using hAbsorbed

end YangMillsGlobal.Proofs

end
