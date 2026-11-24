module

public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow

import Mathlib.Tactic.Linarith
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.RoughStartCurvatureSup
import YangMillsGlobal.YMFlow.RoughBackgroundInitialClass
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-! # Continuation of the background for the ordinary lifetime estimates -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace YangMillsGlobal

private theorem IsFundamentalSolOn.congr_on_positiveSlab {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L L' : ℝ → (Torus2 → E) → Torus2 → E} {T : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hL : EqOn L L' (Ioc 0 T)) (hp : IsFundamentalSolOn L T p) :
    IsFundamentalSolOn L' T p := by
  refine ⟨hp.1, fun s hs φs hφs => ?_⟩
  obtain ⟨φ, hφ, hValue, hRep⟩ := hp.2 s hs φs hφs
  refine ⟨φ, ⟨hφ.1, fun t ht x => ?_⟩, hValue, hRep⟩
  have ht' := interior_subset ht
  have htPos : t ∈ Ioc (0 : ℝ) T := ⟨hs.1.trans_le ht'.1, ht'.2⟩
  simpa only [hL htPos] using hφ.2 t ht x

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Continue an initial-class background while preserving both heat kernels
on the original positive-time domain, as needed in the lifetime tail proof
at TeX L13484–13488. -/
theorem IsInitialClassFlow.exists_extend_with_kernel_agreement (S : YMHSetting n 𝔤 V)
    {κ T U : ℝ} (hκ : 0 < κ) {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsInitialClassFlow S κ T A₀ B) (hTU : T ≤ U) :
    ∃ B' : ℝ → Torus2 → OneFormVal 𝔤,
      IsInitialClassFlow S κ U A₀ B' ∧ EqOn B' B (Ioc 0 T) ∧
      (∀ {p p' : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) U B' p' →
        ∀ (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2), 0 < s → s < t → t ≤ T →
          p s y t x = p' s y t x) ∧
      (∀ {q q' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T B q → IsCovHeatKernelCurv S S.bracket U B' q' →
        ∀ (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2), 0 < s → s < t → t ≤ T →
          q s y t x = q' s y t x) := by
  obtain ⟨B', hB', hAgree⟩ := hB.exists_extend S hκ hTU
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  refine ⟨B', hB', hAgree, ?_, ?_⟩
  · intro p p' hp hp'
    have hpShort : IsCovHeatKernel act T B' p' := IsFundamentalSolOn.mono_horizon hTU hp'
    have hpAgree : IsCovHeatKernel act T B p' :=
      IsFundamentalSolOn.congr_on_positiveSlab
        (fun _ ht => congrArg (covLap act) (hAgree ht)) hpShort
    exact (existsUnique_isCovHeatKernel_of_liftedEvolution S hB.1.1 hB.1.2.1).2 p p' hp hpAgree
  · intro q q' hq hq'
    have hqShort := IsCovHeatKernelCurv.mono_horizon S S.bracket hTU hq'
    have hqAgree : IsCovHeatKernelCurv S S.bracket T B q' :=
      IsFundamentalSolOn.congr_on_positiveSlab
        (fun _ ht => congrArg (covLapCurv S S.bracket) (hAgree ht)) hqShort
    exact (existsUnique_isCovHeatKernelCurv_of_liftedEvolution S hB.1.1 hB.1.2.1).2 q q' hq hqAgree

private theorem setLIntegral_Ioc_adjacent_le_of_antitoneOn {T U : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ 2 * T) {f : ℝ → ℝ≥0∞}
    (hf : AntitoneOn f (Ioc 0 U)) :
    (∫⁻ t in Ioc T U, f t) ≤ ∫⁻ t in Ioc 0 T, f t := by
  have hTmem : T ∈ Ioc (0 : ℝ) U := ⟨hT, hTU⟩
  calc
    (∫⁻ t in Ioc T U, f t) ≤ ∫⁻ _ in Ioc T U, f T :=
      setLIntegral_mono' measurableSet_Ioc fun t ht =>
        hf hTmem ⟨hT.trans ht.1, ht.2⟩ ht.1.le
    _ = f T * ENNReal.ofReal (U - T) := by rw [setLIntegral_const, Real.volume_Ioc]
    _ ≤ f T * ENNReal.ofReal T :=
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
    _ = ∫⁻ _ in Ioc (0 : ℝ) T, f T := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioc fun t ht =>
      hf ⟨ht.1, ht.2.trans hTU⟩ hTmem ht.2

/-- On a continuation of length at most the original horizon, curvature
monotonicity bounds the new Gronwall factor by the square of the old one. -/
theorem gronwallFactor_le_sq_of_restart_continuation (S : YMHSetting n 𝔤 V)
    {T U C₀ : ℝ} (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ 2 * T) (hC₀ : 0 ≤ C₀)
    {B B' : ℝ → Torus2 → OneFormVal 𝔤} (hB' : IsYMFlowOn S (Ioc 0 U) B')
    (hAgree : EqOn B' B (Ioc 0 T)) :
    gronwallFactor C₀ (fun t => curvature S (B' t)) 0 U ≤
      gronwallFactor C₀ (fun t => curvature S (B t)) 0 T ^ 2 := by
  let F (t : ℝ) := curvature S (B t)
  let F' (t : ℝ) := curvature S (B' t)
  have hOld : twoFormL1LinfNorm F' 0 T = twoFormL1LinfNorm F 0 T := by
    rw [twoFormL1LinfNorm_eq_Ioc, twoFormL1LinfNorm_eq_Ioc]
    exact setLIntegral_congr_fun measurableSet_Ioc fun t ht => by simp only [F', F, hAgree ht]
  have hLate : twoFormL1LinfNorm F' T U ≤ twoFormL1LinfNorm F' 0 T := by
    rw [twoFormL1LinfNorm_eq_Ioc, twoFormL1LinfNorm_eq_Ioc]
    exact setLIntegral_Ioc_adjacent_le_of_antitoneOn hT hTU hU
      (Proofs.antitoneOn_iSup_twoFormNorm_curvature_of_isYMFlowOn S hB')
  have hOldGr : gronwallFactor C₀ F' 0 T = gronwallFactor C₀ F 0 T :=
    congrArg (ennrealExpMul C₀) hOld
  change gronwallFactor C₀ F' 0 U ≤ gronwallFactor C₀ F 0 T ^ 2
  rw [← gronwallFactor_mul_split C₀ F' hT.le hTU, ← hOldGr, pow_two]
  exact mul_le_mul' le_rfl (ennrealExpMul_mono_right hC₀ hLate)

end YangMillsGlobal

end
