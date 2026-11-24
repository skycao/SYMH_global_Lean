module

public import YangMillsGlobal.Frozen.Initial.CovHolderNormCurv
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNormCurv
public import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
public import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
import YangMillsGlobal.Frozen.Heat.IsPropagationFrom
import YangMillsGlobal.Global.Admissibility
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.YMFlow.GlobalSmooth
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantComparison
import YangMillsGlobal.YMFlow.RoughBackgroundLinearJetBounds
import YangMillsGlobal.YMFlow.RoughBackgroundRemainderRunningHessian

/-! # Curvature heat jet estimates for the admissible restart horizon -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The full-window curvature heat Hessian factor is controlled by the order-two
curvature Gronwall loss used in the admissible horizon proof (TeX L13404–13411). -/
theorem curvatureHeatHessianFactor_le_gronwallPertLoss_toReal
    (S : YMHSetting n 𝔤 V) {T C₀ : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hT : 0 < T) (hB : IsYMFlowOn S (Icc 0 T) B)
    (hC₀ : 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀) :
    curvatureHeatHessianFactor S S.bracket B 0 T ≤
      (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2 *
        (gronwallPertLoss S C₀ T B 2).toReal := by
  have hfin := gronwallPertLoss_ne_top_of_isYMFlowOn (C₀ := C₀) S hT hB
  have hpoly := ofReal_weightedCurvatureGradientHessian01L1_le_curvNorm S hT hB
  have hexp := ofReal_exp_curvature01ActionL1_le_gronwallFactor S hT hB hC₀
  unfold gronwallPertLoss at hfin ⊢
  unfold curvatureHeatHessianFactor curvatureHessianWindowControl
  set c := ‖S.bracket.toContinuousBilinearMap‖
  set M := max 1 (2 * c)
  set a := curvature01ActionL1 S S.bracket B 0 T
  set g := weightedCurvatureGradient01L1 S S.bracket B 0 T
  set h := weightedCurvatureHessian01L1 S S.bracket B 0 T
  set Cn := curvNorm S B (fun t => curvature S (B t)) 0 T 2
  set Gr := gronwallFactor C₀ (fun t => curvature S (B t)) 0 T
  have hc : 0 ≤ 2 * c := by positivity
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : 2 * c ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hg0 : 0 ≤ g :=
    intervalIntegral.integral_nonneg hT.le fun r _ => mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg hc (Real.iSup_nonneg fun _ => norm_nonneg _))
  have hh0 : 0 ≤ h :=
    intervalIntegral.integral_nonneg hT.le fun r hr => mul_nonneg (sub_nonneg.2 hr.1)
      (mul_nonneg hc (Real.iSup_nonneg fun _ => norm_nonneg _))
  have hbase : ENNReal.ofReal (1 + g + h) ≤ ENNReal.ofReal M * (1 + Cn) := by
    calc
      ENNReal.ofReal (1 + g + h) = ENNReal.ofReal (1 + (g + h)) := by rw [add_assoc]
      _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (g + h) := ENNReal.ofReal_add_le
      _ ≤ ENNReal.ofReal M * 1 + ENNReal.ofReal M * Cn := by
        refine add_le_add ?_ ?_
        · simpa using ENNReal.ofReal_le_ofReal hM1
        · exact hpoly.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hM2) _)
      _ = ENNReal.ofReal M * (1 + Cn) := (mul_add _ _ _).symm
  have hsq : ENNReal.ofReal ((1 + g + h) ^ 2) ≤ ENNReal.ofReal (M ^ 2) * (1 + Cn) ^ 2 := by
    rw [ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_pow hM0, ← mul_pow]
    gcongr
  have hwindow : 1 + (g ^ 2 + h) ≤ (1 + g + h) ^ 2 := by
    nlinarith only [hg0, hh0, mul_nonneg hg0 hh0, sq_nonneg h]
  have hmain : ENNReal.ofReal (Real.exp (54 * a) * (1 + (g ^ 2 + h))) ≤
      ENNReal.ofReal (M ^ 2) * (Gr * (1 + Cn) ^ 2) :=
    calc
      _ ≤ ENNReal.ofReal (Real.exp (54 * a) * (1 + g + h) ^ 2) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hwindow (Real.exp_nonneg _))
      _ = ENNReal.ofReal (Real.exp (54 * a)) * ENNReal.ofReal ((1 + g + h) ^ 2) :=
        ENNReal.ofReal_mul (Real.exp_nonneg _)
      _ ≤ Gr * (ENNReal.ofReal (M ^ 2) * (1 + Cn) ^ 2) := mul_le_mul' hexp hsq
      _ = _ := by ring
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hmain
  rw [ENNReal.toReal_ofReal', ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hM0 2)] at hreal
  exact (le_max_left _ _).trans hreal

/-- The same-horizon order-two heat jet norm is controlled by one order-two
Gronwall loss times the first-order covariant Hölder norm (TeX L13404–13411). -/
theorem exists_covariantHeatJetOrderTwoNormCurv_le_gronwallPertLoss_mul_covHolderNormCurv :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {u₀ : TestDual (OneFormVal 𝔤)} {C₀ : ℝ}, 0 < κ → κ < 1 / 2 → 0 < T → T ≤ 1 →
      IsYMFlowOn S (Icc 0 T) B → u₀ ∈ negHolderSpace (-κ) →
      108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
      covariantHeatJetOrderTwoNormCurv S κ (-κ) T B u₀ ≤
        ENNReal.ofReal (C * (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2 *
          (gronwallPertLoss S C₀ T B 2).toReal *
          (covHolderNormCurv S S.bracket κ (-κ) T B u₀).toReal) := by
  obtain ⟨CH, hCH, hHess⟩ :=
    exists_weighted_covariantHessian_le_fullSlab_of_isCovHeatPropagationCurv
      (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨1 + 8 * CH, by linarith, ?_⟩
  intro S κ T B u₀ C₀ hκ hκ' hT hT₁ hB hu₀ hC₀
  obtain ⟨⟨v, hv⟩, huniq⟩ :=
    existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc S hκ hκ' hT hT₁ hB hu₀
  set N := covHolderNormOf (fun s i => covDOneForm S.bracket (B s) i) (-κ) T v
  have hCurv : covHolderNormCurv S S.bracket κ (-κ) T B u₀ = N := by
    unfold covHolderNormCurv
    refine le_antisymm (iInf_le_of_le v (iInf_le_of_le hv le_rfl)) ?_
    exact le_iInf fun w => le_iInf fun hw =>
      (covHolderNormOf_congr_Ioc _ (-κ) T (huniq v w hv hw)).le
  have hNfin : N ≠ ⊤ :=
    covHolderNormOf_covDOneForm_ne_top_of_isCovHeatPropagationCurv S hT hT₁ hB hv
  set M := max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)
  set L := (gronwallPertLoss S C₀ T B 2).toReal
  have hC₀nn : 0 ≤ C₀ :=
    (show (0 : ℝ) ≤ 108 * ‖S.bracket.toContinuousBilinearMap‖ by positivity).trans hC₀
  have hL1 : 1 ≤ L := by
    have h := (one_le_gronwallFactor hC₀nn (fun s => curvature S (B s)) 0 T).trans
      (gronwallFactor_le_gronwallPertLoss S C₀ T B 2)
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono (gronwallPertLoss_ne_top_of_isYMFlowOn S (C₀ := C₀) hT hB) h
  have hF : curvatureHeatHessianFactor S S.bracket B 0 T ≤ M ^ 2 * L :=
    curvatureHeatHessianFactor_le_gronwallPertLoss_toReal S hT hB hC₀
  have hN0 : 0 ≤ N.toReal := ENNReal.toReal_nonneg
  have hM1 : 1 ≤ M := le_max_left _ _
  have hML : 1 ≤ M ^ 2 * L :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) hL1
  have hML0 : 0 ≤ M ^ 2 * L := zero_le_one.trans hML
  have h2 : (2 : ℝ) ^ (κ / 2) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one _
  let R := CH * 2 * (M ^ 2 * L) * N.toReal
  have hR0 : 0 ≤ R := mul_nonneg (mul_nonneg (by linarith) hML0) hN0
  have hJet : ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ (1 + κ / 2) * ‖covariantHessianOneForm S.bracket (B t) (v t) x‖ ≤ R := by
    intro t ht x
    have hk : 0 ≤ CH * (2 : ℝ) ^ (κ / 2) :=
      mul_nonneg hCH.le (Real.rpow_nonneg (by norm_num) _)
    exact (hHess S hκ.le hT hT₁ hB hv t ht x).trans
      (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hF hk).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCH.le) hML0)) hN0)
  have hFirst : N.toReal ≤ (1 + 8 * CH) * M ^ 2 * L * N.toReal := by
    have hProd : 1 ≤ (1 + 8 * CH) * (M ^ 2 * L) :=
      one_le_mul_of_one_le_of_one_le (by linarith) hML
    calc
      N.toReal = 1 * N.toReal := (one_mul _).symm
      _ ≤ (1 + 8 * CH) * (M ^ 2 * L) * N.toReal := mul_le_mul_of_nonneg_right hProd hN0
      _ = _ := by ring
  have hSecond : 4 * R ≤ (1 + 8 * CH) * M ^ 2 * L * N.toReal := by
    calc
      4 * R = 8 * CH * (M ^ 2 * L * N.toReal) := by dsimp only [R]; ring
      _ ≤ (1 + 8 * CH) * (M ^ 2 * L * N.toReal) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hML0 hN0)
      _ = _ := by ring
  rw [covariantHeatJetOrderTwoNormCurv_eq_of_isCovHeatPropagationCurv
    S hκ hκ' hT hT₁ hB hu₀ hv, hCurv]
  unfold covariantHeatJetOrderTwoNormOf
  refine max_le ((ENNReal.ofReal_toReal hNfin).ge.trans (ENNReal.ofReal_le_ofReal hFirst)) ?_
  refine iSup₂_le fun t ht => ?_
  rw [neg_neg, show (κ + 2) / 2 = 1 + κ / 2 by ring]
  simp only [Fin.sum_univ_two, mul_add]
  have hComponent (i j : Fin 2) : ENNReal.ofReal (min (t ^ (1 + κ / 2)) 1) *
      (⨆ x, ‖covDOneForm S.bracket (B t) i
        (covDOneForm S.bracket (B t) j (v t)) x‖ₑ) ≤ ENNReal.ofReal R :=
    weighted_enorm_iSup_le ht.1 fun x =>
      (mul_le_mul_of_nonneg_left
        (norm_covDOneForm_covDOneForm_le_norm_covariantHessianOneForm S (B t) (v t) x i j)
        (Real.rpow_nonneg ht.1.le _)).trans (hJet t ht x)
  have hFour : ENNReal.ofReal R + ENNReal.ofReal R + (ENNReal.ofReal R + ENNReal.ofReal R) =
      ENNReal.ofReal (4 * R) := by
    rw [← ENNReal.ofReal_add hR0 hR0,
      ← ENNReal.ofReal_add (add_nonneg hR0 hR0) (add_nonneg hR0 hR0)]
    congr 1
    ring
  exact (add_le_add (add_le_add (hComponent 0 0) (hComponent 0 1))
    (add_le_add (hComponent 1 0) (hComponent 1 1))).trans
      (hFour.le.trans (ENNReal.ofReal_le_ofReal hSecond))

private theorem isPropagationFrom_of_horizon_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ → (Torus2 → E) → Torus2 → E} {κ T₁ T₂ : ℝ} {v₀ : TestDual E}
    {v : ℝ → Torus2 → E} (hT : T₁ ≤ T₂) (hv : IsPropagationFrom L κ T₂ v₀ v) :
    IsPropagationFrom L κ T₁ v₀ v := by
  have hIoc : Ioc (0 : ℝ) T₁ ⊆ Ioc 0 T₂ := Ioc_subset_Ioc_right hT
  have hIcc : Icc (0 : ℝ) T₁ ⊆ Icc 0 T₂ := Icc_subset_Icc_right hT
  obtain ⟨⟨hSmooth, hEq⟩, ⟨w, ⟨hSpace, hCont⟩, hw₀, hRep⟩, C, hBound⟩ := hv
  exact ⟨⟨hSmooth.mono (prod_mono hIoc Subset.rfl),
      fun r hr => hEq r (interior_mono hIoc hr)⟩,
    ⟨w, ⟨fun r hr => hSpace r (hIcc hr),
      fun r hr => (hCont r (hIcc hr)).mono_left (nhdsWithin_mono _ hIcc)⟩,
      hw₀, fun r hr => hRep r (hIoc hr)⟩,
    C, fun r hr => hBound r (hIoc hr)⟩

private theorem covHolderNormOf_le_of_horizon_le {E : Type*} [NormedAddCommGroup E]
    (D : ℝ → Fin 2 → (Torus2 → E) → Torus2 → E) (α : ℝ) {T₁ T₂ : ℝ}
    (hT : T₁ ≤ T₂) (v : ℝ → Torus2 → E) :
    covHolderNormOf D α T₁ v ≤ covHolderNormOf D α T₂ v := by
  unfold covHolderNormOf
  refine max_le_max ?_ ?_ <;> refine iSup₂_le fun r hr => ?_
  all_goals exact le_iSup_of_le r (le_iSup_of_le (Ioc_subset_Ioc_right hT hr) le_rfl)

/-- The curvature covariant Hölder norm decreases on restriction to a shorter
time horizon, using the same background and initial distribution. -/
theorem covHolderNormCurv_le_of_horizon_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {κ α T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (u₀ : TestDual (OneFormVal E)) :
    covHolderNormCurv S act κ α T₁ B u₀ ≤ covHolderNormCurv S act κ α T₂ B u₀ := by
  unfold covHolderNormCurv
  refine le_iInf fun v => le_iInf fun hv => ?_
  have hv₁ : IsCovHeatPropagationCurv S act κ T₁ B u₀ v :=
    isPropagationFrom_of_horizon_le hT hv
  refine le_trans ?_ (covHolderNormOf_le_of_horizon_le
    (fun s i => covDOneForm act (B s) i) α hT v)
  exact iInf_le_of_le v (iInf_le_of_le hv₁ le_rfl)

/-- The shorter-horizon jet still has one Gronwall loss on the short horizon
when the datum is controlled in the covariant norm on the longer smooth horizon. -/
theorem exists_covariantHeatJetOrderTwoNormCurv_le_gronwallPertLoss_of_horizon_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T₁ T₂ : ℝ}
      {B : ℝ → Torus2 → OneFormVal 𝔤} {u₀ : TestDual (OneFormVal 𝔤)} {C₀ : ℝ},
      0 < κ → κ < 1 / 2 → 0 < T₁ → T₁ ≤ T₂ → T₂ ≤ 1 →
      IsYMFlowOn S (Icc 0 T₂) B → u₀ ∈ negHolderSpace (-κ) →
      108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
      covariantHeatJetOrderTwoNormCurv S κ (-κ) T₁ B u₀ ≤
        ENNReal.ofReal (C * (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2 *
          (gronwallPertLoss S C₀ T₁ B 2).toReal *
          (covHolderNormCurv S S.bracket κ (-κ) T₂ B u₀).toReal) := by
  obtain ⟨C, hC, hJet⟩ :=
    exists_covariantHeatJetOrderTwoNormCurv_le_gronwallPertLoss_mul_covHolderNormCurv
      (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S κ T₁ T₂ B u₀ C₀ hκ hκ' hT₁ hT hT₂ hB hu₀ hC₀
  have hSubset : Icc (0 : ℝ) T₁ ⊆ Icc 0 T₂ := Icc_subset_Icc_right hT
  have hShort : IsYMFlowOn S (Icc 0 T₁) B :=
    ⟨hB.1.mono (prod_mono hSubset Subset.rfl), fun r hr => hB.2 r (interior_mono hSubset hr)⟩
  have hT₂pos : 0 < T₂ := hT₁.trans_le hT
  obtain ⟨v, hv⟩ := (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc
    S hκ hκ' hT₂pos hT₂ hB hu₀).1
  have hBound : covHolderNormCurv S S.bracket κ (-κ) T₂ B u₀ ≤
      covHolderNormOf (fun s i => covDOneForm S.bracket (B s) i) (-κ) T₂ v := by
    unfold covHolderNormCurv
    exact iInf_le_of_le v (iInf_le_of_le hv le_rfl)
  have hFin : covHolderNormCurv S S.bracket κ (-κ) T₂ B u₀ ≠ ⊤ :=
    ne_top_of_le_ne_top (covHolderNormOf_covDOneForm_ne_top_of_isCovHeatPropagationCurv
      S hT₂pos hT₂ hB hv) hBound
  have hNorm := ENNReal.toReal_mono hFin (covHolderNormCurv_le_of_horizon_le
    S S.bracket (κ := κ) (α := -κ) hT B u₀)
  refine (hJet S hκ hκ' hT₁ (hT.trans hT₂) hShort hu₀ hC₀).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hNorm ?_))
  exact mul_nonneg (mul_nonneg hC.le (sq_nonneg _)) ENNReal.toReal_nonneg

private theorem isCovHeatPropagationCurv_of_eqOn_Ioc {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {κ T : ℝ}
    {B B' : ℝ → Torus2 → OneFormVal 𝔤} (hBB' : EqOn B B' (Ioc 0 T))
    {u₀ : TestDual (OneFormVal E)} {u : ℝ → Torus2 → OneFormVal E}
    (hu : IsCovHeatPropagationCurv S act κ T B u₀ u) :
    IsCovHeatPropagationCurv S act κ T B' u₀ u := by
  obtain ⟨⟨hSmooth, hEq⟩, hRest⟩ := hu
  refine ⟨⟨hSmooth, fun t ht x => ?_⟩, hRest⟩
  have h : HasDerivAt (fun r => u r x) (covLapCurv S act (B t) (u t) x) t := hEq t ht x
  rw [hBB' (interior_subset ht)] at h
  exact h

private theorem covHolderNormOf_covDOneForm_of_eqOn_Ioc {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (α : ℝ) {T : ℝ}
    {B B' : ℝ → Torus2 → OneFormVal 𝔤} (hBB' : EqOn B B' (Ioc 0 T))
    (u : ℝ → Torus2 → OneFormVal E) :
    covHolderNormOf (fun s i => covDOneForm act (B s) i) α T u =
      covHolderNormOf (fun s i => covDOneForm act (B' s) i) α T u := by
  unfold covHolderNormOf
  congr 1
  refine iSup_congr fun s => iSup_congr fun hs => ?_
  simp only [hBB' hs]

/-- The curvature covariant Hölder norm depends only on the background on `(0, T]`. -/
theorem covHolderNormCurv_congr_of_eqOn_Ioc {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {κ α T : ℝ}
    {B B' : ℝ → Torus2 → OneFormVal 𝔤} (hBB' : EqOn B B' (Ioc 0 T))
    (u₀ : TestDual (OneFormVal E)) :
    covHolderNormCurv S act κ α T B u₀ = covHolderNormCurv S act κ α T B' u₀ := by
  have hmono (B₁ B₂ : ℝ → Torus2 → OneFormVal 𝔤) (h : EqOn B₁ B₂ (Ioc 0 T)) :
      covHolderNormCurv S act κ α T B₂ u₀ ≤ covHolderNormCurv S act κ α T B₁ u₀ := by
    unfold covHolderNormCurv
    refine le_iInf fun u => le_iInf fun hu => ?_
    rw [covHolderNormOf_covDOneForm_of_eqOn_Ioc act α h u]
    exact iInf_le_of_le u
      (iInf_le_of_le (isCovHeatPropagationCurv_of_eqOn_Ioc S act h hu) le_rfl)
  exact le_antisymm (hmono B' B hBB'.symm) (hmono B B' hBB')

/-- The global curvature covariant Hölder norm is its value at the unique smooth
Yang–Mills flow on the horizon `(T^{(1)} ∧ T^{(2)})(A, 0)`. -/
theorem globalCovHolderNormCurv_eq_covHolderNormCurv_of_isSmoothYMFlowFrom {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {κ α ε₀ δ r γ₀ : ℝ}
    {A : Torus2 → OneFormVal 𝔤} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsSmoothYMFlowFrom S A B) (u₀ : TestDual (OneFormVal E)) :
    globalCovHolderNormCurv S act κ α ε₀ δ r γ₀ A u₀ =
      covHolderNormCurv S act κ α
        (min (timeScale1 S ε₀ δ r γ₀ A 0) (timeScale2 S ε₀ A)).toReal B u₀ := by
  unfold globalCovHolderNormCurv
  refine le_antisymm (iInf_le_of_le B (iInf_le_of_le hB le_rfl)) ?_
  refine le_iInf fun B' => le_iInf fun hB' => ?_
  exact (covHolderNormCurv_congr_of_eqOn_Ioc S act
    (fun t ht => isSmoothYMFlowFrom_unique_on_Ici S B B' hB hB' t (mem_Ici.2 ht.1.le)) u₀).le

/-- The short-horizon heat jet bound in the global covariant norm uses a single
order-two Gronwall loss on the short horizon (TeX L13404–13411). -/
theorem exists_covariantHeatJetOrderTwoNormCurv_le_gronwallPertLoss_mul_globalCovHolderNormCurv :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ ε₀ δ r γ₀ T : ℝ}
      {A : Torus2 → OneFormVal 𝔤} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {u₀ : TestDual (OneFormVal 𝔤)} {C₀ : ℝ},
      0 < κ → κ < 1 / 2 → ε₀ ≤ 1 → 0 < T →
      T ≤ (min (timeScale1 S ε₀ δ r γ₀ A 0) (timeScale2 S ε₀ A)).toReal →
      IsSmoothYMFlowFrom S A B → u₀ ∈ negHolderSpace (-κ) →
      108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
      covariantHeatJetOrderTwoNormCurv S κ (-κ) T B u₀ ≤
        ENNReal.ofReal (C * (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2 *
          (gronwallPertLoss S C₀ T B 2).toReal *
          (globalCovHolderNormCurv S S.bracket κ (-κ) ε₀ δ r γ₀ A u₀).toReal) := by
  obtain ⟨C, hC, hJet⟩ :=
    exists_covariantHeatJetOrderTwoNormCurv_le_gronwallPertLoss_of_horizon_le
      (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S κ ε₀ δ r γ₀ T A B u₀ C₀ hκ hκ' hε₀ hT hTH hB hu₀ hC₀
  let H := (min (timeScale1 S ε₀ δ r γ₀ A 0) (timeScale2 S ε₀ A)).toReal
  have hH : H ≤ 1 := by
    have hUpper : H ≤ (ENNReal.ofReal ε₀).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((min_le_left _ _).trans (AdmissibleRestart.timeScale1_le_ofReal_eps S ε₀ δ r γ₀ A 0))
    rw [ENNReal.toReal_ofReal'] at hUpper
    exact hUpper.trans (max_le hε₀ zero_le_one)
  have hBH : IsYMFlowOn S (Icc 0 H) B :=
    ⟨hB.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun t ht => hB.1.2 t (interior_mono Icc_subset_Ici_self ht)⟩
  rw [globalCovHolderNormCurv_eq_covHolderNormCurv_of_isSmoothYMFlowFrom S S.bracket hB]
  exact hJet S hκ hκ' hT hTH hH hBH hu₀ hC₀

/-- Adding a Higgs field only lowers `T^{(1)}`: the Higgs entry of the minimum is `⊤` at
`Φ = 0`, and the other entries do not depend on `Φ` (TeX L13404–13411). -/
theorem timeScale1_le_timeScale1_zero (S : YMHSetting n 𝔤 V) (ε₀ δ r γ₀ : ℝ)
    (A : Torus2 → OneFormVal 𝔤) (Φ : Torus2 → V) :
    timeScale1 S ε₀ δ r γ₀ A Φ ≤ timeScale1 S ε₀ δ r γ₀ A 0 := by
  unfold timeScale1
  refine min_le_min le_rfl (min_le_min ?_ le_rfl)
  have h0 : eLpNorm (0 : Torus2 → V) (ENNReal.ofReal r) volume = 0 := eLpNorm_zero
  rw [if_pos h0]
  exact le_top

/-- The real value of the restart horizon `T^{(L)}(A, Φ)` (TeX L13387) is at most
the real value of `(T^{(1)} ∧ T^{(2)})(A, 0)`. -/
theorem restartHorizon_toReal_le_timeScale_zero (S : YMHSetting n 𝔤 V)
    (ε₀ δ r γ₀ L : ℝ) (A : Torus2 → OneFormVal 𝔤) (Φ : Torus2 → V) :
    (min (min (timeScale1 S ε₀ δ r γ₀ A Φ) (timeScale2 S ε₀ A))
        (ENNReal.ofReal L⁻¹)).toReal ≤
      (min (timeScale1 S ε₀ δ r γ₀ A 0) (timeScale2 S ε₀ A)).toReal :=
  ENNReal.toReal_mono (AdmissibleRestart.min_timeScale_ne_top S ε₀ δ r γ₀ A 0)
    ((min_le_left _ _).trans
      (min_le_min (timeScale1_le_timeScale1_zero S ε₀ δ r γ₀ A Φ) le_rfl))

/-- The order-two heat jet on the admissible restart horizon `T^{(L)}` is controlled by one
Gronwall loss on `[0, T]` times the global covariant Hölder norm of `(A, 0)`. -/
theorem exists_covariantHeatJetOrderTwoNormCurv_le_gronwallPertLoss_mul_globalCovHolderNormCurv_of_restartHorizon :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ ε₀ δ r γ₀ L T : ℝ}
      {A : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {u₀ : TestDual (OneFormVal 𝔤)} {C₀ : ℝ},
      0 < κ → κ < 1 / 2 → ε₀ ≤ 1 → 0 < T →
      T ≤ (min (min (timeScale1 S ε₀ δ r γ₀ A Φ) (timeScale2 S ε₀ A))
        (ENNReal.ofReal L⁻¹)).toReal →
      IsSmoothYMFlowFrom S A B → u₀ ∈ negHolderSpace (-κ) →
      108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
      covariantHeatJetOrderTwoNormCurv S κ (-κ) T B u₀ ≤
        ENNReal.ofReal (C * (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2 *
          (gronwallPertLoss S C₀ T B 2).toReal *
          (globalCovHolderNormCurv S S.bracket κ (-κ) ε₀ δ r γ₀ A u₀).toReal) := by
  obtain ⟨C, hC, hJet⟩ :=
    exists_covariantHeatJetOrderTwoNormCurv_le_gronwallPertLoss_mul_globalCovHolderNormCurv
      (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S κ ε₀ δ r γ₀ L T A Φ B u₀ C₀ hκ hκ' hε₀ hT hTL hB hu₀ hC₀
  exact hJet S hκ hκ' hε₀ hT
    (hTL.trans (restartHorizon_toReal_le_timeScale_zero S ε₀ δ r γ₀ L A Φ)) hB hu₀ hC₀

end YangMillsGlobal

end
