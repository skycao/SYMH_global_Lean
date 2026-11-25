module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Initial.CovHolderNormCurv
public import YangMillsGlobal.Frozen.Initial.IsSmoothYMFlowFrom
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Section5.IsDeterministicBackground
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Section5.IsHiggsDataSplit

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Deterministic.RestartComparisonInputs
import YangMillsGlobal.Deterministic.RestartJetComparison
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatKernelCurv
import YangMillsGlobal.Frozen.Section5.DeterministicSystemExistence
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantComparison
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantSmoothing
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.RoughBackgroundHeatLpBounds
import YangMillsGlobal.YMFlow.RoughBackgroundRemainderRunningHessian
import YangMillsGlobal.YMFlow.RoughBackgroundRestartIdentification
import YangMillsGlobal.YMFlow.RoughBackgroundSameGaugeComparison
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Short curved heat comparison at a deterministic restart

The deterministic restart datum admits the rough construction on the shifted slab.
The same-gauge comparison controls the values, and midpoint smoothing bounds the
first covariant derivative (TeX L7180–7228).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology Matrix.Norms.Elementwise

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal. With full spatial support the essential supremum equals the spatial supremum. -/
private theorem restartShort_eLpNorm_top_eq {E : Type*} [NormedAddCommGroup E]
    {f : Torus2 → E} (hf : Continuous f) : eLpNorm f ⊤ volume = ⨆ x, ‖f x‖ₑ := by
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  refine le_antisymm ?_ ?_
  · exact eLpNormEssSup_le_of_ae_enorm_bound (f := f)
      (Eventually.of_forall fun x => le_iSup (fun y => ‖f y‖ₑ) x)
  have hClosed : IsClosed {x : Torus2 | ‖f x‖ₑ ≤ eLpNormEssSup f volume} :=
    isClosed_le hf.enorm continuous_const
  have hAE : {x : Torus2 | ‖f x‖ₑ ≤ eLpNormEssSup f volume} =ᵐ[(volume : Measure Torus2)]
      univ := (ae_le_eLpNormEssSup (f := f) (μ := volume)).mono fun _ hx =>
    propext (iff_true_intro hx)
  refine iSup_le fun x => ?_
  change x ∈ {x : Torus2 | ‖f x‖ₑ ≤ eLpNormEssSup f volume}
  rw [hClosed.ae_eq_univ_iff_eq.mp hAE]
  exact mem_univ _

/-- Internal. The zeroth mixed norm agrees with the corresponding pointwise bound. -/
private theorem restartShort_mixed_le_iff
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) {t₀ e : ℝ} (ht₀ : 0 < t₀)
    (f : ℝ → Torus2 → OneFormVal 𝔤)
    (hf : Continuous (fun z : Ioc (0 : ℝ) t₀ × Torus2 => f z.1 z.2))
    {M : ℝ≥0∞} :
    weightedDerivativeMixedNorm (oneFormAct S.bracket) B t₀ ⊤ ⊤ (fun s => s ^ e) f 0 ≤ M ↔
      ∀ s ∈ Ioc 0 t₀, ∀ x, ENNReal.ofReal (s ^ e) * ‖f s x‖ₑ ≤ M := by
  have hw : Continuous (fun z : Ioc (0 : ℝ) t₀ × Torus2 => (z.1 : ℝ) ^ e) := by
    apply (continuous_subtype_val.comp continuous_fst).rpow_const
    exact fun z => Or.inl z.1.property.1.ne'
  simp only [weightedDerivativeMixedNorm, covariantDerivativeWords, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  refine (roughHeatLp_weightedWordMixedNorm_le_iff (oneFormAct S.bracket) B ht₀
    (by simp : (1 : ℝ≥0∞) ≤ ⊤) [] (fun s => s ^ e) f (hw.smul hf)).trans ?_
  apply forall_congr' fun s => forall_congr' fun hs => ?_
  change eLpNorm (s ^ e • f s) ⊤ volume ≤ M ↔ _
  have hc : Continuous (f s) :=
    hf.comp ((continuous_const (y := (⟨s, hs⟩ : Ioc 0 t₀))).prodMk continuous_id)
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg (Real.rpow_nonneg hs.1.le _),
    restartShort_eLpNorm_top_eq hc, ENNReal.mul_iSup, iSup_le_iff]

/-- Internal. A same-gauge mixed-norm difference estimate gives a pointwise value bound. -/
private theorem restartShort_curved_value_le
    (S : YMHSetting n 𝔤 V) {κ t₀ : ℝ} (hκ : 0 ≤ κ) (ht₀ : t₀ ∈ Ioc (0 : ℝ) 1)
    {Bs B v w : ℝ → Torus2 → OneFormVal 𝔤} {g : ℝ → Torus2 → S.G}
    {v₀ w₀ : TestDual (OneFormVal 𝔤)} {E : ℝ≥0∞}
    (hv : IsCovHeatPropagationCurv S S.bracket κ t₀ Bs v₀ v)
    (hw : IsCovHeatPropagationCurv S S.bracket κ t₀ B w₀ w)
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
      (Ioc 0 t₀ ×ˢ univ))
    (hDiff :
      let N := fun f => weightedDerivativeMixedNorm (oneFormAct S.bracket) B t₀ ⊤ ⊤
        (fun s => s ^ (κ / 2)) f 0
      let pull := fun s x => adjointOneFormOperator S (g s x)⁻¹ (w s x)
      N (pull - v) ≤ E * N v) :
    ∀ s ∈ Ioc 0 t₀, ∀ x, ENNReal.ofReal (s ^ (κ / 2)) * ‖w s x‖ₑ ≤
      (1 + E) * covHolderNormOf (fun s i => covDOneForm S.bracket (Bs s) i) (-κ) t₀ v := by
  let pull := fun s x => adjointOneFormOperator S (g s x)⁻¹ (w s x)
  let N := fun f => weightedDerivativeMixedNorm (oneFormAct S.bracket) B t₀ ⊤ ⊤
    (fun s => s ^ (κ / 2)) f 0
  let M := covHolderNormOf (fun s i => covDOneForm S.bracket (Bs s) i) (-κ) t₀ v
  have hvc : Continuous (fun z : Ioc (0 : ℝ) t₀ × Torus2 => v z.1 z.2) :=
    continuous_torusLift_slab hv.1.1.continuousOn
  have hpc : Continuous (fun z : Ioc (0 : ℝ) t₀ × Torus2 => pull z.1 z.2) := by
    apply continuous_torusLift_slab
    have hgInv : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
        gaugeMatrix S ((g z.1)⁻¹) (torusProj z.2)) (Ioc 0 t₀ ×ˢ univ) := by
      simp only [S.gaugeMatrix_inv_eq_transpose]
      exact (Matrix.transposeLinearEquiv ℝ ℝ (m := Fin n) (n := Fin n)).toLinearMap
        |>.toContinuousLinearMap.contDiff.comp_contDiffOn hg
    exact (contDiffOn_adjointOneForm_lift S (g := fun t => (g t)⁻¹) hgInv hw.1.1).continuousOn
  have hV (s : ℝ) (hs : s ∈ Ioc 0 t₀) (x : Torus2) :
      ENNReal.ofReal (s ^ (κ / 2)) * ‖v s x‖ₑ ≤ M := by
    unfold M covHolderNormOf
    refine le_sup_of_le_left (le_iSup_of_le s (le_iSup_of_le hs ?_))
    rw [neg_neg, min_eq_left (Real.rpow_le_one hs.1.le (hs.2.trans ht₀.2) (by positivity))]
    exact mul_le_mul' le_rfl (le_iSup (fun y : Torus2 => ‖v s y‖ₑ) x)
  have hNv : N v ≤ M := (restartShort_mixed_le_iff S B ht₀.1 v hvc).2 hV
  have hd : N (pull - v) ≤ E * M := hDiff.trans (mul_le_mul' le_rfl hNv)
  have hD := (restartShort_mixed_le_iff S B ht₀.1 (pull - v) (hpc.sub hvc)).1 hd
  intro s hs x
  rw [← ofReal_norm, ← adjointOneFormOperator_norm_eq S (g s x)⁻¹ (w s x), ofReal_norm]
  change ENNReal.ofReal (s ^ (κ / 2)) * ‖pull s x‖ₑ ≤ (1 + E) * M
  calc
    _ ≤ ENNReal.ofReal (s ^ (κ / 2)) *
        (‖v s x‖ₑ + ‖(pull - v) s x‖ₑ) := by
      apply mul_le_mul' le_rfl
      change ‖pull s x‖ₑ ≤ ‖v s x‖ₑ + ‖pull s x - v s x‖ₑ
      simpa only [add_sub_cancel] using enorm_add_le (v s x) (pull s x - v s x)
    _ ≤ (1 + E) * M := by
      simpa only [mul_add, add_mul, one_mul] using add_le_add (hV s hs x) (hD s hs x)

/-- Internal. Midpoint smoothing upgrades any pointwise weighted value bound to the
full curved norm, using the first terminal derivative of the restart kernel. -/
private theorem restartShort_curved_normOf_le (S : YMHSetting n 𝔤 V) :
    ∃ D : ℝ, 0 < D ∧ ∀ {κ t₀ L : ℝ}, 0 ≤ κ → κ ≤ 2 → t₀ ∈ Ioc (0 : ℝ) 1 →
      ∀ {B w : ℝ → Torus2 → OneFormVal 𝔤} {w₀ : TestDual (OneFormVal 𝔤)},
      IsYMFlowOn S (Ioc 0 t₀) B → IsCovHeatPropagationCurv S S.bracket κ t₀ B w₀ w →
      ∀ {M : ℝ≥0∞}, M ≠ ⊤ →
      (∀ s ∈ Ioc 0 t₀, ∀ x, ENNReal.ofReal (s ^ (κ / 2)) * ‖w s x‖ₑ ≤ M) →
      1 ≤ L →
      (∀ s ∈ Ioc 0 t₀, curvatureHeatGradientFactor S S.bracket B (s / 2) s ≤ L) →
      covHolderNormOf (fun s i => covDOneForm S.bracket (B s) i) (-κ) t₀ w ≤
        ENNReal.ofReal (D * L) * M := by
  obtain ⟨C, hC, hSmooth⟩ :=
    YangMillsGlobal.exists_norm_covariantCurvatureHeatGradientIntegral_le
      (n := n) (𝔨 := 𝔤) (V := V) (E := 𝔤)
  let D := max 1 (8 * C)
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨D, zero_lt_one.trans_le hD, ?_⟩
  intro κ t₀ L hκ hκ' ht₀ B w w₀ hB hw M hM hV hL hΓ
  obtain ⟨q, hq⟩ := (existsUnique_isCovHeatKernelCurv S ht₀.1 hB).1
  have hDL : 1 ≤ D * L := one_le_mul_of_one_le_of_one_le hD hL
  unfold covHolderNormOf
  apply max_le
  · refine iSup_le fun s => iSup_le fun hs => ?_
    rw [neg_neg, min_eq_left (Real.rpow_le_one hs.1.le (hs.2.trans ht₀.2) (by positivity)),
      ENNReal.mul_iSup]
    exact iSup_le fun x => (hV s hs x).trans (le_mul_of_one_le_left' (by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hDL))
  · refine iSup_le fun s => iSup_le fun hs => ?_
    simp only [neg_neg, Fin.sum_univ_two, mul_add, ENNReal.mul_iSup]
    let a := s / 2
    have ha : a ∈ Ioc 0 t₀ := ⟨half_pos hs.1, (half_lt_self hs.1).le.trans hs.2⟩
    have has : a < s := half_lt_self hs.1
    let f : C(Torus2, OneFormVal 𝔤) := ⟨w a, continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hw.1.1 ha).continuous⟩
    have hData : a ^ (κ / 2) * ‖f‖ ≤ M.toReal := by
      have h : ENNReal.ofReal (a ^ (κ / 2)) * ‖f‖ₑ ≤ M := by
        rw [ContinuousMap.enorm_eq_iSup_enorm, ENNReal.mul_iSup]
        exact iSup_le fun x => hV a ha x
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.1.le _)] at h
      exact (ENNReal.ofReal_le_iff_le_toReal hM).1 h
    obtain ⟨J, hJ, hJ'⟩ := exists_covariantCurvatureHeatJet S S.bracket hq ha.1 has hs.2 f
    have he : w s = J.1.1 := funext fun x =>
      (hw.eq_kernelIntegral_of_pos hB hq ha.1 has hs.2 x).trans (hJ x).symm
    have hLag : s - a ≤ 1 := (sub_le_self s ha.1.le).trans (hs.2.trans ht₀.2)
    have hpow : s ^ ((κ + 1) / 2) = ((2 : ℝ) ^ (κ / 2) * a ^ (κ / 2)) * Real.sqrt s := by
      rw [show (κ + 1) / 2 = κ / 2 + 1 / 2 by ring, Real.rpow_add hs.1, Real.sqrt_eq_rpow,
        ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ha.1.le]
      congr 2
      dsimp only [a]
      ring
    have hSqrt : Real.sqrt s = Real.sqrt 2 * Real.sqrt (s - a) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      dsimp only [a]
      ring
    have hTw : (2 : ℝ) ^ (κ / 2) ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (show κ / 2 ≤ 1 by linarith)
    have hDir (i : Fin 2) (x : Torus2) :
        ENNReal.ofReal (min (s ^ ((κ + 1) / 2)) 1) *
          ‖covDOneForm S.bracket (B s) i (w s) x‖ₑ ≤ ENNReal.ofReal (4 * C * L) * M := by
      have hGrad : ‖covariantGradientOneForm S.bracket (B s) (w s) x‖ ≤
          C * L * ‖f‖ / Real.sqrt (s - a) := by
        rw [he, hJ' x]
        exact (hSmooth S S.bracket S.bracket_act S.inner_bracket_left hB hq
          ha.1 has hs.2 hLag f x).trans (by gcongr; exact hΓ s hs)
      have hComp : ‖covDOneForm S.bracket (B s) i (w s) x‖ ≤
          ‖covariantGradientOneForm S.bracket (B s) (w s) x‖ := by
        have h (j : Fin 2) : ‖covDOneForm S.bracket (B s) i (w s) x j‖ ≤
            ‖covariantGradientOneForm S.bracket (B s) (w s) x j‖ :=
          show ‖covariantGradientOneForm S.bracket (B s) (w s) x j i‖ ≤ _ from
            PiLp.norm_apply_le (covariantGradientOneForm S.bracket (B s) (w s) x j) i
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2
      rw [← ofReal_norm, ← ENNReal.ofReal_mul
        (le_min (Real.rpow_nonneg hs.1.le _) zero_le_one),
        ← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ s ^ ((κ + 1) / 2) * (C * L * ‖f‖ / Real.sqrt (s - a)) :=
          mul_le_mul (min_le_left _ _) (hComp.trans hGrad) (norm_nonneg _)
            (Real.rpow_nonneg hs.1.le _)
        _ = (Real.sqrt 2 * (2 : ℝ) ^ (κ / 2)) * (C * L * (a ^ (κ / 2) * ‖f‖)) := by
          rw [hpow, hSqrt]
          field_simp [(Real.sqrt_pos.2 (sub_pos.mpr has)).ne']
        _ ≤ 4 * (C * L * M.toReal) := by
          have hsqrt : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
          have hprod : Real.sqrt 2 * (2 : ℝ) ^ (κ / 2) ≤ 4 := by
            calc
              _ ≤ (2 : ℝ) * 2 := mul_le_mul hsqrt hTw
                (Real.rpow_nonneg (by norm_num) _) (by norm_num)
              _ = 4 := by norm_num
          exact mul_le_mul hprod
            (mul_le_mul_of_nonneg_left hData (mul_nonneg hC.le (zero_le_one.trans hL)))
            (mul_nonneg (mul_nonneg hC.le (zero_le_one.trans hL))
              (mul_nonneg (Real.rpow_nonneg ha.1.le _) (norm_nonneg _))) (by norm_num)
        _ = _ := by ring
    refine (add_le_add (iSup_le (hDir 0)) (iSup_le (hDir 1))).trans ?_
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by
      have h : 8 * C ≤ D := le_max_right _ _
      nlinarith [mul_le_mul_of_nonneg_right h (zero_le_one.trans hL)])) le_rfl

/-- Internal. Convert a continuous spatial essential supremum to a real supremum. -/
private theorem restartShort_eLpNorm_top_ofReal {E : Type*} [NormedAddCommGroup E]
    {f : Torus2 → E} (hf : Continuous f) :
    eLpNorm f ⊤ volume = ENNReal.ofReal (⨆ x, ‖f x‖) := by
  let F : C(Torus2, E) := ⟨f, hf⟩
  rw [restartShort_eLpNorm_top_eq hf]
  change (⨆ x, ‖F x‖ₑ) = ENNReal.ofReal (⨆ x, ‖F x‖)
  rw [← ContinuousMap.enorm_eq_iSup_enorm (f := F), ← ofReal_norm,
    ContinuousMap.norm_eq_iSup_norm]

/-- Internal. The norm of a two-component field is bounded by the sum of its components. -/
private theorem restartShort_norm_le_components {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : OneFormVal E) : ‖v‖ ≤ ‖v 0‖ + ‖v 1‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  nlinarith [mul_nonneg (norm_nonneg (v 0)) (norm_nonneg (v 1))]

/-- Internal. Use only the upper integrand's integrability when bounding an interval integral. -/
private theorem restartShort_integral_mono {f g : ℝ → ℝ} {a s : ℝ} (has : a ≤ s)
    (hg : IntervalIntegrable g volume a s) (h : ∀ r ∈ Ioc a s, 0 ≤ f r ∧ f r ≤ g r) :
    (∫ r in a..s, f r) ≤ ∫ r in a..s, g r := by
  rw [intervalIntegral.integral_of_le has, intervalIntegral.integral_of_le has]
  have hae := ae_restrict_of_forall_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc h
  exact integral_mono_of_nonneg (hae.mono fun _ hr => hr.1) hg.1 (hae.mono fun _ hr => hr.2)

/-- Internal. Control the midpoint curvature factor of the rough restart with one
background Grönwall loss. The length of the midpoint interval cancels the time
singularity in the two curvature errors. -/
private theorem restartShort_curvatureFactor_le (S : YMHSetting n 𝔤 V)
    {κ C₀ T K C : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : T ∈ Ioc (0 : ℝ) 1)
    (hC : 0 < C) (hK : 1 ≤ K) (hC₀ : 4 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤} {u₀ : TestDual (OneFormVal 𝔤)}
    {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    (hW : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀)
    (hTK : T ^ ((1 - κ) / 2) * K ≤ 1) :
    let b := 2 * ‖S.bracket.toContinuousBilinearMap‖
    ∀ s ∈ Ioc 0 T,
      ENNReal.ofReal (curvatureHeatGradientFactor S S.bracket B (s / 2) s) ≤
        ENNReal.ofReal (Real.exp (4 * b * C) * (1 + 2 * b + 2 * b * C)) *
          gronwallPertLoss S C₀ T Bs 2 := by
  intro b s hs
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  let e := (1 - κ) / 2
  have he : 0 ≤ e := by dsimp only [e]; linarith
  let J := C * K
  have hJ : 0 ≤ J := mul_nonneg hC.le (zero_le_one.trans hK)
  have hJsmall : J * T ^ e ≤ C := by
    calc
      _ = C * (T ^ e * K) := by dsimp only [J]; ring
      _ ≤ C := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hTK hC.le
  let a := s / 2
  have ha : 0 < a := half_pos hs.1
  have has : a < s := half_lt_self hs.1
  have haT : a ≤ T := has.le.trans hs.2
  have hlen : s - a = a := by dsimp only [a]; ring
  let f (X : ℝ → Torus2 → OneFormVal 𝔤) (r : ℝ) (x : Torus2) := curvature S (X r) x 0 1
  let F X r := ⨆ x, ‖f X r x‖
  let G X r := ⨆ x, ‖covariantGradient S.bracket (X r) (f X r) x‖
  have hF₀ X r : 0 ≤ F X r := Real.iSup_nonneg fun _ => norm_nonneg _
  have hG₀ X r : 0 ≤ G X r := Real.iSup_nonneg fun _ => norm_nonneg _
  obtain ⟨_, _, _, _, _, ⟨_, _, _, _, hB⟩, _, _, _, _, hBounds, _⟩ := hW
  have hSlices (X : ℝ → Torus2 → OneFormVal 𝔤) (r : ℝ)
      (hX : ContDiff ℝ (⊤ : ℕ∞) (X r ∘ torusProj)) :
      eLpNorm (f X r) ⊤ volume = ENNReal.ofReal (F X r) ∧
      (∀ i : Fin 2, Continuous (covD S.bracket (X r) i (f X r))) ∧
      (∀ i : Fin 2, eLpNorm (covD S.bracket (X r) i (f X r)) ⊤ volume ≤
        ENNReal.ofReal (G X r)) := by
    have hf : ContDiff ℝ (⊤ : ℕ∞) (f X r ∘ torusProj) :=
      contDiff_curvature S (by simpa only [ENat.coe_top_add_one] using hX) 0 1
    have hD i : Continuous (covD S.bracket (X r) i (f X r)) :=
      continuous_of_continuous_comp_torusProj
        (contDiff_covD_comp_torusProj S.bracket hX
          (by simpa only [ENat.coe_top_add_one] using hf) i).continuous
    refine ⟨restartShort_eLpNorm_top_ofReal (continuous_of_continuous_comp_torusProj
      hf.continuous), hD, fun i => ?_⟩
    rw [restartShort_eLpNorm_top_ofReal (hD i)]
    apply ENNReal.ofReal_le_ofReal
    let GD : C(Torus2, OneFormVal 𝔤) := ⟨_, (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 2 => 𝔤)).symm.continuous.comp (continuous_pi hD)⟩
    refine ciSup_le fun x => (PiLp.norm_apply_le (GD x) i).trans ?_
    exact (GD.norm_coe_le_norm x).trans_eq (ContinuousMap.norm_eq_iSup_norm GD)
  have hPoint (r : ℝ) (hr : r ∈ Ioc 0 T) :
      F B r ≤ F Bs r + J * r ^ (-(κ / 2)) * (r ^ (-(1 / 2 : ℝ)) + 1) ∧
      G B r ≤ 2 * G Bs r + J * r ^ (-(κ / 2)) * (r ^ (-1 : ℝ) + F Bs r) := by
    obtain ⟨hFB, hDB, _⟩ := hSlices B r (contDiff_torusLift_slice hB.2.1.1 hr)
    obtain ⟨hFs, _, hDs⟩ := hSlices Bs r
      (contDiff_torusLift_slice hBs.1 (Ioc_subset_Icc_self hr))
    have h := hBounds r hr ⊤ (.inr rfl)
    have hErr₀ : 0 ≤ J * r ^ (-(κ / 2)) :=
      mul_nonneg hJ (Real.rpow_nonneg hr.1.le _)
    have hErrF := mul_nonneg hErr₀
      (add_nonneg (Real.rpow_nonneg hr.1.le (-(1 / 2 : ℝ))) zero_le_one)
    have hErrG := mul_nonneg hErr₀
      (add_nonneg (Real.rpow_nonneg hr.1.le (-1 : ℝ)) (hF₀ Bs r))
    constructor
    · have h' := h.1
      change eLpNorm (f B r) ⊤ volume ≤ eLpNorm (f Bs r) ⊤ volume +
        ENNReal.ofReal (J * r ^ (-(κ / 2)) * (r ^ (-(1 / 2 : ℝ)) + 1)) at h'
      rw [hFB, hFs, ← ENNReal.ofReal_add (hF₀ _ _) hErrF] at h'
      exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hF₀ _ _) hErrF)).mp h'
    · have h' := h.2
      change (∑ i : Fin 2, eLpNorm (covD S.bracket (B r) i (f B r)) ⊤ volume) ≤
        (∑ i : Fin 2, eLpNorm (covD S.bracket (Bs r) i (f Bs r)) ⊤ volume) +
          ENNReal.ofReal (J * r ^ (-(κ / 2))) *
            (ENNReal.ofReal (r ^ (-1 : ℝ)) + eLpNorm (f Bs r) ⊤ volume) at h'
      rw [Fin.sum_univ_two, Fin.sum_univ_two, hFs] at h'
      have h'' := h'.trans (add_le_add (add_le_add (hDs 0) (hDs 1)) le_rfl)
      rw [← ENNReal.ofReal_add (hG₀ _ _) (hG₀ _ _),
        ← ENNReal.ofReal_add (Real.rpow_nonneg hr.1.le _) (hF₀ _ _),
        ← ENNReal.ofReal_mul hErr₀,
        ← ENNReal.ofReal_add (add_nonneg (hG₀ _ _) (hG₀ _ _)) hErrG, ← two_mul] at h''
      refine ciSup_le fun x => (restartShort_norm_le_components
        (covariantGradient S.bracket (B r) (f B r) x)).trans ?_
      have hDir (i : Fin 2) :=
        (le_iSup (fun y => ‖covD S.bracket (B r) i (f B r) y‖ₑ) x).trans_eq
          (restartShort_eLpNorm_top_eq (hDB i)).symm
      have hsum := (add_le_add (hDir 0) (hDir 1)).trans h''
      simp only [← ofReal_norm] at hsum
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)] at hsum
      exact (ENNReal.ofReal_le_ofReal_iff
        (add_nonneg (mul_nonneg zero_le_two (hG₀ _ _)) hErrG)).mp hsum
  let d := J * a ^ (e - 1)
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hdC : a * d ≤ C := by
    have hd' : a * d = J * a ^ e := calc
      _ = J * (a ^ (1 : ℝ) * a ^ (e - 1)) := by rw [Real.rpow_one]; dsimp only [d]; ring
      _ = _ := by rw [← Real.rpow_add ha, show 1 + (e - 1) = e by ring]
    rw [hd']
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le haT he) hJ).trans hJsmall
  have hErr (r : ℝ) (hr : r ∈ Ioc a s) :
      F B r ≤ F Bs r + 2 * d ∧
        Real.sqrt (r - a) * G B r ≤ 2 * (Real.sqrt r * G Bs r) + d + C * F Bs r := by
    have hrT : r ∈ Ioc 0 T := ⟨ha.trans hr.1, hr.2.trans hs.2⟩
    have hr₀ := hrT.1
    have hr₁ := hrT.2.trans hT.2
    have hp : J * r ^ (e - 1) ≤ d :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ha hr.1.le (by dsimp only [e]; linarith)) hJ
    obtain ⟨hF, hG⟩ := hPoint r hrT
    constructor
    · refine hF.trans (add_le_add_right ?_ _)
      have hOne : 1 ≤ r ^ (-(1 / 2 : ℝ)) := by
        simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_ge hr₀ hr₁ (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      calc
        _ ≤ J * r ^ (-(κ / 2)) * (2 * r ^ (-(1 / 2 : ℝ))) := by gcongr; linarith
        _ = 2 * (J * r ^ (e - 1)) := by
          rw [show e - 1 = -(κ / 2) + -(1 / 2) by dsimp only [e]; ring,
            Real.rpow_add hr₀]
          ring
        _ ≤ _ := by gcongr
    · have hw : Real.sqrt (r - a) ≤ Real.sqrt r := Real.sqrt_le_sqrt (sub_le_self _ ha.le)
      have hpw : Real.sqrt r * (J * r ^ (-(κ / 2))) = J * r ^ e := by
        rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add hr₀]
        congr 2
        dsimp only [e]
        ring
      have hp₁ : J * r ^ e * r ^ (-1 : ℝ) ≤ d := by
        rw [mul_assoc, ← Real.rpow_add hr₀, ← sub_eq_add_neg]
        exact hp
      have hp₂ : J * r ^ e ≤ C :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr₀.le hrT.2 he) hJ).trans hJsmall
      calc
        _ ≤ Real.sqrt r * (2 * G Bs r + J * r ^ (-(κ / 2)) * (r ^ (-1 : ℝ) + F Bs r)) :=
          mul_le_mul hw hG (hG₀ _ _) (Real.sqrt_nonneg _)
        _ = 2 * (Real.sqrt r * G Bs r) + (J * r ^ e * r ^ (-1 : ℝ)) +
            (J * r ^ e * F Bs r) := by
          rw [mul_add, ← mul_assoc (Real.sqrt r) (J * r ^ (-(κ / 2))), hpw]
          ring
        _ ≤ _ := add_le_add (add_le_add le_rfl hp₁) (mul_le_mul_of_nonneg_right hp₂ (hF₀ _ _))
  let I := ∫ r in 0..T, F Bs r
  let W := weightedCurvatureGradient01L1 S S.bracket Bs 0 T
  let P := ∫ r in a..s, ⨆ z : Torus2, ‖curvatureHeatPotential S S.bracket (B r) z‖
  let Q := weightedCurvatureGradient01L1 S S.bracket B a s
  obtain ⟨hcF, hcG, _⟩ := continuousOn_curvatureJetNorms_of_isYMFlowOn S hT.1 hBs
  have hWi : IntervalIntegrable (fun r => b * (Real.sqrt r * G Bs r)) volume 0 T :=
    ((Real.continuous_sqrt.continuousOn.mul hcG).const_mul b).intervalIntegrable_of_Icc hT.1.le
  have hFi : IntervalIntegrable (F Bs) volume 0 T := hcF.intervalIntegrable_of_Icc hT.1.le
  have hsub : uIcc a s ⊆ uIcc 0 T := by
    rw [uIcc_of_le has.le, uIcc_of_le hT.1.le]
    exact Icc_subset_Icc ha.le hs.2
  have hfsub := hFi.mono_set hsub
  have hwsub := hWi.mono_set hsub
  have hFint : (∫ r in a..s, F Bs r) ≤ I :=
    intervalIntegral.integral_mono_interval ha.le has.le hs.2
      (Eventually.of_forall (hF₀ Bs)) hFi
  have hWint : (∫ r in a..s, b * (Real.sqrt r * G Bs r)) ≤ W := by
    have h := intervalIntegral.integral_mono_interval ha.le has.le hs.2
      (Eventually.of_forall fun r => mul_nonneg hb (mul_nonneg (Real.sqrt_nonneg _) (hG₀ Bs r)))
      hWi
    convert h using 1
    unfold W weightedCurvatureGradient01L1
    simp only [sub_zero]
    apply intervalIntegral.integral_congr
    intro r _
    ring
  have hP : P ≤ b * (I + 2 * C) := by
    have h := restartShort_integral_mono
      (f := fun r => ⨆ z : Torus2, ‖curvatureHeatPotential S S.bracket (B r) z‖) has.le
      ((hfsub.add (intervalIntegrable_const (c := 2 * d))).const_mul b) (fun r hr => by
        refine ⟨Real.iSup_nonneg (fun x => ContinuousLinearMap.opNorm_nonneg
          (curvatureHeatPotential S S.bracket (B r) x)), ciSup_le fun x => ?_⟩
        have hrT : r ∈ Ioc 0 T := ⟨ha.trans hr.1, hr.2.trans hs.2⟩
        have hc : ContDiff ℝ (⊤ : ℕ∞) (f B r ∘ torusProj) :=
          contDiff_curvature S (by
            simpa only [ENat.coe_top_add_one] using contDiff_torusLift_slice hB.2.1.1 hrT) 0 1
        let fB : C(Torus2, 𝔤) := ⟨f B r, continuous_of_continuous_comp_torusProj
          hc.continuous⟩
        have hFx : ‖f B r x‖ ≤ F B r :=
          (fB.norm_coe_le_norm x).trans_eq (ContinuousMap.norm_eq_iSup_norm fB)
        exact (norm_curvatureHeatPotential_bracket_le S (B r) x).trans
          (mul_le_mul_of_nonneg_left (hFx.trans (hErr r hr).1) hb))
    change P ≤ _ at h
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hfsub
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, hlen] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hb)
  have hQ : Q ≤ 2 * W + b * C + b * C * I := by
    have hi := ((hwsub.const_mul 2).add
      (intervalIntegrable_const (c := b * d))).add (hfsub.const_mul (b * C))
    have h := restartShort_integral_mono (f := fun r => Real.sqrt (r - a) * (b * G B r))
      has.le hi (fun r hr => by
      refine ⟨mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hb (hG₀ _ _)), ?_⟩
      have hp := mul_le_mul_of_nonneg_left (hErr r hr).2 hb
      dsimp only [Pi.add_apply] at *
      calc
        Real.sqrt (r - a) * (b * G B r) = b * (Real.sqrt (r - a) * G B r) := by ring
        _ ≤ _ := hp.trans_eq (by ring))
    change Q ≤ _ at h
    rw [intervalIntegral.integral_add ((hwsub.const_mul 2).add intervalIntegrable_const)
      (hfsub.const_mul (b * C)), intervalIntegral.integral_add (hwsub.const_mul 2)
      intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul, hlen] at h
    simp only [intervalIntegral.integral_const_mul] at h
    rw [intervalIntegral.integral_const_mul] at hWint
    have h₁ := mul_le_mul_of_nonneg_left hdC hb
    have h₂ := mul_le_mul_of_nonneg_left hFint (mul_nonneg hb hC.le)
    nlinarith only [h, h₁, h₂, hWint]
  let M := curvNorm S Bs (fun r => curvature S (Bs r)) 0 T 2
  have hM : M ≠ ⊤ := curvNorm_ne_top_of_isYMFlowOn S hT.1 hBs
  have hI : ENNReal.ofReal I ≤ M := by
    refine (ofReal_intervalIntegral_le_lintegral hT.1.le (fun r _ => hF₀ Bs r)).trans ?_
    refine le_trans ?_ (twoFormL1LinfNorm_le_curvNorm S Bs _ 0 T 2)
    unfold twoFormL1LinfNorm
    exact lintegral_mono fun r => by
      simpa only [F, f, twoFormNorm_curvature_eq_norm] using
        (ofReal_iSup_le_iSup_ofReal (fun x => ‖f Bs r x‖))
  have hW : ENNReal.ofReal W ≤ ENNReal.ofReal b * M := by
    have h := ofReal_weightedCurvatureGradientHessian01L1_le_curvNorm S hT.1 hBs
    have hh : 0 ≤ weightedCurvatureHessian01L1 S S.bracket Bs 0 T :=
      intervalIntegral.integral_nonneg hT.1.le fun r hr => by
        simp only [sub_zero]
        exact mul_nonneg hr.1 (mul_nonneg hb (Real.iSup_nonneg fun _ => norm_nonneg _))
    exact (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hh)).trans h
  have hWM : W ≤ b * M.toReal := by
    have h := (ENNReal.ofReal_le_iff_le_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM)).mp hW
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb] at h
  have hIM : I ≤ M.toReal := (ENNReal.ofReal_le_iff_le_toReal hM).mp hI
  have hPoly : ENNReal.ofReal (1 + Q) ≤
      ENNReal.ofReal (1 + 2 * b + 2 * b * C) * (1 + M) := by
    rw [← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h₂ := mul_le_mul_of_nonneg_left hIM (mul_nonneg hb hC.le)
    nlinarith only [hQ, hWM, h₂, hb, hC.le, ENNReal.toReal_nonneg (a := M),
      mul_nonneg hb hC.le, mul_nonneg (mul_nonneg hb hC.le) (ENNReal.toReal_nonneg (a := M))]
  have hExp : ENNReal.ofReal (Real.exp (2 * P)) ≤
      ENNReal.ofReal (Real.exp (4 * b * C)) *
        gronwallFactor C₀ (fun r => curvature S (Bs r)) 0 T := by
    calc
      _ ≤ ENNReal.ofReal (Real.exp (4 * b * C + 2 * b * I)) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hP]))
      _ = ENNReal.ofReal (Real.exp (4 * b * C)) * ENNReal.ofReal (Real.exp (2 * b * I)) := by
        rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
      _ ≤ _ := by
        apply mul_le_mul' le_rfl
        refine (ofReal_exp_curvature01_le_gronwallFactor S Bs
          (show 0 ≤ 2 * b by positivity) hT.1.le).trans ?_
        exact gronwallFactor_mono_const (by dsimp only [b]; linarith) _ _ _
  change ENNReal.ofReal (Real.exp (2 * P) * (1 + Q)) ≤ _
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
  refine (mul_le_mul' hExp hPoly).trans ?_
  unfold gronwallPertLoss
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
  change _ ≤ _ * (gronwallFactor C₀ (fun r => curvature S (Bs r)) 0 T * (1 + M) ^ 2)
  rw [pow_two]
  calc
    _ = (ENNReal.ofReal (Real.exp (4 * b * C)) * ENNReal.ofReal (1 + 2 * b + 2 * b * C)) *
        (gronwallFactor C₀ (fun r => curvature S (Bs r)) 0 T * (1 + M)) := by ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl
      (mul_le_mul' le_rfl (le_mul_of_one_le_right' le_self_add))

/-- Internal, TeX L7180–7228. The curved covariant Hölder norm on each short
prefix of a smooth deterministic restart has one background loss. -/
theorem eventually_restart_NF_short_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] (2 : ℝ),
    ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      let δ := deltaLossOf ϰ
      ∃ T₀ ∈ Ioc (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧
        ∀ {T : ℝ}, 0 < T → T ≤ T₀ →
        ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
          IsDeterministicBackground S κ (2 * T) B₀ B →
          gronwallPertLoss S C₀ (2 * T) B 100 ≤ ENNReal.ofReal (T ^ (-δ)) →
          IsHiggsDataSplit r H₀ h₀ Hrough₀ →
          eLpNorm h₀ (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (T ^ (-1 / γ₀)) →
          covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀ ≤ ENNReal.ofReal (T ^ (-2 * a)) →
          ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V),
            IsDeterministicSystemSol S T B C H H₀ ∧
            deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
            deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ ∧
            ∀ t ∈ Ioc 0 T, ∀ {A : ℝ → Torus2 → OneFormVal 𝔤},
            IsSmoothYMFlowFrom S (B t + C t) A →
            ∀ (u₀ : TestDual (OneFormVal 𝔤)),
            let Bshift := fun s : ℝ => B (t + s)
            let NF := fun U X => covHolderNormCurv S S.bracket κ (-κ) U X u₀
            ∀ t₀ ∈ Ioc 0 T, NF t₀ A ≤ ENNReal.ofReal (K * T ^ (-δ)) * NF t₀ Bshift := by
  obtain ⟨Dmid, hDmid, hMid⟩ := restartShort_curved_normOf_le S
  filter_upwards [eventually_ge_atTop (4 * ‖S.bracket.toContinuousBilinearMap‖),
    eventually_exists_deterministicSmallness_restart_cutoff S,
    exists_deterministicSystemSol_with_estimates S,
    eventually_exists_deterministicConnection_restart_amplitude S,
    admissible_timescale_general_internal_thm S,
    eventually_exists_roughCurvedSameGaugeComparison S]
    with C₀ hC₀' hCutoffC hExistC hAmpC hWitnessC hCompareC
  have hC₀ : 0 ≤ C₀ := (by positivity : 0 ≤ 4 * ‖S.bracket.toContinuousBilinearMap‖).trans hC₀'
  filter_upwards [hCutoffC, hAmpC] with γ₀ hCutoffγ hAmpγ
  filter_upwards [hCutoffγ, hAmpγ] with a hCutoffa hAmpa
  filter_upwards [hCutoffa, hAmpa, hExistC, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)]
    with ϰ hCutoff hAmp hExist hϰ
  let κ := kappaOf ϰ
  let δ := deltaLossOf ϰ
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hκ' : κ < 1 / 2 := by
    refine lt_of_le_of_lt ?_ hϰ.2
    simpa only [κ, kappaOf, pow_one] using pow_le_pow_of_le_one hϰ.1.le
      (hϰ.2.le.trans (by norm_num)) (by decide : 1 ≤ (64 : ℕ))
  have hδ : 0 ≤ δ := pow_nonneg hϰ.1.le _
  obtain ⟨c₁, hc₁, Kdet, hKdet, hSolve⟩ := hExist
  obtain ⟨Tdet, hTdet, hSmallDet⟩ := hCutoff c₁ hc₁
  obtain ⟨c₀, hc₀, Cw, hCw, hWitness⟩ := hWitnessC κ hκ hκ'
  obtain ⟨c₀', hc₀', Ccmp, hCcmp, hCompare⟩ := hCompareC hκ hκ' hCw.le
  obtain ⟨D, _, Tamp, hTamp, hAmpT⟩ := hAmp hKdet (lt_min hc₀.1 hc₀'.1)
  let b := 2 * ‖S.bracket.toContinuousBilinearMap‖
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  let L := Real.exp (4 * b * Cw) * (1 + 2 * b + 2 * b * Cw)
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp (by positivity)) (by linarith [mul_nonneg hb hCw.le])
  let Kshort := Dmid * L * (1 + Ccmp)
  have hKshort : 0 < Kshort :=
    mul_pos (mul_pos hDmid (zero_lt_one.trans_le hL)) (by linarith)
  refine ⟨min Tdet Tamp, ⟨lt_min hTdet.1 hTamp.1, (min_le_left _ _).trans hTdet.2⟩,
    Kshort, hKshort, ?_⟩
  intro T hT hTT₀ B₀ B H₀ Hrough₀ h₀ hB hLoss hSplit hReg hRough
  have hTd := hTT₀.trans (min_le_left _ _)
  have hTa := hTT₀.trans (min_le_right _ _)
  have hT₁ := hTd.trans hTdet.2
  obtain ⟨hBT, hSmallT⟩ := hSmallDet hT hTd hB hLoss hSplit hReg hRough
  obtain ⟨C, H, hSol, _, _, hC, hH, _⟩ := hSolve hT hT₁ hBT hSplit hSmallT
  obtain ⟨hCfin, hHfin⟩ := deterministicSystem_estimate_rhs_lt_top (K := Kdet) hC₀ hT hSmallT
  obtain ⟨hK, hSmall, hData⟩ := hAmpT hT hTa hB hLoss hReg hRough hSol hC
  let K := max 1 (D * T ^ (1 / 2 - 2 / rOf ϰ - 2 / γ₀ - 2 * δ))
  change 1 ≤ K at hK
  change T ^ (-δ) * T ^ ((1 - κ) / 2) * K ≤ min c₀ c₀' at hSmall
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hTpow : 1 ≤ T ^ (-δ) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hT hT₁ (neg_nonpos.mpr hδ)
  refine ⟨C, H, hSol, hC.trans_lt hCfin, hH.trans_lt hHfin, ?_⟩
  intro t ht A hA
  let Bs := fun s : ℝ => B (t + s)
  have hBs : IsYMFlowOn S (Icc 0 T) Bs :=
    (hB.1.2.1.comp_const_add t).mono fun s hs =>
      show t + s ∈ Ioc 0 (2 * T) from
        ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hLossShift : gronwallPertLoss S C₀ T Bs 2 ≤ ENNReal.ofReal (T ^ (-δ)) :=
    (gronwallPertLoss_restart_le S hC₀ ht.1.le hT (by linarith [ht.2]) B 2).trans
      ((gronwallPertLoss_mono_k S C₀ (2 * T) B (by decide : 2 ≤ 100)).trans hLoss)
  have hSmallShift : gronwallPertLoss S C₀ T Bs 2 *
      ENNReal.ofReal (T ^ ((1 - κ) / 2) * K) ≤ ENNReal.ofReal (min c₀ c₀') := by
    refine (mul_le_mul' hLossShift le_rfl).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal hSmall
  have hSmallOne : gronwallPertLoss S C₀ T Bs 2 *
      ENNReal.ofReal (T ^ ((1 - κ) / 2) * K) ≤ 1 :=
    hSmallShift.trans (by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
        ((min_le_left _ _).trans hc₀.2))
  have hM₂one : 1 ≤ gronwallPertLoss S C₀ T Bs 2 :=
    (one_le_gronwallFactor hC₀ _ 0 T).trans (gronwallFactor_le_gronwallPertLoss S C₀ T Bs 2)
  have hTK : T ^ ((1 - κ) / 2) * K ≤ 1 :=
    (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
      ((le_mul_of_one_le_left' hM₂one).trans (hSmallOne.trans_eq ENNReal.ofReal_one.symm))
  obtain ⟨c, hc, _, hJet⟩ := hData t ht
  obtain ⟨B', U, J, g, g₀, hW⟩ := hWitness T ⟨hT, hT₁⟩ Bs hBs
    (torusContinuousTestDual c) (torusContinuousTestDual_mem_negHolderSpace (neg_neg_of_pos hκ) c)
    K hK (hSmallShift.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) hJet
  have hA' : IsSmoothYMFlowFrom S (Bs 0 + ⇑c) A := by simpa only [Bs, add_zero, hc] using hA
  obtain ⟨A₀, B'₀, _, hAclass, hB'class, hg₀, hAB⟩ :=
    restart_identification_of_roughAdmissibleWitness S hκ hκ' ⟨hT, hT₁⟩
      (mul_nonneg hCw.le hKpos.le) hBs c hW hA'
  let fs : C(Torus2, OneFormVal 𝔤) := ⟨Bs 0, continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hBs.1 (show 0 ∈ Icc (0 : ℝ) T from ⟨le_rfl, hT.le⟩)).continuous⟩
  have hBsclass := restart_isInitialClassFlow_of_smooth_slab S hκ ⟨hT, hT₁⟩ hBs
    (isRepresentedBy_torusContinuousTestDual fs)
  have hFactor (s : ℝ) (hs : s ∈ Ioc 0 T) :
      curvatureHeatGradientFactor S S.bracket B' (s / 2) s ≤ L * T ^ (-δ) := by
    apply (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (zero_le_one.trans hL) (Real.rpow_nonneg hT.le _))).mp
    rw [ENNReal.ofReal_mul (zero_le_one.trans hL)]
    exact (restartShort_curvatureFactor_le S hκ hκ' ⟨hT, hT₁⟩ hCw hK hC₀' hBs hW hTK s hs).trans
      (mul_le_mul' le_rfl hLossShift)
  intro u₀ Bshift NF t₀ ht₀
  change NF t₀ A ≤ ENNReal.ofReal (Kshort * T ^ (-δ)) * NF t₀ Bs
  by_cases hfin : NF t₀ Bs = ⊤
  · rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (mul_pos hKshort (Real.rpow_pos_of_pos hT _))).ne']
    exact le_top
  have hu₀ := restart_mem_negHolderSpace_of_covHolderNormCurv_ne_top S ht₀.1.le hfin
  obtain ⟨w₀, ⟨hAct, hw₀⟩, _⟩ :=
    existsUnique_isRoughAdjointOneFormAction_of_smooth S hκ hκ' hg₀ hu₀
  have hApre := hAclass.mono_horizon ht₀.1 ht₀.2
  have hB'pre := hB'class.mono_horizon ht₀.1 ht₀.2
  have hBspre := hBsclass.mono_horizon ht₀.1 ht₀.2
  have hGauge := restart_covHolderNormCurv_adjoint_eq S (α := -κ) hκ hκ' hg₀
    (hAB.mono (Ioc_subset_Ioc_right ht₀.2)) hApre hB'pre hAct hw₀
  obtain ⟨⟨v, hv⟩, hUnique⟩ := restart_curved_existsUnique S hκ hκ' hBspre hu₀
  obtain ⟨w, hw⟩ := (restart_curved_existsUnique S hκ hκ' hB'pre hw₀).1
  let M := covHolderNormOf (fun s i => covDOneForm S.bracket (Bs s) i) (-κ) t₀ v
  have hM : NF t₀ Bs = M := by
    unfold NF covHolderNormCurv
    refine le_antisymm (iInf_le_of_le v (iInf_le_of_le hv le_rfl)) ?_
    exact le_iInf fun v' => le_iInf fun hv' =>
      (covHolderNormOf_congr_Ioc _ (-κ) t₀ (hUnique v v' hv hv')).le
  have hMfin : M ≠ ⊤ := hM ▸ hfin
  have hDiff := hCompare ⟨hT, hT₁⟩ hBs hK
    (hSmallShift.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) hJet hW
    t₀ ht₀ κ ⟨hκ.le, hκ'.le⟩ ⊤ (by simp) hAct hv hw
  let E := ENNReal.ofReal Ccmp * gronwallPertLoss S C₀ T Bs 1 *
    ENNReal.ofReal (t₀ ^ ((1 - κ) / 2) * K)
  have hE : E ≤ ENNReal.ofReal Ccmp := by
    have hz := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ht₀.1.le ht₀.2 (by linarith : 0 ≤ (1 - κ) / 2)) hKpos.le)
    unfold E
    rw [mul_assoc]
    exact (mul_le_mul' le_rfl
      ((mul_le_mul' (gronwallPertLoss_mono_k S C₀ T Bs (by decide : 1 ≤ 2)) hz).trans
        hSmallOne)).trans_eq (mul_one _)
  have hVal := restartShort_curved_value_le S hκ.le ⟨ht₀.1, ht₀.2.trans hT₁⟩ hv hw
    (hW.2.2.2.1.mono (prod_mono_left (Ioc_subset_Ioc_right ht₀.2))) hDiff
  have hOut := hMid hκ.le (by linarith) ⟨ht₀.1, ht₀.2.trans hT₁⟩ hB'pre.1.2.1 hw
    (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.one_ne_top, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE⟩) hMfin)
    hVal (one_le_mul_of_one_le_of_one_le hL hTpow)
    (fun s hs => hFactor s (Ioc_subset_Ioc_right ht₀.2 hs))
  rw [hM]
  have hInf : covHolderNormCurv S S.bracket κ (-κ) t₀ B' w₀ ≤
      covHolderNormOf (fun s i => covDOneForm S.bracket (B' s) i) (-κ) t₀ w := by
    unfold covHolderNormCurv
    exact iInf_le_of_le w (iInf_le_of_le hw le_rfl)
  refine hGauge.le.trans (hInf.trans (hOut.trans ?_))
  calc
    _ ≤ ENNReal.ofReal (Dmid * (L * T ^ (-δ))) * ((1 + ENNReal.ofReal Ccmp) * M) :=
      mul_le_mul' le_rfl (mul_le_mul' (add_le_add le_rfl hE) le_rfl)
    _ = ENNReal.ofReal (Kshort * T ^ (-δ)) * M := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hCcmp.le,
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      dsimp only [Kshort]
      congr 2
      ring

end YangMillsGlobal.Proofs

end
