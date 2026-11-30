/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Analysis.NegHolderSpace
public import YangMillsGlobal.Frozen.Setting.YMHSetting
public import YangMillsGlobal.Gauge.GaugeActionApproximation
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import YangMillsGlobal.YMFlow.FlatHeat.Fourier
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import YangMillsGlobal.Probability.CondLExpRpow

/-!
# Fixed linear isometries acting on test functionals

Postcomposition by a fixed real linear isometry transports represented distributions,
the Fourier heat flow, and the little negative Hölder spaces. These identities apply to
the orthogonal representation at a fixed gauge element.
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace YangMillsGlobal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Transport of `tsum` and of the Bochner integral -/

/-- A linear isometry equivalence commutes with `tsum`, in both the summable and the
non-summable branch. -/
theorem linearIsometryEquiv_map_tsum {ι : Type*} (e : E ≃ₗᵢ[ℝ] F) (f : ι → E) :
    e (∑' i, f i) = ∑' i, e (f i) := by
  by_cases hf : Summable f
  · exact ((hf.hasSum.map e e.continuous).tsum_eq).symm
  · have hef : ¬ Summable fun i => e (f i) := fun h => hf <| by
      have h2 := (h.hasSum.map e.symm e.symm.continuous).summable
      have h3 : (⇑e.symm ∘ fun i => e (f i)) = f :=
        funext fun i => e.symm_apply_apply (f i)
      rwa [h3] at h2
    rw [tsum_eq_zero_of_not_summable hf, tsum_eq_zero_of_not_summable hef, map_zero]

/-- A linear isometry equivalence commutes with the Bochner integral, integrable or not. -/
theorem integral_linearIsometryEquiv_comp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [CompleteSpace E] [CompleteSpace F] (e : E ≃ₗᵢ[ℝ] F) (g : X → E) :
    ∫ x, e (g x) ∂μ = e (∫ x, g x ∂μ) := by
  by_cases hg : Integrable g μ
  · simpa using (e.toContinuousLinearEquiv : E →L[ℝ] F).integral_comp_comm hg
  · have hg' : ¬ Integrable (fun x => e (g x)) μ := fun h => hg <| by
      have h2 := (e.symm.toContinuousLinearEquiv : F →L[ℝ] E).integrable_comp h
      have h3 : (fun x => (e.symm.toContinuousLinearEquiv : F →L[ℝ] E) (e (g x))) = g :=
        funext fun x => by simp
      rwa [h3] at h2
    rw [integral_undef hg, integral_undef hg', map_zero]

/-! ### The pointwise action on test functionals -/

/-- Postcomposition of a test functional with a fixed linear isometry equivalence. -/
@[expose] def testDualMapIsometry (e : E ≃ₗᵢ[ℝ] F) (u : TestDual E) : TestDual F :=
  e.toLinearEquiv.toLinearMap.comp u

@[simp] theorem testDualMapIsometry_apply (e : E ≃ₗᵢ[ℝ] F) (u : TestDual E)
    (φ : testFunctions) : testDualMapIsometry e u φ = e (u φ) := rfl

theorem testDualMapIsometry_sub (e : E ≃ₗᵢ[ℝ] F) (u v : TestDual E) :
    testDualMapIsometry e (u - v) = testDualMapIsometry e u - testDualMapIsometry e v :=
  LinearMap.ext fun φ => by simp

@[simp] theorem testDualMapIsometry_symm_apply_self (e : E ≃ₗᵢ[ℝ] F) (u : TestDual E) :
    testDualMapIsometry e.symm (testDualMapIsometry e u) = u :=
  LinearMap.ext fun φ => by simp

@[simp] theorem testDualMapIsometry_self_apply_symm (e : E ≃ₗᵢ[ℝ] F) (u : TestDual F) :
    testDualMapIsometry e (testDualMapIsometry e.symm u) = u :=
  LinearMap.ext fun φ => by simp

theorem isDistribution_testDualMapIsometry_iff (e : E ≃ₗᵢ[ℝ] F) (u : TestDual E) :
    IsDistribution (testDualMapIsometry e u) ↔ IsDistribution u := by
  simp only [IsDistribution, testDualMapIsometry_apply, LinearIsometryEquiv.norm_map]

/-- Pointwise action of `e` on a representative. -/
theorem IsRepresentedBy.mapIsometry [CompleteSpace E] [CompleteSpace F] (e : E ≃ₗᵢ[ℝ] F)
    {u : TestDual E} {f : Torus2 → E} (hu : IsRepresentedBy u f) :
    IsRepresentedBy (testDualMapIsometry e u) fun x => e (f x) := fun φ => by
  rw [testDualMapIsometry_apply, hu φ, ← integral_linearIsometryEquiv_comp]
  simp only [map_smul]

/-! ### Heat flow and negative Hölder norms -/

/-- The frozen heat flow commutes with a fixed linear isometry equivalence. -/
theorem heatFlow_testDualMapIsometry (e : E ≃ₗᵢ[ℝ] F) (t : ℝ) (u : TestDual E)
    (x : Torus2) : heatFlow t (testDualMapIsometry e u) x = e (heatFlow t u x) := by
  unfold heatFlow
  rw [map_smul e, linearIsometryEquiv_map_tsum]
  congr 1
  refine tsum_congr fun k => ?_
  simp only [testDualMapIsometry_apply, map_smul, map_add]

theorem norm_heatFlow_testDualMapIsometry (e : E ≃ₗᵢ[ℝ] F) (t : ℝ) (u : TestDual E)
    (x : Torus2) : ‖heatFlow t (testDualMapIsometry e u) x‖ = ‖heatFlow t u x‖ := by
  rw [heatFlow_testDualMapIsometry, LinearIsometryEquiv.norm_map]

/-- `negHolderNorm` is invariant under a fixed linear isometry equivalence, at every
exponent (both branches of the frozen `if`). -/
theorem negHolderNorm_testDualMapIsometry (e : E ≃ₗᵢ[ℝ] F) (α : ℝ) (u : TestDual E) :
    negHolderNorm α (testDualMapIsometry e u) = negHolderNorm α u := by
  have hd := isDistribution_testDualMapIsometry_iff e u
  unfold negHolderNorm
  by_cases h : α < 0 ∧ IsDistribution u
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, hd.2 h.2⟩]
    simp only [heatFlow_testDualMapIsometry, LinearIsometryEquiv.enorm_map]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.1, hd.1 h'.2⟩]

theorem negHolderNorm_testDualMapIsometry_sub (e : E ≃ₗᵢ[ℝ] F) (α : ℝ) (u v : TestDual E) :
    negHolderNorm α (testDualMapIsometry e u - testDualMapIsometry e v) =
      negHolderNorm α (u - v) := by
  rw [← testDualMapIsometry_sub, negHolderNorm_testDualMapIsometry]

/-- The frozen little space `negHolderSpace α` is preserved, by transporting the smooth
approximating sequence `f n ↦ e ∘ f n`. -/
theorem testDualMapIsometry_mem_negHolderSpace [CompleteSpace E] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℝ] F) {α : ℝ} {u : TestDual E} (hu : u ∈ negHolderSpace α) :
    testDualMapIsometry e u ∈ negHolderSpace α := by
  simp only [negHolderSpace, Set.mem_ofPred_eq] at hu ⊢
  obtain ⟨hd, f, v, hfv, hlim⟩ := hu
  refine ⟨(isDistribution_testDualMapIsometry_iff e u).2 hd, fun n x => e (f n x),
    fun n => testDualMapIsometry e (v n), fun n => ⟨?_, (hfv n).2.mapIsometry e⟩, ?_⟩
  · exact (e.toContinuousLinearEquiv : E →L[ℝ] F).contDiff.comp (hfv n).1
  · refine hlim.congr fun n => ?_
    rw [negHolderNorm_testDualMapIsometry_sub]

theorem testDualMapIsometry_mem_negHolderSpace_iff [CompleteSpace E] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℝ] F) {α : ℝ} (u : TestDual E) :
    testDualMapIsometry e u ∈ negHolderSpace α ↔ u ∈ negHolderSpace α := by
  refine ⟨fun h => ?_, testDualMapIsometry_mem_negHolderSpace e⟩
  have h' := testDualMapIsometry_mem_negHolderSpace e.symm h
  rwa [testDualMapIsometry_symm_apply_self] at h'

/-! ### The fixed orthogonal operator `ρ(g)` -/

section Gauge

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `ρ(g)` is norm preserving. -/
theorem YMHSetting.norm_ρ_apply (S : YMHSetting n 𝔤 V) (g : S.G) (v : V) :
    ‖S.ρ g v‖ = ‖v‖ :=
  (S.ρ g).norm_map v

/-- A constant gauge element acts on a represented functional through its representative,
in the pointwise shape `x ↦ ρ(g) (f x)` of the frozen `IsGaugeActionHiggs`. -/
theorem IsRepresentedBy.constGaugeAction [CompleteSpace V] (S : YMHSetting n 𝔤 V) (g : S.G)
    {u : TestDual V} {f : Torus2 → V} (hu : IsRepresentedBy u f) :
    IsRepresentedBy (testDualMapIsometry (S.ρ g) u) fun x => S.ρ g (f x) :=
  hu.mapIsometry (S.ρ g)

theorem heatFlow_constGaugeAction (S : YMHSetting n 𝔤 V) (g : S.G) (t : ℝ) (u : TestDual V)
    (x : Torus2) : heatFlow t (testDualMapIsometry (S.ρ g) u) x = S.ρ g (heatFlow t u x) :=
  heatFlow_testDualMapIsometry (S.ρ g) t u x

theorem negHolderNorm_constGaugeAction (S : YMHSetting n 𝔤 V) (g : S.G) (α : ℝ)
    (u : TestDual V) : negHolderNorm α (testDualMapIsometry (S.ρ g) u) = negHolderNorm α u :=
  negHolderNorm_testDualMapIsometry (S.ρ g) α u

theorem constGaugeAction_mem_negHolderSpace_iff [CompleteSpace V] (S : YMHSetting n 𝔤 V)
    (g : S.G) {α : ℝ} (u : TestDual V) :
    testDualMapIsometry (S.ρ g) u ∈ negHolderSpace α ↔ u ∈ negHolderSpace α :=
  testDualMapIsometry_mem_negHolderSpace_iff (S.ρ g) u

end Gauge

/-! ### A heat-semigroup difference under a Hölder multiplier -/

section HolderMultiplier

open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Shifted semigroup identity: `∫ K_t(x−y) K_r(y−w) dy = K_{t+r}(x−w)`. -/
theorem integral_torusHeatKernel_sub_mul_sub {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (x w : Torus2) :
    (∫ y, torusHeatKernel t (x - y) * torusHeatKernel r (y - w)) =
      torusHeatKernel (t + r) (x - w) := by
  calc (∫ y, torusHeatKernel t (x - y) * torusHeatKernel r (y - w))
      = ∫ y, torusHeatKernel t (x - (y + w)) * torusHeatKernel r (y + w - w) :=
        (integral_add_right_eq_self
          (fun y => torusHeatKernel t (x - y) * torusHeatKernel r (y - w)) w).symm
    _ = ∫ y, torusHeatKernel r y * torusHeatKernel t (x - w - y) := by
        congr 1
        funext y
        rw [add_sub_cancel_right, mul_comm, show x - (y + w) = x - w - y by abel]
    _ = torusHeatKernel (r + t) (x - w) := integral_torusHeatKernel_mul_sub hr ht (x - w)
    _ = torusHeatKernel (t + r) (x - w) := by rw [add_comm]

/-- Exact dyadic difference estimate for a bounded `β`-Hölder operator multiplier. -/
theorem norm_integral_torusHeatKernel_smul_sub_flatHeat_le
    {t : ℝ} (ht : 0 < t) {r : ℝ≥0} (hr : (0 : ℝ) < r)
    (M : Torus2 → E →L[ℝ] F) {B : ℝ} (hB : ∀ y, ‖M y‖ ≤ B)
    {L β : ℝ≥0} (hβ : 0 < β) (hM : HolderWith L β M)
    (v : C(Torus2, E)) (x : Torus2) :
    ‖∫ y, torusHeatKernel t (x - y) • M y (v y - flatHeatEvolution r v y)‖ ≤
      (B * (∫ z, |torusHeatKernel t z - torusHeatKernel (t + r) z|) +
        L * (∫ z, torusHeatKernel r z * ‖z‖ ^ (β : ℝ))) * ‖v‖ := by
  have hMc : Continuous M := hM.continuous hβ
  have hKt : Continuous (torusHeatKernel t) := continuous_torusHeatKernel ht
  have hKr : Continuous (torusHeatKernel r) := continuous_torusHeatKernel hr
  have hKtr : Continuous (torusHeatKernel (t + r)) :=
    continuous_torusHeatKernel (add_pos ht hr)
  have hKt0 (y : Torus2) : 0 ≤ torusHeatKernel t y := (torusHeatKernel_pos ht y).le
  have hKr0 (y : Torus2) : 0 ≤ torusHeatKernel r y := (torusHeatKernel_pos hr y).le
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x)
  have hpow : Continuous (fun z : Torus2 => ‖z‖ ^ (β : ℝ)) :=
    continuous_norm.rpow_const fun _ => Or.inr (NNReal.coe_nonneg β)
  have hx : Continuous (fun y : Torus2 => x - y) := continuous_const.sub continuous_id
  have hintF {f : Torus2 → F} (hf : Continuous f) : Integrable f :=
    integrable_of_continuous_torus hf
  have hintR {f : Torus2 → ℝ} (hf : Continuous f) : Integrable f :=
    integrable_of_continuous_torus hf
  have hprodF {f : Torus2 × Torus2 → F} (hf : Continuous f) :
      Integrable f ((volume : Measure Torus2).prod volume) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hprodR {f : Torus2 × Torus2 → ℝ} (hf : Continuous f) :
      Integrable f ((volume : Measure Torus2).prod volume) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- Hölder increment
  have hHol (y w : Torus2) :
      ‖(M y - M w) (v w)‖ ≤ L * ‖y - w‖ ^ (β : ℝ) * ‖v‖ := by
    have h1 : ‖M y - M w‖ ≤ L * ‖y - w‖ ^ (β : ℝ) := by
      simpa only [dist_eq_norm] using hM.dist_le y w
    calc ‖(M y - M w) (v w)‖ ≤ ‖M y - M w‖ * ‖v w‖ := (M y - M w).le_opNorm _
      _ ≤ (L * ‖y - w‖ ^ (β : ℝ)) * ‖v‖ :=
        mul_le_mul h1 (v.norm_coe_le_norm w) (norm_nonneg _)
          (mul_nonneg L.coe_nonneg (Real.rpow_nonneg (norm_nonneg _) _))
  -- Step 1: kernel form of `H_r v`, with `M y` passed inside
  have hHv (y : Torus2) :
      M y (flatHeatEvolution r v y) = ∫ w, torusHeatKernel r (y - w) • M y (v w) := by
    have hi : Integrable (fun w => torusHeatKernel r (y - w) • v w) :=
      integrable_of_continuous_torus
        ((hKr.comp (continuous_const.sub continuous_id)).smul v.continuous)
    rw [flatHeatEvolution_apply_pos_kernel_sub hr, ← (M y).integral_comp_comm hi]
    simp only [map_smul]
  -- Step 2: Fubini
  have hswap :
      (∫ y, torusHeatKernel t (x - y) • M y (flatHeatEvolution r v y)) =
        ∫ w, ∫ y, (torusHeatKernel t (x - y) * torusHeatKernel r (y - w)) • M y (v w) := by
    have hF : Integrable (Function.uncurry fun y w =>
        (torusHeatKernel t (x - y) * torusHeatKernel r (y - w)) • M y (v w))
        ((volume : Measure Torus2).prod volume) :=
      hprodF (((hKt.comp (continuous_const.sub continuous_fst)).mul
        (hKr.comp (continuous_fst.sub continuous_snd))).smul
        ((hMc.comp continuous_fst).clm_apply (v.continuous.comp continuous_snd)))
    rw [← integral_integral_swap hF]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [hHv, ← integral_smul, smul_smul]
  -- Step 3: inner identity via the shifted semigroup law
  have hinner (w : Torus2) :
      (∫ y, (torusHeatKernel t (x - y) * torusHeatKernel r (y - w)) • M y (v w)) =
        (∫ y, (torusHeatKernel t (x - y) * torusHeatKernel r (y - w)) •
            (M y - M w) (v w)) +
          torusHeatKernel (t + r) (x - w) • M w (v w) := by
    have hkw : Continuous (fun y => torusHeatKernel t (x - y) * torusHeatKernel r (y - w)) :=
      (hKt.comp hx).mul (hKr.comp (continuous_id.sub continuous_const))
    have h1 := hintF (hkw.smul ((hMc.sub continuous_const).clm_apply continuous_const) :
      Continuous (fun y => (torusHeatKernel t (x - y) * torusHeatKernel r (y - w)) •
        (M y - M w) (v w)))
    have h2 := hintF (hkw.smul continuous_const :
      Continuous (fun y => (torusHeatKernel t (x - y) * torusHeatKernel r (y - w)) •
        M w (v w)))
    rw [← integral_torusHeatKernel_sub_mul_sub ht hr x w, ← integral_smul_const]
    calc
      _ = ∫ y, ((torusHeatKernel t (x - y) * torusHeatKernel r (y - w)) •
          (M y - M w) (v w)) +
          (torusHeatKernel t (x - y) * torusHeatKernel r (y - w)) • M w (v w) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [sub_apply, smul_sub, sub_add_cancel]
      _ = _ := integral_add h1 h2
  -- Step 4: exact identity
  have hG : Integrable (fun w => ∫ y, (torusHeatKernel t (x - y) *
      torusHeatKernel r (y - w)) • (M y - M w) (v w)) :=
    (hprodF (((hKt.comp (continuous_const.sub continuous_snd)).mul
      (hKr.comp (continuous_snd.sub continuous_fst))).smul
      (((hMc.comp continuous_snd).sub (hMc.comp continuous_fst)).clm_apply
        (v.continuous.comp continuous_fst)) :
      Continuous (fun p : Torus2 × Torus2 =>
        (torusHeatKernel t (x - p.2) * torusHeatKernel r (p.2 - p.1)) •
          (M p.2 - M p.1) (v p.1)))).integral_prod_left
  have hT1 : Integrable (fun y => torusHeatKernel t (x - y) • M y (v y)) :=
    hintF ((hKt.comp hx).smul (hMc.clm_apply v.continuous))
  have hT2 : Integrable (fun y => torusHeatKernel t (x - y) • M y (flatHeatEvolution r v y)) :=
    hintF ((hKt.comp hx).smul (hMc.clm_apply (flatHeatEvolution r v).continuous))
  have hB2 : Integrable (fun w => torusHeatKernel (t + r) (x - w) • M w (v w)) :=
    hintF ((hKtr.comp hx).smul (hMc.clm_apply v.continuous))
  have hident :
      (∫ y, torusHeatKernel t (x - y) • M y (v y - flatHeatEvolution r v y)) =
        (∫ w, (torusHeatKernel t (x - w) - torusHeatKernel (t + r) (x - w)) • M w (v w)) -
          ∫ w, ∫ y, (torusHeatKernel t (x - y) * torusHeatKernel r (y - w)) •
            (M y - M w) (v w) := by
    have hsplit : (∫ y, torusHeatKernel t (x - y) • M y (v y - flatHeatEvolution r v y)) =
        (∫ y, torusHeatKernel t (x - y) • M y (v y)) -
          ∫ y, torusHeatKernel t (x - y) • M y (flatHeatEvolution r v y) := by
      rw [← integral_sub hT1 hT2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [map_sub, smul_sub]
    have hsub : (∫ w, (torusHeatKernel t (x - w) - torusHeatKernel (t + r) (x - w)) •
          M w (v w)) =
        (∫ w, torusHeatKernel t (x - w) • M w (v w)) -
          ∫ w, torusHeatKernel (t + r) (x - w) • M w (v w) := by
      rw [← integral_sub hT1 hB2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      simp only [sub_smul]
    rw [hsplit, hswap]
    simp_rw [hinner]
    rw [integral_add hG hB2, hsub]
    abel
  -- Step 5a: time-difference term
  have hbound1 :
      ‖∫ w, (torusHeatKernel t (x - w) - torusHeatKernel (t + r) (x - w)) • M w (v w)‖ ≤
        (∫ z, |torusHeatKernel t z - torusHeatKernel (t + r) z|) * (B * ‖v‖) := by
    have hD : Continuous (fun z => |torusHeatKernel t z - torusHeatKernel (t + r) z|) :=
      (hKt.sub hKtr).abs
    calc _ ≤ ∫ w, |torusHeatKernel t (x - w) - torusHeatKernel (t + r) (x - w)| *
            (B * ‖v‖) := by
          refine norm_integral_le_of_norm_le (hintR ((hD.comp hx).mul continuous_const))
            (Filter.Eventually.of_forall fun w => ?_)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (((M w).le_opNorm _).trans
            (mul_le_mul (hB w) (v.norm_coe_le_norm w) (norm_nonneg _) hB0)) (abs_nonneg _)
      _ = _ := by
          rw [integral_mul_const]
          congr 1
          exact integral_sub_left_eq_self
            (fun z => |torusHeatKernel t z - torusHeatKernel (t + r) z|) volume x
  -- Step 5b: commutator term
  have hm (y : Torus2) :
      (∫ w, torusHeatKernel r (y - w) * ‖y - w‖ ^ (β : ℝ)) =
        ∫ z, torusHeatKernel r z * ‖z‖ ^ (β : ℝ) :=
    integral_sub_left_eq_self (fun z => torusHeatKernel r z * ‖z‖ ^ (β : ℝ)) volume y
  have hKint : (∫ y, torusHeatKernel t (x - y)) = 1 :=
    (integral_sub_left_eq_self (fun z => torusHeatKernel t z) volume x).trans
      (integral_torusHeatKernel ht)
  have hbound2 :
      ‖∫ w, ∫ y, (torusHeatKernel t (x - y) * torusHeatKernel r (y - w)) •
          (M y - M w) (v w)‖ ≤
        L * (∫ z, torusHeatKernel r z * ‖z‖ ^ (β : ℝ)) * ‖v‖ := by
    have hc : Continuous (fun p : Torus2 × Torus2 =>
        (torusHeatKernel t (x - p.2) * torusHeatKernel r (p.2 - p.1)) *
          (L * ‖p.2 - p.1‖ ^ (β : ℝ) * ‖v‖)) :=
      ((hKt.comp (continuous_const.sub continuous_snd)).mul
        (hKr.comp (continuous_snd.sub continuous_fst))).mul
        ((continuous_const.mul (hpow.comp (continuous_snd.sub continuous_fst))).mul
          continuous_const)
    calc _ ≤ ∫ w, ∫ y, (torusHeatKernel t (x - y) * torusHeatKernel r (y - w)) *
            (L * ‖y - w‖ ^ (β : ℝ) * ‖v‖) := by
          refine norm_integral_le_of_norm_le (hprodR hc).integral_prod_left
            (Filter.Eventually.of_forall fun w => ?_)
          have hcw : Continuous (fun y => (torusHeatKernel t (x - y) *
              torusHeatKernel r (y - w)) * (L * ‖y - w‖ ^ (β : ℝ) * ‖v‖)) :=
            ((hKt.comp hx).mul (hKr.comp (continuous_id.sub continuous_const))).mul
              ((continuous_const.mul (hpow.comp (continuous_id.sub continuous_const))).mul
                continuous_const)
          refine norm_integral_le_of_norm_le (hintR hcw)
            (Filter.Eventually.of_forall fun y => ?_)
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hKt0 _) (hKr0 _))]
          exact mul_le_mul_of_nonneg_left (hHol y w) (mul_nonneg (hKt0 _) (hKr0 _))
      _ = ∫ y, ∫ w, (torusHeatKernel t (x - y) * torusHeatKernel r (y - w)) *
            (L * ‖y - w‖ ^ (β : ℝ) * ‖v‖) := by
          have hR : Integrable (Function.uncurry fun y w =>
              (torusHeatKernel t (x - y) * torusHeatKernel r (y - w)) *
                (L * ‖y - w‖ ^ (β : ℝ) * ‖v‖)) ((volume : Measure Torus2).prod volume) :=
            hprodR (((hKt.comp (continuous_const.sub continuous_fst)).mul
              (hKr.comp (continuous_fst.sub continuous_snd))).mul
              ((continuous_const.mul (hpow.comp (continuous_fst.sub continuous_snd))).mul
                continuous_const))
          exact (integral_integral_swap hR).symm
      _ = ∫ y, torusHeatKernel t (x - y) *
            (L * (∫ z, torusHeatKernel r z * ‖z‖ ^ (β : ℝ)) * ‖v‖) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          have hfun : (fun w => (torusHeatKernel t (x - y) * torusHeatKernel r (y - w)) *
              (L * ‖y - w‖ ^ (β : ℝ) * ‖v‖)) =
              fun w => (torusHeatKernel t (x - y) * (L * ‖v‖)) *
                (torusHeatKernel r (y - w) * ‖y - w‖ ^ (β : ℝ)) := by
            funext w
            ring
          change (∫ w, (torusHeatKernel t (x - y) * torusHeatKernel r (y - w)) *
              (L * ‖y - w‖ ^ (β : ℝ) * ‖v‖)) =
            torusHeatKernel t (x - y) *
              (L * (∫ z, torusHeatKernel r z * ‖z‖ ^ (β : ℝ)) * ‖v‖)
          rw [hfun, integral_const_mul, hm y]
          ring
      _ = L * (∫ z, torusHeatKernel r z * ‖z‖ ^ (β : ℝ)) * ‖v‖ := by
          rw [integral_mul_const, hKint, one_mul]
  rw [hident]
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ (∫ z, |torusHeatKernel t z - torusHeatKernel (t + r) z|) * (B * ‖v‖) +
        L * (∫ z, torusHeatKernel r z * ‖z‖ ^ (β : ℝ)) * ‖v‖ := add_le_add hbound1 hbound2
    _ = _ := by ring

/-- Chord bound on one circle factor: `‖a‖² ≤ (π²/2)(1 - Re e(a))`. -/
private theorem addCircle_norm_sq_le_one_sub_re_fourier_one (a : AddCircle (2 * Real.pi)) :
    ‖a‖ ^ 2 ≤ Real.pi ^ 2 / 2 * (1 - (fourier 1 a).re) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  obtain ⟨y, hy⟩ : ∃ y : ℝ,
      y = x - (round ((2 * Real.pi)⁻¹ * x) : ℤ) * (2 * Real.pi) := ⟨_, rfl⟩
  have hnorm : ‖(x : AddCircle (2 * Real.pi))‖ = |y| := by
    rw [hy]
    exact AddCircle.norm_eq (p := 2 * Real.pi) (x := x)
  have hhalf : |y| ≤ Real.pi := by
    have h := AddCircle.norm_le_half_period (p := 2 * Real.pi)
      (x := (x : AddCircle (2 * Real.pi))) hp
    rw [hnorm, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h
    linarith
  have hcosy : Real.cos y = Real.cos x := by
    rw [hy]
    exact Real.cos_sub_int_mul_two_pi x _
  have hre : (fourier 1 (x : AddCircle (2 * Real.pi))).re = Real.cos x := by
    rw [fourier_coe_apply]
    convert Complex.exp_ofReal_mul_I_re x using 3
    have hT : (((2 * Real.pi : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp
    rw [div_eq_iff hT]
    push_cast
    ring
  have hchord : y ^ 2 ≤ Real.pi ^ 2 / 2 * (1 - Real.cos y) := by
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = |y| / 2 := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := by rw [hu]; positivity
    have hu1 : u ≤ Real.pi / 2 := by rw [hu]; linarith
    have hsin : 2 / Real.pi * u ≤ Real.sin u := Real.mul_le_sin hu0 hu1
    have hsq : (2 / Real.pi * u) ^ 2 ≤ Real.sin u ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin 2
    have hcos : Real.cos y = 1 - 2 * Real.sin u ^ 2 := by
      rw [← Real.cos_abs y, show |y| = 2 * u by rw [hu]; ring, Real.cos_two_mul]
      have := Real.sin_sq_add_cos_sq u
      linarith
    have hyu : y ^ 2 = 4 * u ^ 2 := by rw [hu, div_pow, sq_abs]; ring
    have hkey : (2 / Real.pi * u) ^ 2 * Real.pi ^ 2 = 4 * u ^ 2 := by
      calc (2 / Real.pi * u) ^ 2 * Real.pi ^ 2 = (2 / Real.pi * Real.pi * u) ^ 2 := by ring
        _ = 4 * u ^ 2 := by rw [div_mul_cancel₀ (2 : ℝ) Real.pi_ne_zero]; ring
    have h := mul_le_mul_of_nonneg_right hsq (sq_nonneg Real.pi)
    rw [hcos, hyu]
    nlinarith
  rw [hnorm, sq_abs, hre, ← hcosy]
  exact hchord

/-- Sup-norm square on the torus against the first-mode loss. -/
private theorem torus2_norm_sq_le_firstModeLoss (z : Torus2) :
    ‖z‖ ^ 2 ≤ Real.pi ^ 2 / 2 * ∑ j : Fin 2, (1 - (fourier 1 (z j)).re) := by
  have hS : 0 ≤ ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by positivity
  have hle : ‖z‖ ≤ Real.sqrt (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 (Fin.forall_fin_two.2
      ⟨(le_abs_self _).trans (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))),
       (le_abs_self _).trans (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))⟩)
  calc ‖z‖ ^ 2 ≤ Real.sqrt (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := Real.sq_sqrt hS
    _ ≤ _ := by
      rw [Fin.sum_univ_two, mul_add]
      exact add_le_add (addCircle_norm_sq_le_one_sub_re_fourier_one (z 0))
        (addCircle_norm_sq_le_one_sub_re_fourier_one (z 1))

/-- The total first-mode loss of the mass-one kernel. -/
private theorem integral_torusHeatKernel_mul_firstModeSum {t : ℝ} (ht : 0 < t) :
    (∫ y : Torus2, torusHeatKernel t y * ∑ j : Fin 2, (1 - (fourier 1 (y j)).re)) =
      2 * (1 - Real.exp (-t)) := by
  let K := torusHeatKernel t
  have hK : Continuous K := continuous_torusHeatKernel ht
  have hmoment (j : Fin 2) : Continuous (fun y : Torus2 => K y * (fourier 1 (y j)).re) :=
    hK.mul (Complex.continuous_re.comp ((fourier 1).continuous.comp (continuous_apply j)))
  have hi {g : Torus2 → ℝ} (hg : Continuous g) : Integrable g :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hterm (j : Fin 2) :
      (∫ y : Torus2, K y - K y * (fourier 1 (y j)).re) = 1 - Real.exp (-t) := by
    rw [integral_sub (hi hK) (hi (hmoment j))]
    dsimp only [K]
    rw [integral_torusHeatKernel ht, integral_torusHeatKernel_mul_re_fourier_one ht]
  change (∫ y : Torus2, K y * ∑ j : Fin 2, (1 - (fourier 1 (y j)).re)) = _
  simp_rw [Finset.mul_sum, mul_sub, mul_one]
  rw [integral_finsetSum]
  · simp_rw [hterm]
    rw [Fin.sum_univ_two]
    ring
  · intro j _
    exact hi (hK.sub (hmoment j))

/-- Second distance moment of the torus heat kernel. -/
theorem integral_torusHeatKernel_mul_norm_sq_le {r : ℝ} (hr : 0 < r) :
    (∫ z : Torus2, torusHeatKernel r z * ‖z‖ ^ 2) ≤ Real.pi ^ 2 * r := by
  have hK : Continuous (torusHeatKernel r) := continuous_torusHeatKernel hr
  have hi {g : Torus2 → ℝ} (hg : Continuous g) : Integrable g :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hloss : Continuous (fun z : Torus2 => ∑ j : Fin 2, (1 - (fourier 1 (z j)).re)) :=
    continuous_finsetSum _ fun j _ => continuous_const.sub
      (Complex.continuous_re.comp ((fourier 1).continuous.comp (continuous_apply j)))
  calc (∫ z : Torus2, torusHeatKernel r z * ‖z‖ ^ 2)
      ≤ ∫ z : Torus2, Real.pi ^ 2 / 2 *
          (torusHeatKernel r z * ∑ j : Fin 2, (1 - (fourier 1 (z j)).re)) := by
        refine integral_mono (hi (hK.mul (continuous_norm.pow 2)))
          (hi (continuous_const.mul (hK.mul hloss))) fun z => ?_
        change torusHeatKernel r z * ‖z‖ ^ 2 ≤ Real.pi ^ 2 / 2 *
          (torusHeatKernel r z * ∑ j : Fin 2, (1 - (fourier 1 (z j)).re))
        exact (mul_le_mul_of_nonneg_left (torus2_norm_sq_le_firstModeLoss z)
          (torusHeatKernel_pos hr z).le).trans_eq (by ring)
    _ = Real.pi ^ 2 / 2 * (2 * (1 - Real.exp (-r))) := by
        rw [integral_const_mul, integral_torusHeatKernel_mul_firstModeSum hr]
    _ ≤ Real.pi ^ 2 * r := by
        have h1 : 1 - Real.exp (-r) ≤ r := by linarith [Real.add_one_le_exp (-r)]
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg Real.pi)
        linarith

/-- Fractional distance moment of the torus heat kernel, `0 < β ≤ 2`. -/
theorem integral_torusHeatKernel_mul_norm_rpow_le {r β : ℝ} (hr : 0 < r) (hβ0 : 0 < β)
    (hβ2 : β ≤ 2) :
    (∫ z : Torus2, torusHeatKernel r z * ‖z‖ ^ β) ≤ Real.pi ^ 2 * r ^ (β / 2) := by
  have hθ0 : 0 < β / 2 := by positivity
  have hθ1 : β / 2 ≤ 1 := by linarith
  have hpt (z : Torus2) : ‖z‖ ^ β ≤
      (1 - β / 2) * r ^ (β / 2) + β / 2 * r ^ (β / 2 - 1) * ‖z‖ ^ 2 := by
    have h := rpow_le_tangent_aux hθ0 hθ1 hr (sq_nonneg ‖z‖)
    have he : (‖z‖ ^ 2) ^ (β / 2) = ‖z‖ ^ β := by
      rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg z)]
      congr 1
      ring
    rwa [he] at h
  have hK : Continuous (torusHeatKernel r) := continuous_torusHeatKernel hr
  have hi {g : Torus2 → ℝ} (hg : Continuous g) : Integrable g :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc1 : Continuous (fun z : Torus2 => (1 - β / 2) * r ^ (β / 2) * torusHeatKernel r z) :=
    continuous_const.mul hK
  have hc2 : Continuous (fun z : Torus2 =>
      β / 2 * r ^ (β / 2 - 1) * (torusHeatKernel r z * ‖z‖ ^ 2)) :=
    continuous_const.mul (hK.mul (continuous_norm.pow 2))
  have hA : 0 ≤ β / 2 * r ^ (β / 2 - 1) := mul_nonneg hθ0.le (Real.rpow_nonneg hr.le _)
  have hm2 := mul_le_mul_of_nonneg_left (integral_torusHeatKernel_mul_norm_sq_le hr) hA
  have hR : r ^ (β / 2 - 1) * r = r ^ (β / 2) := by
    rw [Real.rpow_sub_one hr.ne', div_mul_cancel₀ _ hr.ne']
  have hpi : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  have hcoef : 1 - β / 2 + β / 2 * Real.pi ^ 2 ≤ Real.pi ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hθ1) (sub_nonneg.2 hpi)]
  calc (∫ z : Torus2, torusHeatKernel r z * ‖z‖ ^ β)
      ≤ ∫ z : Torus2, ((1 - β / 2) * r ^ (β / 2) * torusHeatKernel r z +
          β / 2 * r ^ (β / 2 - 1) * (torusHeatKernel r z * ‖z‖ ^ 2)) := by
        refine integral_mono (hi (hK.mul (continuous_norm.rpow_const fun _ => Or.inr hβ0.le)))
          (hi (hc1.add hc2)) fun z => ?_
        change torusHeatKernel r z * ‖z‖ ^ β ≤ (1 - β / 2) * r ^ (β / 2) * torusHeatKernel r z +
          β / 2 * r ^ (β / 2 - 1) * (torusHeatKernel r z * ‖z‖ ^ 2)
        exact (mul_le_mul_of_nonneg_left (hpt z) (torusHeatKernel_pos hr z).le).trans_eq
          (by ring)
    _ = (1 - β / 2) * r ^ (β / 2) +
          β / 2 * r ^ (β / 2 - 1) * ∫ z : Torus2, torusHeatKernel r z * ‖z‖ ^ 2 := by
        rw [integral_add (hi hc1) (hi hc2), integral_const_mul, integral_const_mul,
          integral_torusHeatKernel hr, mul_one]
    _ ≤ (1 - β / 2) * r ^ (β / 2) + β / 2 * r ^ (β / 2 - 1) * (Real.pi ^ 2 * r) := by
        linarith
    _ = (1 - β / 2 + β / 2 * Real.pi ^ 2) * r ^ (β / 2) := by
        linear_combination (β / 2 * Real.pi ^ 2) * hR
    _ ≤ Real.pi ^ 2 * r ^ (β / 2) :=
        mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hr.le _)

end HolderMultiplier

/-! ### Time increments of the flat heat kernel in `L¹` -/

section HeatKernelTimeIncrement

open Set

/-- Time-increment `L¹` bound for the circle heat kernel on the period cell `[0, 2π]`,
from the pointwise time FTC, Fubini on the compact time slab, and the second-derivative
scaling `∫₀^{2π} |∂ₓ² kₛ| ≤ C s⁻¹`. -/
theorem exists_intervalIntegral_abs_circleHeatKernel_add_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t r : ℝ, 0 < t → 0 ≤ r →
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        |circleHeatKernel (t + r) (x : AddCircle (2 * Real.pi)) -
          circleHeatKernel t (x : AddCircle (2 * Real.pi))|) ≤ C * r / t := by
  obtain ⟨C, hC, hbound⟩ := exists_integral_norm_iteratedDeriv_circleHeatKernel_le 2
  refine ⟨C, hC, fun t r ht hr => ?_⟩
  have hP : (0 : ℝ) < 2 * Real.pi := by positivity
  have htr : t ≤ t + r := le_add_of_nonneg_right hr
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  let G : ℝ × ℝ → ℝ := fun q => circleHeatKernel q.1 (q.2 : AddCircle (2 * Real.pi))
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G (Ioi (0 : ℝ) ×ˢ univ) := contDiffOn_circleHeatKernel_lift
  have hD : ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ G q (1, 0)) (Ioi (0 : ℝ) ×ˢ univ) :=
    (hG.continuousOn_fderiv_of_isOpen hopen (by simp)).clm_apply continuousOn_const
  have hderiv (s x : ℝ) (hs : 0 < s) :
      HasDerivAt (fun u => circleHeatKernel u (x : AddCircle (2 * Real.pi)))
        (fderiv ℝ G (s, x) (1, 0)) s := by
    have h := (hG.differentiableOn (by simp) (s, x) ⟨hs, mem_univ _⟩).differentiableAt
      (hopen.mem_nhds ⟨hs, mem_univ _⟩)
    exact h.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))
  have hkx (s : ℝ) (hs : 0 < s) :
      Continuous fun x : ℝ => circleHeatKernel s (x : AddCircle (2 * Real.pi)) :=
    continuousOn_univ.mp (hG.continuousOn.comp
      ((continuous_const (y := s)).prodMk continuous_id).continuousOn
      (fun x _ => ⟨hs, mem_univ _⟩))
  have hswap : ContinuousOn (fun q : ℝ × ℝ => |fderiv ℝ G (q.2, q.1) (1, 0)|)
      (Icc 0 (2 * Real.pi) ×ˢ Icc t (t + r)) :=
    continuous_abs.comp_continuousOn (hD.comp continuous_swap.continuousOn
      (fun q hq => ⟨lt_of_lt_of_le ht hq.2.1, mem_univ _⟩))
  -- pointwise interval FTC in time
  have hpt (x : ℝ) :
      |circleHeatKernel (t + r) (x : AddCircle (2 * Real.pi)) -
          circleHeatKernel t (x : AddCircle (2 * Real.pi))| ≤
        ∫ s in Ioc t (t + r), |fderiv ℝ G (s, x) (1, 0)| := by
    have hpos (s : ℝ) (hs : s ∈ uIcc t (t + r)) : 0 < s := by
      rw [uIcc_of_le htr] at hs
      exact lt_of_lt_of_le ht hs.1
    have hcont : ContinuousOn (fun s => fderiv ℝ G (s, x) (1, 0)) (uIcc t (t + r)) :=
      hD.comp (continuous_id.prodMk (continuous_const (y := x))).continuousOn
        (fun s hs => ⟨hpos s hs, mem_univ _⟩)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hderiv s x (hpos s hs)) hcont.intervalIntegrable
    rw [← intervalIntegral.integral_of_le htr, ← hFTC]
    exact intervalIntegral.abs_integral_le_integral_abs htr
  -- joint integrability on the positive compact time slab
  have hF : Integrable (Function.uncurry fun x s => |fderiv ℝ G (s, x) (1, 0)|)
      ((volume.restrict (Ioc 0 (2 * Real.pi))).prod (volume.restrict (Ioc t (t + r)))) := by
    rw [Measure.prod_restrict]
    exact (hswap.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hleft : IntegrableOn (fun x : ℝ =>
      |circleHeatKernel (t + r) (x : AddCircle (2 * Real.pi)) -
        circleHeatKernel t (x : AddCircle (2 * Real.pi))|) (Ioc 0 (2 * Real.pi)) :=
    ((continuous_abs.comp ((hkx (t + r) (by linarith)).sub (hkx t ht))).intervalIntegrable
      0 (2 * Real.pi)).1
  -- derivative L¹ time decay on the period cell
  have hinner (s : ℝ) (hs : t ≤ s) :
      (∫ x in Ioc 0 (2 * Real.pi), |fderiv ℝ G (s, x) (1, 0)|) ≤ C / t := by
    have hs0 : 0 < s := lt_of_lt_of_le ht hs
    have heq : (fun x : ℝ => |fderiv ℝ G (s, x) (1, 0)|) = fun x =>
        ‖iteratedDeriv 2 (fun y : ℝ => circleHeatKernel s (y : AddCircle (2 * Real.pi))) x‖ := by
      funext x
      rw [Real.norm_eq_abs, ← deriv_circleHeatKernel s x hs0, (hderiv s x hs0).deriv]
    rw [← intervalIntegral.integral_of_le hP.le, heq]
    calc _ ≤ C * s ^ (-((2 : ℕ) : ℝ) / 2) := hbound s hs0
      _ = C / s := by
        rw [show (-((2 : ℕ) : ℝ) / 2) = (-1 : ℝ) by norm_num, Real.rpow_neg_one,
          div_eq_mul_inv]
      _ ≤ C / t := div_le_div_of_nonneg_left hC ht hs
  calc _ = ∫ x in Ioc 0 (2 * Real.pi),
          |circleHeatKernel (t + r) (x : AddCircle (2 * Real.pi)) -
            circleHeatKernel t (x : AddCircle (2 * Real.pi))| :=
        intervalIntegral.integral_of_le hP.le
    _ ≤ ∫ x in Ioc 0 (2 * Real.pi), ∫ s in Ioc t (t + r), |fderiv ℝ G (s, x) (1, 0)| :=
        integral_mono hleft hF.integral_prod_left hpt
    _ = ∫ s in Ioc t (t + r), ∫ x in Ioc 0 (2 * Real.pi), |fderiv ℝ G (s, x) (1, 0)| :=
        integral_integral_swap hF
    _ ≤ ∫ s in Ioc t (t + r), C / t := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun s =>
          integral_nonneg fun x => abs_nonneg _) (integrable_const _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hinner s hs.1.le
    _ = C * r / t := by
        rw [← intervalIntegral.integral_of_le htr, intervalIntegral.integral_const, smul_eq_mul]
        ring

/-- `L¹` time-increment bound for the flat torus heat kernel: the crude bound `2` from
positivity and unit mass, and `C r / t` from the separable product structure. -/
theorem exists_integral_abs_torusHeatKernel_add_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t r : ℝ, 0 < t → 0 ≤ r →
      (∫ z : Torus2, |torusHeatKernel (t + r) z - torusHeatKernel t z|) ≤
        min 2 (C * r / t) := by
  obtain ⟨C, hC, hcircle⟩ := exists_intervalIntegral_abs_circleHeatKernel_add_sub_le
  refine ⟨2 * C, by positivity, fun t r ht hr => ?_⟩
  have htr : 0 < t + r := by linarith
  have hKint (s : ℝ) (hs : 0 < s) : Integrable (circleHeatKernel s) := by
    by_contra h
    have h1 := integral_circleHeatKernel s hs
    rw [integral_undef h] at h1
    exact zero_ne_one h1
  apply le_min
  · have hc1 := continuous_torusHeatKernel htr
    have hc0 := continuous_torusHeatKernel ht
    calc (∫ z : Torus2, |torusHeatKernel (t + r) z - torusHeatKernel t z|)
        ≤ ∫ z : Torus2, (torusHeatKernel (t + r) z + torusHeatKernel t z) := by
          refine integral_mono (integrable_of_continuous_torus (continuous_abs.comp (hc1.sub hc0)))
            (integrable_of_continuous_torus (hc1.add hc0)) fun z => ?_
          have ha := torusHeatKernel_pos htr z
          have hb := torusHeatKernel_pos ht z
          exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
      _ = 2 := by
          rw [integral_add (integrable_of_continuous_torus hc1)
              (integrable_of_continuous_torus hc0),
            integral_torusHeatKernel htr, integral_torusHeatKernel ht]
          norm_num
  · let e := MeasurableEquiv.piFinTwo (fun _ => AddCircle (2 * Real.pi))
    have he : MeasurePreserving e (volume : Measure Torus2) (volume.prod volume) :=
      volume_preserving_piFinTwo (fun _ => AddCircle (2 * Real.pi))
    have hcomp : (fun z : Torus2 => |torusHeatKernel (t + r) z - torusHeatKernel t z|) =
        (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) =>
          |circleHeatKernel (t + r) p.1 * circleHeatKernel (t + r) p.2 -
            circleHeatKernel t p.1 * circleHeatKernel t p.2|) ∘ e := by
      funext z
      simp only [torusHeatKernel, Fin.prod_univ_two, Function.comp_apply]
      rfl
    rw [hcomp, Function.comp_def,
      he.integral_comp' (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) =>
        |circleHeatKernel (t + r) p.1 * circleHeatKernel (t + r) p.2 -
          circleHeatKernel t p.1 * circleHeatKernel t p.2|)]
    have hDint : Integrable (fun θ : AddCircle (2 * Real.pi) =>
        |circleHeatKernel (t + r) θ - circleHeatKernel t θ|) :=
      ((hKint _ htr).sub (hKint t ht)).abs
    have h1 := hDint.mul_prod (hKint _ htr)
    have h2 := (hKint t ht).mul_prod hDint
    have hbd (p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :
        |circleHeatKernel (t + r) p.1 * circleHeatKernel (t + r) p.2 -
            circleHeatKernel t p.1 * circleHeatKernel t p.2| ≤
          |circleHeatKernel (t + r) p.1 - circleHeatKernel t p.1| *
              circleHeatKernel (t + r) p.2 +
            circleHeatKernel t p.1 *
              |circleHeatKernel (t + r) p.2 - circleHeatKernel t p.2| := by
      have ha := circleHeatKernel_pos (t + r) htr p.2
      have hb := circleHeatKernel_pos t ht p.1
      calc _ = |(circleHeatKernel (t + r) p.1 - circleHeatKernel t p.1) *
              circleHeatKernel (t + r) p.2 +
            circleHeatKernel t p.1 *
              (circleHeatKernel (t + r) p.2 - circleHeatKernel t p.2)| := by
            congr 1
            ring
        _ ≤ _ := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
    have hcell : (∫ θ : AddCircle (2 * Real.pi),
        |circleHeatKernel (t + r) θ - circleHeatKernel t θ|) ≤ C * r / t := by
      rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]
      exact hcircle t r ht hr
    calc _ ≤ ∫ p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi),
          (|circleHeatKernel (t + r) p.1 - circleHeatKernel t p.1| *
              circleHeatKernel (t + r) p.2 +
            circleHeatKernel t p.1 *
              |circleHeatKernel (t + r) p.2 - circleHeatKernel t p.2|) ∂(volume.prod volume) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => abs_nonneg _)
            (h1.add h2) (Filter.Eventually.of_forall hbd)
      _ = (∫ θ, |circleHeatKernel (t + r) θ - circleHeatKernel t θ|) *
            (∫ θ, circleHeatKernel (t + r) θ) +
          (∫ θ, circleHeatKernel t θ) *
            ∫ θ, |circleHeatKernel (t + r) θ - circleHeatKernel t θ| := by
          rw [integral_add h1 h2,
            integral_prod_mul (fun θ : AddCircle (2 * Real.pi) =>
              |circleHeatKernel (t + r) θ - circleHeatKernel t θ|) (circleHeatKernel (t + r)),
            integral_prod_mul (circleHeatKernel t) (fun θ : AddCircle (2 * Real.pi) =>
              |circleHeatKernel (t + r) θ - circleHeatKernel t θ|)]
      _ = 2 * ∫ θ, |circleHeatKernel (t + r) θ - circleHeatKernel t θ| := by
          rw [integral_circleHeatKernel _ htr, integral_circleHeatKernel _ ht]
          ring
      _ ≤ 2 * (C * r / t) := mul_le_mul_of_nonneg_left hcell (by norm_num)
      _ = 2 * C * r / t := by ring

end HeatKernelTimeIncrement

end YangMillsGlobal

end
