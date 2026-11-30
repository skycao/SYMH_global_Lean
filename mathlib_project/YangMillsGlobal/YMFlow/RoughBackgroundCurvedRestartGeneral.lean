/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv
public import YangMillsGlobal.YMFlow.RoughBackgroundAdmissibleGeneral
public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantSmoothing

import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.RoughBackgroundRemainderRunningHessian
import Mathlib.Topology.ContinuousMap.Compact

/-! # Positive-slice restart for the curved heat equation with a general action -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal. A positive-time slice of the actual curvature heat propagation evolves
under the same kernel from that slice. -/
theorem IsCovHeatPropagationCurv.eq_kernelIntegral_of_pos_of_act
    {S : YMHSetting n 𝔤 V} (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    {u₀ : TestDual (OneFormVal E)} {v : ℝ → Torus2 → OneFormVal E}
    (hv : IsCovHeatPropagationCurv S act κ T B u₀ v)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (x : Torus2) :
    v t x = ∫ y, q s y t x (v s y) := by
  have hsT : s < T := hst.trans_le ht
  have hSub : Icc s T ⊆ Ioc 0 T := fun r hr => ⟨hs.trans_le hr.1, hr.2⟩
  have hv₀ : ContDiff ℝ (⊤ : ℕ∞) (v s ∘ torusProj) :=
    contDiff_torusLift_slice hv.1.1 ⟨hs, hsT.le⟩
  obtain ⟨w, hw, hw₀, hwq⟩ := hq.2 s ⟨hs, hsT⟩ (v s) hv₀
  have hv' : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc s T) v :=
    ⟨hv.1.1.mono (prod_mono_left hSub),
      fun r hr y => hv.1.2 r (interior_mono hSub hr) y⟩
  have hBs := hB.1.mono (prod_mono_left hSub)
  have hEq := eqOn_isClassicalSolOn_covLapCurv S act hSkew hsT hBs hv' hw hw₀.symm
  exact (congrFun (hEq ⟨hst.le, ht⟩) x).trans (hwq t ⟨hst, ht⟩ x)

private theorem restart_weightedCurvatureGradient01L1_nonneg
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {s t : ℝ} (hst : s ≤ t) :
    0 ≤ weightedCurvatureGradient01L1 S act B s t := by
  apply intervalIntegral.integral_nonneg hst
  intro r _
  exact mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (by positivity) (Real.iSup_nonneg fun _ => norm_nonneg _))

/-- Internal. The actual curvature heat propagation has a weighted first-jet bound from
its own positive-time value bound. -/
theorem exists_weighted_covariantGradient_isCovHeatPropagationCurv_le_of_act :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q →
      ∀ {u₀ : TestDual (OneFormVal E)} {v : ℝ → Torus2 → OneFormVal E},
        IsCovHeatPropagationCurv S act κ T B u₀ v →
      ∃ A : ℝ, 0 ≤ A ∧
        (∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖v t x‖ ≤ A) ∧
        ∀ t ∈ Ioc 0 T, t ≤ 1 → ∀ x : Torus2,
          t ^ ((1 + κ) / 2) * ‖covariantGradientOneForm act (B t) (v t) x‖ ≤
            C * (2 : ℝ) ^ (κ / 2) * curvatureHeatGradientFactor S act B (t / 2) t * A := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_norm_covariantCurvatureHeatGradientIntegral_le (n := n) (𝔨 := 𝔤) (V := V) (E := E)
  refine ⟨Real.sqrt 2 * C, mul_pos (Real.sqrt_pos.2 (by norm_num)) hC, ?_⟩
  intro S act hLie hSkew κ T B hB q hq u₀ v hv
  obtain ⟨M, hM⟩ := hv.2.2
  let A := max M 0
  have hA : 0 ≤ A := le_max_right _ _
  have hVal (r : ℝ) (hr : r ∈ Ioc 0 T) (x : Torus2) : r ^ (κ / 2) * ‖v r x‖ ≤ A :=
    (hM r hr x).trans (le_max_left _ _)
  refine ⟨A, hA, hVal, fun t ht ht₁ x => ?_⟩
  let s := t / 2
  have hs : 0 < s := half_pos ht.1
  have hst : s < t := half_lt_self ht.1
  have hsT : s ∈ Ioc 0 T := ⟨hs, hst.le.trans ht.2⟩
  let g : C(Torus2, OneFormVal E) :=
    ⟨v s, continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hv.1.1 hsT).continuous⟩
  have hpow : 0 < s ^ (κ / 2) := Real.rpow_pos_of_pos hs _
  have hgn : ‖g‖ ≤ A / s ^ (κ / 2) := by
    apply (ContinuousMap.norm_le g (div_nonneg hA hpow.le)).2
    intro y
    change ‖v s y‖ ≤ A / s ^ (κ / 2)
    rw [le_div_iff₀ hpow, mul_comm]
    exact hVal s hsT y
  have hData : s ^ (κ / 2) * ‖g‖ ≤ A := by
    rw [mul_comm]
    exact (le_div_iff₀ hpow).1 hgn
  obtain ⟨J, hJ, hJ'⟩ := exists_covariantCurvatureHeatJet S act hq hs hst ht.2 g
  have hRestart : v t = J.1.1 := funext fun y =>
    (IsCovHeatPropagationCurv.eq_kernelIntegral_of_pos_of_act act hSkew
      hB hq hv hs hst ht.2 y).trans (hJ y).symm
  have hLag : t - s ≤ 1 := (sub_le_self t hs.le).trans ht₁
  have hH := hbound S act hLie hSkew hB hq hs hst ht.2 hLag g x
  let Γ := curvatureHeatGradientFactor S act B s t
  have hΓ : 0 ≤ Γ := mul_nonneg (Real.exp_nonneg _)
    (add_nonneg zero_le_one (restart_weightedCurvatureGradient01L1_nonneg S act B hst.le))
  have htPow : t ^ ((1 + κ) / 2) = t ^ (κ / 2) * Real.sqrt t := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht.1]
    congr 1
    ring
  have htLag : t - s = s := by dsimp only [s]; ring
  have hSplit : t ^ (κ / 2) = (2 : ℝ) ^ (κ / 2) * s ^ (κ / 2) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs.le]
    congr 1
    dsimp only [s]
    ring
  have hSqrt : Real.sqrt t = Real.sqrt 2 * Real.sqrt s := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    dsimp only [s]
    ring
  rw [hRestart, hJ' x]
  calc
    _ ≤ t ^ ((1 + κ) / 2) * (C * Γ * ‖g‖ / Real.sqrt (t - s)) :=
      mul_le_mul_of_nonneg_left hH (Real.rpow_nonneg ht.1.le _)
    _ = Real.sqrt 2 * C * (2 : ℝ) ^ (κ / 2) * Γ * (s ^ (κ / 2) * ‖g‖) := by
      rw [htPow, htLag, hSplit, hSqrt]
      field_simp [(Real.sqrt_pos.2 hs).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hData (by positivity)

private theorem restart_enorm_le_eLpNorm_top {F : Type*} [NormedAddCommGroup F]
    {f : Torus2 → F} (hf : Continuous f) (x : Torus2) : ‖f x‖ₑ ≤ eLpNorm f ⊤ volume := by
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  have hClosed : IsClosed {y : Torus2 | ‖f y‖ₑ ≤ eLpNormEssSup f volume} :=
    isClosed_le hf.enorm continuous_const
  have hAE : {y : Torus2 | ‖f y‖ₑ ≤ eLpNormEssSup f volume} =ᵐ[(volume : Measure Torus2)]
      univ := (ae_le_eLpNormEssSup (f := f) (μ := volume)).mono fun _ hy =>
    propext (iff_true_intro hy)
  change x ∈ {y : Torus2 | ‖f y‖ₑ ≤ eLpNormEssSup f volume}
  rw [hClosed.ae_eq_univ_iff_eq.mp hAE]
  exact mem_univ _

/-- Internal. The rough witness's curvature estimates bound the midpoint gradient factor
uniformly on the positive time interval. -/
theorem curvedDiff_midpointFactor_bound_of_act (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {κ C₀ T K C : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT₁ : T ≤ 1) (hCK : 0 ≤ C * K)
    {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤} {u₀ : TestDual (OneFormVal 𝔤)}
    {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hA : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀)
    (hBs : IsYMFlowOn S (Icc 0 T) Bs) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ t ∈ Ioc 0 T, curvatureHeatGradientFactor S act B (t / 2) t ≤ H := by
  obtain ⟨_, _, _, _, _, ⟨_, _, _, _, hB⟩, _, _, _, _, hBounds, _⟩ := hA
  let J := C * K
  have hJ : 0 ≤ J := hCK
  let c := 2 * ‖act.toContinuousBilinearMap‖
  have hc : 0 ≤ c := by dsimp [c]; positivity
  obtain ⟨M, N, hM, hN, hRef⟩ := exists_uniform_curvature_covDiv_bounds_of_isYMFlowOn_Icc S hB.1 hBs
  let F (A : ℝ → Torus2 → OneFormVal 𝔤) (s : ℝ) (x : Torus2) := curvature S (A s) x 0 1
  let D (A : ℝ → Torus2 → OneFormVal 𝔤) (i : Fin 2) (s : ℝ) :=
    covD S.bracket (A s) i (F A s)
  have hRefF s (hs : s ∈ Ioc 0 T) x : ‖F Bs s x‖ ≤ M := by
    simpa only [F, twoFormNorm_curvature_eq_norm] using (hRef s (Ioc_subset_Icc_self hs) x).1
  have hRefD i s (hs : s ∈ Ioc 0 T) x : ‖D Bs i s x‖ ≤ N := by
    have hd := (hRef s (Ioc_subset_Icc_self hs) x).2
    fin_cases i
    · change ‖covD S.bracket (Bs s) 0 (F Bs s) x‖ ≤ N
      simpa only [F, covDivCurvature_apply_one, norm_neg] using
        (PiLp.norm_apply_le (covDivCurvature S (Bs s) x) (1 : Fin 2)).trans hd
    · change ‖covD S.bracket (Bs s) 1 (F Bs s) x‖ ≤ N
      simpa only [F, covDivCurvature_apply_zero] using
        (PiLp.norm_apply_le (covDivCurvature S (Bs s) x) (0 : Fin 2)).trans hd
  have hFC {A : ℝ → Torus2 → OneFormVal 𝔤} {s : ℝ}
      (h : ContDiff ℝ ∞ (A s ∘ torusProj)) : ContDiff ℝ ∞ (F A s ∘ torusProj) :=
    contDiff_curvature S (by simpa only [ENat.coe_top_add_one] using h) 0 1
  have hDC {A : ℝ → Torus2 → OneFormVal 𝔤} {s : ℝ}
      (h : ContDiff ℝ ∞ (A s ∘ torusProj)) (i : Fin 2) : Continuous (D A i s) :=
    continuous_of_continuous_comp_torusProj
      (contDiff_covD_comp_torusProj S.bracket h (by
        simpa only [ENat.coe_top_add_one] using hFC h) i).continuous
  have hPow {r a b : ℝ} (hr : r ∈ Ioc 0 T) (hab : a ≤ b) : r ^ b ≤ r ^ a :=
    Real.rpow_le_rpow_of_exponent_ge hr.1 (hr.2.trans hT₁) hab
  have hF0 r (hr : r ∈ Ioc 0 T) : eLpNorm (F Bs r) ⊤ volume ≤ ENNReal.ofReal M := by
    have hBs₁ := contDiff_torusLift_slice hBs.1 (Ioc_subset_Icc_self hr)
    rw [eLpNorm_exponent_top
      (continuous_of_continuous_comp_torusProj (hFC hBs₁).continuous).aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (hRefF r hr))
  have hFbound r (hr : r ∈ Ioc 0 T) x : ‖F B r x‖ ≤ (M + 2 * J) * r ^ (-1 : ℝ) := by
    have hBr := contDiff_torusLift_slice hB.2.1.1 hr
    have hr₀ := hr.1
    have hErr : 0 ≤ J * r ^ (-(κ / 2)) * (r ^ (-(1 / 2 : ℝ)) + 1) := by positivity
    have hh : ‖F B r x‖ₑ ≤ ENNReal.ofReal M +
        ENNReal.ofReal (J * r ^ (-(κ / 2)) * (r ^ (-(1 / 2 : ℝ)) + 1)) :=
      (restart_enorm_le_eLpNorm_top
        (continuous_of_continuous_comp_torusProj (hFC hBr).continuous) x).trans
        ((hBounds r hr ⊤ (.inr rfl)).1.trans (add_le_add_left (hF0 r hr) _))
    rw [← ofReal_norm, ← ENNReal.ofReal_add hM hErr] at hh
    have h1 : (1 : ℝ) ≤ r ^ (-1 : ℝ) := by
      simpa only [Real.rpow_zero] using hPow (a := -1) (b := 0) hr (by norm_num)
    refine (ENNReal.ofReal_le_ofReal_iff (add_nonneg hM hErr)).mp hh |>.trans ?_
    rw [mul_add, mul_one, mul_assoc J, ← Real.rpow_add hr.1]
    have h2 := mul_le_mul_of_nonneg_left
      (hPow hr (by linarith : -1 ≤ -(κ / 2) + -(1 / 2))) hCK
    have h3 := mul_le_mul_of_nonneg_left (hPow hr (by linarith : -1 ≤ -(κ / 2))) hCK
    have h4 := mul_le_mul_of_nonneg_left h1 hM
    linarith only [h2, h3, h4]
  have hDbound r (hr : r ∈ Ioc 0 T) i x :
      ‖D B i r x‖ ≤ (2 * N + J * (1 + M)) * r ^ (-(3 / 2 : ℝ)) := by
    have hBs₁ := contDiff_torusLift_slice hBs.1 (Ioc_subset_Icc_self hr)
    have hBr := contDiff_torusLift_slice hB.2.1.1 hr
    have hD0 (j : Fin 2) : eLpNorm (D Bs j r) ⊤ volume ≤ ENNReal.ofReal N := by
      rw [eLpNorm_exponent_top (hDC hBs₁ j).aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (hRefD j r hr))
    have hN0 : (∑ j : Fin 2, eLpNorm (D Bs j r) ⊤ volume) ≤ ENNReal.ofReal (2 * N) := by
      conv_rhs => rw [two_mul, ENNReal.ofReal_add hN hN]
      rw [Fin.sum_univ_two]
      exact add_le_add (hD0 _) (hD0 _)
    have hh : ‖D B i r x‖ₑ ≤ ENNReal.ofReal (2 * N) +
        ENNReal.ofReal (J * r ^ (-(κ / 2))) *
          (ENNReal.ofReal (r ^ (-1 : ℝ)) + ENNReal.ofReal M) :=
      (restart_enorm_le_eLpNorm_top (hDC hBr i) x).trans
      ((Finset.single_le_sum (f := fun j : Fin 2 => eLpNorm (D B j r) ⊤ volume)
        (fun _ _ => zero_le) (Finset.mem_univ i)).trans ((hBounds r hr ⊤ (.inr rfl)).2.trans
        (add_le_add hN0 (mul_le_mul' le_rfl (add_le_add_right (hF0 r hr) _)))))
    have hr₀ := hr.1
    have hJ' : 0 ≤ J * r ^ (-(κ / 2)) := by positivity
    rw [← ofReal_norm, ← ENNReal.ofReal_add (Real.rpow_nonneg hr.1.le _) hM,
      ← ENNReal.ofReal_mul hJ', ← ENNReal.ofReal_add (by positivity) (by positivity)] at hh
    have h1 : (1 : ℝ) ≤ r ^ (-(3 / 2 : ℝ)) := by
      simpa only [Real.rpow_zero] using hPow (a := -(3 / 2)) (b := 0) hr (by norm_num)
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh |>.trans ?_
    rw [mul_add, mul_assoc J, ← Real.rpow_add hr.1]
    have h2 := mul_le_mul_of_nonneg_left
      (hPow hr (by linarith : -(3 / 2) ≤ -(κ / 2) + (-1 : ℝ))) hCK
    have h3 := mul_le_mul_of_nonneg_left
      (hPow hr (by linarith : -(3 / 2) ≤ -(κ / 2))) (mul_nonneg hCK hM)
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * N)
    linarith only [h2, h3, h4]
  let P (s : ℝ) := ⨆ x, ‖curvatureHeatPotential S act (B s) x‖
  let Q (s : ℝ) := ⨆ x, ‖covariantGradient S.bracket (B s) (F B s) x‖
  let H₀ := c * (M + 2 * J)
  let H₁ := 2 * c * (2 * N + J * (1 + M))
  have hH₁ : 0 ≤ H₁ := by dsimp [H₁, c]; positivity
  refine ⟨Real.exp (2 * H₀) * (1 + H₁), by positivity, fun t ht => ?_⟩
  let a := t / 2
  have ha : 0 < a := half_pos ht.1
  have hat : a < t := half_lt_self ht.1
  have hSub : Icc a t ⊆ Ioc 0 T := fun _ hr => ⟨ha.trans_le hr.1, hr.2.trans ht.2⟩
  have hBsub := hB.2.1.1.mono (Set.prod_mono hSub Subset.rfl)
  have hCurv (i j : Fin 2) :
      ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => curvature S (B p.1) (torusProj p.2) i j)
        (Icc a t ×ˢ univ) :=
    contDiffOn_curvature_torusLift S hat (m := (⊤ : ℕ∞)) (by simpa using hBsub) i j
  have hP : ContinuousOn P (Icc a t) := by
    apply continuousOn_iSup_norm_of_torusSlab (F := fun s => curvatureHeatPotential S act (B s))
    have hF (i j : Fin 2) : Continuous (fun p : Icc a t × Torus2 => curvature S (B p.1) p.2 i j) :=
      continuous_torusLift_slab (f := fun r x => curvature S (B r) x i j) (hCurv i j).continuousOn
    exact ((curvatureHeatAction act).continuous.comp
      (continuous_pi fun i => continuous_pi (hF i))).const_smul (2 : ℝ)
  have hQ : ContinuousOn Q (Icc a t) := by
    apply continuousOn_iSup_norm_of_torusSlab
      (F := fun s => covariantGradient S.bracket (B s) (F B s))
    have hD (i : Fin 2) : Continuous (fun p : Icc a t × Torus2 => D B i p.1 p.2) :=
      continuous_torusLift_slab (f := D B i) (contDiffOn_covD_torusLift S.bracket hat (m := 0)
        (hBsub.of_le (by simp)) ((hCurv 0 1).of_le (by simp)) i).continuousOn
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.continuous.comp
      (continuous_pi hD)
  have hLen : t - a = a := by dsimp only [a]; ring
  have hPa : (∫ s in a..t, P s) ≤ H₀ := by
    have hConst : (t - a) * (H₀ * a ^ (-1 : ℝ)) = H₀ := by
      rw [hLen, Real.rpow_neg_one]
      field_simp [ha.ne']
    conv_rhs => rw [← hConst, ← smul_eq_mul, ← intervalIntegral.integral_const]
    refine intervalIntegral.integral_mono_on hat.le (hP.intervalIntegrable_of_Icc hat.le)
      intervalIntegrable_const fun r hr => ciSup_le fun x => ?_
    exact (norm_curvatureHeatPotential_le_component S act (B r) x).trans (by
      change c * ‖F B r x‖ ≤ (c * (M + 2 * J)) * a ^ (-1 : ℝ)
      conv_rhs => rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((hFbound r (hSub hr) x).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos ha hr.1 (by norm_num)) (by positivity))) hc)
  have hQa : weightedCurvatureGradient01L1 S act B a t ≤ H₁ := by
    have ha' : a ^ (1 / 2 : ℝ) * a ^ (-(3 / 2 : ℝ)) = a⁻¹ := by
      rw [← Real.rpow_add ha, show (1 / 2 : ℝ) + -(3 / 2) = -1 by norm_num, Real.rpow_neg_one]
    have hConst : (t - a) * (H₁ * a⁻¹) = H₁ := by
      rw [hLen]
      field_simp [ha.ne']
    unfold weightedCurvatureGradient01L1
    conv_rhs => rw [← hConst, ← smul_eq_mul, ← intervalIntegral.integral_const]
    refine intervalIntegral.integral_mono_on hat.le
      ((((Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn).mul
        (hQ.const_mul c)).intervalIntegrable_of_Icc hat.le)
      intervalIntegrable_const fun r hr => ?_
    have hGrad : Q r ≤ 2 * ((2 * N + J * (1 + M)) * a ^ (-(3 / 2 : ℝ))) := by
      apply ciSup_le
      intro x
      have hDir i := (hDbound r (hSub hr) i x).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ha hr.1 (by norm_num)) (by positivity))
      let m := (2 * N + J * (1 + M)) * a ^ (-(3 / 2 : ℝ))
      have hm : 0 ≤ m := by dsimp [m]; positivity
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have h₀ : ‖D B 0 r x‖ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hDir 0) 2
      have h₁ : ‖D B 1 r x‖ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hDir 1) 2
      change ‖D B 0 r x‖ ^ 2 + ‖D B 1 r x‖ ^ 2 ≤ (2 * m) ^ 2
      nlinarith only [h₀, h₁, sq_nonneg m]
    have hSqrt : Real.sqrt (r - a) ≤ a ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt ((sub_le_sub_right hr.2 a).trans_eq hLen)
    calc
      _ ≤ a ^ (1 / 2 : ℝ) * (c * (2 * ((2 * N + J * (1 + M)) * a ^ (-(3 / 2 : ℝ))))) :=
        mul_le_mul hSqrt (mul_le_mul_of_nonneg_left hGrad hc)
          (mul_nonneg hc (Real.iSup_nonneg fun _ => norm_nonneg _))
          (Real.rpow_nonneg ha.le _)
      _ = H₁ * a⁻¹ := by rw [← ha']; dsimp [H₁]; ring
  have hQnonneg := restart_weightedCurvatureGradient01L1_nonneg S act B hat.le
  unfold curvatureHeatGradientFactor
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hPa (by norm_num)))
    (add_le_add le_rfl hQa) (add_nonneg zero_le_one hQnonneg) (Real.exp_nonneg _)

end YangMillsGlobal.Proofs
