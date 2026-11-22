module

public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantRemainder
public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantSmoothing
public import YangMillsGlobal.YMFlow.RoughBackgroundWeightedForce
public import YangMillsGlobal.Heat.HigherCurvatureKernelGradients

import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.Bracket
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Weighted comparison for the covariant background remainder -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem sqrt_weight_mul_rpow {t : ℝ} (ht : 0 < t) (κ : ℝ) :
    t ^ (κ / 2) * Real.sqrt t = t ^ ((1 + κ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht]
  congr 1
  ring

private theorem weight_mul_remainder_powers {t : ℝ} (ht : 0 < t) (κ M : ℝ) :
    t ^ (κ / 2) * (M ^ 2 * t ^ (1 / 2 - κ) + M ^ 3 * t ^ (1 - 3 * κ / 2)) =
      M ^ 2 * t ^ ((1 - κ) / 2) + M ^ 3 * t ^ (1 - κ) := by
  rw [mul_add]
  congr 1
  · rw [mul_left_comm, ← Real.rpow_add ht]
    congr 2
    ring
  · rw [mul_left_comm, ← Real.rpow_add ht]
    congr 2
    ring

/-- Orders zero and one of the a priori comparison for a background
solution and the linear flow of its datum. The weighted norm bound is
on the perturbation itself. -/
theorem exists_backgroundDeturck_roughRemainder_firstComparison (S : YMHSetting n 𝔤 V)
    {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T T₀ M : ℝ}, 0 ≤ M → T ≤ T₀ → T ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T₀) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
      IsCovHeatKernelCurv S S.bracket T₀ B q →
      ∀ {u₀ : TestDual (OneFormVal 𝔤)} {v : ℝ → Torus2 → OneFormVal 𝔤},
      IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v →
      ∀ (u : ℝ → C(Torus2, OneFormVal 𝔤)), ContinuousOn u (Ioc 0 T) →
      ∀ (U : ℝ → TestDual (OneFormVal 𝔤)), IsContNegHolderOn (-κ) (Icc 0 T) U →
      U 0 = u₀ → (∀ s ∈ Ioc 0 T, IsRepresentedBy (U s) (u s)) →
      (∀ a ∈ Ioo 0 T, ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) =>
        u p.1 (torusProj p.2)) (Icc a T ×ˢ univ)) →
      (∀ s ∈ Ioc 0 T, ∀ x, ‖u s x‖ ≤ M * s ^ (-(κ / 2))) →
      (∀ s ∈ Ioc 0 T, ∀ i j x,
        ‖covD S.bracket (B s) i (fun y => u s y j) x‖ ≤ M * s ^ (-((1 + κ) / 2))) →
      (∀ s ∈ Ioc 0 T, ∀ l i j x,
        ‖covD S.bracket (B s) l (covD S.bracket (B s) i (fun y => u s y j)) x‖ ≤
          M * s ^ (-((2 + κ) / 2))) →
      ∀ (G : ℝ → C(Torus2, OneFormVal 𝔤)), ContinuousOn G (Ioc 0 T) →
      (∀ s ∈ Ioc 0 T, ∀ x, G s x = backgroundDeturckForce S (B s) (u s) x) →
      (∀ s ∈ Ioo 0 T, ∃ P : C(Torus2, OneFormVal 𝔤),
        HasDerivAt u (P + G s) s ∧ ∀ x, P x = covLapCurv S S.bracket (B s) (u s) x) →
      ∀ t ∈ Ioc 0 T, ∀ x, let R := C * curvatureHeatGradientFactor S S.bracket B 0 t *
            (M ^ 2 * t ^ ((1 - κ) / 2) + M ^ 3 * t ^ (1 - κ))
        t ^ (κ / 2) * ‖u t x - v t x‖ ≤ R ∧
          t ^ ((1 + κ) / 2) *
            ‖covariantGradientOneForm S.bracket (B t) (fun y => u t y - v t y) x‖ ≤ R := by
  obtain ⟨A, hA, hForce⟩ := exists_backgroundDeturckForceTimeBounds S hκ hκ'
  obtain ⟨D, hD, hHeat⟩ := exists_covariantCurvatureDuhamel_firstJet
    (𝔨 := 𝔤) (E := 𝔤) (V := V) (n := n)
  refine ⟨A * (1 + 2 * D), mul_nonneg hA (by positivity), ?_⟩
  intro T T₀ M hM hTT hT₁ B hB q hq u₀ v hv u hu U hUtrace hUinit hUrep
    hU hU₀ hU₁ hU₂ G hG hGF hPDE t ht x
  let F := backgroundDeturckForceSpatialNorm S B (fun s => u s) 0
  let W := backgroundDeturckForceTimeWeight S B (fun s => u s)
  let P := M ^ 2 * t ^ (1 / 2 - κ) + M ^ 3 * t ^ (1 - 3 * κ / 2)
  let H := curvatureHeatGradientFactor S S.bracket B 0 t
  have hH : 0 ≤ H := by
    apply mul_nonneg (Real.exp_nonneg _)
    apply add_nonneg zero_le_one
    apply intervalIntegral.integral_nonneg ht.1.le
    intro s _
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by positivity) (Real.iSup_nonneg fun _ => norm_nonneg _))
  have hBT (a : ℝ) (ha : a ∈ Ioo 0 T) : ContDiffOn ℝ 2
      (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2)) (Icc a T ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono (Set.prod_mono (Icc_subset_Icc ha.1.le hTT) Subset.rfl)
  obtain ⟨⟨hF, hFbound⟩, hW, _, _⟩ := hForce hM hBT hU hU₀ hU₁ hU₂ t ht
  have hsT : Ioo 0 t ⊆ Ioc 0 T := Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2)
  have hFun (s : ℝ) (hs : s ∈ Ioo 0 t) : ‖G s‖ = F s := by
    change ‖G s‖ = backgroundDeturckForceSpatialNorm S B (fun s => u s) 0 s
    rw [ContinuousMap.norm_eq_iSup_norm, backgroundDeturckForceSpatialNorm, ite_eq_left rfl]
    exact congrArg iSup (funext fun y => congrArg norm (hGF s (hsT hs) y))
  have hWF (s : ℝ) (hs : s ∈ Ioo 0 t) :
      Real.sqrt s * ‖G s‖ / Real.sqrt (t - s) = (t - s) ^ (-(1 / 2 : ℝ)) * W 0 s := by
    dsimp only [W, backgroundDeturckForceTimeWeight]
    rw [hFun s hs, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.rpow_neg (sub_nonneg.mpr hs.2.le), div_eq_mul_inv]
    simp only [Fin.val_zero, Nat.cast_zero, zero_add]
    exact mul_comm _ _
  have hF' := hF.congr_uIoo (by
    rw [uIoo_of_le ht.1.le]
    exact fun s hs => (hFun s hs).symm)
  have htT : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hTrace : IsContNegHolderOn (-κ) (Icc 0 t) U :=
    ⟨fun s hs => hUtrace.1 s (Icc_subset_Icc_right ht.2 hs),
      fun s hs => (hUtrace.2 s (Icc_subset_Icc_right ht.2 hs)).mono_left
        (nhdsWithin_mono _ (Icc_subset_Icc_right ht.2))⟩
  have hu₂ (s : ℝ) (hs : s ∈ Ioc 0 t) : ContDiff ℝ 2 (u s ∘ torusProj) :=
    contDiff_torusLift_slice (f := fun r => u r)
      (hU (s / 2) ⟨by linarith only [hs.1], by linarith only [hs.1, hs.2, ht.2]⟩)
      ⟨by linarith only [hs.1], (htT hs).2⟩
  have hDuh (y : Torus2) : u t y - v t y = ∫ s in 0..t, ∫ z, q s z t y (G s z) := by
    have h := backgroundDeturck_remainder_eq_covariantDuhamel S hκ (by linarith only [hκ'])
      ht.1 (ht.2.trans hTT) hB hq hv u G (hu.mono htT) (hG.mono htT) hF' U hTrace hUinit
      (fun s hs => hUrep s (htT hs)) hu₂
      (fun s hs => hPDE s (Ioo_subset_Ioo_right ht.2 hs)) (fun s hs => hGF s (htT hs))
      (right_mem_Ioc.mpr ht.1) y
    refine h.trans (intervalIntegral.integral_congr_Ioo_of_le ht.1.le fun s hs => ?_)
    apply integral_congr_ae
    exact Eventually.of_forall fun z => congrArg (q s z t y) (hGF s (hsT hs) z).symm
  obtain ⟨hWF', hWFbound⟩ := (hW 0).2.2 t ⟨ht.1.le, le_rfl⟩
  have hWF'' := hWF'.congr_uIoo (by
    rw [uIoo_of_le ht.1.le]
    exact fun s hs => (hWF s hs).symm)
  obtain ⟨J, hJ⟩ := hHeat S S.bracket S.bracket_act S.inner_bracket_left hB hq
    ht.1 (ht.2.trans hTT) (ht.2.trans hT₁) G (hG.mono hsT) hF' hWF''
  have hEq : (fun y => u t y - v t y) = J.1.1 :=
    funext fun y => (hDuh y).trans (hJ y).1.symm
  have hRaw : (∫ s in 0..t, ‖G s‖) ≤ A * P :=
    (intervalIntegral.integral_congr_Ioo_of_le ht.1.le fun s hs => hFun s hs).trans_le hFbound
  have hWeighted : (∫ s in 0..t, Real.sqrt s * ‖G s‖ / Real.sqrt (t - s)) ≤ A * P :=
    (intervalIntegral.integral_congr_Ioo_of_le ht.1.le fun s hs => hWF s hs).trans_le hWFbound
  have hP : 0 ≤ P :=
    add_nonneg (mul_nonneg (pow_nonneg hM _) (Real.rpow_nonneg ht.1.le _))
      (mul_nonneg (pow_nonneg hM _) (Real.rpow_nonneg ht.1.le _))
  change t ^ (κ / 2) * ‖(fun y => u t y - v t y) x‖ ≤ _ ∧ _
  rw [hEq]
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ t ^ (κ / 2) * (H * (A * P)) :=
        mul_le_mul_of_nonneg_left ((hJ x).2.2.1.trans (mul_le_mul_of_nonneg_left hRaw hH))
          (Real.rpow_nonneg ht.1.le _)
      _ ≤ A * (1 + 2 * D) * H * (t ^ (κ / 2) * P) := by
        have h := mul_nonneg (mul_nonneg (mul_nonneg hA (by positivity : 0 ≤ 2 * D)) hH)
          (mul_nonneg (Real.rpow_nonneg ht.1.le (κ / 2)) hP)
        nlinarith only [h]
      _ = _ := by dsimp only [P]; rw [weight_mul_remainder_powers ht.1]
  · rw [← sqrt_weight_mul_rpow ht.1, mul_assoc]
    calc
      _ ≤ t ^ (κ / 2) * (D * H * (A * P + A * P)) :=
        mul_le_mul_of_nonneg_left
          ((hJ x).2.2.2.trans (mul_le_mul_of_nonneg_left (add_le_add hRaw hWeighted)
            (mul_nonneg hD.le hH))) (Real.rpow_nonneg ht.1.le _)
      _ ≤ A * (1 + 2 * D) * H * (t ^ (κ / 2) * P) := by
        have h := mul_nonneg (mul_nonneg hA hH)
          (mul_nonneg (Real.rpow_nonneg ht.1.le (κ / 2)) hP)
        nlinarith only [h]
      _ = _ := by dsimp only [P]; rw [weight_mul_remainder_powers ht.1]

section CovariantHessian

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The spatially integrated terminal Hessian of the genuine curvature kernel. -/
@[expose] noncomputable def covariantCurvatureHeatHessianIntegral
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (Bt : Torus2 → OneFormVal 𝔤)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E)
    (s t : ℝ) (g : C(Torus2, OneFormVal E)) (x : Torus2) :
    OneFormVal (OneFormVal (OneFormVal E)) :=
  ∫ y, covariantHessianOneForm act Bt (fun z => q s y t z (g y)) x

/-- The curvature factor in the order-two spatial kernel bound. -/
@[expose] noncomputable def curvatureHeatHessianFactor (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤) (s t : ℝ) : ℝ :=
  Real.exp (54 * curvature01ActionL1 S act B s t) * (1 + curvatureHessianWindowControl S act B s t)

/-- Integrating the positive-base Gaussian Hessian estimate in the source
space gives the inverse-lag norm for bounded data. -/
theorem exists_norm_covariantCurvatureHeatHessianIntegral_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q → 0 < s → s < t → t ≤ T → t - s ≤ 1 →
      ∀ (g : C(Torus2, OneFormVal E)) (x : Torus2),
        ‖covariantCurvatureHeatHessianIntegral act (B t) q s t g x‖ ≤
          C * curvatureHeatHessianFactor S act B s t * ‖g‖ / (t - s) := by
  obtain ⟨C, hC, hHess⟩ :=
    Proofs.exists_norm_covariantHessianOneForm_isCovHeatKernelCurv_le_gaussian
      (𝔨 := 𝔤) (E := E) (V := V) (n := n)
  refine ⟨32 * Real.pi * C, by positivity, ?_⟩
  intro S act hAct hSkew s t T B hB q hq hs hst ht hLag g x
  let d := t - s
  let M := curvatureHeatHessianFactor S act B s t
  let D := C * M * ‖g‖ / d ^ 2
  have hd : 0 < d := sub_pos.mpr hst
  have hM : 0 ≤ M := mul_nonneg (Real.exp_nonneg _)
    (by
      have h := (Proofs.exists_terminal_window_curvatureHessian_rate_le S act hB hs hst ht).1
      linarith only [h])
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let G (y : Torus2) := Real.exp (-dist x y ^ 2 / (16 * d))
  have hG : Continuous G :=
    Real.continuous_exp.comp (((continuous_const.dist continuous_id).pow 2).neg.div_const _)
  have hBound (y : Torus2) :
      ‖covariantHessianOneForm act (B t) (fun z => q s y t z (g y)) x‖ ≤ D * G y := by
    calc
      _ ≤ (C * M * ‖g y‖ / d ^ 2) * G y := by
        have h := hHess S act hAct hSkew hB hq hs hst ht hLag y x (g y)
        convert h using 1
        dsimp only [G, d, M, curvatureHeatHessianFactor]
        ring
      _ ≤ D * G y := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm y) (mul_nonneg hC.le hM))
          (sq_nonneg d)) (Real.exp_nonneg _)
  calc
    _ ≤ ∫ y : Torus2, D * G y :=
      norm_integral_le_of_norm_le
        ((hG.const_mul D).integrable_of_hasCompactSupport (.of_compactSpace _))
        (Eventually.of_forall hBound)
    _ = D * ∫ y : Torus2, G y := integral_const_mul _ _
    _ ≤ D * (32 * Real.pi * d) :=
      mul_le_mul_of_nonneg_left (integral_exp_neg_dist_sq_le hd x) hD
    _ = _ := by
      change C * M * ‖g‖ / d ^ 2 * (32 * Real.pi * d) = (32 * Real.pi * C) * M * ‖g‖ / d
      field_simp [hd.ne']

private theorem continuousOn_sup_norm_of_torusSlab {W : Type*} [NormedAddCommGroup W]
    {a b : ℝ} {f : ℝ → Torus2 → W}
    (hf : Continuous (fun p : Icc a b × Torus2 => f p.1 p.2)) :
    ContinuousOn (fun s => ⨆ x : Torus2, ‖f s x‖) (Icc a b) := by
  let P : C(Icc a b × Torus2, W) := ⟨_, hf⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact P.curry.continuous.norm.congr fun s => (P.curry s).norm_eq_iSup_norm

private theorem continuousOn_curvatureHessianFactor_inputs
    (S : YMHSetting n 𝔤 V) {t : ℝ} (ht : 0 < t)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2)) (Icc 0 t ×ˢ univ)) :
    let F (s : ℝ) (x : Torus2) := curvature S (B s) x 0 1
    ContinuousOn (fun s => ⨆ x : Torus2, ‖F s x‖) (Icc 0 t) ∧
      ContinuousOn (fun s => ⨆ x : Torus2, ‖covariantGradient S.bracket (B s) (F s) x‖)
        (Icc 0 t) ∧
      ContinuousOn (fun s => ⨆ x : Torus2, ‖covariantHessian S.bracket (B s) (F s) x‖)
        (Icc 0 t) := by
  let X := ℝ × (Fin 2 → ℝ)
  let D : Set X := Icc 0 t ×ˢ univ
  let F (s : ℝ) (x : Torus2) := curvature S (B s) x 0 1
  let G (s : ℝ) := covariantGradient S.bracket (B s) (F s)
  let H (s : ℝ) := covariantHessian S.bracket (B s) (F s)
  have hF : ContDiffOn ℝ 2 (fun p : X => F p.1 (torusProj p.2)) D :=
    Proofs.contDiffOn_curvature_torusLift S ht (m := 2) (by norm_num; exact hB) 0 1
  have hGi (i : Fin 2) : ContDiffOn ℝ 1 (fun p : X => G p.1 (torusProj p.2) i) D :=
    Proofs.contDiffOn_covD_torusLift S.bracket ht (m := 1) (u := F) (hB.of_le (by norm_num))
      (by simpa only [one_add_one_eq_two] using hF) i
  have hG : ContDiffOn ℝ 1 (fun p : X => G p.1 (torusProj p.2)) D := (contDiffOn_piLp 2).mpr hGi
  have hH : ContDiffOn ℝ 0 (fun p : X => H p.1 (torusProj p.2)) D := by
    apply (contDiffOn_piLp 2).mpr
    intro i
    apply (contDiffOn_piLp 2).mpr
    intro j
    exact Proofs.contDiffOn_covD_torusLift S.bracket ht (m := 0) (u := fun s x => G s x i)
      (hB.of_le (by simp)) (by simpa only [zero_add] using hGi i) j
  exact ⟨continuousOn_sup_norm_of_torusSlab (continuous_torusLift_slab (f := F) hF.continuousOn),
    continuousOn_sup_norm_of_torusSlab (continuous_torusLift_slab (f := G) hG.continuousOn),
    continuousOn_sup_norm_of_torusSlab (continuous_torusLift_slab (f := H) hH.continuousOn)⟩

private theorem weighted_integral_le_initial {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    {f w : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 t)) (hf₀ : ∀ r, 0 ≤ f r)
    (hw : Continuous w) (hw₀ : ∀ r ∈ Icc 0 t, 0 ≤ w r) (hmono : Monotone w) :
    (∫ r in s..t, w (r - s) * f r) ≤ ∫ r in 0..t, w r * f r := by
  have hst' : Icc s t ⊆ Icc 0 t := Icc_subset_Icc_left hs
  have hShift : ContinuousOn (fun r => w (r - s) * f r) (Icc s t) :=
    (hw.comp (continuous_id.sub continuous_const)).continuousOn.mul (hf.mono hst')
  have hFull : ContinuousOn (fun r => w r * f r) (Icc 0 t) := hw.continuousOn.mul hf
  calc
    _ ≤ ∫ r in s..t, w r * f r := intervalIntegral.integral_mono_on_of_le_Ioo hst.le
      (hShift.intervalIntegrable_of_Icc hst.le)
      ((hFull.mono hst').intervalIntegrable_of_Icc hst.le)
      (fun r _ => mul_le_mul_of_nonneg_right (hmono (sub_le_self r hs)) (hf₀ r))
    _ ≤ _ := intervalIntegral.integral_mono_interval hs hst.le le_rfl
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
        mul_nonneg (hw₀ r (Ioc_subset_Icc_self hr)) (hf₀ r))
      (hFull.intervalIntegrable_of_Icc (hs.trans hst.le))

/-- The positive-base Hessian loss is controlled by the curvature
integrals on the full initial slab. -/
theorem curvatureHeatHessianFactor_le_initial
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2)) (Icc 0 t ×ˢ univ)) :
    curvatureHeatHessianFactor S act B s t ≤ curvatureHeatHessianFactor S act B 0 t := by
  let F (s : ℝ) (x : Torus2) := curvature S (B s) x 0 1
  let L := 2 * ‖act.toContinuousBilinearMap‖
  let f₀ (r : ℝ) := L * ⨆ z : Torus2, ‖F r z‖
  let f₁ (r : ℝ) := L * ⨆ z : Torus2, ‖covariantGradient S.bracket (B r) (F r) z‖
  let f₂ (r : ℝ) := L * ⨆ z : Torus2, ‖covariantHessian S.bracket (B r) (F r) z‖
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have f₀_nn (r : ℝ) : 0 ≤ f₀ r := mul_nonneg hL (Real.iSup_nonneg fun _ => norm_nonneg _)
  have f₁_nn (r : ℝ) : 0 ≤ f₁ r := mul_nonneg hL (Real.iSup_nonneg fun _ => norm_nonneg _)
  have f₂_nn (r : ℝ) : 0 ≤ f₂ r := mul_nonneg hL (Real.iSup_nonneg fun _ => norm_nonneg _)
  obtain ⟨h₀, h₁, h₂⟩ := continuousOn_curvatureHessianFactor_inputs S (hs.trans_lt hst) hB
  have hz : curvature01ActionL1 S act B s t ≤ curvature01ActionL1 S act B 0 t :=
    intervalIntegral.integral_mono_interval hs hst.le le_rfl (Eventually.of_forall f₀_nn)
      ((h₀.const_mul L).intervalIntegrable_of_Icc (hs.trans hst.le))
  have hd₁ : weightedCurvatureGradient01L1 S act B s t ≤
      weightedCurvatureGradient01L1 S act B 0 t := by
    simpa only [weightedCurvatureGradient01L1, sub_zero] using weighted_integral_le_initial hs hst
      (f := f₁) (w := Real.sqrt) (h₁.const_mul L) f₁_nn Real.continuous_sqrt
      (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_le_sqrt)
  have hd₂ : weightedCurvatureHessian01L1 S act B s t ≤
      weightedCurvatureHessian01L1 S act B 0 t := by
    simpa only [weightedCurvatureHessian01L1, sub_zero, id_eq] using
      weighted_integral_le_initial hs hst (f := f₂) (w := id) (h₂.const_mul L) f₂_nn
      continuous_id (fun _ hr => hr.1) monotone_id
  have hn₁ : 0 ≤ weightedCurvatureGradient01L1 S act B s t :=
    intervalIntegral.integral_nonneg hst.le fun r _ => mul_nonneg (Real.sqrt_nonneg _) (f₁_nn r)
  have hn₂ : 0 ≤ weightedCurvatureHessian01L1 S act B s t :=
    intervalIntegral.integral_nonneg hst.le fun r hr => mul_nonneg (sub_nonneg.mpr hr.1) (f₂_nn r)
  unfold curvatureHeatHessianFactor curvatureHessianWindowControl
  refine mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz (by norm_num))) ?_
    (add_nonneg zero_le_one (add_nonneg (sq_nonneg _) hn₂)) (Real.exp_nonneg _)
  exact add_le_add le_rfl (add_le_add (pow_le_pow_left₀ hn₁ hd₁ 2) hd₂)

/-- The full initial-slab factor for the Hessian kernel bound increases with the
terminal time of the slab. -/
theorem curvatureHeatHessianFactor_le_final
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {t b : ℝ}
    (ht : 0 ≤ t) (htb : t ≤ b) (hb : 0 < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2)) (Icc 0 b ×ˢ univ)) :
    curvatureHeatHessianFactor S act B 0 t ≤ curvatureHeatHessianFactor S act B 0 b := by
  let F (r : ℝ) (x : Torus2) := curvature S (B r) x 0 1
  let L := 2 * ‖act.toContinuousBilinearMap‖
  let f₀ (r : ℝ) := L * ⨆ z : Torus2, ‖F r z‖
  let f₁ (r : ℝ) := L * ⨆ z : Torus2, ‖covariantGradient S.bracket (B r) (F r) z‖
  let f₂ (r : ℝ) := L * ⨆ z : Torus2, ‖covariantHessian S.bracket (B r) (F r) z‖
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have f₀_nn (r : ℝ) : 0 ≤ f₀ r := mul_nonneg hL (Real.iSup_nonneg fun _ => norm_nonneg _)
  have f₁_nn (r : ℝ) : 0 ≤ f₁ r := mul_nonneg hL (Real.iSup_nonneg fun _ => norm_nonneg _)
  have f₂_nn (r : ℝ) : 0 ≤ f₂ r := mul_nonneg hL (Real.iSup_nonneg fun _ => norm_nonneg _)
  obtain ⟨h₀, h₁, h₂⟩ := continuousOn_curvatureHessianFactor_inputs S hb hB
  have hMono {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 b))
      (hn : ∀ r ∈ Ioc 0 b, 0 ≤ f r) : (∫ r in 0..t, f r) ≤ ∫ r in 0..b, f r :=
    intervalIntegral.integral_mono_interval le_rfl ht htb
      ((ae_restrict_mem measurableSet_Ioc).mono hn)
      (hc.intervalIntegrable_of_Icc (ht.trans htb))
  have hz : curvature01ActionL1 S act B 0 t ≤ curvature01ActionL1 S act B 0 b :=
    hMono (h₀.const_mul L) (fun r _ => f₀_nn r)
  have hd₁ : weightedCurvatureGradient01L1 S act B 0 t ≤
      weightedCurvatureGradient01L1 S act B 0 b := by
    simpa only [weightedCurvatureGradient01L1, sub_zero] using
      hMono (f := fun r => Real.sqrt r * f₁ r)
        (Real.continuous_sqrt.continuousOn.mul (h₁.const_mul L))
        (fun r _ => mul_nonneg (Real.sqrt_nonneg _) (f₁_nn r))
  have hd₂ : weightedCurvatureHessian01L1 S act B 0 t ≤
      weightedCurvatureHessian01L1 S act B 0 b := by
    simpa only [weightedCurvatureHessian01L1, sub_zero] using
      hMono (f := fun r => r * f₂ r) (continuous_id.continuousOn.mul (h₂.const_mul L))
        (fun r hr => mul_nonneg hr.1.le (f₂_nn r))
  have hn₁ : 0 ≤ weightedCurvatureGradient01L1 S act B 0 t :=
    intervalIntegral.integral_nonneg ht fun r _ => mul_nonneg (Real.sqrt_nonneg _) (f₁_nn r)
  have hn₂ : 0 ≤ weightedCurvatureHessian01L1 S act B 0 t :=
    intervalIntegral.integral_nonneg ht fun r hr => mul_nonneg (sub_nonneg.mpr hr.1) (f₂_nn r)
  unfold curvatureHeatHessianFactor curvatureHessianWindowControl
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz (by norm_num)))
    (add_le_add le_rfl (add_le_add (pow_le_pow_left₀ hn₁ hd₁ 2) hd₂))
    (add_nonneg zero_le_one (add_nonneg (sq_nonneg _) hn₂)) (Real.exp_nonneg _)

private theorem contDiffOn_covD_torusParameter {P W : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W]
    (act : 𝔤 →ₗ[ℝ] W →ₗ[ℝ] W) (A : Torus2 → OneFormVal 𝔤)
    {D : Set P} (hD : IsOpen D) {m : ℕ∞ω} {u : P → Torus2 → W}
    (hA : ContDiff ℝ m (A ∘ torusProj))
    (hu : ContDiffOn ℝ (m + 1) (fun p : P × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (D ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ m (fun p : P × (Fin 2 → ℝ) => covD act A j (u p.1) (torusProj p.2))
      (D ×ˢ univ) := by
  let X := Fin 2 → ℝ
  let v : P × X := (0, Pi.single j 1)
  have hOpen : IsOpen (D ×ˢ (univ : Set X)) := hD.prod isOpen_univ
  have hD' := hu.fderiv_of_isOpen hOpen (m := m) le_rfl
  have hPartial : ContDiffOn ℝ m (fun p : P × X => torusPartial j (u p.1) (torusProj p.2))
      (D ×ˢ univ) := by
    apply ((ContinuousLinearMap.apply ℝ W v).contDiff.comp_contDiffOn hD').congr
    intro p hp
    have hU := ((hu.differentiableOn (by simp) p hp).differentiableAt
      (hOpen.mem_nhds hp)).hasFDerivAt
    have hSlice := hU.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    change HasFDerivAt (u p.1 ∘ torusProj) _ p.2 at hSlice
    rw [torusPartial_torusProj hSlice.differentiableAt, hSlice.fderiv]
    rfl
  have hAj : ContDiff ℝ m (fun p : P × X => A (torusProj p.2) j) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hA).comp contDiff_snd
  exact hPartial.add ((act.toContinuousBilinearMap.contDiff.comp hAj).contDiffOn.clm_apply
    (hu.of_le (by simp)))

private theorem continuous_curvatureKernel_hessian_action
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {t T : ℝ} (ht : t ≤ T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiff ℝ 1 (B t ∘ torusProj))
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    (g : ℝ → C(Torus2, OneFormVal E)) (hg : ContinuousOn g (Ioo 0 t)) (x : Torus2) :
    Continuous (fun p : Ioo (0 : ℝ) t × Torus2 =>
      covariantHessianOneForm act (B t) (fun z => q p.1 p.2 t z (g p.1 p.2)) x) := by
  let X := Fin 2 → ℝ
  let P := ℝ × X × OneFormVal E
  let D : Set P := Ioo 0 t ×ˢ univ
  let U (p : P) (z : Torus2) := q p.1 (torusProj p.2.1) t z p.2.2
  let Q (p : P × X) := (p.1.1, p.1.2.1, t, p.2)
  have hOpen : IsOpen D := isOpen_Ioo.prod isOpen_univ
  have hQ : ContDiff ℝ 2 Q := by
    exact (contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk
        (contDiff_const.prodMk contDiff_snd))
  have hMaps : MapsTo Q (D ×ˢ univ)
      {p : ℝ × X × ℝ × X | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ T} :=
    fun p hp => ⟨hp.1.1.1, hp.1.1.2, ht⟩
  have hUL : ContDiffOn ℝ 2 (fun p : P × X => U p.1 (torusProj p.2)) (D ×ˢ univ) := by
    have hk := (hq.1.of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))).comp hQ.contDiffOn hMaps
    exact hk.clm_apply (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).contDiffOn
  let H (p : P × X) := covariantHessianOneForm act (B t) (U p.1) (torusProj p.2)
  have hH : ContDiffOn ℝ 0 H (D ×ˢ univ) := by
    apply (contDiffOn_piLp 2).mpr
    intro i
    let Uᵢ (p : P) (z : Torus2) := U p z i
    have hUᵢ : ContDiffOn ℝ 2 (fun p : P × X => Uᵢ p.1 (torusProj p.2)) (D ×ˢ univ) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp_contDiffOn hUL
    apply (contDiffOn_piLp 2).mpr
    intro j
    let Dᵢⱼ (p : P) := covD act (B t) j (Uᵢ p)
    have hDᵢⱼ : ContDiffOn ℝ 1 (fun p : P × X => Dᵢⱼ p.1 (torusProj p.2)) (D ×ˢ univ) :=
      contDiffOn_covD_torusParameter act (B t) hOpen (u := Uᵢ) hB
        (by simpa only [one_add_one_eq_two] using hUᵢ) j
    apply (contDiffOn_piLp 2).mpr
    intro k
    change ContDiffOn ℝ 0 (fun p : P × X => covD act (B t) k (Dᵢⱼ p.1) (torusProj p.2)) _
    exact contDiffOn_covD_torusParameter act (B t) hOpen (u := Dᵢⱼ) (hB.of_le (by simp))
      (by simpa only [zero_add] using hDᵢⱼ) k
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  apply ((IsOpenQuotientMap.id).prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  have hg' : Continuous (fun p : Ioo (0 : ℝ) t × X => g p.1 (torusProj p.2)) :=
    continuous_eval.comp ((hg.domRestrict.comp continuous_fst).prodMk
      (torusProj_isOpenQuotientMap.continuous.comp continuous_snd))
  let pmap (p : Ioo (0 : ℝ) t × X) : P × X := ((p.1, p.2, g p.1 (torusProj p.2)), ξ)
  have hpmap : Continuous pmap :=
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_snd.prodMk hg')).prodMk
      continuous_const
  exact hH.continuousOn.comp_continuous hpmap (fun p => ⟨⟨p.1.property, mem_univ _⟩, mem_univ _⟩)

/-- For continuous forcing, the spatial Hessian integral is continuous in
the strictly positive source time below the terminal slice. -/
theorem continuousOn_covariantCurvatureHeatHessianIntegral
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {t T : ℝ} (ht : t ≤ T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiff ℝ 1 (B t ∘ torusProj))
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    (g : ℝ → C(Torus2, OneFormVal E)) (hg : ContinuousOn g (Ioo 0 t)) (x : Torus2) :
    ContinuousOn (fun s => covariantCurvatureHeatHessianIntegral act (B t) q s t (g s) x)
      (Ioo 0 t) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let : LocallyCompactSpace (Ioo (0 : ℝ) t) := isOpen_Ioo.locallyCompactSpace
  have h := continuous_curvatureKernel_hessian_action S act ht hB hq g hg x
  change Continuous (fun s : Ioo (0 : ℝ) t =>
    ∫ y, covariantHessianOneForm act (B t) (fun z => q s y t z (g s y)) x)
  simpa only [setIntegral_univ] using
    continuous_parametric_integral_of_continuous (μ := (volume : Measure Torus2)) h isCompact_univ

/-- The early Hessian contribution is a genuine Bochner integral. Its
initial-slab bound uses the positive-base kernel at almost every source
time and the curvature controls of the entire slab. -/
theorem exists_covariantCurvatureHeatHessian_early_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q → 0 < t → t ≤ T → t ≤ 1 →
      ∀ (g : ℝ → C(Torus2, OneFormVal E)), ContinuousOn g (Ioo 0 t) →
        IntervalIntegrable (fun s => ‖g s‖) volume 0 t → ∀ x : Torus2,
      let H (s : ℝ) := covariantCurvatureHeatHessianIntegral act (B t) q s t (g s) x
      IntervalIntegrable H volume 0 (t / 2) ∧
        t * ‖∫ s in 0..(t / 2), H s‖ ≤
          C * curvatureHeatHessianFactor S act B 0 t * ∫ s in 0..t, ‖g s‖ := by
  obtain ⟨C, hC, hHeat⟩ := exists_norm_covariantCurvatureHeatHessianIntegral_le
    (𝔤 := 𝔤) (E := E) (V := V) (n := n)
  refine ⟨2 * C, by positivity, ?_⟩
  intro S act hAct hSkew t T B hB q hq ht htT ht₁ g hg hgi x H
  let M := curvatureHeatHessianFactor S act B 0 t
  let K := 2 * C * M / t
  have hhalf : 0 < t / 2 := by positivity
  have hhalft : t / 2 < t := by linarith only [ht]
  have hB' : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun s hs => hB.2 s (interior_mono Ioc_subset_Icc_self hs)⟩
  have hB₃ : ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 t ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono (Set.prod_mono (Icc_subset_Icc_right htT) Subset.rfl)
  have hBt : ContDiff ℝ 1 (B t ∘ torusProj) :=
    (contDiff_torusLift_slice hB₃ ⟨ht.le, le_rfl⟩).of_le (by norm_num)
  have hHs (s : ℝ) (hs : 0 < s) (hst : s < t) : 0 ≤ curvatureHeatHessianFactor S act B s t := by
    have hN := (Proofs.exists_terminal_window_curvatureHessian_rate_le S act hB' hs hst htT).1
    exact mul_nonneg (Real.exp_nonneg _) (add_nonneg zero_le_one hN)
  have hM : 0 ≤ M := (hHs (t / 2) hhalf hhalft).trans
    (curvatureHeatHessianFactor_le_initial S act hhalf.le hhalft hB₃)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hHold : ContinuousOn H (Ioo 0 t) :=
    continuousOn_covariantCurvatureHeatHessianIntegral S act htT hBt hq g hg x
  have hPoint (s : ℝ) (hs : s ∈ Ioc 0 (t / 2)) : ‖H s‖ ≤ K * ‖g s‖ := by
    have hst : s < t := hs.2.trans_lt hhalft
    have hlag : t - s ≤ 1 := (sub_le_self t hs.1.le).trans ht₁
    calc
      _ ≤ C * curvatureHeatHessianFactor S act B s t * ‖g s‖ / (t - s) :=
        hHeat S act hAct hSkew hB' hq hs.1 hst htT hlag (g s) x
      _ ≤ C * M * ‖g s‖ / (t - s) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (curvatureHeatHessianFactor_le_initial S act hs.1.le hst hB₃) hC.le)
          (norm_nonneg _)) (sub_nonneg.mpr hst.le)
      _ ≤ C * M * ‖g s‖ / (t / 2) :=
        div_le_div_of_nonneg_left (by positivity) hhalf (by linarith only [hs.2])
      _ = _ := by dsimp only [K]; ring
  have hgi' : IntervalIntegrable (fun s => ‖g s‖) volume 0 (t / 2) :=
    hgi.mono_set (by
      rw [uIcc_of_le ht.le, uIcc_of_le hhalf.le]
      exact Icc_subset_Icc_right hhalft.le)
  have hDom := hgi'.const_mul K
  have hI : IntervalIntegrable H volume 0 (t / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hhalf.le] at hDom ⊢
    refine hDom.mono'
      ((hHold.mono (Ioo_subset_Ioo_right hhalft.le)).aestronglyMeasurable measurableSet_Ioo) ?_
    exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs => hPoint s (Ioo_subset_Ioc_self hs)
  refine ⟨hI, ?_⟩
  have hNorm := intervalIntegral.norm_integral_le_of_norm_le hhalf.le
    (Eventually.of_forall hPoint) hDom
  rw [intervalIntegral.integral_const_mul] at hNorm
  have hFull := intervalIntegral.integral_mono_interval le_rfl hhalf.le hhalft.le
    (Eventually.of_forall fun s => norm_nonneg (g s)) hgi
  calc
    _ ≤ t * (K * ∫ s in 0..t, ‖g s‖) :=
      mul_le_mul_of_nonneg_left (hNorm.trans (mul_le_mul_of_nonneg_left hFull hK)) ht.le
    _ = _ := by dsimp only [K, M]; field_simp [ht.ne']

end CovariantHessian

end YangMillsGlobal

end
