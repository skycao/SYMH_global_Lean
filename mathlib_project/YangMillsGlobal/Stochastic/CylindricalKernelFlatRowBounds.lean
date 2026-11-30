/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelContinuousModification
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Positive-gap bounds for flat cylindrical heat-kernel rows

On compact positive elapsed-time intervals, smoothness of the periodic
lift gives a uniform derivative bound. The resulting operator bound
controls the covariance metric of the actual time-space rows.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

private local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

private theorem torusProj_sub (x y : Fin 2 → ℝ) :
    torusProj (x - y) = torusProj x - torusProj y := by
  funext j
  simp only [torusProj, Pi.sub_apply, AddCircle.coe_sub]

private noncomputable def cellLift (y : Torus2) : Fin 2 → ℝ :=
  fun j => AddCircle.equivIco (2 * Real.pi) 0 (y j)

private theorem cellLift_mem (y : Torus2) (j : Fin 2) : cellLift y j ∈ Icc 0 (2 * Real.pi) := by
  have h := (AddCircle.equivIco (2 * Real.pi) 0 (y j)).property
  have hh : cellLift y j < (0 : ℝ) + 2 * Real.pi := h.2
  rw [zero_add] at hh
  exact ⟨h.1, hh.le⟩

private theorem torusProj_cellLift (y : Torus2) : torusProj (cellLift y) = y := by
  funext j
  exact AddCircle.coe_equivIco

private abbrev Lift := ℝ × (Fin 2 → ℝ)

private noncomputable def liftSlab (δ S : ℝ) : Set Lift :=
  Icc δ S ×ˢ Icc (fun _ => -(2 * Real.pi)) (fun _ => 2 * Real.pi)

private theorem exists_torusHeatKernel_lift_bounds {δ S : ℝ} (hδ : 0 < δ) :
    ∃ B L : ℝ≥0,
      (∀ z ∈ liftSlab δ S, ‖torusHeatKernel z.1 (torusProj z.2)‖ ≤ (B : ℝ)) ∧
      ∀ z ∈ liftSlab δ S, ∀ w ∈ liftSlab δ S,
        ‖torusHeatKernel z.1 (torusProj z.2) - torusHeatKernel w.1 (torusProj w.2)‖ ≤
          (L : ℝ) * dist z w := by
  let f (z : Lift) := torusHeatKernel z.1 (torusProj z.2)
  let U : Set Lift := Ioi 0 ×ˢ univ
  let A := liftSlab δ S
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
  have hsub : A ⊆ U := fun z hz => ⟨hδ.trans_le hz.1.1, mem_univ _⟩
  have hdiff : ContDiffOn ℝ (⊤ : ℕ∞) f U := contDiffOn_torusHeatKernel_lift
  have hA : IsCompact A := isCompact_Icc.prod isCompact_Icc
  have hAc : Convex ℝ A := (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨b, hb⟩ := hA.exists_bound_of_continuousOn (hdiff.continuousOn.mono hsub)
  have hder := hdiff.continuousOn_fderiv_of_isOpen hU (by simp)
  obtain ⟨l, hl⟩ := hA.exists_bound_of_continuousOn (hder.mono hsub)
  refine ⟨b.toNNReal, l.toNNReal, fun z hz => (hb z hz).trans (Real.le_coe_toNNReal _),
    fun z hz w hw => ?_⟩
  have hDiffAt (x : Lift) (hx : x ∈ A) : DifferentiableAt ℝ f x :=
    (hdiff.differentiableOn (by simp) x (hsub hx)).differentiableAt (hU.mem_nhds (hsub hx))
  have hL (x : Lift) (hx : x ∈ A) : ‖fderiv ℝ f x‖ ≤ (l.toNNReal : ℝ) :=
    (hl x hx).trans (Real.le_coe_toNNReal _)
  rw [dist_eq_norm]
  exact hAc.norm_image_sub_le_of_norm_fderiv_le hDiffAt hL hw hz

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The flat heat kernel acting on the vector noise, with terminal time
`b`, source time `r`, and the spatial evaluation point specified by its lift. -/
@[expose] noncomputable def flatCylindricalHeatKernel (b : ℝ) (x : Fin 2 → ℝ)
    (r : ℝ) (y : Torus2) : Y →L[ℝ] Y :=
  torusHeatKernel (b - r) (torusProj x - y) • ContinuousLinearMap.id ℝ Y

/-- The lifted deterministic kernel is smooth up to any integration
window separated from its terminal time. -/
theorem contDiffOn_flatCylindricalHeatKernel_lift (b : ℝ) (x : Fin 2 → ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => flatCylindricalHeatKernel (Y := Y) b x z.1 (torusProj z.2))
      (Iio b ×ˢ univ) := by
  let F (z : Lift) : Lift := (b - z.1, x - z.2)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    (contDiff_const.sub contDiff_fst).prodMk (contDiff_const.sub contDiff_snd)
  have hmap : MapsTo F (Iio b ×ˢ univ) (Ioi (0 : ℝ) ×ˢ univ) :=
    fun z hz => ⟨sub_pos.2 hz.1, mem_univ _⟩
  have hf := contDiffOn_torusHeatKernel_lift.comp hF.contDiffOn hmap
  have hg : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Lift => torusHeatKernel (F z).1 (torusProj (F z).2) •
        ContinuousLinearMap.id ℝ Y) (Iio b ×ˢ univ) :=
    hf.smul contDiffOn_const
  simpa only [F, flatCylindricalHeatKernel, torusProj_sub] using hg

private theorem norm_smul_id_le (c : ℝ) : ‖c • ContinuousLinearMap.id ℝ Y‖ ≤ ‖c‖ := by
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le

/-- On a positive-gap parameter box the actual flat kernel is bounded
on every integration window. Its difference on the overlap is Lipschitz
in cutoff time, added smoothing time, and the lifted spatial point. -/
theorem exists_flatCylindricalHeatKernel_bounds {X : Type*} [PseudoMetricSpace X] {T δ S : ℝ}
    (hδ : 0 < δ)
    (t : X → Icc (0 : ℝ) T) (s : X → Icc δ S) (x : X → Fin 2 → ℝ)
    (hx : ∀ a j, x a j ∈ Icc 0 (2 * Real.pi))
    (Aₜ Aₛ Aₓ : ℝ≥0) (ht : LipschitzWith Aₜ t) (hs : LipschitzWith Aₛ s)
    (hLx : LipschitzWith Aₓ x) :
    ∃ B D : ℝ≥0,
      (∀ a r, r ∈ Ioc (0 : ℝ) (t a : ℝ) → ∀ y,
        ‖flatCylindricalHeatKernel (Y := Y) ((t a : ℝ) + s a) (x a) r y‖ ≤ (B : ℝ)) ∧
      ∀ a a' r, r ∈ Ioc (0 : ℝ) (min (t a : ℝ) (t a' : ℝ)) → ∀ y,
        ‖flatCylindricalHeatKernel (Y := Y) ((t a : ℝ) + s a) (x a) r y -
          flatCylindricalHeatKernel ((t a' : ℝ) + s a') (x a') r y‖ ≤ (D : ℝ) * dist a a' := by
  obtain ⟨B, L, hBound, hDiff⟩ := exists_torusHeatKernel_lift_bounds (S := T + S) hδ
  let z (a : X) (r : ℝ) (y : Torus2) : Lift :=
    ((t a : ℝ) + s a - r, x a - cellLift y)
  have hz (a : X) (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) (t a : ℝ)) (y : Torus2) :
      z a r y ∈ liftSlab δ (T + S) := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · dsimp only [z]
      linarith only [(s a).2.1, hr.2]
    · dsimp only [z]
      linarith only [(t a).2.2, (s a).2.2, hr.1.le]
    · intro j
      change -(2 * Real.pi) ≤ x a j - cellLift y j
      linarith only [(hx a j).1, (cellLift_mem y j).2]
    · intro j
      change x a j - cellLift y j ≤ 2 * Real.pi
      linarith only [(hx a j).2, (cellLift_mem y j).1]
  have hrepr (a : X) (r : ℝ) (y : Torus2) :
      flatCylindricalHeatKernel (Y := Y) ((t a : ℝ) + s a) (x a) r y =
        torusHeatKernel (z a r y).1 (torusProj (z a r y).2) • ContinuousLinearMap.id ℝ Y := by
    simp only [z, flatCylindricalHeatKernel, torusProj_sub, torusProj_cellLift]
  refine ⟨B, L * (Aₜ + Aₛ + Aₓ), ?_, ?_⟩
  · intro a r hr y
    rw [hrepr]
    exact (norm_smul_id_le _).trans (hBound _ (hz a r hr y))
  · intro a a' r hr y
    have hrr : r ∈ Ioc (0 : ℝ) (t a : ℝ) := ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
    have hrr' : r ∈ Ioc (0 : ℝ) (t a' : ℝ) := ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
    have hdist : dist (z a r y) (z a' r y) ≤ ((Aₜ : ℝ) + Aₛ + Aₓ) * dist a a' := by
      rw [Prod.dist_eq, max_le_iff]
      constructor
      · have htt := ht.dist_le_mul a a'
        have hss := hs.dist_le_mul a a'
        rw [Subtype.dist_eq] at htt hss
        change dist ((t a : ℝ) + s a - r) ((t a' : ℝ) + s a' - r) ≤ _
        rw [dist_sub_right]
        have hd := dist_add_add_le (t a : ℝ) (s a : ℝ) (t a' : ℝ) (s a' : ℝ)
        linarith [mul_nonneg Aₓ.coe_nonneg (dist_nonneg (x := a) (y := a'))]
      · change dist (x a - cellLift y) (x a' - cellLift y) ≤ _
        rw [dist_sub_right]
        exact (hLx.dist_le_mul a a').trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (add_nonneg Aₜ.coe_nonneg Aₛ.coe_nonneg)) dist_nonneg)
    rw [hrepr, hrepr, ← sub_smul]
    calc
      _ ≤ ‖torusHeatKernel (z a r y).1 (torusProj (z a r y).2) -
            torusHeatKernel (z a' r y).1 (torusProj (z a' r y).2)‖ := norm_smul_id_le _
      _ ≤ (L : ℝ) * dist (z a r y) (z a' r y) := hDiff _ (hz _ _ hrr _) _ (hz _ _ hrr' _)
      _ ≤ _ := by
        push_cast
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hdist L.coe_nonneg

variable [FiniteDimensional ℝ Y]

/-- The actual time-space `L²` rows of the flat kernel are half-Hölder
on a bounded positive-gap parameter set. The square-root loss comes
from the moving integration cutoff. -/
theorem exists_holderWith_flatCylindricalHeatKernel_rows {X : Type*} [PseudoMetricSpace X]
    {T δ S : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ)
    (t : X → Icc (0 : ℝ) T) (s : X → Icc δ S) (x : X → Fin 2 → ℝ)
    (hx : ∀ a j, x a j ∈ Icc 0 (2 * Real.pi))
    (Aₜ Aₛ Aₓ R : ℝ≥0) (ht : LipschitzWith Aₜ t) (hs : LipschitzWith Aₛ s)
    (hLx : LipschitzWith Aₓ x) (hR : ∀ a a' : X, edist a a' ≤ (R : ℝ≥0∞))
    (F : X → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (hF : ∀ a j, (F a j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (flatCylindricalHeatKernel ((t a : ℝ) + s a) (x a)) j 0 (t a)) :
    ∃ C : ℝ≥0, ∀ j, HolderWith C (1 / 2) (fun a => F a j) := by
  obtain ⟨B, D, hB, hD⟩ := exists_flatCylindricalHeatKernel_bounds (Y := Y)
    hδ t s x hx Aₜ Aₛ Aₓ ht hs hLx
  let l : X → Icc (0 : ℝ) T := fun _ => ⟨0, le_rfl, hT⟩
  let K (a : X) := flatCylindricalHeatKernel (Y := Y) ((t a : ℝ) + s a) (x a)
  have hlt (a : X) : (l a : ℝ) ≤ t a := (t a).2.1
  have h := exists_holderWith_cylindricalKernelRows_varyingWindows_of_power
    l t hlt K F 0 Aₜ B D R (LipschitzWith.const _) ht hR
    (γ := 0) le_rfl (by norm_num) hF
    (by simpa only [K, l, neg_zero, Real.rpow_zero, mul_one] using hB)
    (by simpa only [K, l, max_self, neg_zero, Real.rpow_zero, mul_one] using hD)
  have he : (1 / 2 : ℝ).toNNReal = (1 / 2 : ℝ≥0) := NNReal.eq (by
    rw [Real.coe_toNNReal _ (by norm_num)]
    norm_num)
  simpa only [sub_zero, he] using h

private theorem edist_unitBox_le_one {d : ℕ} (a b : Fin d → unitInterval) :
    edist a b ≤ (1 : ℝ≥0∞) := by
  rw [edist_dist, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply (dist_pi_le_iff zero_le_one).2
  intro j
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  exact ⟨by linarith [(a j).2.1, (b j).2.2], by linarith [(a j).2.2, (b j).2.1]⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {μ : Measure Ω} {W : Ω → ℝ → TestDual Y} [IsProbabilityMeasure μ]

/-- Smooth deterministic kernels with a uniform operator bound and
Lipschitz variation on the overlaps of their moving windows have a jointly
measurable continuous cylindrical version on the box. Its supremum
increments have square-root moment growth above the indicated order. -/
theorem IsCylindricalWiener.exists_continuous_unitBox_noisePathIntegral_of_lipschitz
    [MeasurableSpace Y] [BorelSpace Y] (hW : IsCylindricalWiener 𝓕 μ W) (d : ℕ)
    {T : ℝ} (hT : 0 ≤ T) (t : (Fin d → unitInterval) → Icc (0 : ℝ) T)
    (K : (Fin d → unitInterval) → ℝ → Torus2 → Y →L[ℝ] Y)
    (A B D : ℝ≥0) (ht : LipschitzWith A t)
    (hSmooth : ∀ a, ∃ U : Set ℝ, IsOpen U ∧ Icc (0 : ℝ) (t a : ℝ) ⊆ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K a z.1 (torusProj z.2))
        (U ×ˢ (univ : Set (Fin 2 → ℝ))))
    (hB : ∀ a r, r ∈ Ioc (0 : ℝ) (t a : ℝ) → ∀ y, ‖K a r y‖ ≤ (B : ℝ))
    (hD : ∀ a b r, r ∈ Ioc (0 : ℝ) (min (t a : ℝ) (t b : ℝ)) → ∀ y,
      ‖K a r y - K b r y‖ ≤ (D : ℝ) * dist a b)
    {p₀ : ℝ} (hp₀ : 2 ≤ p₀) (hpdim : (d : ℝ) / p₀ < 1 / 2) :
    ∃ V : (Fin d → unitInterval) × Ω → Y, Measurable V ∧
      (∀ ω, Continuous (fun a => V (a, ω))) ∧
      (∀ a, (fun ω => V (a, ω)) =ᵐ[μ] fun ω => noisePathIntegral (W ω) (K a) 0 (t a)) ∧
      ∀ a, ∃ C : ℝ≥0, ∀ p : ℝ, p₀ ≤ p →
        eLpNorm (fun ω => ⨆ b, ‖V (b, ω) - V (a, ω)‖ₑ) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (Real.sqrt (p + 2) * (C : ℝ)) := by
  let X := Fin d → unitInterval
  let tNonneg (a : X) : ℝ≥0 := ⟨t a, (t a).2.1⟩
  have hRows (a : X) :
      ∃ F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
        (∀ j, (F j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (K a) j 0 (t a)) ∧
        (fun ω => noisePathIntegral (W ω) (K a) 0 (t a)) =ᵐ[μ] hW.cylindricalVectorIntegral F := by
    obtain ⟨U, hU, hUA, hKU⟩ := hSmooth a
    exact hW.exists_ae_noisePathIntegral_eq_cylindricalVectorIntegral (K := K a)
      (r := 0) (t := tNonneg a) hU zero_le hUA hKU
  choose F hF hEq using hRows
  let l : X → Icc (0 : ℝ) T := fun _ => ⟨0, le_rfl, hT⟩
  have hlt (a : X) : (l a : ℝ) ≤ t a := (t a).2.1
  obtain ⟨C, hC, _⟩ := hW.exists_eLpNorm_sub_cylindricalVectorIntegral_varyingWindows_le
    l t hlt K F 0 A B D 1 (LipschitzWith.const _) ht edist_unitBox_le_one
    (γ := 0) le_rfl (by norm_num) hF
    (by simpa only [l, neg_zero, Real.rpow_zero, mul_one] using hB)
    (by simpa only [l, max_self, neg_zero, Real.rpow_zero, mul_one] using hD)
  simp only [sub_zero] at hC
  obtain ⟨V, hV, hv, he⟩ :=
    hW.exists_continuous_modification_unitBox_cylindricalVectorIntegral d F
      (by norm_num) C.coe_nonneg hC
  refine ⟨V, hV, hv, fun a => (he a).trans (hEq a).symm, fun a => ?_⟩
  obtain ⟨L, hL⟩ := hW.exists_eLpNorm_iSup_unitBox_cylindricalVectorIntegral_sub_le_sqrt d F a
    (fun a ω => V (a, ω)) (ae_of_all _ hv) he hp₀ hpdim C.coe_nonneg hC
  refine ⟨C * L, fun p hp => ?_⟩
  rw [NNReal.coe_mul, ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
  exact hL p hp


/-- The stochastic convolution with the actual flat heat kernel on a
positive-gap time, smoothing, and spatial parameter box. An empty-window
parameter anchors the supremum of the field itself. -/
theorem IsCylindricalWiener.exists_continuous_unitBox_flatCylindricalHeatKernel
    [MeasurableSpace Y] [BorelSpace Y] (hW : IsCylindricalWiener 𝓕 μ W) (d : ℕ)
    {T δ S : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ)
    (t : (Fin d → unitInterval) → Icc (0 : ℝ) T)
    (s : (Fin d → unitInterval) → Icc δ S)
    (x : (Fin d → unitInterval) → Fin 2 → ℝ)
    (hx : ∀ a j, x a j ∈ Icc 0 (2 * Real.pi))
    (Aₜ Aₛ Aₓ : ℝ≥0) (ht : LipschitzWith Aₜ t) (hs : LipschitzWith Aₛ s)
    (hLx : LipschitzWith Aₓ x) (a₀ : Fin d → unitInterval) (ht₀ : (t a₀ : ℝ) = 0) :
    ∃ V : (Fin d → unitInterval) × Ω → Y, Measurable V ∧
      (∀ ω, Continuous (fun a => V (a, ω))) ∧
      (∀ a, (fun ω => V (a, ω)) =ᵐ[μ] fun ω => noisePathIntegral (W ω)
        (flatCylindricalHeatKernel ((t a : ℝ) + s a) (x a)) 0 (t a)) ∧
      ∃ C : ℝ≥0, ∀ p : ℝ, 2 ≤ p →
        eLpNorm (fun ω => ⨆ a, ‖V (a, ω)‖ₑ) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (Real.sqrt (p + 2) * (C : ℝ)) := by
  let K (a : Fin d → unitInterval) :=
    flatCylindricalHeatKernel (Y := Y) ((t a : ℝ) + s a) (x a)
  let p₀ := 2 + 2 * (d : ℝ)
  have hp₀ : 2 ≤ p₀ := le_add_of_nonneg_right (by positivity)
  have hpdim : (d : ℝ) / p₀ < 1 / 2 := by
    apply (div_lt_iff₀ (by linarith : 0 < p₀)).2
    dsimp only [p₀]
    linarith
  obtain ⟨B, D, hB, hD⟩ :=
    exists_flatCylindricalHeatKernel_bounds (Y := Y) hδ t s x hx Aₜ Aₛ Aₓ ht hs hLx
  obtain ⟨V, hV, hcont, hpath, hinc⟩ :=
    hW.exists_continuous_unitBox_noisePathIntegral_of_lipschitz d hT t K Aₜ B D ht
      (fun a => ⟨Iio ((t a : ℝ) + s a), isOpen_Iio,
        fun r hr => hr.2.trans_lt (lt_add_of_pos_right _ (hδ.trans_le (s a).2.1)),
        contDiffOn_flatCylindricalHeatKernel_lift _ _⟩) hB hD hp₀ hpdim
  have hZero : (fun ω => V (a₀, ω)) =ᵐ[μ] (fun _ => 0) := by
    filter_upwards [hpath a₀] with ω hω
    simpa only [ht₀, noisePathIntegral, sub_self, intervalIntegral.integral_same] using hω
  obtain ⟨C, hC⟩ := hinc a₀
  let Q := (Real.sqrt (p₀ + 2) / 2).toNNReal
  have hQ : (Q : ℝ) = Real.sqrt (p₀ + 2) / 2 := Real.coe_toNNReal _ (by positivity)
  have htwo (q : ℝ) (hq : 2 ≤ q) : 2 ≤ Real.sqrt (q + 2) := by
    have h := Real.sqrt_le_sqrt (show (4 : ℝ) ≤ q + 2 by linarith)
    have hfour : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa only [hfour] using h
  have hQ₁ : 1 ≤ (Q : ℝ) := by rw [hQ]; linarith [htwo p₀ hp₀]
  refine ⟨V, hV, hcont, hpath, C * Q, fun p hp => ?_⟩
  have he : (fun ω => ⨆ a, ‖V (a, ω)‖ₑ) =ᵐ[μ] fun ω => ⨆ a, ‖V (a, ω) - V (a₀, ω)‖ₑ := by
    filter_upwards [hZero] with ω hω
    simp only [hω, sub_zero]
  rw [eLpNorm_congr_ae he]
  let q := max p p₀
  have hq : p₀ ≤ q := le_max_right _ _
  refine (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (le_max_left p p₀))).trans
    ((hC q hq).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [NNReal.coe_mul]
  rcases le_total p₀ p with h | h
  · change Real.sqrt (max p p₀ + 2) * (C : ℝ) ≤ _
    rw [max_eq_left h]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right C.coe_nonneg hQ₁) (Real.sqrt_nonneg _)
  · change Real.sqrt (max p p₀ + 2) * (C : ℝ) ≤ _
    rw [max_eq_right h]
    calc
      Real.sqrt (p₀ + 2) * (C : ℝ) = 2 * ((C : ℝ) * (Q : ℝ)) := by rw [hQ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (htwo p hp) (by positivity)


private noncomputable def boxAffineCoordinate {d : ℕ} (u v : ℝ) (huv : u ≤ v) (j : Fin d)
    (a : Fin d → unitInterval) : Icc u v :=
  ⟨u + (v - u) * (a j : ℝ), by
    have h : 0 ≤ v - u := sub_nonneg.2 huv
    refine ⟨le_add_of_nonneg_right (mul_nonneg h (a j).2.1), ?_⟩
    have hb := mul_le_of_le_one_right h (a j).2.2
    linarith⟩

private theorem lipschitzWith_boxAffineCoordinate {d : ℕ} (u v : ℝ) (huv : u ≤ v) (j : Fin d) :
    LipschitzWith (v - u).toNNReal (boxAffineCoordinate u v huv j) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [Subtype.dist_eq, Real.coe_toNNReal _ (sub_nonneg.2 huv), Real.dist_eq]
  change |u + (v - u) * (a j : ℝ) - (u + (v - u) * (b j : ℝ))| ≤ _
  rw [show u + (v - u) * (a j : ℝ) - (u + (v - u) * (b j : ℝ)) =
    (v - u) * ((a j : ℝ) - (b j : ℝ)) by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 huv)]
  have h := dist_le_pi_dist a b j
  rw [Subtype.dist_eq, Real.dist_eq] at h
  exact mul_le_mul_of_nonneg_left h (sub_nonneg.2 huv)

/-- On the affine box with time in `[0,T]`, smoothing in `[δ,S]`, and
spatial coordinates in the full torus cell, the flat stochastic heat field
has a continuous version with square-root moment growth for its supremum. -/
theorem IsCylindricalWiener.exists_continuous_flatHeat_timeScale_spaceBox
    [MeasurableSpace Y] [BorelSpace Y] (hW : IsCylindricalWiener 𝓕 μ W)
    {T δ S : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ) (hδS : δ ≤ S) :
    let cut (a : Fin 4 → unitInterval) := T * (a 0 : ℝ)
    let scale (a : Fin 4 → unitInterval) := δ + (S - δ) * (a 1 : ℝ)
    let pos (a : Fin 4 → unitInterval) (j : Fin 2) := (2 * Real.pi) * (a j.succ.succ : ℝ)
    ∃ V : (Fin 4 → unitInterval) × Ω → Y, Measurable V ∧
      (∀ ω, Continuous (fun a => V (a, ω))) ∧
      (∀ a, (fun ω => V (a, ω)) =ᵐ[μ] fun ω => noisePathIntegral (W ω)
        (flatCylindricalHeatKernel (cut a + scale a) (pos a)) 0 (cut a)) ∧
      ∃ C : ℝ≥0, ∀ p : ℝ, 2 ≤ p →
        eLpNorm (fun ω => ⨆ a, ‖V (a, ω)‖ₑ) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (Real.sqrt (p + 2) * (C : ℝ)) := by
  let X := Fin 4 → unitInterval
  let t : X → Icc (0 : ℝ) T := boxAffineCoordinate 0 T hT 0
  let s : X → Icc δ S := boxAffineCoordinate δ S hδS 1
  have hπ : 0 ≤ 2 * Real.pi := (Fact.out : 0 < 2 * Real.pi).le
  let x (a : X) (j : Fin 2) : ℝ := boxAffineCoordinate 0 (2 * Real.pi) hπ j.succ.succ a
  have ht : LipschitzWith (T - 0).toNNReal t := lipschitzWith_boxAffineCoordinate _ _ hT _
  have hs : LipschitzWith (S - δ).toNNReal s := lipschitzWith_boxAffineCoordinate _ _ hδS _
  have hx : LipschitzWith (2 * Real.pi - 0).toNNReal x := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    apply (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).2
    intro j
    have hb := (lipschitzWith_boxAffineCoordinate 0 (2 * Real.pi) hπ j.succ.succ).dist_le_mul a b
    rw [Subtype.dist_eq] at hb
    exact hb
  let a₀ : X := fun _ => ⟨0, by norm_num⟩
  have ht₀ : (t a₀ : ℝ) = 0 := by simp [t, a₀, boxAffineCoordinate]
  have h := hW.exists_continuous_unitBox_flatCylindricalHeatKernel 4 hT hδ t s x
    (fun a j => (boxAffineCoordinate 0 (2 * Real.pi) hπ j.succ.succ a).2)
    _ _ _ ht hs hx a₀ ht₀
  simpa only [t, s, x, boxAffineCoordinate, sub_zero, zero_add] using h


end YangMillsGlobal
