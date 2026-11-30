/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelInitialRegulator

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Group.Integral
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-!
# Joint initial regularized noise on a compact terminal box

A positive intermediate time separates the terminal derivatives of
the outgoing kernel from the source time approaching zero. The
incoming kernel is used only through its spatial mass bound.

The construction applies to any smooth time weight that vanishes on the
lags in `[0, ε²]`, in particular to the cutoff `rhoEps ρ ε` itself
(`IsCylindricalWiener.exists_continuous_unitBox_weightedInitialNoise_of_split`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

private abbrev SpaceLift := Fin 2 → ℝ

private noncomputable def terminalCell : Set SpaceLift := Icc 0 (fun _ => 2 * Real.pi)

private noncomputable def terminalCellLift (y : Torus2) : SpaceLift :=
  fun j => AddCircle.equivIco (2 * Real.pi) 0 (y j)

private theorem terminalCellLift_mem (y : Torus2) : terminalCellLift y ∈ terminalCell := by
  refine ⟨fun j => (AddCircle.equivIco (2 * Real.pi) 0 (y j)).2.1, fun j => ?_⟩
  have h : terminalCellLift y j < (0 : ℝ) + 2 * Real.pi :=
    (AddCircle.equivIco (2 * Real.pi) 0 (y j)).2.2
  exact (zero_add (2 * Real.pi) ▸ h).le

private theorem torusProj_terminalCellLift (y : Torus2) : torusProj (terminalCellLift y) = y :=
  funext fun _ => AddCircle.coe_equivIco

/-! ### Compact positive-gap slabs for a smooth time weight -/

private abbrev WeightLift := ℝ × SpaceLift × ℝ × SpaceLift

private noncomputable def weightSource : WeightLift →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ _

private noncomputable def weightTerminal : WeightLift →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ SpaceLift).comp
    ((ContinuousLinearMap.snd ℝ SpaceLift _).comp (ContinuousLinearMap.snd ℝ ℝ _))

private noncomputable def weightLag : WeightLift →L[ℝ] ℝ := weightTerminal - weightSource

private theorem weightSource_apply (z : WeightLift) : weightSource z = z.1 := rfl
private theorem weightTerminal_apply (z : WeightLift) : weightTerminal z = z.2.2.1 := rfl
private theorem weightLag_apply (z : WeightLift) : weightLag z = z.2.2.1 - z.1 := rfl

private noncomputable def weightDomain (T : ℝ) : Set WeightLift :=
  weightSource ⁻¹' Ioi 0 ∩ (weightLag ⁻¹' Ioi 0 ∩ weightTerminal ⁻¹' Iic T)

private theorem mem_weightDomain {T : ℝ} {z : WeightLift} :
    z ∈ weightDomain T ↔ 0 < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 ≤ T := by
  simp only [weightDomain, mem_inter_iff, mem_preimage, mem_Ioi, mem_Iic,
    weightSource_apply, weightTerminal_apply, weightLag_apply, sub_pos]

private theorem uniqueDiffOn_weightDomain {T : ℝ} (hT : 0 < T) :
    UniqueDiffOn ℝ (weightDomain T) := by
  have hconv : Convex ℝ (weightDomain T) :=
    ((convex_Ioi (0 : ℝ)).linear_preimage weightSource.toLinearMap).inter
      (((convex_Ioi (0 : ℝ)).linear_preimage weightLag.toLinearMap).inter
        ((convex_Iic T).linear_preimage weightTerminal.toLinearMap))
  let U : Set WeightLift :=
    weightSource ⁻¹' Ioi 0 ∩ (weightLag ⁻¹' Ioi 0 ∩ weightTerminal ⁻¹' Iio T)
  have hU : IsOpen U := (isOpen_Ioi.preimage weightSource.continuous).inter
    ((isOpen_Ioi.preimage weightLag.continuous).inter
      (isOpen_Iio.preimage weightTerminal.continuous))
  have hsub : U ⊆ weightDomain T := fun _ h => ⟨h.1, h.2.1, h.2.2.le⟩
  have hmem : (T / 3, 0, 2 * T / 3, 0) ∈ U := by
    simp only [U, mem_inter_iff, mem_preimage, mem_Ioi, mem_Iio, weightSource_apply,
      weightTerminal_apply, weightLag_apply]
    exact ⟨by linarith, by linarith, by linarith⟩
  exact uniqueDiffOn_convex hconv ⟨_, (hU.subset_interior_iff.2 hsub) hmem⟩

private noncomputable def weightSlab (r₀ δ T : ℝ) : Set WeightLift :=
  (Icc r₀ T ×ˢ (terminalCell ×ˢ (Icc r₀ T ×ˢ terminalCell))) ∩ weightLag ⁻¹' Ici δ

private theorem isCompact_weightSlab (r₀ δ T : ℝ) : IsCompact (weightSlab r₀ δ T) :=
  (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).inter_right
    (isClosed_Ici.preimage weightLag.continuous)

private theorem convex_weightSlab (r₀ δ T : ℝ) : Convex ℝ (weightSlab r₀ δ T) :=
  ((convex_Icc _ _).prod ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)))).inter
    ((convex_Ici δ).linear_preimage weightLag.toLinearMap)

private theorem weightSlab_subset_domain {r₀ δ T : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) :
    weightSlab r₀ δ T ⊆ weightDomain T := by
  intro z hz
  refine mem_weightDomain.2 ⟨hr₀.trans_le hz.1.1.1, ?_, hz.1.2.2.1.2⟩
  exact sub_pos.1 (hδ.trans_le hz.2)

private theorem exists_weightSlab_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : WeightLift → E} {r₀ δ T : ℝ} (hT : 0 < T) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (weightDomain T)) :
    ∃ B D : ℝ≥0, (∀ z ∈ weightSlab r₀ δ T, ‖F z‖ ≤ (B : ℝ)) ∧
      ∀ z ∈ weightSlab r₀ δ T, ∀ w ∈ weightSlab r₀ δ T,
        ‖F z - F w‖ ≤ (D : ℝ) * dist z w := by
  let A := weightSlab r₀ δ T
  have hsub : A ⊆ weightDomain T := weightSlab_subset_domain hr₀ hδ
  have hc : IsCompact A := isCompact_weightSlab r₀ δ T
  have hf := hF.continuousOn_fderivWithin (uniqueDiffOn_weightDomain hT) (by simp)
  obtain ⟨b, hb⟩ := hc.exists_bound_of_continuousOn (hF.continuousOn.mono hsub)
  obtain ⟨d, hd⟩ := hc.exists_bound_of_continuousOn (hf.mono hsub)
  refine ⟨b.toNNReal, d.toNNReal, fun z hz => (hb z hz).trans (Real.le_coe_toNNReal _),
    fun z hz w hw => ?_⟩
  have hDiff (x : WeightLift) (hx : x ∈ A) :
      HasFDerivWithinAt F (fderivWithin ℝ F (weightDomain T) x) A x :=
    ((hF.differentiableOn (by simp) x (hsub hx)).hasFDerivWithinAt).mono hsub
  have hD (x : WeightLift) (hx : x ∈ A) :
      ‖fderivWithin ℝ F (weightDomain T) x‖ ≤ (d.toNNReal : ℝ) :=
    (hd x hx).trans (Real.le_coe_toNNReal _)
  rw [dist_eq_norm]
  exact (convex_weightSlab _ _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le hDiff hD hw hz

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private theorem continuous_fundamental_output_slice
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T r b : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
    (hK : IsFundamentalSolOn L T K) (hr : 0 < r) (hrb : r < b) (hbT : b ≤ T) (y : Torus2) :
    Continuous (fun z => K r y b z) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective y
  apply continuous_of_continuous_comp_torusProj
  let g (z : SpaceLift) : ℝ × SpaceLift × ℝ × SpaceLift := (r, ξ, b, z)
  have hg : Continuous g :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  exact continuousOn_univ.mp (hK.1.continuousOn.comp hg.continuousOn
    (fun _ _ => ⟨hr, hrb, hbT⟩))

private theorem continuous_fundamental_input_slice
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T r b : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
    (hK : IsFundamentalSolOn L T K) (hr : 0 < r) (hrb : r < b) (hbT : b ≤ T) (x : Torus2) :
    Continuous (fun z => K r z b x) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  apply continuous_of_continuous_comp_torusProj
  let g (z : SpaceLift) : ℝ × SpaceLift × ℝ × SpaceLift := (r, z, b, ξ)
  have hg : Continuous g :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  exact continuousOn_univ.mp (hK.1.continuousOn.comp hg.continuousOn
    (fun _ _ => ⟨hr, hrb, hbT⟩))

private theorem integral_norm_fundamental_output_le
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T r b : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
    (hK : IsFundamentalSolOn L T K) (hr : 0 < r) (hrb : r < b) (hbT : b ≤ T)
    (G : ℝ≥0) (y : Torus2)
    (hDom : ∀ z, ‖K r y b z‖ ≤ (G : ℝ) * torusHeatKernel (b - r) (z - y)) :
    (∫ z, ‖K r y b z‖) ≤ (G : ℝ) := by
  have hlag : 0 < b - r := sub_pos.2 hrb
  have hc : Continuous (fun z => ‖K r y b z‖) :=
    (continuous_fundamental_output_slice hK hr hrb hbT y).norm
  have hd : Continuous (fun z : Torus2 => (G : ℝ) * torusHeatKernel (b - r) (z - y)) :=
    ((continuous_torusHeatKernel hlag).comp (continuous_id.sub continuous_const)).const_mul _
  calc
    _ ≤ ∫ z, (G : ℝ) * torusHeatKernel (b - r) (z - y) :=
      integral_mono (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
        (hd.integrable_of_hasCompactSupport (.of_compactSpace _)) hDom
    _ = _ := by
      rw [integral_const_mul, integral_sub_right_eq_self (torusHeatKernel (b - r)) y,
        integral_torusHeatKernel hlag, mul_one]

omit [FiniteDimensional ℝ Y] in
private theorem norm_integral_clm_comp_le
    {A B : Torus2 → Y →L[ℝ] Y} (hA : Continuous A) (hB : Continuous B)
    {M C : ℝ} (hC : 0 ≤ C) (h : ∀ z, ‖A z‖ ≤ C) (hm : (∫ z, ‖B z‖) ≤ M) :
    ‖∫ z, (A z).comp (B z)‖ ≤ C * M := by
  have hAB : Continuous (fun z => (A z).comp (B z)) := hA.clm_comp hB
  calc
    _ ≤ ∫ z, ‖(A z).comp (B z)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, C * ‖B z‖ := integral_mono
      (hAB.norm.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hB.norm.const_mul C).integrable_of_hasCompactSupport (.of_compactSpace _))
      (fun z => ((A z).opNorm_comp_le (B z)).trans
        (mul_le_mul_of_nonneg_right (h z) (norm_nonneg _)))
    _ = C * ∫ z, ‖B z‖ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hm hC

omit [FiniteDimensional ℝ Y] in
private theorem norm_sub_integral_clm_comp_le
    {A A' B : Torus2 → Y →L[ℝ] Y}
    (hA : Continuous A) (hA' : Continuous A') (hB : Continuous B)
    {M C : ℝ} (hC : 0 ≤ C) (h : ∀ z, ‖A z - A' z‖ ≤ C) (hm : (∫ z, ‖B z‖) ≤ M) :
    ‖(∫ z, (A z).comp (B z)) - ∫ z, (A' z).comp (B z)‖ ≤ C * M := by
  rw [← integral_sub ((hA.clm_comp hB).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hA'.clm_comp hB).integrable_of_hasCompactSupport (.of_compactSpace _))]
  have he : (fun z => (A z).comp (B z) - (A' z).comp (B z)) =
      (fun z => (A z - A' z).comp (B z)) := by
    funext z
    ext y
    rfl
  rw [he]
  exact norm_integral_clm_comp_le (hA.sub hA') hB hC h hm

/-- Outgoing bounds from a fixed positive intermediate time `m`, for any smooth
time weight `w` of the terminal lag. -/
private theorem exists_regularized_outgoing_bounds
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T m e c : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hm : 0 < m) (hmc : m < c)
    {X : Type*} [PseudoMetricSpace X] (b : X → Icc c T) (x : X → SpaceLift)
    (hcell : ∀ a j, x a j ∈ Icc 0 (2 * Real.pi))
    (A B : ℝ≥0) (hb : LipschitzWith A b) (hx : LipschitzWith B x) :
    ∃ C D : ℝ≥0,
      (∀ r ∈ Icc (0 : ℝ) e, ∀ a z,
        ‖w ((b a : ℝ) - r) • K m z (b a) (torusProj (x a))‖ ≤
          (C : ℝ)) ∧
      ∀ r ∈ Icc (0 : ℝ) e, ∀ a a' z,
        ‖w ((b a : ℝ) - r) • K m z (b a) (torusProj (x a)) -
          w ((b a' : ℝ) - r) • K m z (b a') (torusProj (x a'))‖ ≤
          (D : ℝ) * dist a a' := by
  let R := ℝ × SpaceLift × ℝ × SpaceLift
  let U : Set R := univ ×ˢ (univ ×ˢ (Ioc m T ×ˢ univ))
  let V : Set R := Icc 0 e ×ˢ (terminalCell ×ˢ (Icc c T ×ˢ terminalCell))
  let f (q : R) := w (q.2.2.1 - q.1) •
    K m (torusProj q.2.1) q.2.2.1 (torusProj q.2.2.2)
  have hsub : V ⊆ U := fun _ h =>
    ⟨mem_univ _, mem_univ _, ⟨hmc.trans_le h.2.2.1.1, h.2.2.1.2⟩, mem_univ _⟩
  have hV : IsCompact V := isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hconv : Convex ℝ V := (convex_Icc _ _).prod
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)))
  have hU : UniqueDiffOn ℝ U := uniqueDiffOn_univ.prod
    (uniqueDiffOn_univ.prod ((uniqueDiffOn_Ioc m T).prod uniqueDiffOn_univ))
  have hlag : ContDiff ℝ (⊤ : ℕ∞) (fun q : R => q.2.2.1 - q.1) := by fun_prop
  have hwU := (hw.comp hlag).contDiffOn (s := U)
  let g (q : R) : R := (m, q.2)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_const.prodMk contDiff_snd
  have hcont := hK.1.comp (s := U) hg.contDiffOn
    (fun _ hq => ⟨hm, hq.2.2.1.1, hq.2.2.1.2⟩)
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f U := hwU.smul hcont
  obtain ⟨Bf, hBf⟩ := hV.exists_bound_of_continuousOn (hf.continuousOn.mono hsub)
  obtain ⟨Df, hDf⟩ := hV.exists_bound_of_continuousOn
    ((hf.continuousOn_fderivWithin hU (by simp)).mono hsub)
  have hDiff (q : R) (hq : q ∈ V) : HasFDerivWithinAt f (fderivWithin ℝ f U q) V q :=
    ((hf.differentiableOn (by simp) q (hsub hq)).hasFDerivWithinAt).mono hsub
  have hNorm (q : R) (hq : q ∈ V) : ‖fderivWithin ℝ f U q‖ ≤ (Df.toNNReal : ℝ) :=
    (hDf q hq).trans (Real.le_coe_toNNReal _)
  let z (r : ℝ) (a : X) (y : Torus2) : R := (r, terminalCellLift y, b a, x a)
  have hz (r : ℝ) (hr : r ∈ Icc (0 : ℝ) e) (a : X) (y : Torus2) : z r a y ∈ V :=
    ⟨hr, terminalCellLift_mem y, (b a).2, ⟨fun j => (hcell a j).1, fun j => (hcell a j).2⟩⟩
  have hval (r : ℝ) (a : X) (y : Torus2) :
      f (z r a y) = w ((b a : ℝ) - r) • K m y (b a) (torusProj (x a)) := by
    simp only [f, z, torusProj_terminalCellLift]
  refine ⟨Bf.toNNReal, Df.toNNReal * (A + B), ?_, ?_⟩
  · intro r hr a y
    rw [← hval]
    exact (hBf _ (hz r hr a y)).trans (Real.le_coe_toNNReal _)
  · intro r hr a a' y
    have hd : dist (z r a y) (z r a' y) ≤ ((A : ℝ) + B) * dist a a' := by
      change max (dist r r) (max (dist (terminalCellLift y) (terminalCellLift y))
        (max (dist (b a : ℝ) (b a' : ℝ)) (dist (x a) (x a')))) ≤ _
      simp only [dist_self, max_le_iff]
      have hnonneg : 0 ≤ ((A : ℝ) + B) * dist a a' := by positivity
      have htime := hb.dist_le_mul a a'
      rw [Subtype.dist_eq] at htime
      exact ⟨hnonneg, hnonneg,
        htime.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right B.coe_nonneg) dist_nonneg),
        (hx.dist_le_mul a a').trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left A.coe_nonneg) dist_nonneg)⟩
    rw [← hval, ← hval]
    calc
      _ ≤ (Df.toNNReal : ℝ) * dist (z r a y) (z r a' y) := by
        rw [dist_eq_norm]
        exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hDiff hNorm
          (hz r hr a' y) (hz r hr a y)
      _ ≤ _ := by
        push_cast
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hd Df.toNNReal.coe_nonneg

private theorem exists_regularized_initial_overlap_bounds_of_split
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    (hεT : ε ^ 2 ≤ T)
    (hComp : ∀ r, 0 < r → r < ε ^ 2 / 4 → ∀ y b x, ε ^ 2 / 4 < b → b ≤ T →
      K r y b x = ∫ z, (K (ε ^ 2 / 4) z b x).comp (K r y (ε ^ 2 / 4) z))
    (G : ℝ≥0)
    (hDom : ∀ r, 0 < r → r < ε ^ 2 / 4 → ∀ y z,
      ‖K r y (ε ^ 2 / 4) z‖ ≤ (G : ℝ) * torusHeatKernel (ε ^ 2 / 4 - r) (z - y))
    {X : Type*} [PseudoMetricSpace X]
    (b : X → Icc (ε ^ 2) T) (x : X → SpaceLift)
    (hcell : ∀ a j, x a j ∈ Icc 0 (2 * Real.pi))
    (A B : ℝ≥0) (hb : LipschitzWith A b) (hx : LipschitzWith B x) :
    let u (a : X) := (b a : ℝ) - ε ^ 2 / 2
    let J (a : X) := regularizedCovariantHeatKernel K ρ ε (b a) (torusProj (x a))
    ∃ C D : ℝ≥0,
      (∀ a r, r ∈ Ioc (0 : ℝ) (u a) → ∀ y, ‖J a r y‖ ≤ (C : ℝ)) ∧
      ∀ a a' r, r ∈ Ioc (0 : ℝ) (min (u a) (u a')) → ∀ y,
        ‖J a r y - J a' r y‖ ≤ (D : ℝ) * dist a a' := by
  let m := ε ^ 2 / 4
  let e := ε ^ 2 / 8
  let δ := ε ^ 2 / 2
  let u (a : X) := (b a : ℝ) - δ
  let J (a : X) := regularizedCovariantHeatKernel K ρ ε (b a) (torusProj (x a))
  have hε₂ : 0 < ε ^ 2 := pow_pos hε _
  have hm : 0 < m := by dsimp only [m]; positivity
  have he : 0 < e := by dsimp only [e]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hem : e < m := by dsimp only [e, m]; linarith
  have hmc : m < ε ^ 2 := by dsimp only [m]; linarith
  have hu₀ (a : X) : e ≤ u a := by dsimp only [e, u, δ]; linarith [(b a).2.1]
  have huT (a : X) : u a ≤ T := (sub_le_self _ hδ.le).trans (b a).2.2
  let uPos (a : X) : Icc e T := ⟨u a, hu₀ a, huT a⟩
  let bPos (a : X) : Icc e T :=
    ⟨b a, ((hu₀ a).trans (sub_le_self _ hδ.le)), (b a).2.2⟩
  have hbPos : LipschitzWith A bPos := LipschitzWith.of_dist_le_mul fun a a' => by
    simpa only [Subtype.dist_eq, bPos] using hb.dist_le_mul a a'
  have hgap (a : X) : (uPos a : ℝ) + δ ≤ bPos a := by
    change (b a : ℝ) - δ + δ ≤ b a
    linarith
  obtain ⟨C₁, D₁, hC₁, hD₁⟩ := exists_regularizedCovariantHeatKernel_bounds
    hK hρ ε he (hem.le.trans (hmc.le.trans hεT)) hδ uPos bPos x hgap hcell A B hbPos hx
  have hρe : ContDiff ℝ (⊤ : ℕ∞) (rhoEps ρ ε) :=
    hρ.1.comp (contDiff_const.mul contDiff_id)
  obtain ⟨C₀, D₀, hC₀, hD₀⟩ :=
    exists_regularized_outgoing_bounds (e := e) hK (contDiff_infty_iff_deriv.1 hρe).2
      hm hmc b x hcell A B hb hx
  let O (r : ℝ) (a : X) (z : Torus2) :=
    deriv (rhoEps ρ ε) ((b a : ℝ) - r) • K m z (b a) (torusProj (x a))
  have hOut (r : ℝ) (a : X) : Continuous (O r a) := by
    exact (continuous_const (y := deriv (rhoEps ρ ε) ((b a : ℝ) - r))).smul
      (continuous_fundamental_input_slice hK hm (hmc.trans_le (b a).2.1)
        (b a).2.2 (torusProj (x a)))
  have hIn (r : ℝ) (hr : 0 < r) (hrm : r < m) (y : Torus2) :
      Continuous (fun z => K r y m z) :=
    continuous_fundamental_output_slice hK hr hrm (hmc.le.trans hεT) y
  have hMass (r : ℝ) (hr : 0 < r) (hrm : r < m) (y : Torus2) :
      (∫ z, ‖K r y m z‖) ≤ (G : ℝ) :=
    integral_norm_fundamental_output_le hK hr hrm (hmc.le.trans hεT) G y (hDom r hr hrm y)
  have hRepr (r : ℝ) (hr : 0 < r) (hrm : r < m) (y : Torus2) (a : X) :
      J a r y = ∫ z, (O r a z).comp (K r y m z) := by
    change deriv (rhoEps ρ ε) ((b a : ℝ) - r) • K r y (b a) (torusProj (x a)) = _
    rw [hComp r hr hrm y (b a) (torusProj (x a)) (hmc.trans_le (b a).2.1) (b a).2.2,
      ← integral_smul]
    apply integral_congr_ae
    filter_upwards with z
    ext v
    rfl
  refine ⟨C₀ * G + C₁, D₀ * G + D₁, ?_, ?_⟩
  · intro a r hr y
    change ‖J a r y‖ ≤ (↑(C₀ * G + C₁) : ℝ)
    by_cases hs : r ≤ e
    · have hrm : r < m := hs.trans_lt hem
      rw [hRepr r hr.1 hrm y a]
      refine (norm_integral_clm_comp_le (hOut r a) (hIn r hr.1 hrm y)
        C₀.coe_nonneg (hC₀ r ⟨hr.1.le, hs⟩ a) (hMass r hr.1 hrm y)).trans ?_
      push_cast
      exact le_add_of_nonneg_right C₁.coe_nonneg
    · have hpos : r ∈ Ioc e (uPos a : ℝ) := ⟨lt_of_not_ge hs, hr.2⟩
      have h := hC₁ a r hpos y
      change ‖J a r y‖ ≤ (C₁ : ℝ) at h
      push_cast
      exact h.trans (le_add_of_nonneg_left (mul_nonneg C₀.coe_nonneg G.coe_nonneg))
  · intro a a' r hr y
    change ‖J a r y - J a' r y‖ ≤ (↑(D₀ * G + D₁) : ℝ) * dist a a'
    by_cases hs : r ≤ e
    · have hrm : r < m := hs.trans_lt hem
      rw [hRepr r hr.1 hrm y a, hRepr r hr.1 hrm y a']
      refine (norm_sub_integral_clm_comp_le (hOut r a) (hOut r a') (hIn r hr.1 hrm y)
        (mul_nonneg D₀.coe_nonneg dist_nonneg)
        (hD₀ r ⟨hr.1.le, hs⟩ a a') (hMass r hr.1 hrm y)).trans ?_
      push_cast
      rw [mul_right_comm (D₀ : ℝ)]
      exact mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right D₁.coe_nonneg) dist_nonneg
    · have hpos : r ∈ Ioc e (min (uPos a : ℝ) (uPos a' : ℝ)) := ⟨lt_of_not_ge hs, hr.2⟩
      have h := hD₁ a a' r hpos y
      change ‖J a r y - J a' r y‖ ≤ (D₁ : ℝ) * dist a a' at h
      push_cast
      exact h.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (mul_nonneg D₀.coe_nonneg G.coe_nonneg)) dist_nonneg)

private theorem cylindricalKernelRowOn_trim_initialWindow
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    {b : ℝ} (x : Torus2) (j : Fin (Module.finrank ℝ Y)) :
    let c := max (ε ^ 2) b
    cylindricalKernelRowOn (regularizedCovariantHeatKernel K ρ ε b x) j 0 b =
      cylindricalKernelRowOn (regularizedCovariantHeatKernel K ρ ε c x) j 0 (c - ε ^ 2 / 2) := by
  let c := max (ε ^ 2) b
  let u := c - ε ^ 2 / 2
  let A : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) b
  let B : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) u
  funext z
  change A.indicator (cylindricalKernelRow (regularizedCovariantHeatKernel K ρ ε b x) j) z =
    B.indicator (cylindricalKernelRow (regularizedCovariantHeatKernel K ρ ε c x) j) z
  have hε₂ : 0 < ε ^ 2 := pow_pos hε _
  have hzero (t : ℝ) (ht : z.1 ≤ t) (hgap : t - z.1 ≤ ε ^ 2) :
      cylindricalKernelRow (regularizedCovariantHeatKernel K ρ ε t x) j z = 0 := by
    rw [cylindricalKernelRow_regularizedCovariantHeatKernel,
      deriv_rhoEps_eq_zero_of_mem_Icc hρ hε ⟨sub_nonneg.2 ht, hgap⟩, zero_smul]
  by_cases hlarge : ε ^ 2 ≤ b
  · have hc : c = b := max_eq_right hlarge
    have hu : u ≤ b := by dsimp only [u]; rw [hc]; linarith
    rw [hc]
    by_cases hz : z ∈ B
    · have ha : z ∈ A := ⟨hz.1, hz.2.trans hu⟩
      rw [indicator_of_mem ha, indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      by_cases ha : z ∈ A
      · rw [indicator_of_mem ha]
        have hz' : u < z.1 := lt_of_not_ge (fun h => hz ⟨ha.1, h⟩)
        exact hzero b ha.2 (by dsimp only [u] at hz'; rw [hc] at hz'; linarith)
      · exact indicator_of_notMem ha _
  · have hsmall : b ≤ ε ^ 2 := (lt_of_not_ge hlarge).le
    have hc : c = ε ^ 2 := max_eq_left hsmall
    have hleft : A.indicator
        (cylindricalKernelRow (regularizedCovariantHeatKernel K ρ ε b x) j) z = 0 := by
      by_cases hz : z ∈ A
      · rw [indicator_of_mem hz]
        exact hzero b hz.2 ((sub_le_self _ hz.1.le).trans hsmall)
      · exact indicator_of_notMem hz _
    have hright : B.indicator
        (cylindricalKernelRow (regularizedCovariantHeatKernel K ρ ε c x) j) z = 0 := by
      by_cases hz : z ∈ B
      · rw [indicator_of_mem hz]
        have hzu : z.1 ≤ u := hz.2
        exact hzero c (by dsimp only [u] at hzu; linarith)
          (by rw [hc]; exact sub_le_self _ hz.1.le)
      · exact indicator_of_notMem hz _
    exact hleft.trans hright.symm

private theorem edist_initial_unitBox_le_one {d : ℕ} (a b : Fin d → unitInterval) :
    edist a b ≤ (1 : ℝ≥0∞) := by
  rw [edist_dist, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply (dist_pi_le_iff zero_le_one).2
  intro j
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  exact ⟨by linarith [(a j).2.1, (b j).2.2], by linarith [(a j).2.2, (b j).2.1]⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {W : Ω → ℝ → TestDual Y} [IsProbabilityMeasure P]

private theorem exists_continuous_initial_noise_of_split
    [MeasurableSpace Y] [BorelSpace Y] (hW : IsCylindricalWiener 𝓕 P W) (d : ℕ)
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    (b : (Fin d → unitInterval) → Ioc (0 : ℝ) T)
    (x : (Fin d → unitInterval) → SpaceLift)
    (hcell : ∀ a j, x a j ∈ Icc 0 (2 * Real.pi))
    (A B : ℝ≥0) (hb : LipschitzWith A b) (hx : LipschitzWith B x)
    (hComp : ∀ r, 0 < r → r < ε ^ 2 / 4 → ∀ y t z, ε ^ 2 / 4 < t → t ≤ T →
      K r y t z = ∫ v, (K (ε ^ 2 / 4) v t z).comp (K r y (ε ^ 2 / 4) v))
    (hDom : ε ^ 2 ≤ T → ∃ G : ℝ≥0, ∀ r, 0 < r → r < ε ^ 2 / 4 → ∀ y z,
      ‖K r y (ε ^ 2 / 4) z‖ ≤ (G : ℝ) * torusHeatKernel (ε ^ 2 / 4 - r) (z - y))
    (hFace : ∀ a, ∃ F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ j, (F j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (regularizedCovariantHeatKernel K ρ ε (b a) (torusProj (x a)))
          j 0 (b a)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω)
        (regularizedCovariantHeatKernel K ρ ε (b a) (torusProj (x a))) r (b a))
        (𝓝[>] (0 : ℝ)) (𝓝 (hW.cylindricalVectorIntegral F ω)))
    {p₀ : ℝ} (hp₀ : 2 ≤ p₀) (hpdim : (d : ℝ) / p₀ < 1 / 2) :
    ∃ V : (Fin d → unitInterval) × Ω → Y, Measurable V ∧
      (∀ ω, Continuous (fun a => V (a, ω))) ∧
      (∀ a, ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω)
        (regularizedCovariantHeatKernel K ρ ε (b a) (torusProj (x a))) r (b a))
        (𝓝[>] (0 : ℝ)) (𝓝 (V (a, ω)))) ∧
      ∀ a, ∃ C : ℝ≥0, ∀ p : ℝ, p₀ ≤ p →
        eLpNorm (fun ω => ⨆ a', ‖V (a', ω) - V (a, ω)‖ₑ) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Real.sqrt (p + 2) * (C : ℝ)) := by
  by_cases hT : ε ^ 2 ≤ T
  · obtain ⟨G, hG⟩ := hDom hT
    let X := Fin d → unitInterval
    let c (a : X) : Icc (ε ^ 2) T :=
      ⟨max (ε ^ 2) (b a : ℝ), le_max_left _ _, max_le hT (b a).2.2⟩
    have hc : LipschitzWith A c := by
      have hb' : LipschitzWith A (fun a => (b a : ℝ)) :=
        LipschitzWith.of_dist_le_mul fun a a' => by
          simpa only [Subtype.dist_eq] using hb.dist_le_mul a a'
      apply LipschitzWith.of_dist_le_mul
      intro a a'
      simpa only [c, Subtype.dist_eq] using (hb'.const_max (ε ^ 2)).dist_le_mul a a'
    obtain ⟨C, D, hC, hD⟩ :=
      exists_regularized_initial_overlap_bounds_of_split hK hρ hε hT hComp G hG
        c x hcell A B hc hx
    have hε₂ : 0 < ε ^ 2 := pow_pos hε _
    let l : X → Icc (0 : ℝ) T := fun _ => ⟨0, le_rfl, hε₂.le.trans hT⟩
    let u (a : X) : Icc (0 : ℝ) T := ⟨(c a : ℝ) - ε ^ 2 / 2,
      by linarith only [(c a).2.1, hε₂],
      (sub_le_self _ (by positivity)).trans (c a).2.2⟩
    let J (a : X) := regularizedCovariantHeatKernel K ρ ε (c a) (torusProj (x a))
    have hu : LipschitzWith A u := LipschitzWith.of_dist_le_mul fun a a' => by
      simpa only [u, Subtype.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right]
        using hc.dist_le_mul a a'
    have hlu (a : X) : (l a : ℝ) ≤ u a := (u a).2.1
    choose F hF hLimit using hFace
    have hRows (a : X) (j : Fin (Module.finrank ℝ Y)) :
        (F a j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (J a) j (l a) (u a) := by
      simpa only [c, J, l, u, ← cylindricalKernelRowOn_trim_initialWindow K hρ hε (b := b a)]
        using hF a j
    obtain ⟨E, hE, _⟩ := hW.exists_eLpNorm_sub_cylindricalVectorIntegral_varyingWindows_le
      l u hlu J F 0 A C D 1 (LipschitzWith.const _) hu edist_initial_unitBox_le_one
      (γ := 0) le_rfl (by norm_num) hRows
      (by simpa only [l, u, J, neg_zero, Real.rpow_zero, mul_one] using hC)
      (by simpa only [l, u, J, max_self, neg_zero, Real.rpow_zero, mul_one] using hD)
    simp only [sub_zero] at hE
    obtain ⟨V, hV, hv, he⟩ :=
      hW.exists_continuous_modification_unitBox_cylindricalVectorIntegral d F
        (by norm_num) E.coe_nonneg hE
    refine ⟨V, hV, hv, fun a => ?_, fun a => ?_⟩
    · filter_upwards [he a, hLimit a] with ω hω hlim
      rw [hω]
      exact hlim
    · obtain ⟨M, hM⟩ :=
        hW.exists_eLpNorm_iSup_unitBox_cylindricalVectorIntegral_sub_le_sqrt d F a
          (fun a ω => V (a, ω)) (ae_of_all _ hv) he hp₀ hpdim E.coe_nonneg hE
      refine ⟨E * M, fun p hp => ?_⟩
      rw [NNReal.coe_mul, ← mul_assoc, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_coe_nnreal]
      exact hM p hp
  · refine ⟨fun _ => 0, measurable_const, fun _ => continuous_const, fun a => ?_, fun _ => ?_⟩
    · filter_upwards with ω
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioc_mem_nhdsGT (b a).2.1] with r hr
      have hgap := (sub_le_self (b a : ℝ) hr.1.le).trans ((b a).2.2.trans (le_of_not_ge hT))
      exact (noisePathIntegral_regularizedCovariantHeatKernel_eq_zero_of_short (W ω) K hρ hε
        (torusProj (x a)) hr.2 hgap).symm
    · exact ⟨0, fun p hp => by simp⟩

/-! ### A smooth time weight vanishing on the short lags

The same construction for `w (b - r) • K r y b x`, where `w` is smooth and vanishes
for lags in `[0, ε²]`. Smoothness gives the compact bounds at positive source times.
The zero strip trims the window away from the terminal time. The actual cutoff `rhoEps ρ ε`
is one such weight. -/

/-- Positive-gap bounds for a smooth time weight, uniform on the terminal box. -/
private theorem exists_weighted_positive_bounds
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T r₀ δ : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hr₀ : 0 < r₀) (hrT : r₀ ≤ T) (hδ : 0 < δ)
    {X : Type*} [PseudoMetricSpace X]
    (u b : X → Icc r₀ T) (x : X → SpaceLift)
    (hgap : ∀ a, (u a : ℝ) + δ ≤ b a)
    (hcell : ∀ a j, x a j ∈ Icc 0 (2 * Real.pi))
    (A B : ℝ≥0) (hb : LipschitzWith A b) (hx : LipschitzWith B x) :
    ∃ C D : ℝ≥0,
      (∀ a r, r ∈ Ioc r₀ (u a : ℝ) → ∀ y,
        ‖w ((b a : ℝ) - r) • K r y (b a) (torusProj (x a))‖ ≤ (C : ℝ)) ∧
      ∀ a a' r, r ∈ Ioc r₀ (min (u a : ℝ) (u a' : ℝ)) → ∀ y,
        ‖w ((b a : ℝ) - r) • K r y (b a) (torusProj (x a)) -
          w ((b a' : ℝ) - r) • K r y (b a') (torusProj (x a'))‖ ≤
          (D : ℝ) * dist a a' := by
  let F (z : WeightLift) : Y →L[ℝ] Y :=
    w (z.2.2.1 - z.1) • K z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2)
  have hF : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : WeightLift =>
        w (z.2.2.1 - z.1) • K z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2))
      (weightDomain T) := by
    have hwl : ContDiff ℝ (⊤ : ℕ∞) (fun z : WeightLift => w (weightLag z)) :=
      hw.comp weightLag.contDiff
    have hcont : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : WeightLift => K z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2))
        (weightDomain T) := hK.1.mono (fun _ hz => mem_weightDomain.1 hz)
    have h : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : WeightLift => w (weightLag z) •
          K z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2)) (weightDomain T) :=
      hwl.contDiffOn.smul hcont
    simpa only [weightLag_apply] using h
  obtain ⟨C, D, hC, hD⟩ := exists_weightSlab_bounds (F := F) (hr₀.trans_le hrT) hr₀ hδ hF
  let z (a : X) (r : ℝ) (y : Torus2) : WeightLift := (r, terminalCellLift y, b a, x a)
  have hmem (a : X) (r : ℝ) (hr : r ∈ Ioc r₀ (u a : ℝ)) (y : Torus2) :
      z a r y ∈ weightSlab r₀ δ T := by
    have hc : x a ∈ terminalCell := ⟨fun j => (hcell a j).1, fun j => (hcell a j).2⟩
    refine ⟨⟨⟨hr.1.le, hr.2.trans (u a).2.2⟩, terminalCellLift_mem y, (b a).2, hc⟩, ?_⟩
    change δ ≤ (b a : ℝ) - r
    linarith only [hgap a, hr.2]
  have hrepr (a : X) (r : ℝ) (y : Torus2) :
      F (z a r y) = w ((b a : ℝ) - r) • K r y (b a) (torusProj (x a)) := by
    simp only [F, z, torusProj_terminalCellLift]
  refine ⟨C, D * (A + B), ?_, ?_⟩
  · intro a r hr y
    rw [← hrepr]
    exact hC _ (hmem a r hr y)
  · intro a a' r hr y
    have hrr : r ∈ Ioc r₀ (u a : ℝ) := ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
    have hrr' : r ∈ Ioc r₀ (u a' : ℝ) := ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
    have hdist : dist (z a r y) (z a' r y) ≤ ((A : ℝ) + B) * dist a a' := by
      simp only [z, Prod.dist_eq, dist_self, max_le_iff]
      have hnonneg : 0 ≤ ((A : ℝ) + B) * dist a a' := by positivity
      have hba := hb.dist_le_mul a a'
      rw [Subtype.dist_eq] at hba
      exact ⟨hnonneg, hnonneg,
        hba.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right B.coe_nonneg) dist_nonneg),
        (hx.dist_le_mul a a').trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left A.coe_nonneg) dist_nonneg)⟩
    rw [← hrepr, ← hrepr]
    calc
      _ ≤ (D : ℝ) * dist (z a r y) (z a' r y) := hD _ (hmem _ _ hrr _) _ (hmem _ _ hrr' _)
      _ ≤ _ := by
        push_cast
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hdist D.coe_nonneg

/-- Bounds for the weighted kernel on the trimmed window `(0, b - ε²/2]`, uniform on the
terminal box. Near the singular source time the kernel factors through the positive
intermediate time `ε²/4`. The incoming factor enters through its spatial mass. -/
private theorem exists_weighted_initial_overlap_bounds_of_split
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) {ε : ℝ} (hε : 0 < ε)
    (hεT : ε ^ 2 ≤ T)
    (hComp : ∀ r, 0 < r → r < ε ^ 2 / 4 → ∀ y b x, ε ^ 2 / 4 < b → b ≤ T →
      K r y b x = ∫ z, (K (ε ^ 2 / 4) z b x).comp (K r y (ε ^ 2 / 4) z))
    (G : ℝ≥0)
    (hDom : ∀ r, 0 < r → r < ε ^ 2 / 4 → ∀ y z,
      ‖K r y (ε ^ 2 / 4) z‖ ≤ (G : ℝ) * torusHeatKernel (ε ^ 2 / 4 - r) (z - y))
    {X : Type*} [PseudoMetricSpace X]
    (b : X → Icc (ε ^ 2) T) (x : X → SpaceLift)
    (hcell : ∀ a j, x a j ∈ Icc 0 (2 * Real.pi))
    (A B : ℝ≥0) (hb : LipschitzWith A b) (hx : LipschitzWith B x) :
    ∃ C D : ℝ≥0,
      (∀ a r, r ∈ Ioc (0 : ℝ) ((b a : ℝ) - ε ^ 2 / 2) → ∀ y,
        ‖w ((b a : ℝ) - r) • K r y (b a) (torusProj (x a))‖ ≤ (C : ℝ)) ∧
      ∀ a a' r, r ∈ Ioc (0 : ℝ) (min ((b a : ℝ) - ε ^ 2 / 2) ((b a' : ℝ) - ε ^ 2 / 2)) →
        ∀ y, ‖w ((b a : ℝ) - r) • K r y (b a) (torusProj (x a)) -
          w ((b a' : ℝ) - r) • K r y (b a') (torusProj (x a'))‖ ≤ (D : ℝ) * dist a a' := by
  let m := ε ^ 2 / 4
  let e := ε ^ 2 / 8
  let δ := ε ^ 2 / 2
  have hε₂ : 0 < ε ^ 2 := pow_pos hε _
  have hm : 0 < m := by dsimp only [m]; positivity
  have he : 0 < e := by dsimp only [e]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hem : e < m := by dsimp only [e, m]; linarith
  have hmc : m < ε ^ 2 := by dsimp only [m]; linarith
  have hu₀ (a : X) : e ≤ (b a : ℝ) - δ := by dsimp only [e, δ]; linarith [(b a).2.1]
  have huT (a : X) : (b a : ℝ) - δ ≤ T := (sub_le_self _ hδ.le).trans (b a).2.2
  let uPos (a : X) : Icc e T := ⟨(b a : ℝ) - δ, hu₀ a, huT a⟩
  let bPos (a : X) : Icc e T :=
    ⟨b a, ((hu₀ a).trans (sub_le_self _ hδ.le)), (b a).2.2⟩
  have hbPos : LipschitzWith A bPos := LipschitzWith.of_dist_le_mul fun a a' => by
    simpa only [Subtype.dist_eq, bPos] using hb.dist_le_mul a a'
  have hgap (a : X) : (uPos a : ℝ) + δ ≤ bPos a := by
    change (b a : ℝ) - δ + δ ≤ b a
    linarith
  obtain ⟨C₁, D₁, hC₁, hD₁⟩ := exists_weighted_positive_bounds
    hK hw he (hem.le.trans (hmc.le.trans hεT)) hδ uPos bPos x hgap hcell A B hbPos hx
  obtain ⟨C₀, D₀, hC₀, hD₀⟩ :=
    exists_regularized_outgoing_bounds (e := e) hK hw hm hmc b x hcell A B hb hx
  let O (r : ℝ) (a : X) (z : Torus2) :=
    w ((b a : ℝ) - r) • K m z (b a) (torusProj (x a))
  have hOut (r : ℝ) (a : X) : Continuous (O r a) := by
    exact (continuous_const (y := w ((b a : ℝ) - r))).smul
      (continuous_fundamental_input_slice hK hm (hmc.trans_le (b a).2.1)
        (b a).2.2 (torusProj (x a)))
  have hIn (r : ℝ) (hr : 0 < r) (hrm : r < m) (y : Torus2) :
      Continuous (fun z => K r y m z) :=
    continuous_fundamental_output_slice hK hr hrm (hmc.le.trans hεT) y
  have hMass (r : ℝ) (hr : 0 < r) (hrm : r < m) (y : Torus2) :
      (∫ z, ‖K r y m z‖) ≤ (G : ℝ) :=
    integral_norm_fundamental_output_le hK hr hrm (hmc.le.trans hεT) G y (hDom r hr hrm y)
  have hRepr (r : ℝ) (hr : 0 < r) (hrm : r < m) (y : Torus2) (a : X) :
      w ((b a : ℝ) - r) • K r y (b a) (torusProj (x a)) =
        ∫ z, (O r a z).comp (K r y m z) := by
    rw [hComp r hr hrm y (b a) (torusProj (x a)) (hmc.trans_le (b a).2.1) (b a).2.2,
      ← integral_smul]
    apply integral_congr_ae
    filter_upwards with z
    ext v
    rfl
  refine ⟨C₀ * G + C₁, D₀ * G + D₁, ?_, ?_⟩
  · intro a r hr y
    by_cases hs : r ≤ e
    · have hrm : r < m := hs.trans_lt hem
      rw [hRepr r hr.1 hrm y a]
      refine (norm_integral_clm_comp_le (hOut r a) (hIn r hr.1 hrm y)
        C₀.coe_nonneg (hC₀ r ⟨hr.1.le, hs⟩ a) (hMass r hr.1 hrm y)).trans ?_
      rw [NNReal.coe_add, NNReal.coe_mul]
      exact le_add_of_nonneg_right C₁.coe_nonneg
    · have hpos : r ∈ Ioc e (uPos a : ℝ) := ⟨lt_of_not_ge hs, hr.2⟩
      have h : ‖w ((b a : ℝ) - r) • K r y (b a) (torusProj (x a))‖ ≤ (C₁ : ℝ) :=
        hC₁ a r hpos y
      refine h.trans ?_
      rw [NNReal.coe_add, NNReal.coe_mul]
      exact le_add_of_nonneg_left (mul_nonneg C₀.coe_nonneg G.coe_nonneg)
  · intro a a' r hr y
    by_cases hs : r ≤ e
    · have hrm : r < m := hs.trans_lt hem
      rw [hRepr r hr.1 hrm y a, hRepr r hr.1 hrm y a']
      refine (norm_sub_integral_clm_comp_le (hOut r a) (hOut r a') (hIn r hr.1 hrm y)
        (mul_nonneg D₀.coe_nonneg dist_nonneg)
        (hD₀ r ⟨hr.1.le, hs⟩ a a') (hMass r hr.1 hrm y)).trans ?_
      rw [NNReal.coe_add, NNReal.coe_mul, mul_right_comm (D₀ : ℝ)]
      exact mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right D₁.coe_nonneg) dist_nonneg
    · have hpos : r ∈ Ioc e (min (uPos a : ℝ) (uPos a' : ℝ)) := ⟨lt_of_not_ge hs, hr.2⟩
      have h : ‖w ((b a : ℝ) - r) • K r y (b a) (torusProj (x a)) -
          w ((b a' : ℝ) - r) • K r y (b a') (torusProj (x a'))‖ ≤ (D₁ : ℝ) * dist a a' :=
        hD₁ a a' r hpos y
      refine h.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
      rw [NNReal.coe_add, NNReal.coe_mul]
      exact le_add_of_nonneg_left (mul_nonneg D₀.coe_nonneg G.coe_nonneg)

/-- The weighted row on `(0, b]` equals the row at terminal time `max (ε²) b` on the
trimmed window `(0, max (ε²) b - ε²/2]`. Both omitted strips lie in the zero strip. -/
private theorem cylindricalKernelRowOn_trim_weightedWindow
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {w : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hw0 : ∀ s ∈ Icc (0 : ℝ) (ε ^ 2), w s = 0)
    {b : ℝ} (x : Torus2) (j : Fin (Module.finrank ℝ Y)) :
    cylindricalKernelRowOn (fun r y => w (b - r) • K r y b x) j 0 b =
      cylindricalKernelRowOn
        (fun r y => w (max (ε ^ 2) b - r) • K r y (max (ε ^ 2) b) x) j 0
        (max (ε ^ 2) b - ε ^ 2 / 2) := by
  let c := max (ε ^ 2) b
  let u := c - ε ^ 2 / 2
  let A : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) b
  let B : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) u
  funext z
  change A.indicator (cylindricalKernelRow (fun r y => w (b - r) • K r y b x) j) z =
    B.indicator (cylindricalKernelRow (fun r y => w (c - r) • K r y c x) j) z
  have hε₂ : 0 < ε ^ 2 := pow_pos hε _
  have hzero (t : ℝ) (ht : z.1 ≤ t) (hgap : t - z.1 ≤ ε ^ 2) :
      cylindricalKernelRow (fun r y => w (t - r) • K r y t x) j z = 0 := by
    simp only [cylindricalKernelRow_eq_adjoint, hw0 (t - z.1) ⟨sub_nonneg.2 ht, hgap⟩,
      zero_smul, map_zero, zero_apply]
  by_cases hlarge : ε ^ 2 ≤ b
  · have hc : c = b := max_eq_right hlarge
    have hu : u ≤ b := by dsimp only [u]; rw [hc]; linarith
    rw [hc]
    by_cases hz : z ∈ B
    · have ha : z ∈ A := ⟨hz.1, hz.2.trans hu⟩
      rw [indicator_of_mem ha, indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      by_cases ha : z ∈ A
      · rw [indicator_of_mem ha]
        have hz' : u < z.1 := lt_of_not_ge (fun h => hz ⟨ha.1, h⟩)
        exact hzero b ha.2 (by dsimp only [u] at hz'; rw [hc] at hz'; linarith)
      · exact indicator_of_notMem ha _
  · have hsmall : b ≤ ε ^ 2 := (lt_of_not_ge hlarge).le
    have hc : c = ε ^ 2 := max_eq_left hsmall
    have hleft : A.indicator
        (cylindricalKernelRow (fun r y => w (b - r) • K r y b x) j) z = 0 := by
      by_cases hz : z ∈ A
      · rw [indicator_of_mem hz]
        exact hzero b hz.2 ((sub_le_self _ hz.1.le).trans hsmall)
      · exact indicator_of_notMem hz _
    have hright : B.indicator
        (cylindricalKernelRow (fun r y => w (c - r) • K r y c x) j) z = 0 := by
      by_cases hz : z ∈ B
      · rw [indicator_of_mem hz]
        have hzu : z.1 ≤ u := hz.2
        exact hzero c (by dsimp only [u] at hzu; linarith)
          (by rw [hc]; exact sub_le_self _ hz.1.le)
      · exact indicator_of_notMem hz _
    exact hleft.trans hright.symm

/-- If the whole integration interval lies in the zero strip of the weight, the weighted
frozen integral is zero. -/
private theorem noisePathIntegral_weighted_eq_zero_of_short
    (W' : ℝ → TestDual Y) (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {w : ℝ → ℝ} {ε r b : ℝ} (hw0 : ∀ s ∈ Icc (0 : ℝ) (ε ^ 2), w s = 0)
    (x : Torus2) (hrb : r ≤ b) (hgap : b - r ≤ ε ^ 2) :
    noisePathIntegral W' (fun s y => w (b - s) • K s y b x) r b = 0 := by
  have hz : ∀ s ∈ Icc r b, ∀ y, (fun s y => w (b - s) • K s y b x) s y = 0 := by
    intro s hs y
    simp only [hw0 (b - s) ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩, zero_smul]
  rw [noisePathIntegral_eq_of_zero_upper_strip W' (fun s y => w (b - s) • K s y b x)
    le_rfl hrb hz]
  simp only [noisePathIntegral, sub_self, intervalIntegral.integral_same]

/-- For a smooth time weight `w` vanishing on
lags in `[0, ε²]`, the initial weighted convolution `w (b - r) • K r y b x` has a jointly
measurable modification with continuous paths on the terminal box, agreeing at each
parameter almost surely with the full positive lower-cutoff limit. The inputs are the
kernel composition through `ε²/4`, the heat domination of the incoming kernel, and,
at each parameter, closure rows of the actual window with that a.s. limit. -/
theorem IsCylindricalWiener.exists_continuous_unitBox_weightedInitialNoise_of_split
    [MeasurableSpace Y] [BorelSpace Y] (hW : IsCylindricalWiener 𝓕 P W) (d : ℕ)
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) {ε : ℝ} (hε : 0 < ε)
    (hw0 : ∀ s ∈ Icc (0 : ℝ) (ε ^ 2), w s = 0)
    (b : (Fin d → unitInterval) → Ioc (0 : ℝ) T)
    (x : (Fin d → unitInterval) → Fin 2 → ℝ)
    (hcell : ∀ a j, x a j ∈ Icc 0 (2 * Real.pi))
    (A B : ℝ≥0) (hb : LipschitzWith A b) (hx : LipschitzWith B x)
    (hComp : ∀ r, 0 < r → r < ε ^ 2 / 4 → ∀ y t z, ε ^ 2 / 4 < t → t ≤ T →
      K r y t z = ∫ v, (K (ε ^ 2 / 4) v t z).comp (K r y (ε ^ 2 / 4) v))
    (hDom : ε ^ 2 ≤ T → ∃ G : ℝ≥0, ∀ r, 0 < r → r < ε ^ 2 / 4 → ∀ y z,
      ‖K r y (ε ^ 2 / 4) z‖ ≤ (G : ℝ) * torusHeatKernel (ε ^ 2 / 4 - r) (z - y))
    (hFace : ∀ a, ∃ F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ j, (F j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn
          (fun r y => w ((b a : ℝ) - r) • K r y (b a) (torusProj (x a))) j 0 (b a)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω)
        (fun s y => w ((b a : ℝ) - s) • K s y (b a) (torusProj (x a))) r (b a))
        (𝓝[>] (0 : ℝ)) (𝓝 (hW.cylindricalVectorIntegral F ω))) :
    ∃ V : (Fin d → unitInterval) × Ω → Y, Measurable V ∧
      (∀ ω, Continuous (fun a => V (a, ω))) ∧
      ∀ a, ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω)
        (fun s y => w ((b a : ℝ) - s) • K s y (b a) (torusProj (x a))) r (b a))
        (𝓝[>] (0 : ℝ)) (𝓝 (V (a, ω))) := by
  by_cases hT : ε ^ 2 ≤ T
  · obtain ⟨G, hG⟩ := hDom hT
    let X := Fin d → unitInterval
    let c (a : X) : Icc (ε ^ 2) T :=
      ⟨max (ε ^ 2) (b a : ℝ), le_max_left _ _, max_le hT (b a).2.2⟩
    have hc : LipschitzWith A c := by
      have hb' : LipschitzWith A (fun a => (b a : ℝ)) :=
        LipschitzWith.of_dist_le_mul fun a a' => by
          simpa only [Subtype.dist_eq] using hb.dist_le_mul a a'
      apply LipschitzWith.of_dist_le_mul
      intro a a'
      simpa only [c, Subtype.dist_eq] using (hb'.const_max (ε ^ 2)).dist_le_mul a a'
    obtain ⟨C, D, hC, hD⟩ :=
      exists_weighted_initial_overlap_bounds_of_split hK hw hε hT hComp G hG
        c x hcell A B hc hx
    have hε₂ : 0 < ε ^ 2 := pow_pos hε _
    let l : X → Icc (0 : ℝ) T := fun _ => ⟨0, le_rfl, hε₂.le.trans hT⟩
    let u (a : X) : Icc (0 : ℝ) T := ⟨(c a : ℝ) - ε ^ 2 / 2,
      by linarith only [(c a).2.1, hε₂],
      (sub_le_self _ (by positivity)).trans (c a).2.2⟩
    let J (a : X) : ℝ → Torus2 → Y →L[ℝ] Y :=
      fun r y => w ((c a : ℝ) - r) • K r y (c a) (torusProj (x a))
    have hu : LipschitzWith A u := LipschitzWith.of_dist_le_mul fun a a' => by
      simpa only [u, Subtype.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right]
        using hc.dist_le_mul a a'
    have hlu (a : X) : (l a : ℝ) ≤ u a := (u a).2.1
    choose F hF hLimit using hFace
    have hRows (a : X) (j : Fin (Module.finrank ℝ Y)) :
        (F a j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (J a) j (l a) (u a) := by
      have h := hF a j
      rw [cylindricalKernelRowOn_trim_weightedWindow K hε hw0 (b := (b a : ℝ))
        (torusProj (x a)) j] at h
      exact h
    obtain ⟨E, hE, _⟩ := hW.exists_eLpNorm_sub_cylindricalVectorIntegral_varyingWindows_le
      l u hlu J F 0 A C D 1 (LipschitzWith.const _) hu edist_initial_unitBox_le_one
      (γ := 0) le_rfl (by norm_num) hRows
      (by simpa only [l, u, J, neg_zero, Real.rpow_zero, mul_one] using hC)
      (by simpa only [l, u, J, max_self, neg_zero, Real.rpow_zero, mul_one] using hD)
    simp only [sub_zero] at hE
    obtain ⟨V, hV, hv, he⟩ :=
      hW.exists_continuous_modification_unitBox_cylindricalVectorIntegral d F
        (by norm_num) E.coe_nonneg hE
    refine ⟨V, hV, hv, fun a => ?_⟩
    filter_upwards [he a, hLimit a] with ω hω hlim
    rw [hω]
    exact hlim
  · refine ⟨fun _ => 0, measurable_const, fun _ => continuous_const, fun a => ?_⟩
    filter_upwards with ω
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioc_mem_nhdsGT (b a).2.1] with r hr
    have hgap := (sub_le_self (b a : ℝ) hr.1.le).trans ((b a).2.2.trans (le_of_not_ge hT))
    exact (noisePathIntegral_weighted_eq_zero_of_short (W ω) K hw0
      (torusProj (x a)) hr.2 hgap).symm

section CovariantKernels

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤]

omit [FiniteDimensional ℝ 𝔤] in
private theorem contDiff_positive_background_slice
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ × SpaceLift => B u.1 (torusProj u.2))
      (Ioc (0 : ℝ) T ×ˢ univ)) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) T) :
    ContDiff ℝ 1 (B s ∘ torusProj) := by
  have hf : ContDiff ℝ 1 (fun x : SpaceLift => (s, x)) :=
    contDiff_const.prodMk contDiff_id
  exact contDiffOn_univ.mp ((hB.of_le (by simp)).comp hf.contDiffOn
    (fun _ _ => ⟨hs, mem_univ _⟩))

/-- The actual initial regularized noise of a covariant heat kernel
has a jointly measurable modification with continuous paths in the
terminal box and square-root moment growth for its centered supremum.
At each fixed terminal parameter it agrees almost surely with the full
positive lower-cutoff limit of the frozen integral. -/
theorem IsCovHeatKernel.exists_continuous_unitBox_regularizedNoise_initial
    [MeasurableSpace Y] [BorelSpace Y] (hW : IsCylindricalWiener 𝓕 P W) (d : ℕ)
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hp : IsCovHeatKernel act T B p)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ × (Fin 2 → ℝ) => B u.1 (torusProj u.2))
      (Ioc (0 : ℝ) T ×ˢ univ))
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    (b : (Fin d → unitInterval) → Ioc (0 : ℝ) T)
    (x : (Fin d → unitInterval) → Fin 2 → ℝ)
    (hcell : ∀ a j, x a j ∈ Icc 0 (2 * Real.pi))
    (A D : ℝ≥0) (hb : LipschitzWith A b) (hx : LipschitzWith D x)
    {p₀ : ℝ} (hp₀ : 2 ≤ p₀) (hpdim : (d : ℝ) / p₀ < 1 / 2) :
    ∃ V : (Fin d → unitInterval) × Ω → Y, Measurable V ∧
      (∀ ω, Continuous (fun a => V (a, ω))) ∧
      (∀ a, ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω)
        (regularizedCovariantHeatKernel p ρ ε (b a) (torusProj (x a))) r (b a))
        (𝓝[>] (0 : ℝ)) (𝓝 (V (a, ω)))) ∧
      ∀ a, ∃ C : ℝ≥0, ∀ k : ℝ, p₀ ≤ k →
        eLpNorm (fun ω => ⨆ a', ‖V (a', ω) - V (a, ω)‖ₑ) (ENNReal.ofReal k) P ≤
          ENNReal.ofReal (Real.sqrt (k + 2) * (C : ℝ)) := by
  have hSlice : ∀ s ∈ Ioc (0 : ℝ) T, ContDiff ℝ 1 (B s ∘ torusProj) :=
    fun _ hs => contDiff_positive_background_slice hB hs
  refine exists_continuous_initial_noise_of_split hW d hp hρ hε b x hcell A D hb hx
    ?_ ?_ (fun a => hp.exists_ae_regularizedNoise_initial hW act hskew hSlice hρ hε
      (b a).2.1 (b a).2.2 (torusProj (x a))) hp₀ hpdim
  · intro r hr hrm y t z hmt htT
    exact Proofs.isCovHeatKernel_comp act hskew hp hr hrm hmt htT
      (hB.mono fun _ hu => ⟨⟨(hr.trans hrm).trans_le hu.1.1, hu.1.2⟩, hu.2⟩) y z
  · intro hεT
    refine ⟨1, fun r hr hrm y z => ?_⟩
    simp only [NNReal.coe_one, one_mul]
    have hmT : ε ^ 2 / 4 ≤ T := (by nlinarith [sq_nonneg ε] : ε ^ 2 / 4 ≤ ε ^ 2).trans hεT
    exact Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew act hskew hp hr hrm hmT
      (fun s hs => hSlice s ⟨hr.trans hs.1, hs.2.le.trans hmT⟩) y z

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The initial-class Yang–Mills curvature kernel yields a joint
continuous version of the actual initial regularized convolution. The
spatial mass bound before the positive split uses the integrable
curvature growth supplied by the weighted initial class. -/
theorem IsInitialClassFlow.exists_continuous_unitBox_regularizedCurvatureNoise_initial
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 μ w) (d : ℕ)
    {S : YMHSetting n 𝔤 E} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B) (hκ : κ < 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    (b : (Fin d → unitInterval) → Ioc (0 : ℝ) T)
    (x : (Fin d → unitInterval) → Fin 2 → ℝ)
    (hcell : ∀ a j, x a j ∈ Icc 0 (2 * Real.pi))
    (A D : ℝ≥0) (hb : LipschitzWith A b) (hx : LipschitzWith D x)
    {p₀ : ℝ} (hp₀ : 2 ≤ p₀) (hpdim : (d : ℝ) / p₀ < 1 / 2) :
    ∃ V : (Fin d → unitInterval) × Ω → OneFormVal 𝔤, Measurable V ∧
      (∀ ω, Continuous (fun a => V (a, ω))) ∧
      (∀ a, ∀ᵐ ω ∂μ, Tendsto (fun r => noisePathIntegral (w ω)
        (regularizedCovariantHeatKernel q ρ ε (b a) (torusProj (x a))) r (b a))
        (𝓝[>] (0 : ℝ)) (𝓝 (V (a, ω)))) ∧
      ∀ a, ∃ C : ℝ≥0, ∀ k : ℝ, p₀ ≤ k →
        eLpNorm (fun ω => ⨆ a', ‖V (a', ω) - V (a, ω)‖ₑ) (ENNReal.ofReal k) μ ≤
          ENNReal.ofReal (Real.sqrt (k + 2) * (C : ℝ)) := by
  refine exists_continuous_initial_noise_of_split hW d hq hρ hε b x hcell A D hb hx
    (fun r hr hrm y t z hmt htT =>
      Proofs.isCovHeatKernelCurv_bracket_comp S hI.1.2.1 hq hr hrm hmt htT y z)
    ?_ (fun a => hI.exists_ae_regularizedCurvatureNoise_initial hW hκ hq hρ hε
      (b a).2.1 (b a).2.2 (torusProj (x a))) hp₀ hpdim
  intro hεT
  let m := ε ^ 2 / 4
  have hmT : m ≤ T := (by dsimp only [m]; nlinarith [sq_nonneg ε] : m ≤ ε ^ 2).trans hεT
  obtain ⟨C, _, hC⟩ := hI.exists_integral_curvatureSup_le hκ
  let M := (C : ℝ) * m ^ (1 - (1 + κ) / 2) / (1 - (1 + κ) / 2)
  let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ * M)
  refine ⟨⟨G, Real.exp_nonneg _⟩, fun r hr hrm y z => ?_⟩
  have hg : Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      (∫ s in r..m, ⨆ x : Torus2, ‖curvature S (B s) x 0 1‖)) ≤ G :=
    Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (hC r m hr.le hrm.le hmT) (by positivity))
  exact (Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S
    hI.1.2.1 hq hr hrm hmT y z).trans
      (mul_le_mul_of_nonneg_right hg (torusHeatKernel_pos (sub_pos.2 hrm) _).le)

end CovariantKernels

end YangMillsGlobal
