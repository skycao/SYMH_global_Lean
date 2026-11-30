/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.IsParabolicC10On
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.LocalTheory.SchauderInterfaces

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Frozen.Renorm.MollifierClassNonempty
import YangMillsGlobal.Heat.CovariantIntegralCalculus
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.MixedDerivativeBounds
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.SpaceTimeWordCalculus
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Schauder kernel rows

Internal localized row estimates for both Schauder kernels from `Yang-Mills_Global.tex`,
L8402–8404 and L8440–8459.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
/-- Internal: the direct sum of two positive-gap smooth kernels is positive-gap smooth. -/
theorem isPositiveGapSmooth_yKernel {q : OperatorKernel (OneFormVal 𝔤)} {p : OperatorKernel V}
    {T : ℝ} (hq : IsPositiveGapSmooth q T) (hp : IsPositiveGapSmooth p T) :
    IsPositiveGapSmooth (yKernel q p) T := by
  let P := WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V
  let D := ContinuousLinearMap.prodMapL ℝ (OneFormVal 𝔤) (OneFormVal 𝔤) V V
  have hD : ContDiff ℝ (⊤ : ℕ∞)
      (fun ab : (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) × (V →L[ℝ] V) => yEndSum ab.1 ab.2) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun ab => P.symm.toContinuousLinearMap.comp
      ((D ab).comp P.toContinuousLinearMap))
    exact contDiff_const.clm_comp (D.contDiff.clm_comp contDiff_const)
  simpa only [IsPositiveGapSmooth, Function.comp_def, yKernel, Prod.fst, Prod.snd] using
    hD.comp_contDiffOn (hq.prodMk hp)

private theorem mixedRowLoss_le_lossFactor (S : YMHSetting n 𝔤 V)
    (B : SchauderCylinderField (OneFormVal 𝔤)) (T C₀ ϰ : ℝ) {C D : ℝ} (hCD : C ≤ D)
    {k m d : ℕ} (hk : k ≤ 10) (hm : m ≤ 1) (hd : d ≤ 1) :
    mixedRowLoss S B T C₀ C k m d ≤ ENNReal.ofReal D * lossFactor S C₀ ϰ T B := by
  let G := fun r => curvature S (B r)
  let Q (i : ℕ) : ℝ≥0∞ := 1 + curvNorm S B G 0 T i
  have hindex : max k (m + 2 * d) ≤ 100 := max_le (by omega) (by omega)
  have hQ : Q (max k (m + 2 * d)) ≤ Q 100 :=
    add_le_add le_rfl (curvNorm_mono_k S B G 0 T hindex)
  have hpow (W : ℝ≥0∞) :
      Q (max k (m + 2 * d)) ^ (k + m + 2 * d + 2) ≤ (Q 100 + W) ^ (100 : ℕ) := by
    calc
      _ ≤ Q 100 ^ (k + m + 2 * d + 2) := pow_le_pow_left' hQ _
      _ ≤ Q 100 ^ (100 : ℕ) := pow_le_pow_right' (show 1 ≤ Q 100 from le_self_add) (by omega)
      _ ≤ _ := pow_le_pow_left' (show Q 100 ≤ Q 100 + W from le_self_add) _
  unfold mixedRowLoss lossFactor
  rw [mul_assoc (ENNReal.ofReal C)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hCD) (mul_le_mul' le_rfl (hpow _))

private theorem exists_localizedRowBounds_of_mixedBareRows (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (valid : ℝ → SchauderCylinderField (OneFormVal 𝔤) → OperatorKernel E → Prop)
    (hsmooth : ∀ {T B K}, valid T B K → IsPositiveGapSmooth K T)
    {C₀ c : ℝ} (hraw : MixedBareRows S act valid C₀ c) {d : ℕ} (hd : d ≤ 1)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∃ D : ℝ, 0 < D ∧ ∀ {D' c' : ℝ}, D ≤ D' → c' ≤ c →
      ∀ (ϰ : ℝ) {T N : ℝ} {B : SchauderCylinderField (OneFormVal 𝔤)} {K : OperatorKernel E},
        0 < T → T ≤ 1 / 128 → IsYMFlowOn S (Ioc 0 T) B → valid T B K → 0 < N →
        localizedRowBounds act B K χ T N (lossFactor S C₀ ϰ T B) d D' c' := by
  obtain ⟨ρ₀, hρ₀⟩ := YangMillsGlobal.mollifierClass_nonempty
  choose C hC hrow using fun i : Fin 11 × Fin 2 =>
    localized_mixedKernelRows_le_of_bareRows S act valid hsmooth hraw i.1 i.2 d hd hχ hρ₀
  let D := Finset.univ.sup' Finset.univ_nonempty C
  have hCD (i : Fin 11 × Fin 2) : C i ≤ D := Finset.le_sup' C (Finset.mem_univ i)
  refine ⟨D, (hC (0, 0)).trans_le (hCD (0, 0)), ?_⟩
  intro D' c' hDD' hc' ϰ T N B K hT hsmall hB hK hN w hw v hv s t hs hst ht y x
  by_cases hlag : t - s ∈ Icc ((64 : ℝ)⁻¹ * (N ^ 2)⁻¹) (64 * (N ^ 2)⁻¹)
  · let i : Fin 11 × Fin 2 := (⟨parabolicOrder w, by omega⟩, ⟨v.length, by omega⟩)
    have hcut := (hrow i hT hsmall hB hK hN hs hst ht hlag.1 hlag.2 w v rfl rfl y x).2.1
    have hexponent : (if d = 0 then -(v.length : ℝ) else -((v.length : ℝ) + 2)) / 2 =
        -((v.length : ℝ) + 2 * d) / 2 := by
      interval_cases d <;> norm_num
    refine hcut.trans (mul_le_mul' (mixedRowLoss_le_lossFactor S B T C₀ ϰ
      ((hCD i).trans hDD') hw hv hd) ?_)
    unfold mixedRowScale
    rw [hexponent]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc' (sq_nonneg N)) (sq_nonneg (dist x y))))
  · rw [mixedKernelRow_dyadicKernel_eq_zero_of_lag_not_mem act hχ hN hs hst ht hlag w v d y x]
    exact (enorm_zero (E := E →L[ℝ] E)).le.trans zero_le

/-- TeX L8440–8459 and L8402–8404. Supply the localized mixed bounds for the
curvature and curvature-free kernels and absorb the finite word orders into
lossFactor. Source spatial words carry the sign of the frozen source action. -/
theorem schauderBothKernels_localizedRows (S : YMHSetting n 𝔤 V) (d : ℕ) (hd : d ≤ 1) :
    ∀ᶠ C₀ in atTop, 0 ≤ C₀ ∧ ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
      ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
        {p : OperatorKernel V} {j : ℕ},
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        IsCovHeatKernel (schauderHiggsAct S) T B p → lowDyadicScale T ≤ (2 : ℝ) ^ j →
        (∀ q, IsCovHeatKernelCurv S S.bracket T B q →
          IsPositiveGapSmooth (yKernel q p) T ∧
          localizedRowBounds (yAct S) B (yKernel q p) χ T ((2 : ℝ) ^ j)
            (lossFactor S C₀ ϰ T B) d D c) ∧
        (∀ p', IsCovHeatKernel (oneFormAct S.bracket) T B p' →
          IsPositiveGapSmooth (yKernel p' p) T ∧
          localizedRowBounds (yAct S) B (yKernel p' p) χ T ((2 : ℝ) ^ j)
            (lossFactor S C₀ ϰ T B) d D c) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), curvedKernel_mixedBareRows S,
    curvatureFreeKernel_mixedBareRows S] with C₀ hC₀ hcurved hfree
  obtain ⟨c₁, hc₁, hcurved⟩ := hcurved
  obtain ⟨c₂, hc₂, hfree⟩ := hfree
  let curved (T : ℝ) (B : SchauderCylinderField (OneFormVal 𝔤))
      (K : OperatorKernel (NoiseSpace 𝔤 V)) : Prop :=
    ∃ q p, IsCovHeatKernelCurv S S.bracket T B q ∧
      IsCovHeatKernel (schauderHiggsAct S) T B p ∧ K = yKernel q p
  let curvatureFree (T : ℝ) (B : SchauderCylinderField (OneFormVal 𝔤))
      (K : OperatorKernel (NoiseSpace 𝔤 V)) : Prop :=
    ∃ p' p, IsCovHeatKernel (oneFormAct S.bracket) T B p' ∧
      IsCovHeatKernel (schauderHiggsAct S) T B p ∧ K = yKernel p' p
  have hcurvedSmooth {T B K} (h : curved T B K) : IsPositiveGapSmooth K T := by
    obtain ⟨q, p, hq, hp, rfl⟩ := h
    exact isPositiveGapSmooth_yKernel hq.1 hp.1
  have hfreeSmooth {T B K} (h : curvatureFree T B K) : IsPositiveGapSmooth K T := by
    obtain ⟨p', p, hp', hp, rfl⟩ := h
    exact isPositiveGapSmooth_yKernel hp'.1 hp.1
  refine ⟨hC₀, Eventually.of_forall fun ϰ χ hχ => ?_⟩
  obtain ⟨D₁, hD₁, hrows₁⟩ :=
    exists_localizedRowBounds_of_mixedBareRows S (yAct S) curved hcurvedSmooth hcurved hd hχ
  obtain ⟨D₂, _, hrows₂⟩ :=
    exists_localizedRowBounds_of_mixedBareRows S (yAct S) curvatureFree hfreeSmooth hfree hd hχ
  refine ⟨max D₁ D₂, min c₁ c₂, hD₁.trans_le (le_max_left _ _), lt_min hc₁ hc₂, ?_⟩
  intro T A₀ B p j hT hsmall hB hp _
  have hN : 0 < (2 : ℝ) ^ j := by positivity
  constructor
  · intro q hq
    have hK : curved T B (yKernel q p) := ⟨q, p, hq, hp, rfl⟩
    exact ⟨hcurvedSmooth hK,
      hrows₁ (le_max_left _ _) (min_le_left _ _) ϰ hT hsmall hB.2.1 hK hN⟩
  · intro p' hp'
    have hK : curvatureFree T B (yKernel p' p) := ⟨p', p, hp', hp, rfl⟩
    exact ⟨hfreeSmooth hK,
      hrows₂ (le_max_right _ _) (min_le_right _ _) ϰ hT hsmall hB.2.1 hK hN⟩

section DuhamelWords

omit [FiniteDimensional ℝ E] in
private theorem schauderDyadicKernel_eq_zero_of_small_lag (K : OperatorKernel E)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) {N s t : ℝ}
    (hlag : N ^ 2 * (t - s) < 1 / 16) (x y : Torus2) :
    dyadicKernel K χ N t x s y = 0 := by
  have hzero : χ (N ^ 2 * (t - s)) = 0 := by
    by_contra h
    exact (not_le_of_gt hlag) (hχ.2.2.1 (show _ ∈ Function.support χ from h)).1
  simp [dyadicKernel, dyadicCutoffN, hzero]

omit [FiniteDimensional ℝ 𝔤] in
private theorem schauderTerminalRow_eq_zero_of_small_lag (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (K : OperatorKernel E) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) {T N s : ℝ} (y : Torus2) (w : List (Option (Fin 2))) :
    ∀ t ∈ Ioc (0 : ℝ) T, N ^ 2 * (t - s) < 1 / 16 →
      ∀ x, schauderTerminalRow act B K χ T N w t x s y = 0 := by
  induction w with
  | nil => exact fun t _ hlag x => schauderDyadicKernel_eq_zero_of_small_lag K hχ hlag x y
  | cons letter w ih =>
    intro t ht hlag x
    cases letter with
    | none =>
      have hlagCont : Continuous (fun r : ℝ => N ^ 2 * (r - s)) :=
        continuous_const.mul (continuous_id.sub continuous_const)
      have hloc : ∀ᶠ r in 𝓝[Ioc 0 T] t, N ^ 2 * (r - s) < 1 / 16 :=
        hlagCont.continuousWithinAt.eventually_lt continuousWithinAt_const hlag
      have heq : (fun r => schauderTerminalRow act B K χ T N w r x s y)
          =ᶠ[𝓝[Ioc 0 T] t] fun _ => 0 := by
        filter_upwards [eventually_mem_nhdsWithin, hloc] with r hr hrLag
        exact ih r hr hrLag x
      change derivWithin (fun r => schauderTerminalRow act B K χ T N w r x s y) (Ioc 0 T) t = 0
      rw [heq.derivWithin_eq_of_mem ht]
      exact congrFun (derivWithin_const _ _) t
    | some i =>
      change covD (kernelTerminalAction act) (B t) i
        (fun z => schauderTerminalRow act B K χ T N w t z s y) x = 0
      rw [show (fun z => schauderTerminalRow act B K χ T N w t z s y) = 0 from
        funext (ih t ht hlag)]
      simp [covD, torusPartial]

/-- Localizing in the lag gives a jointly smooth lift on the fixed source and terminal slab. -/
private theorem schauderTerminalRow_contDiffOn_lift (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (K : OperatorKernel E) {χ : ℝ → ℝ} {T N : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hK : IsPositiveGapSmooth K T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) (w : List (Option (Fin 2))) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : (ℝ × (Fin 2 → ℝ)) × (ℝ × (Fin 2 → ℝ)) =>
        schauderTerminalRow act B K χ T N w q.2.1 (torusProj q.2.2) q.1.1 (torusProj q.1.2))
      ((Ioi 0 ×ˢ univ) ×ˢ (Ioc 0 T ×ˢ univ)) := by
  let D : Set ((ℝ × (Fin 2 → ℝ)) × (ℝ × (Fin 2 → ℝ))) :=
    (Ioi 0 ×ˢ univ) ×ˢ (Ioc 0 T ×ˢ univ)
  have hD : UniqueDiffOn ℝ D := ((uniqueDiffOn_Ioi 0).prod uniqueDiffOn_univ).prod
    ((uniqueDiffOn_Ioc 0 T).prod uniqueDiffOn_univ)
  induction w with
  | nil =>
    apply contDiffOn_of_locally_contDiffOn
    intro q hq
    by_cases hgap : q.1.1 < q.2.1
    · let U := {p : (ℝ × (Fin 2 → ℝ)) × (ℝ × (Fin 2 → ℝ)) | p.1.1 < p.2.1}
      have hU : IsOpen U := isOpen_lt (continuous_fst.fst) (continuous_snd.fst)
      refine ⟨U, hU, hgap, ?_⟩
      have hs : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : (ℝ × (Fin 2 → ℝ)) × (ℝ × (Fin 2 → ℝ)) => χ (N ^ 2 * (p.2.1 - p.1.1))) :=
        hχ.1.comp (contDiff_const.mul (contDiff_snd.fst.sub contDiff_fst.fst))
      have hmap : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : (ℝ × (Fin 2 → ℝ)) × (ℝ × (Fin 2 → ℝ)) => (p.1.1, p.1.2, p.2)) :=
        contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)
      exact hs.contDiffOn.smul (hK.comp hmap.contDiffOn (fun p hp =>
        ⟨hp.1.1.1, hp.2, hp.1.2.1.2⟩))
    · let U := {p : (ℝ × (Fin 2 → ℝ)) × (ℝ × (Fin 2 → ℝ)) |
        N ^ 2 * (p.2.1 - p.1.1) < 1 / 16}
      have hU : IsOpen U := isOpen_lt
        (continuous_const.mul (continuous_snd.fst.sub continuous_fst.fst)) continuous_const
      have hqU : q ∈ U := (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N)
        (sub_nonpos.mpr (le_of_not_gt hgap))).trans_lt (by norm_num)
      refine ⟨U, hU, hqU, (contDiffOn_const (c := (0 : E →L[ℝ] E))).congr ?_⟩
      intro p hp
      exact schauderDyadicKernel_eq_zero_of_small_lag K hχ hp.2 _ _
  | cons a w ih =>
    let R (q : (ℝ × (Fin 2 → ℝ)) × (ℝ × (Fin 2 → ℝ))) :=
      schauderTerminalRow act B K χ T N w q.2.1 (torusProj q.2.2) q.1.1 (torusProj q.1.2)
    have hR : ContDiffOn ℝ (⊤ : ℕ∞) R D := ih
    have hder := hR.fderivWithin (m := (⊤ : ℕ∞)) hD (by simp)
    cases a with
    | none =>
      apply ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) (0, 1, 0)).contDiff.comp_contDiffOn
        hder).congr
      rintro ⟨p, r, z⟩ hq
      have hl : HasDerivAt (fun u : ℝ => (p, u, z)) (0, 1, 0) r := by
        simpa using (hasDerivAt_const r p).prodMk
          ((hasDerivAt_id r).prodMk (hasDerivAt_const r z))
      have hline := (hR.differentiableOn (by simp) _ hq).hasFDerivWithinAt.comp_hasDerivWithinAt r
        hl.hasDerivWithinAt (fun u hu => show (p, u, z) ∈ D from ⟨hq.1, hu, mem_univ _⟩)
      exact hline.derivWithin (uniqueDiffOn_Ioc 0 T r hq.2.1)
    | some j =>
      have hpartial : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun q : (ℝ × (Fin 2 → ℝ)) × (ℝ × (Fin 2 → ℝ)) => torusPartial j
            (fun x => schauderTerminalRow act B K χ T N w q.2.1 x q.1.1 (torusProj q.1.2))
            (torusProj q.2.2)) D := by
        let v : (ℝ × (Fin 2 → ℝ)) × (ℝ × (Fin 2 → ℝ)) := (0, 0, Pi.single j 1)
        apply ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) v).contDiff.comp_contDiffOn hder).congr
        rintro ⟨p, r, z⟩ hq
        have hline := (hR.differentiableOn (by simp) _ hq).hasFDerivWithinAt.comp_hasFDerivAt z
          ((hasFDerivAt_const p z).prodMk (hasFDerivAt_prodMk_right (𝕜 := ℝ) r z))
          (Eventually.of_forall fun v => show (p, r, v) ∈ D from ⟨hq.1, hq.2.1, mem_univ _⟩)
        change HasFDerivAt
          ((fun x => schauderTerminalRow act B K χ T N w r x p.1 (torusProj p.2)) ∘ torusProj)
          _ z at hline
        rw [torusPartial_torusProj hline.differentiableAt, hline.fderiv]
        rfl
      have hmaps : MapsTo (Prod.snd : (ℝ × (Fin 2 → ℝ)) × (ℝ × (Fin 2 → ℝ)) → _)
          D (Ioc 0 T ×ˢ univ) := fun _ hq => hq.2
      have hBi := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn
        (hB.comp contDiff_snd.contDiffOn hmaps)
      let A : 𝔤 →L[ℝ] (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
        (kernelTerminalAction act).toContinuousBilinearMap
      have hA := (A.contDiff.comp_contDiffOn hBi).clm_apply hR
      refine hpartial.add (hA.congr fun q _ => ?_)
      exact ((kernelTerminalAction act).toContinuousBilinearMap_apply _ _).symm

omit [FiniteDimensional ℝ E] in
/-- Differentiate on a convex time set by dominating the slopes with the derivative bound. -/
private theorem schauderHasDerivWithinAt_integral_of_dominated {P : Type*} [MeasurableSpace P]
    {μ : Measure P} {J : Set ℝ} (hJ : Convex ℝ J) {t : ℝ} (ht : t ∈ J)
    {F D : ℝ → P → E} {bound : P → ℝ} (hInt : ∀ r ∈ J, Integrable (F r) μ)
    (hBound : Integrable bound μ) (hD : ∀ᵐ z ∂μ, ∀ r ∈ J,
      HasDerivWithinAt (fun u => F u z) (D r z) J r ∧ ‖D r z‖ ≤ bound z) :
    HasDerivWithinAt (fun r => ∫ z, F r z ∂μ) (∫ z, D t z ∂μ) J t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hmem : ∀ᶠ r in 𝓝[J \ {t}] t, r ∈ J \ {t} := eventually_mem_nhdsWithin
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (l := 𝓝[J \ {t}] t) (F := fun r z => slope (fun u => F u z) t r)
    (f := D t) bound (hmem.mono fun r hr => by
      simp only [slope_def_module]
      exact ((hInt r hr.1).aestronglyMeasurable.sub
        (hInt t ht).aestronglyMeasurable).const_smul _)
    (hmem.mono fun r hr => hD.mono fun z hz => by
      have hmv := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu => (hz u hu).1) (fun u hu => (hz u hu).2) ht hr.1
      have hn : 0 < ‖r - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hr.2)
      rw [slope_def_module, norm_smul, norm_inv, ← div_eq_inv_mul]
      exact (div_le_iff₀ hn).2 hmv)
    hBound (hD.mono fun z hz => hasDerivWithinAt_iff_tendsto_slope.mp (hz t ht).1)
  apply hlim.congr'
  filter_upwards [hmem] with r hr
  simp only [slope_def_module, integral_smul, integral_sub (hInt r hr.1) (hInt t ht)]

/-- TeX L8541–8546. Extend by the lag cutoff to the fixed cylinder, use
covD_integral_of_dominated and dominated differentiation along time, and
induct on the output word with one-sided time derivatives at T. -/
theorem schauderDuhamel_words_of_uniform_rows (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (K : OperatorKernel E) {χ : ℝ → ℝ} {T N : ℝ}
    (hT : 0 < T) (hN : 0 < N) (hχ : χ ∈ dyadicCutoffClass)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hK : IsPositiveGapSmooth K T)
    (hBound : ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 10 →
      ∃ M : ℝ, ∀ t ∈ Ioc (0 : ℝ) T, ∀ x s y, 0 < s → s < t →
        ‖schauderTerminalRow act B K χ T N w t x s y‖ ≤ M)
    (f : ℝ → Torus2 → E) (hf : Integrable (Function.uncurry f) (schauderCylinder T)) :
    (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ N t x z.1 z.2 (f z.1 z.2))
        (Ioo (0 : ℝ) t ×ˢ univ)) ∧
    IsParabolicC10On act B T (dyadicDuhamel K χ N f) ∧
    ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 10 → ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      spaceTimeDerivativeWord act B T (dyadicDuhamel K χ N f) w t x =
        ∫ z in Ioo (0 : ℝ) t ×ˢ univ,
          schauderTerminalRow act B K χ T N w t x z.1 z.2 (f z.1 z.2) := by
  let J := Ioc (0 : ℝ) T
  let S : Set (ℝ × Torus2) := J ×ˢ univ
  let μ := schauderCylinder T
  let R (w : List (Option (Fin 2))) (t : ℝ) (x : Torus2) (z : ℝ × Torus2) :=
    schauderTerminalRow act B K χ T N w t x z.1 z.2
  let F (w : List (Option (Fin 2))) (t : ℝ) (x : Torus2) (z : ℝ × Torus2) :=
    R w t x z (f z.1 z.2)
  let G (w : List (Option (Fin 2))) (t : ℝ) (x : Torus2) := ∫ z, F w t x z ∂μ
  have hμ : μ = (volume : Measure (ℝ × Torus2)).restrict S :=
    Measure.restrict_prod_eq_prod_univ J
  have hmS : MeasurableSet S := measurableSet_Ioc.prod MeasurableSet.univ
  have hsource : ∀ᵐ z : ℝ × Torus2 ∂μ, z ∈ S := hμ ▸ ae_restrict_mem hmS
  -- Rows above the moving integration limit vanish, including at the limit itself.
  have hzero (w) {t : ℝ} (ht : t ∈ J) (x : Torus2) (z : ℝ × Torus2) (hz : t ≤ z.1) :
      R w t x z = 0 :=
    schauderTerminalRow_eq_zero_of_small_lag act B K hχ z.2 w t ht
      ((mul_nonpos_of_nonneg_of_nonpos (pow_pos hN 2).le
        (sub_nonpos.mpr hz)).trans_lt (by norm_num)) x
  have hcut (w) {t : ℝ} (ht : t ∈ J) (x : Torus2) :
      G w t x = ∫ z in Ioo (0 : ℝ) t ×ˢ univ, F w t x z := by
    rw [show G w t x = ∫ z, F w t x z ∂μ from rfl, hμ]
    have hsub : Ioo (0 : ℝ) t ×ˢ (univ : Set Torus2) ⊆ S :=
      fun z hz => ⟨⟨hz.1.1, hz.1.2.le.trans ht.2⟩, hz.2⟩
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmS hsub ?_
    intro z hz
    have hle : t ≤ z.1 := le_of_not_gt fun hlt => hz.2 ⟨⟨hz.1.1.1, hlt⟩, mem_univ _⟩
    change R w t x z (f z.1 z.2) = 0
    rw [hzero w ht x z hle, zero_apply]
  have hLift := schauderTerminalRow_contDiffOn_lift act B K hχ hK hB (N := N)
  have hRowCont (w) : ContinuousOn
      (fun p : (ℝ × Torus2) × (ℝ × Torus2) => R w p.2.1 p.2.2 p.1)
      ((Ioi 0 ×ˢ univ) ×ˢ S) := by
    let π : ℝ × (Fin 2 → ℝ) → ℝ × Torus2 := Prod.map id torusProj
    have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((hπ.prodMap hπ).restrictPreimage _).continuous_comp_iff.mp
      (continuousOn_iff_continuous_domRestrict.mp (hLift w).continuousOn)
  have hSlice (w) (z : ℝ × Torus2) (hz : z ∈ S) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => R w q.1 (torusProj q.2) z)
        (J ×ˢ univ) := by
    obtain ⟨y, hy⟩ := torusProj_surjective z.2
    simpa only [R, Function.comp_def, id_eq, hy] using
      (hLift w).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun q hq => show ((z.1, y), q) ∈ (Ioi 0 ×ˢ univ) ×ˢ (Ioc 0 T ×ˢ univ) from
          ⟨⟨hz.1.1, mem_univ y⟩, hq⟩)
  have hReg (w) (z : ℝ × Torus2) (hz : z ∈ S) :
      IsParabolicC10On (kernelTerminalAction act) B T (fun t x => R w t x z) :=
    isParabolicC10On_of_contDiffOn (kernelTerminalAction act) hB (hSlice w z hz)
  choose M hM using hBound
  have hM_nonneg (w) (hw : parabolicOrder w ≤ 10) : 0 ≤ M w hw :=
    (norm_nonneg _).trans (hM w hw T ⟨hT, le_rfl⟩ 0 (T / 2) 0 (half_pos hT) (half_lt_self hT))
  let b (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) (z : ℝ × Torus2) :=
    M w hw * ‖f z.1 z.2‖
  have hb (w) (hw : parabolicOrder w ≤ 10) : Integrable (b w hw) μ := hf.norm.const_mul _
  have hFBound (w) (hw : parabolicOrder w ≤ 10) (z : ℝ × Torus2) (hz : z ∈ S)
      (t : ℝ) (ht : t ∈ J) (x : Torus2) : ‖F w t x z‖ ≤ b w hw z := by
    apply (ContinuousLinearMap.le_opNorm (R w t x z) (f z.1 z.2)).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    by_cases hst : z.1 < t
    · exact hM w hw t ht x z.1 z.2 hz.1.1 hst
    · simpa only [hzero w ht x z (le_of_not_gt hst), norm_zero] using hM_nonneg w hw
  have hInt (w) (hw : parabolicOrder w ≤ 10) (t : ℝ) (ht : t ∈ J) (x : Torus2) :
      Integrable (F w t x) μ := by
    have hc : ContinuousOn (R w t x) S :=
      (hRowCont w).comp (continuous_id.prodMk continuous_const).continuousOn
        (show MapsTo (fun z : ℝ × Torus2 => (z, (t, x))) S ((Ioi 0 ×ˢ univ) ×ˢ S) from
          fun _ hz => ⟨⟨hz.1.1, mem_univ _⟩, ht, mem_univ x⟩)
    have hm : AEStronglyMeasurable (R w t x) μ := hμ.symm ▸ hc.aestronglyMeasurable hmS
    have heval : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact (hb w hw).mono' (heval.comp_aestronglyMeasurable (hm.prodMk hf.aestronglyMeasurable))
      (hsource.mono fun z hz => hFBound w hw z hz t ht x)
  have hCont (w) (hw : parabolicOrder w ≤ 10) : ContinuousOn (Function.uncurry (G w)) S := by
    intro p hp
    have hmem : ∀ᶠ q in 𝓝[S] p, q ∈ S := eventually_mem_nhdsWithin
    refine tendsto_integral_filter_of_dominated_convergence (b w hw)
      (hmem.mono fun q hq => (hInt w hw q.1 hq.1 q.2).aestronglyMeasurable)
      (hmem.mono fun q hq => hsource.mono fun z hz => hFBound w hw z hz q.1 hq.1 q.2)
      (hb w hw) ?_
    filter_upwards [hsource] with z hz
    have hc := (hRowCont w).comp (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun q : ℝ × Torus2 => (z, q)) S ((Ioi 0 ×ˢ univ) ×ˢ S) from
        fun _ hq => ⟨⟨hz.1.1, mem_univ _⟩, hq⟩)
    exact (hc p hp).clm_apply continuousWithinAt_const
  have htime (w) (hw : parabolicOrder w ≤ 10) (hd : parabolicOrder (none :: w) ≤ 10)
      (t : ℝ) (ht : t ∈ J) (x : Torus2) :
      HasDerivWithinAt (fun r => G w r x) (G (none :: w) t x) J t := by
    refine schauderHasDerivWithinAt_integral_of_dominated (convex_Ioc _ _) ht
      (D := fun r => F (none :: w) r x) (fun r hr => hInt w hw r hr x) (hb (none :: w) hd) ?_
    filter_upwards [hsource] with z hz
    intro r hr
    refine ⟨?_, hFBound (none :: w) hd z hz r hr x⟩
    have h := (hReg w z hz [] (by decide)).2.1 (by decide) r hr x
    exact (ContinuousLinearMap.apply ℝ E (f z.1 z.2)).hasFDerivAt.comp_hasDerivWithinAt r
      h.hasDerivWithinAt
  have hspace (w) (hw : parabolicOrder w ≤ 10) (i : Fin 2)
      (hd : parabolicOrder (some i :: w) ≤ 10) (t : ℝ) (ht : t ∈ J) (x : Torus2) :
      DifferentiableAt ℝ (fun r : ℝ => G w t (x + Pi.single i (r : AddCircle (2 * Real.pi)))) 0 ∧
      covD act (B t) i (G w t) x = G (some i :: w) t x := by
    let A (q : Torus2) : E →L[ℝ] E := act.toContinuousBilinearMap (B t q i)
    have hBt : Continuous (B t) := continuous_of_continuous_comp_torusProj
      (contDiff_torus_slice hB ht).continuous
    have hA : Continuous A := by
      exact act.toContinuousBilinearMap.continuous.comp
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous.comp hBt)
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
    have hPoint (q : Torus2) (z : ℝ × Torus2) (hz : z ∈ S) :
        HasDerivAt (fun u : ℝ => F w t (q + Pi.single i (u : AddCircle (2 * Real.pi))) z)
          (F (some i :: w) t q z - A q (F w t q z)) 0 := by
      have h := (hReg w z hz [] (by decide)).2.2 (by decide) t ht q i
      change DifferentiableAt ℝ
        (fun u : ℝ => R w t (q + Pi.single i (u : AddCircle (2 * Real.pi))) z) 0 at h
      have heval := (ContinuousLinearMap.apply ℝ E (f z.1 z.2)).hasFDerivAt.comp_hasDerivAt 0
        h.hasDerivAt
      apply heval.congr_deriv
      change torusPartial i (fun x => R w t x z) q (f z.1 z.2) =
        covD (kernelTerminalAction act) (B t) i (fun x => R w t x z) q (f z.1 z.2) -
          A q (F w t q z)
      rw [covD, add_apply]
      change _ = _ + A q (F w t q z) - A q (F w t q z)
      rw [add_sub_cancel_right]
    have hCov (q : Torus2) (z : ℝ × Torus2) (hz : z ∈ S) :
        covD act (B t) i (fun x => F w t x z) q = F (some i :: w) t q z := by
      rw [covD, torusPartial, (hPoint q z hz).deriv]
      rw [← act.toContinuousBilinearMap_apply, sub_add_cancel]
    -- The plain derivative along a coordinate line subtracts the connection term.
    let line (r : ℝ) := x + Pi.single i (r : AddCircle (2 * Real.pi))
    let D (r : ℝ) (z : ℝ × Torus2) :=
      F (some i :: w) t (line r) z - A (line r) (F w t (line r) z)
    have hdiff : ∀ᵐ z ∂μ, ∀ r ∈ (univ : Set ℝ),
        HasDerivWithinAt (fun u => F w t (line u) z) (D r z) univ r ∧
          ‖D r z‖ ≤ b (some i :: w) hd z + C * b w hw z := by
      filter_upwards [hsource] with z hz
      intro r _
      refine ⟨?_, ?_⟩
      · have h0 : HasDerivAt (fun u : ℝ => u - r) 1 r := (hasDerivAt_id r).sub_const r
        have hshift := (hPoint (line r) z hz).scomp_of_eq r h0 (sub_self r).symm
        have heq (u : ℝ) : line r + Pi.single i ((u - r : ℝ) : AddCircle (2 * Real.pi)) =
            line u := by
          dsimp only [line]
          rw [add_assoc, ← Pi.single_add, ← AddCircle.coe_add, show r + (u - r) = u by ring]
        simpa only [Function.comp_def, one_smul, heq, D] using hshift.hasDerivWithinAt (s := univ)
      · exact (norm_sub_le _ _).trans (add_le_add (hFBound (some i :: w) hd z hz t ht (line r))
          (((A (line r)).le_opNorm _).trans (mul_le_mul (hC _ (mem_univ _))
            (hFBound w hw z hz t ht (line r)) (norm_nonneg _) (by
              exact (norm_nonneg (A (line r))).trans (hC _ (mem_univ _))))))
    have hder := schauderHasDerivWithinAt_integral_of_dominated (convex_univ (𝕜 := ℝ))
      (mem_univ (0 : ℝ)) (fun r _ => hInt w hw t ht (line r))
      ((hb (some i :: w) hd).add ((hb w hw).const_mul C)) hdiff
    refine ⟨by simpa only [line] using (hasDerivWithinAt_univ.mp hder).differentiableAt, ?_⟩
    have hCovInt (q : Torus2) : Integrable (fun z => covD act (B t) i (fun x => F w t x z) q) μ :=
      (hInt (some i :: w) hd t ht q).congr (hsource.mono fun z hz => (hCov q z hz).symm)
    have hBounds : ∀ᵐ z ∂μ, ∀ q, ‖F w t q z‖ ≤ b w hw z ∧
        ‖covD act (B t) i (fun x => F w t x z) q‖ ≤ b (some i :: w) hd z :=
      hsource.mono fun z hz q => ⟨hFBound w hw z hz t ht q, by
        rw [hCov q z hz]
        exact hFBound (some i :: w) hd z hz t ht q⟩
    have hDiff : ∀ᵐ z ∂μ, Differentiable ℝ ((fun x => F w t x z) ∘ torusProj) :=
      hsource.mono fun z hz => by
        have hs := (contDiff_torus_slice (hSlice w z hz) ht).clm_apply
          (contDiff_const (c := f z.1 z.2))
        exact hs.differentiable (by simp)
    rw [show G w t = fun q => ∫ z, F w t q z ∂μ from rfl,
      covD_integral_of_dominated act (B t) hBt i (fun z q => F w t q z)
        (b w hw) (b (some i :: w) hd) (hb w hw) (hb (some i :: w) hd)
        (hInt w hw t ht) hCovInt hBounds hDiff x]
    exact integral_congr_ae (hsource.mono fun z hz => hCov x z hz)
  have hword (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) :
      ∀ t ∈ J, ∀ x, spaceTimeDerivativeWord act B T (dyadicDuhamel K χ N f) w t x = G w t x := by
    induction w with
    | nil => exact fun t ht x => (hcut [] ht x).symm
    | cons a w ih =>
      intro t ht x
      cases a with
      | none =>
        have hw' : parabolicOrder w ≤ 10 := by simp [parabolicOrder] at hw ⊢; omega
        have h := (htime w hw' hw t ht x).congr_of_mem (fun r hr => ih hw' r hr x) ht
        exact h.derivWithin (uniqueDiffOn_Ioc 0 T t ht)
      | some i =>
        have hw' : parabolicOrder w ≤ 10 := by simp [parabolicOrder] at hw ⊢; omega
        change covD act (B t) i (spaceTimeDerivativeWord act B T (dyadicDuhamel K χ N f) w t) x = _
        rw [funext (ih hw' t ht)]
        exact (hspace w hw' i hw t ht x).2
  refine ⟨?_, ?_, fun w hw t ht x => (hword w hw t ht x).trans (hcut w ht x)⟩
  · intro t ht x
    rw [IntegrableOn]
    refine (hInt [] (by decide) t ht x).mono_measure ?_
    rw [hμ]
    apply Measure.restrict_mono _ le_rfl
    exact fun z hz => ⟨⟨hz.1.1, hz.1.2.le.trans ht.2⟩, hz.2⟩
  · intro w hw
    refine ⟨(hCont w hw).congr (fun z hz => hword w hw z.1 hz.1 z.2), ?_, ?_⟩
    · intro hw' t ht x
      have hd : parabolicOrder (none :: w) ≤ 10 := by simp [parabolicOrder] at hw' ⊢; omega
      exact ((htime w hw hd t ht x).congr_of_mem
        (fun r hr => hword w hw r hr x) ht).differentiableWithinAt
    · intro hw' t ht x i
      have hd : parabolicOrder (some i :: w) ≤ 10 := by simp [parabolicOrder] at hw' ⊢; omega
      rw [funext (hword w hw t ht)]
      exact (hspace w hw i hd t ht x).1

end DuhamelWords

section LocalizedEstimates

open scoped BigOperators

variable {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : SchauderCylinderField (OneFormVal 𝔤)}
  {K : OperatorKernel E} {χ : ℝ → ℝ} {T N : ℝ}

private theorem schauderSourceMeasure_le (J : Set ℝ) (hJ : J ⊆ Ioc 0 T) :
    (volume.restrict J).prod (volume : Measure Torus2) ≤ schauderCylinder T :=
  Measure.prod_mono (Measure.restrict_mono_set _ hJ) le_rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem schauderScaledBlockNorm_eq_zero_of_ae {f : SchauderCylinderField E} (α m : ℝ)
    (hf : Function.uncurry f =ᵐ[schauderCylinder T] 0) :
    schauderScaledBlockNorm act B K χ T α N m f = 0 := by
  have heq (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
      (fun z : ℝ × Torus2 => dyadicKernel K χ N t x z.1 z.2 (f z.1 z.2))
        =ᵐ[volume.restrict (Ioo 0 t ×ˢ univ)] 0 := by
    have hμ := schauderSourceMeasure_le (Ioo 0 t)
      (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2))
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod] at hμ
    filter_upwards [hf.filter_mono (ae_mono hμ)] with z hz
    change f z.1 z.2 = 0 at hz
    simp [hz]
  have hInt (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
      IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ N t x z.1 z.2 (f z.1 z.2))
        (Ioo 0 t ×ˢ univ) := (integrable_zero _ _ _).congr (heq t ht x).symm
  have hzero (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) : dyadicDuhamel K χ N f t = 0 := by
    funext x
    change (∫ z in Ioo 0 t ×ˢ univ, dyadicKernel K χ N t x z.1 z.2 (f z.1 z.2)) = 0
    simpa only [Pi.zero_apply, integral_zero] using integral_congr_ae (heq t ht x)
  simp only [schauderScaledBlockNorm, nlBlockNorm, ite_eq_left hInt,
    solBlockNorm_congr_Ioc (ψ := 0) _ _ _ hzero, solBlockNorm_zero, mul_zero]

private noncomputable abbrev schauderLocalizedRow (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : SchauderCylinderField (OneFormVal 𝔤)) (K : OperatorKernel E) (χ : ℝ → ℝ)
    (T N : ℝ) (w : List (Option (Fin 2))) (v : List (Fin 2)) (d : ℕ) (t : ℝ) (x : Torus2)
    (s : ℝ) (y : Torus2) : E →L[ℝ] E :=
  mixedKernelRow act B (fun a b r z => dyadicKernel K χ N r z a b) T w v d s y t x

omit [FiniteDimensional ℝ 𝔤] in
private theorem schauderWord_eq_zero_on_open {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (op : 𝔤 →ₗ[ℝ] F →ₗ[ℝ] F) {J : Set ℝ} (hJ : IsOpen J) {g : SchauderCylinderField F}
    (hg : ∀ r ∈ J, g r = 0) (w : List (Option (Fin 2))) :
    ∀ r ∈ J, r ∈ Ioc 0 T → spaceTimeDerivativeWord op B T g w r = 0 := by
  induction w with
  | nil => exact fun r hr _ => hg r hr
  | cons a w ih =>
    intro r hr hrT
    cases a with
    | some j =>
      change covD op (B r) j (spaceTimeDerivativeWord op B T g w r) = 0
      rw [ih r hr hrT]
      funext x
      simp [covD, torusPartial]
    | none =>
      funext x
      have heq : (fun u => spaceTimeDerivativeWord op B T g w u x) =ᶠ[𝓝[Ioc 0 T] r]
          (fun _ => 0) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hJ.mem_nhds hr),
          eventually_mem_nhdsWithin (s := Ioc (0 : ℝ) T)] with u hu huT
        simpa only [Pi.zero_apply] using congrFun (ih u hu huT) x
      exact (heq.derivWithin_eq_of_mem hrT).trans (congrFun (derivWithin_const _ _) r)

omit [FiniteDimensional ℝ 𝔤] in
private theorem schauderLocalizedRow_eq_zero (hχ : χ ∈ dyadicCutoffClass) (hN : 0 < N)
    {s t : ℝ} (hs : s ∈ Ioo 0 t) (ht : t ≤ T) (hwin : s ∉ schauderLagWindow N t)
    (w : List (Option (Fin 2))) (v : List (Fin 2)) (d : ℕ) (x y : Torus2) :
    schauderLocalizedRow act B K χ T N w v d t x s y = 0 := by
  let U := {p : ℝ × ℝ | N ^ 2 * (p.2 - p.1) ∉ Icc (1 / 16 : ℝ) 16}
  have hU : IsOpen U := isClosed_Icc.isOpen_compl.preimage
    (continuous_const.mul (continuous_snd.sub continuous_fst))
  have hmem : (s, t) ∈ U := by
    intro h
    change 1 / 16 ≤ N ^ 2 * (t - s) ∧ N ^ 2 * (t - s) ≤ 16 at h
    apply hwin
    refine ⟨hs.1, ?_, ?_⟩
    · have hu := (le_div_iff₀ (pow_pos hN 2)).mpr (by simpa [mul_comm] using h.2)
      linarith
    · have hl : 1 / (16 * N ^ 2) ≤ t - s := by
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith only [h.1]
      linarith
  obtain ⟨J, L, hJ, hL, hsJ, htL, hJL⟩ := isOpen_prod_iff.mp hU s t hmem
  have heq (a : ℝ) (ha : a ∈ J) (b : Torus2) :
      ∀ r ∈ L, (fun z => dyadicKernel K χ N r z a b) = 0 := by
    intro r hr
    have hp : (a, r) ∈ U := hJL ⟨ha, hr⟩
    have hz : χ (N ^ 2 * (r - a)) = 0 := by
      by_contra hne
      exact hp (hχ.2.2.1 (show N ^ 2 * (r - a) ∈ Function.support χ from hne))
    funext z
    simp [dyadicKernel, dyadicCutoffN, hz]
  have hterm (a : ℝ) (ha : a ∈ J) :
      (fun b => schauderTerminalRow act B K χ T N w t x a b) = 0 := by
    funext b
    exact congrFun (schauderWord_eq_zero_on_open (B := B) (kernelTerminalAction act) hL
      (heq a ha b) w t htL ⟨hs.1.trans hs.2, ht⟩) x
  exact congrFun (schauderWord_eq_zero_on_open (B := B) (kernelSourceAction act) hJ hterm
    (List.replicate d none ++ v.map some) s hsJ ⟨hs.1, hs.2.le.trans ht⟩) y

private theorem schauderLagWindow_subset (hN : 0 < N) (t : ℝ) :
    schauderLagWindow N t ⊆ Ioo 0 t :=
  fun _ hs => ⟨hs.1, hs.2.2.trans_lt (sub_lt_self _ (by positivity))⟩

private theorem schauderLocalizedRow_lift (hχ : χ ∈ dyadicCutoffClass)
    (hK : IsPositiveGapSmooth K T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) (w : List (Option (Fin 2))) (v : List (Fin 2)) (d : ℕ)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) =>
        schauderLocalizedRow act B K χ T N w v d t x z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have h := schauderTerminalRow_contDiffOn_lift act B K hχ hK hB (N := N) w
  apply contDiffOn_spaceTimeDerivativeWord (kernelSourceAction act) hB
  exact h.comp (contDiff_id.prodMk (contDiff_const (c := (t, ξ)))).contDiffOn
    (fun _ hz => ⟨⟨hz.1.1, hz.2⟩, ht, mem_univ _⟩)

omit [FiniteDimensional ℝ E] in
private theorem schauderLocalizedRow_continuousOn {G : ℝ → Torus2 → E →L[ℝ] E}
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => G z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) {J : Set ℝ} (hJ : J ⊆ Ioc 0 T) :
    ContinuousOn (Function.uncurry G) (J ×ˢ univ) := by
  let π : ℝ × (Fin 2 → ℝ) → ℝ × Torus2 := Prod.map id torusProj
  have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  rw [continuousOn_iff_continuous_domRestrict]
  apply ((hπ.restrictPreimage (J ×ˢ univ)).continuous_comp_iff).mp
  have hsub : π ⁻¹' (J ×ˢ (univ : Set Torus2)) ⊆
      Ioc (0 : ℝ) T ×ˢ (univ : Set (Fin 2 → ℝ)) := fun _ hz => ⟨hJ hz.1, mem_univ _⟩
  exact continuousOn_iff_continuous_domRestrict.mp
    (hG.continuousOn.mono hsub)

omit [FiniteDimensional ℝ 𝔤] in
private theorem schauderLocalizedRow_bound {Λ : ℝ≥0∞} (hΛ : Λ ≠ ⊤) {D c : ℝ}
    (hD : 0 < D) (hN : 0 < N) {d : ℕ} (hrows : localizedRowBounds act B K χ T N Λ d D c)
    (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) (v : List (Fin 2)) (hv : v.length ≤ 1)
    {t s : ℝ} (hs : s ∈ Ioo 0 t) (ht : t ≤ T) (x y : Torus2) :
    ‖schauderLocalizedRow act B K χ T N w v d t x s y‖ ≤
      (D * Λ.toReal * N ^ (parabolicOrder w + 2) *
        (min s (N ^ 2)⁻¹) ^ (-((v.length : ℝ) + 2 * d) / 2)) *
          Real.exp (-(c * N ^ 2 * dist x y ^ 2)) := by
  have h := hrows w hw v hv hs.1 hs.2 ht y x
  rw [← ENNReal.ofReal_toReal hΛ, ← ENNReal.ofReal_mul hD.le,
    ← ENNReal.ofReal_mul (mul_nonneg hD.le ENNReal.toReal_nonneg)] at h
  have hbase : 0 ≤ min s (N ^ 2)⁻¹ := le_min hs.1.le (by positivity)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_norm]
  convert h using 2
  ring

omit [FiniteDimensional ℝ 𝔤] in
private theorem schauderUniformTerminalRows {Λ : ℝ≥0∞} (hΛ : Λ ≠ ⊤) {D c : ℝ}
    (hD : 0 < D) (hc : 0 < c) (hN : 0 < N)
    (hrows : localizedRowBounds act B K χ T N Λ 0 D c) :
    ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 10 →
      ∃ M : ℝ, ∀ t ∈ Ioc (0 : ℝ) T, ∀ x s y, 0 < s → s < t →
        ‖schauderTerminalRow act B K χ T N w t x s y‖ ≤ M := by
  intro w hw
  refine ⟨D * Λ.toReal * N ^ (parabolicOrder w + 2), ?_⟩
  intro t ht x s y hs hst
  have h := schauderLocalizedRow_bound hΛ hD hN hrows w hw [] (by simp) ⟨hs, hst⟩ ht.2 x y
  simp only [List.length_nil, Nat.cast_zero, mul_zero, add_zero, neg_zero, zero_div,
    Real.rpow_zero, mul_one] at h
  exact h.trans (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))

private noncomputable def schauderWordCount : ℝ :=
  (∑ j : Fin 11, ((spaceTimeWords j).length : ℝ)) + 1

private theorem schauderWordCount_pos : 0 < schauderWordCount := by
  unfold schauderWordCount
  positivity

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem schauderScaledBlockNorm_le_of_words {f : SchauderCylinderField E}
    (hN : 0 < N) (α m δ : ℝ) {A : ℝ≥0∞}
    (hInt : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ N t x z.1 z.2 (f z.1 z.2))
        (Ioo 0 t ×ˢ univ))
    (hClass : IsParabolicC10On act B T (dyadicDuhamel K χ N f))
    (hword : ∀ w, parabolicOrder w ≤ 10 → ∀ t ∈ Ioc (0 : ℝ) T, ∀ x,
      ‖spaceTimeDerivativeWord act B T (dyadicDuhamel K χ N f) w t x‖ₑ ≤
        ENNReal.ofReal (N ^ ((parabolicOrder w : ℝ) + m - 2 + δ)) * A) :
    schauderScaledBlockNorm act B K χ T α N m f ≤
      ENNReal.ofReal schauderWordCount * (ENNReal.ofReal (N ^ δ) * A) := by
  simp only [schauderScaledBlockNorm, nlBlockNorm, ite_eq_left hInt, solBlockNorm,
    ite_eq_left hClass, ENNReal.mul_iSup]
  refine iSup_le fun j => ?_
  have hsum : weightedSpaceTimeSup act B T 0 (dyadicDuhamel K χ N f) j ≤
      ((spaceTimeWords j).length : ℝ≥0∞) *
        (ENNReal.ofReal (N ^ ((j : ℕ) + m - 2 + δ)) * A) := by
    unfold weightedSpaceTimeSup
    rw [← nsmul_eq_mul, ← List.sum_replicate, ← List.map_const']
    apply List.sum_le_sum
    intro w hw
    have hj := (mem_spaceTimeWords_iff _ _).mp hw
    unfold weightedWordSup
    simp only [neg_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    refine iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_
    rw [← hj]
    exact hword w (hj.trans_le (Nat.le_of_lt_succ j.isLt)) t ht x
  refine (mul_le_mul_right (mul_le_mul_right hsum _) _).trans ?_
  have hjle : ((spaceTimeWords j).length : ℝ≥0∞) ≤ ENNReal.ofReal schauderWordCount := by
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    exact (Finset.single_le_sum (f := fun i : Fin 11 => ((spaceTimeWords i).length : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ j)).trans (by
        unfold schauderWordCount
        linarith)
  have heq : ENNReal.ofReal (N ^ (-α - m)) * ENNReal.ofReal (N ^ (α + 2 - (j : ℕ))) *
      ENNReal.ofReal (N ^ ((j : ℕ) + m - 2 + δ)) = ENNReal.ofReal (N ^ δ) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_add hN, ← Real.rpow_add hN]
    congr 2
    ring
  calc
    _ = ((spaceTimeWords j).length : ℝ≥0∞) * (ENNReal.ofReal (N ^ δ) * A) := by
      rw [← heq]
      ac_rfl
    _ ≤ _ := mul_le_mul_left hjle _

private theorem schauderLocalizedWord_norm (hχ : χ ∈ dyadicCutoffClass)
    (hK : IsPositiveGapSmooth K T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) {f : SchauderCylinderField E} (i : SchauderInputDerivative)
    (hi : schauderDerivativeInputPremises act B T f i)
    (hg : Integrable (Function.uncurry (schauderDifferentiatedInput act B f i))
      (schauderCylinder T)) (w : List (Option (Fin 2))) {t : ℝ} (ht : t ∈ Ioc 0 T)
    (x : Torus2) {M : ℝ}
    (hM : ∀ s ∈ Ioo 0 t, ∀ y, ‖schauderTerminalRow act B K χ T N w t x s y‖ ≤ M) :
    let G := schauderLocalizedRow act B K χ T N w i.toList 0 t x
    let g := schauderDifferentiatedInput act B f i
    IntegrableOn (fun s => ∫ y, G s y (f s y)) (Ioo 0 t) ∧
      ‖∫ z in Ioo 0 t ×ˢ univ, schauderTerminalRow act B K χ T N w t x z.1 z.2 (g z.1 z.2)‖ =
        ‖∫ s in Ioo 0 t, ∫ y, G s y (f s y)‖ := by
  let J := Ioo (0 : ℝ) t
  let μ := (volume.restrict J).prod (volume : Measure Torus2)
  let R := schauderTerminalRow act B K χ T N w t x
  let g := schauderDifferentiatedInput act B f i
  have hJ : J ⊆ Ioc 0 T := Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2)
  have hμ : μ = volume.restrict (J ×ˢ univ) := Measure.restrict_prod_eq_prod_univ J
  have hgJ : Integrable (Function.uncurry g) μ := hg.mono_measure (schauderSourceMeasure_le J hJ)
  have hR : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => R z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := schauderLocalizedRow_lift hχ hK hB w [] 0 ht x
  have hRmeas : AEStronglyMeasurable (Function.uncurry R) μ := hμ ▸
    (schauderLocalizedRow_continuousOn hR hJ).aestronglyMeasurable
      (measurableSet_Ioo.prod MeasurableSet.univ)
  have hInt : Integrable (fun z : ℝ × Torus2 => R z.1 z.2 (g z.1 z.2)) μ := by
    refine (hgJ.norm.const_mul M).mono'
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hRmeas.prodMk hgJ.aestronglyMeasurable)) ?_
    have hmem : ∀ᵐ z ∂μ, z ∈ J ×ˢ (univ : Set Torus2) :=
      hμ ▸ ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
    exact hmem.mono fun z hz => ((R z.1 z.2).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hM _ hz.1 _) (norm_nonneg _))
  dsimp only
  rw [← hμ, integral_prod _ hInt]
  change _ ∧ ‖∫ s in J, ∫ y, R s y (g s y)‖ = _
  cases i with
  | none => exact ⟨hInt.integral_prod_left, rfl⟩
  | some i =>
    have hparts (s : ℝ) (hs : s ∈ J) :
        (∫ y, R s y (g s y)) =
          -(∫ y, schauderLocalizedRow act B K χ T N w [i] 0 t x s y (f s y)) := by
      have h := schauderIntegral_spatial_covD_row act (B s) (R s) (f s) i
        ((contDiff_torus_slice hB (hJ hs)).of_le (by simp))
        ((contDiff_torus_slice hR (hJ hs)).of_le (by simp)) (hi.1 s (hJ hs))
      have hsign (y : Torus2) : covDSourceKernel (kernelConnection act (B s) i) i (R s) y =
          -schauderLocalizedRow act B K χ T N w [i] 0 t x s y := by
        change _ = -covD (kernelSourceAction act) (B s) i (R s) y
        rw [covDSourceKernel, covD, neg_add]
        congr 1
        change (R s y).comp ((act (B s y i)).toContinuousLinearMap) =
          -((R s y).comp ((act (-(B s y i))).toContinuousLinearMap))
        ext z
        simp
      simpa only [hsign, neg_apply, integral_neg, g, schauderDifferentiatedInput] using h
    have hae := ae_restrict_of_forall_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo
      (fun s hs => hparts s hs)
    refine ⟨?_, ?_⟩
    · simpa only [Pi.neg_def, neg_neg, Option.toList, IntegrableOn, J] using
        (hInt.integral_prod_left.congr hae).neg
    · rw [integral_congr_ae hae, integral_neg, norm_neg]
      simp only [Option.toList]

private theorem schauderGaussianPair_bound {c : ℝ} (hc : 0 < c) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N A L : ℝ}, 0 < N → 0 ≤ A → 0 ≤ L →
      ∀ (x : Torus2) {row : Torus2 → E →L[ℝ] E} {f : Torus2 → E},
      Continuous row → eLpNorm f r volume ≤ ENNReal.ofReal L →
      (∀ y, ‖row y‖ ≤ A * Real.exp (-(c * N ^ 2 * dist x y ^ 2))) →
      Integrable (fun y => row y (f y)) volume ∧
        (∫ y, ‖row y (f y)‖) ≤ C * A * N ^ (-2 + 2 / r.toReal) * L := by
  obtain ⟨C, hC, hpair⟩ := schauderGaussianRowPairing (E := E) hc hr
  refine ⟨C, hC, ?_⟩
  intro N A L hN hA hL x row f hrow hf hdom
  obtain ⟨hi, hb⟩ := hpair hN hA x row f hrow.aestronglyMeasurable
    (hf.trans_lt ENNReal.ofReal_lt_top) hdom
  have h := hb.trans (mul_le_mul_right hf (ENNReal.ofReal (C * A * N ^ (-2 + 2 / r.toReal))))
  rw [← ENNReal.ofReal_mul (by positivity)] at h
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h⟩

private theorem schauderLagSliceMoments :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : SchauderInputDerivative) {N t : ℝ}, 0 < N →
      let m : ℝ := i.toList.length
      let weight := fun s : ℝ => (min s (N ^ 2)⁻¹) ^ (-(m / 2))
      IntegrableOn weight (schauderLagWindow N t) ∧
        (∫ s in schauderLagWindow N t, weight s) ≤ C * N ^ (m - 2) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_integral_lagWindow_min_rpow_le (m := 0) (by norm_num)
  obtain ⟨C₁, hC₁, h₁⟩ := exists_integral_lagWindow_min_rpow_le (m := 1) (by norm_num)
  refine ⟨C₀ + C₁, by positivity, ?_⟩
  intro i N t hN
  cases i with
  | none =>
    obtain ⟨hi, hb⟩ := h₀ N t hN
    simpa only [Option.toList, List.length_nil, Nat.cast_zero] using
      And.intro hi (hb.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hC₁.le) (Real.rpow_nonneg hN.le (0 - 2))))
  | some i =>
    obtain ⟨hi, hb⟩ := h₁ N t hN
    simpa only [Option.toList, List.length_singleton, Nat.cast_one] using
      And.intro hi (hb.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC₀.le) (Real.rpow_nonneg hN.le (1 - 2))))

private theorem schauderSliceBlock_bound {D c : ℝ} (hD : 0 < D) (hc : 0 < c)
    {r : ℝ≥0∞} (hr : 1 ≤ r) {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T N : ℝ} {B : SchauderCylinderField (OneFormVal 𝔤)}
      {K : OperatorKernel E} {Λ X : ℝ≥0∞}, 0 < T → 0 < N →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
        (Ioc 0 T ×ˢ univ) →
      IsPositiveGapSmooth K T → Λ ≠ ⊤ → X ≠ ⊤ →
      localizedRowBounds act B K χ T N Λ 0 D c →
      ∀ (α : ℝ) (f : SchauderCylinderField E) (i : SchauderInputDerivative),
      schauderDerivativeInputPremises act B T f i →
      Integrable (Function.uncurry (schauderDifferentiatedInput act B f i)) (schauderCylinder T) →
      (∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) T)), eLpNorm (f s) r volume ≤ X) →
      schauderScaledBlockNorm act B K χ T α N i.toList.length
        (schauderDifferentiatedInput act B f i) ≤
          ENNReal.ofReal C * Λ * schauderTemporalScale N 0 r * X := by
  obtain ⟨P, hP, hpair⟩ := schauderGaussianPair_bound (E := E) hc hr
  obtain ⟨L, hL, hmoment⟩ := schauderLagSliceMoments
  refine ⟨schauderWordCount * (P * D * L), mul_pos schauderWordCount_pos (by positivity), ?_⟩
  intro T N B K Λ X hT hN hB hK hΛ hX hrows α f i hi hg hslices
  let g := schauderDifferentiatedInput act B f i
  let m : ℝ := i.toList.length
  let δ : ℝ := 2 / r.toReal
  have hv : i.toList.length ≤ 1 := by cases i <;> simp
  have hM := schauderUniformTerminalRows hΛ hD hc hN hrows
  obtain ⟨hInt, hClass, hwords⟩ := schauderDuhamel_words_of_uniform_rows
    act B K hT hN hχ hB hK hM g hg
  have hW : ∀ w, parabolicOrder w ≤ 10 → ∀ t ∈ Ioc (0 : ℝ) T, ∀ x,
      ‖spaceTimeDerivativeWord act B T (dyadicDuhamel K χ N g) w t x‖ₑ ≤
        ENNReal.ofReal (N ^ ((parabolicOrder w : ℝ) + m - 2 + δ)) *
          (ENNReal.ofReal (P * D * L) * Λ * X) := by
    intro w hw t ht x
    let G := schauderLocalizedRow act B K χ T N w i.toList 0 t x
    let W := schauderLagWindow N t
    let weight (s : ℝ) := (min s (N ^ 2)⁻¹) ^ (-(m / 2))
    let A := D * Λ.toReal * N ^ (parabolicOrder w + 2)
    let F := P * A * N ^ (-2 + δ) * X.toReal
    have hsub := schauderLagWindow_subset hN t
    have hWT : W ⊆ Ioc 0 T := hsub.trans (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2))
    have hmW : MeasurableSet W := measurableSet_Ioi.inter measurableSet_Icc
    obtain ⟨M, hM⟩ := hM w hw
    have hnorm := (schauderLocalizedWord_norm hχ hK hB i hi hg w ht x
      (fun s hs y => hM t ht x s y hs.1 hs.2)).2
    have hG := schauderLocalizedRow_lift (act := act) (N := N) hχ hK hB w i.toList 0 ht x
    have hrestrict : (∫ s in Ioo 0 t, ∫ y, G s y (f s y)) = ∫ s in W, ∫ y, G s y (f s y) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub ?_
      intro s hs
      simp only [G, schauderLocalizedRow_eq_zero hχ hN hs.1 ht.2 hs.2, zero_apply, integral_zero]
    obtain ⟨hweight, hmoment⟩ := hmoment i (t := t) hN
    have hdom : ∀ᵐ s ∂volume.restrict W, ‖∫ y, G s y (f s y)‖ ≤ F * weight s := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) hmW,
        hslices.filter_mono (ae_mono (Measure.restrict_mono_set _ hWT))] with s hs hslice
      have hGc : Continuous (G s) :=
        continuous_of_continuous_comp_torusProj (contDiff_torus_slice hG (hWT hs)).continuous
      have hA : 0 ≤ A * weight s := by
        have hmin : 0 ≤ min s (N ^ 2)⁻¹ := le_min hs.1.le (by positivity)
        dsimp [A, weight]
        positivity
      have hdom := (hpair hN hA ENNReal.toReal_nonneg x hGc
        (by rwa [ENNReal.ofReal_toReal hX]) (fun y => by
          simpa [G, A, weight, m, neg_div] using
            schauderLocalizedRow_bound hΛ hD hN hrows w hw i.toList hv (hsub hs) ht.2 x y)).2
      exact (norm_integral_le_integral_norm _).trans (hdom.trans_eq (by dsimp [F]; ring))
    rw [hwords w hw t ht x, ← ofReal_norm, hnorm, hrestrict]
    have hF : 0 ≤ F := by dsimp [F, A]; positivity
    have hb : ‖∫ s in W, ∫ y, G s y (f s y)‖ ≤
        N ^ ((parabolicOrder w : ℝ) + m - 2 + δ) * (P * D * L * Λ.toReal * X.toReal) := by
      calc
        _ ≤ ∫ s in W, F * weight s := norm_integral_le_of_norm_le (hweight.const_mul F) hdom
        _ ≤ F * (L * N ^ (m - 2)) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left hmoment hF
        _ = _ := by
          dsimp only [F, A]
          rw [← Real.rpow_natCast]
          simp only [Nat.cast_add, Nat.cast_ofNat]
          rw [show ((P * (D * Λ.toReal * N ^ ((parabolicOrder w : ℝ) + 2)) *
            N ^ (-2 + δ) * X.toReal) * (L * N ^ (m - 2))) =
            (N ^ ((parabolicOrder w : ℝ) + 2) * N ^ (-2 + δ) * N ^ (m - 2)) *
              (P * D * L * Λ.toReal * X.toReal) by ring,
            ← Real.rpow_add hN, ← Real.rpow_add hN]
          congr 2
          ring
    refine (ENNReal.ofReal_le_ofReal hb).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hΛ, ENNReal.ofReal_toReal hX]
  have hblock := schauderScaledBlockNorm_le_of_words hN α m δ hInt hClass hW
  refine hblock.trans_eq ?_
  rw [schauderTemporalScale, neg_zero, zero_add, ENNReal.ofReal_mul schauderWordCount_pos.le]
  ac_rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem schauderPrimitive_aestronglyMeasurable {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : SchauderCylinderField F}
    (hf : Integrable (Function.uncurry f) (schauderCylinder T)) :
    AEStronglyMeasurable (Function.uncurry (schauderPrimitive f)) (schauderCylinder T) := by
  let g := hf.aestronglyMeasurable.mk (Function.uncurry f)
  let μ := volume.restrict (Ioc (0 : ℝ) T)
  let S : Set ((ℝ × Torus2) × ℝ) := {p | p.2 ≤ p.1.1}
  let F' : (ℝ × Torus2) × ℝ → F := S.indicator (fun p => g (p.2, p.1.2))
  have hS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst.fst
  have hF' : StronglyMeasurable F' :=
    (hf.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
      (measurable_snd.prodMk measurable_fst.snd)).indicator hS
  refine (hF'.integral_prod_right' (ν := μ)).aestronglyMeasurable.congr
    (g := Function.uncurry (schauderPrimitive f)) ?_
  have hswap : ∀ᵐ p ∂(volume : Measure Torus2).prod μ, f p.2 p.1 = g (p.2, p.1) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hf.aestronglyMeasurable.ae_eq_mk
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ae_of_ae_prod hswap),
    Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 T) measurableSet_Ioc)] with z hz ht
  change (∫ u, (Iic z.1).indicator (fun u => g (u, z.2)) u ∂μ) =
    schauderPrimitive f z.1 z.2
  have hset : Iic z.1 ∩ Ioc 0 T = Ioc 0 z.1 := by
    ext u
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, ⟨h.1, h.2.trans ht.2⟩⟩⟩
  dsimp only [μ]
  rw [integral_indicator (measurableSet_Iic (a := z.1)), schauderPrimitive,
    intervalIntegral.integral_of_le ht.1.le, Measure.restrict_restrict measurableSet_Iic, hset]
  apply integral_congr_ae
  filter_upwards [hz.filter_mono
    (ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)))] with u hu
  exact hu.symm

omit [FiniteDimensional ℝ E] in
private theorem schauderPrimitive_increment_le {β : ℝ} (hβ : β < 0) {r : ℝ≥0∞}
    {f : SchauderCylinderField E} (hf : Integrable (Function.uncurry f) (schauderCylinder T))
    {s a : ℝ} (hs : s ∈ Icc 0 T) (ha : a ∈ Icc 0 T) (hne : s ≠ a) :
    eLpNorm (schauderPrimitive f s - schauderPrimitive f a) r volume ≤
      ENNReal.ofReal (|s - a| ^ (1 + β / 2)) * timeRegLrENorm T (β / 2) r f := by
  let P := schauderPrimitive f
  let γ := 1 + β / 2
  have hneg : β / 2 < 0 := by linarith
  rw [timeRegLrENorm, ite_eq_left hneg, ite_eq_left ⟨hf.aestronglyMeasurable, hf.prod_left_ae⟩]
  change eLpNorm (P s - P a) r volume ≤ ENNReal.ofReal (|s - a| ^ γ) * timeHolderLrENorm T γ r P
  have hb {u v : ℝ} (hu : u ∈ Icc 0 T) (hv : v ∈ Ioc u T) :
      eLpNorm (P v - P u) r volume ≤ ENNReal.ofReal ((v - u) ^ γ) * timeHolderLrENorm T γ r P := by
    rw [mul_comm (ENNReal.ofReal ((v - u) ^ γ))]
    apply (ENNReal.div_le_iff_le_mul
      (Or.inl (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr hv.1) _)).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mp
    calc
      _ ≤ ⨆ v ∈ Ioc u T, eLpNorm (P v - P u) r volume / ENNReal.ofReal ((v - u) ^ γ) :=
        le_iSup₂ (f := fun v _ => eLpNorm (P v - P u) r volume /
          ENNReal.ofReal ((v - u) ^ γ)) v hv
      _ ≤ _ := (le_iSup₂ (f := fun u _ => ⨆ v ∈ Ioc u T,
        eLpNorm (P v - P u) r volume / ENNReal.ofReal ((v - u) ^ γ)) u hu).trans le_add_self
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h), ← neg_sub, eLpNorm_neg]
    exact hb hs ⟨h, ha.2⟩
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact hb ha ⟨h, hs.2⟩

private theorem schauderLagHolderMoments {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : SchauderInputDerivative) {N t : ℝ}, 0 < N →
      let m : ℝ := i.toList.length
      m / 2 < γ →
      let weight := fun s : ℝ =>
        (min s (t - s)) ^ γ * (min s (N ^ 2)⁻¹) ^ (-(m + 2) / 2)
      IntegrableOn weight (schauderLagWindow N t) ∧
        (∫ s in schauderLagWindow N t, weight s) ≤ C * N ^ (m - 2 * γ) := by
  obtain ⟨C₀, hC₀, hm₀⟩ := schauderHolderLagMoment (m := 0) (by norm_num) (by simpa using hγ) hγ'
  have hm₁ := schauderHolderLagMoment (m := 1) (γ := γ) (by norm_num)
  by_cases h : 1 / 2 < γ
  · obtain ⟨C₁, hC₁, hm₁⟩ := hm₁ h hγ'
    refine ⟨C₀ + C₁, by positivity, ?_⟩
    intro i N t hN
    dsimp only
    intro hi
    cases i with
    | none =>
      obtain ⟨hwi, hwb⟩ := hm₀ (t := t) hN
      simpa only [Option.toList, List.length_nil, Nat.cast_zero] using
        And.intro hwi (hwb.trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right hC₁.le) (Real.rpow_nonneg hN.le _)))
    | some i =>
      obtain ⟨hwi, hwb⟩ := hm₁ (t := t) hN
      simpa only [Option.toList, List.length_singleton, Nat.cast_one] using
        And.intro hwi (hwb.trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hC₀.le) (Real.rpow_nonneg hN.le _)))
  · refine ⟨C₀, hC₀, ?_⟩
    intro i N t hN
    dsimp only
    intro hi
    cases i with
    | none => simpa only [Option.toList, List.length_nil, Nat.cast_zero] using hm₀ (t := t) hN
    | some i => exact (h (by simpa [Option.toList] using hi)).elim

private theorem schauderNegativeBlock_bound {D₀ c₀ D₁ c₁ β : ℝ} (hD₀ : 0 < D₀) (hc₀ : 0 < c₀)
    (hD₁ : 0 < D₁) (hc₁ : 0 < c₁) (hβ : -2 < β) (hβ' : β < 0)
    {r : ℝ≥0∞} (hr : 1 ≤ r) {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T N : ℝ} {B : SchauderCylinderField (OneFormVal 𝔤)}
      {K : OperatorKernel E} {Λ : ℝ≥0∞}, 0 < T → 0 < N →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
        (Ioc 0 T ×ˢ univ) →
      IsPositiveGapSmooth K T → Λ ≠ ⊤ →
      localizedRowBounds act B K χ T N Λ 0 D₀ c₀ →
      localizedRowBounds act B K χ T N Λ 1 D₁ c₁ →
      ∀ (α : ℝ) (f : SchauderCylinderField E) (i : SchauderInputDerivative),
      (i.toList.length : ℝ) < 2 + β →
      schauderDerivativeInputPremises act B T f i →
      Integrable (Function.uncurry f) (schauderCylinder T) →
      Integrable (Function.uncurry (schauderDifferentiatedInput act B f i)) (schauderCylinder T) →
      timeRegLrENorm T (β / 2) r f ≠ ⊤ →
      schauderScaledBlockNorm act B K χ T α N i.toList.length
        (schauderDifferentiatedInput act B f i) ≤
          ENNReal.ofReal C * Λ * schauderTemporalScale N β r * timeRegLrENorm T (β / 2) r f := by
  let γ := 1 + β / 2
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hγ' : γ < 1 := by dsimp [γ]; linarith
  obtain ⟨P₀, hP₀, hpair₀⟩ := schauderGaussianPair_bound (E := E) hc₀ hr
  obtain ⟨P₁, hP₁, hpair₁⟩ := schauderGaussianPair_bound (E := E) hc₁ hr
  obtain ⟨L, hL, hmoment⟩ := schauderLagHolderMoments hγ hγ'
  let C := 512 * P₁ * D₁ * L
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨schauderWordCount * C, mul_pos schauderWordCount_pos hC, ?_⟩
  intro T N B K Λ hT hN hB hK hΛ hrows₀ hrows₁ α f i hi hiC hf hg hX
  let m : ℝ := i.toList.length
  let δ : ℝ := -β + 2 / r.toReal
  let X := timeRegLrENorm T (β / 2) r f
  let g := schauderDifferentiatedInput act B f i
  have hmg : m / 2 < γ := by dsimp [m, γ]; linarith
  have hv : i.toList.length ≤ 1 := by cases i <;> simp
  have hM := schauderUniformTerminalRows hΛ hD₀ hc₀ hN hrows₀
  obtain ⟨hInt, hClass, hwords⟩ := schauderDuhamel_words_of_uniform_rows
    act B K hT hN hχ hB hK hM g hg
  have hW : ∀ w, parabolicOrder w ≤ 10 → ∀ t ∈ Ioc (0 : ℝ) T, ∀ x,
      ‖spaceTimeDerivativeWord act B T (dyadicDuhamel K χ N g) w t x‖ₑ ≤
        ENNReal.ofReal (N ^ ((parabolicOrder w : ℝ) + m - 2 + δ)) *
          (ENNReal.ofReal C * Λ * X) := by
    intro w hw t ht x
    let J := Ioo (0 : ℝ) t
    let W := schauderLagWindow N t
    let G := schauderLocalizedRow act B K χ T N w i.toList 0 t x
    let G' := schauderLocalizedRow act B K χ T N w i.toList 1 t x
    -- For large terminal times the whole lag window stays away from zero.
    let a := if t ≤ 32 / N ^ 2 then 0 else t
    let Q (s : ℝ) (y : Torus2) := schauderPrimitive f s y - schauderPrimitive f a y
    let A₀ := D₀ * Λ.toReal * N ^ (parabolicOrder w + 2)
    let A₁ := D₁ * Λ.toReal * N ^ (parabolicOrder w + 2)
    let F := 512 * P₁ * A₁ * N ^ (-2 + 2 / r.toReal) * X.toReal
    let weight (s : ℝ) := (min s (t - s)) ^ γ * (min s (N ^ 2)⁻¹) ^ (-(m + 2) / 2)
    have hF : 0 ≤ F := by dsimp [F, A₁]; positivity
    have hJ : J ⊆ Ioc 0 T := Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2)
    have hsub : W ⊆ J := schauderLagWindow_subset hN t
    have hmW : MeasurableSet W := measurableSet_Ioi.inter measurableSet_Icc
    have ha : a ∈ Icc 0 T := by
      dsimp [a]
      split
      · exact ⟨le_rfl, hT.le⟩
      · exact Ioc_subset_Icc_self ht
    have hQ {s : ℝ} (hs : s ∈ J) :
        eLpNorm (Q s) r volume ≤ ENNReal.ofReal (|s - a| ^ γ * X.toReal) := by
      have hne : s ≠ a := by
        dsimp [a]
        split
        · exact hs.1.ne'
        · exact hs.2.ne
      have h := schauderPrimitive_increment_le hβ' (r := r) hf
        (Ioc_subset_Icc_self (hJ hs)) ha hne
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ |s - a| ^ γ),
        ENNReal.ofReal_toReal (show X ≠ ⊤ from hX)]
      exact h
    have hG := schauderLocalizedRow_lift (act := act) (N := N) hχ hK hB w i.toList 0 ht x
    have hG' := schauderLocalizedRow_lift (act := act) (N := N) hχ hK hB w i.toList 1 ht x
    have hcont := schauderLocalizedRow_continuousOn hG hJ
    have hcont' := schauderLocalizedRow_continuousOn hG' hJ
    have hderiv (s : ℝ) (hs : s ∈ J) (y : Torus2) : HasDerivAt (G · y) (G' s y) s := by
      obtain ⟨η, rfl⟩ := torusProj_surjective y
      have hdiff : DifferentiableOn ℝ (fun u => G u (torusProj η)) J :=
        (hG.comp (contDiff_id.prodMk (contDiff_const (c := η))).contDiffOn
          (fun _ hu => ⟨hJ hu, mem_univ _⟩)).differentiableOn (by simp)
      have hd := (hdiff s hs).differentiableAt (Ioo_mem_nhds hs.1 hs.2)
      exact hd.hasDerivAt.congr_deriv
        (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 T s (hJ hs))).symm
    have hupper : ∃ b ∈ J, ∀ s ∈ Ico b t, ∀ y, G s y = 0 := by
      let ε := min (t / 2) (1 / (32 * N ^ 2))
      have hε : 0 < ε := lt_min (by linarith [ht.1]) (by positivity)
      have hεt : ε ≤ t / 2 := min_le_left _ _
      have hb : t - ε ∈ J := ⟨by linarith [ht.1], sub_lt_self _ hε⟩
      refine ⟨t - ε, hb, fun s hs y => schauderLocalizedRow_eq_zero hχ hN
        ⟨hb.1.trans_le hs.1, hs.2⟩ ht.2 (fun hwin => ?_) w i.toList 0 x y⟩
      have hεN : ε ≤ 1 / (32 * N ^ 2) := min_le_right _ _
      have hh : 1 / (32 * N ^ 2) < 1 / (16 * N ^ 2) := by
        apply one_div_lt_one_div_of_lt (by positivity)
        nlinarith [pow_pos hN 2]
      linarith [hwin.2.2, hs.1]
    have hboundary : Tendsto (fun s => ∫ y, G s y (Q s y)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      by_cases htN : t ≤ 32 / N ^ 2
      · let F₀ := P₀ * A₀ * N ^ (-2 + 2 / r.toReal) * X.toReal
        refine squeeze_zero_norm' (a := fun s => F₀ * s ^ (γ - m / 2)) ?_ ?_
        · have hnear : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (min t (N ^ 2)⁻¹) := by
            have hp : 0 < min t (N ^ 2)⁻¹ := lt_min ht.1 (by positivity)
            filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
              mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)] with s h₁ h₂
            exact ⟨h₁, h₂⟩
          filter_upwards [hnear] with s hs
          have hsJ : s ∈ J := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
          have hbase : min s (N ^ 2)⁻¹ = s := min_eq_left (hs.2.le.trans (min_le_right _ _))
          have hGc := continuous_of_continuous_comp_torusProj
            (contDiff_torus_slice hG (hJ hsJ)).continuous
          have hA : 0 ≤ A₀ * s ^ (-(m / 2)) :=
            mul_nonneg (by dsimp [A₀]; positivity) (Real.rpow_nonneg hs.1.le _)
          have hqs := hQ hsJ
          rw [show a = 0 by simp [a, htN], sub_zero, abs_of_pos hs.1] at hqs
          have hb := (hpair₀ hN hA (mul_nonneg (Real.rpow_nonneg hs.1.le _)
            ENNReal.toReal_nonneg) x hGc hqs (fun y => by
              simpa [G, A₀, m, hbase, neg_div] using
                schauderLocalizedRow_bound hΛ hD₀ hN hrows₀ w hw i.toList hv hsJ ht.2 x y)).2
          refine (norm_integral_le_integral_norm _).trans (hb.trans_eq ?_)
          dsimp only [F₀]
          rw [show γ - m / 2 = -(m / 2) + γ by ring, Real.rpow_add hs.1 (-(m / 2)) γ]
          ring
        · have hp : 0 < γ - m / 2 := sub_pos.mpr hmg
          have hh := (Real.continuousAt_rpow_const 0 (γ - m / 2) (Or.inr hp.le)).const_mul F₀
          simpa only [ContinuousAt, Real.zero_rpow hp.ne', mul_zero] using
            hh.tendsto.mono_left nhdsWithin_le_nhds
      · have hp : 0 < t - 16 / N ^ 2 := by
          have hd : 0 < (16 : ℝ) / N ^ 2 := by positivity
          have htlarge : 2 * (16 / N ^ 2) < t := by
            convert lt_of_not_ge htN using 1
            ring
          linarith only [hd, htlarge]
        have hnear : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (t - 16 / N ^ 2) := by
          filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
            mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)] with s hs₁ hs₂
          exact ⟨hs₁, hs₂⟩
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hnear] with s hs
        have hsJ : s ∈ J := ⟨hs.1, hs.2.trans (sub_lt_self t (by positivity))⟩
        have hnot : s ∉ W := fun h => (not_lt_of_ge h.2.1) hs.2
        simp only [G, schauderLocalizedRow_eq_zero hχ hN hsJ ht.2 hnot, zero_apply, integral_zero]
    obtain ⟨hweight, hmoment⟩ := hmoment i (t := t) hN hmg
    have hpair (s : ℝ) (hs : s ∈ W) : Integrable (fun y => G' s y (Q s y)) volume ∧
        (∫ y, ‖G' s y (Q s y)‖) ≤ F * weight s := by
      have hbase : |s - a| ≤ 512 * min s (t - s) := by
        have hs₀ : 0 < s := hs.1
        have hs₁ : s < t := (hsub hs).2
        dsimp [a]
        rw [mul_min_of_nonneg _ _ (by norm_num : 0 ≤ (512 : ℝ))]
        by_cases htN : t ≤ 32 / N ^ 2
        · rw [ite_eq_left htN, sub_zero, abs_of_pos hs₀]
          have hlag : s ≤ t - 1 / (16 * N ^ 2) := hs.2.2
          have heq : 512 * (1 / (16 * N ^ 2)) = 32 / N ^ 2 := by ring
          exact le_min (by linarith only [hs₀]) (by linarith only [hs₁, htN, hlag, heq])
        · rw [ite_eq_right htN, abs_of_neg (sub_neg.mpr hs₁)]
          have hlag : t - 16 / N ^ 2 ≤ s := hs.2.1
          have htlarge : 2 * (16 / N ^ 2) < t := by
            convert lt_of_not_ge htN using 1
            ring
          exact le_min (by linarith only [hs₀, hlag, htlarge]) (by linarith only [hs₁])
      have hpow : |s - a| ^ γ ≤ 512 * (min s (t - s)) ^ γ := by
        have hn : 0 ≤ min s (t - s) := le_min hs.1.le (sub_pos.mpr (hsub hs).2).le
        refine (Real.rpow_le_rpow (abs_nonneg _) hbase hγ.le).trans ?_
        rw [Real.mul_rpow (by norm_num) hn]
        exact mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ'.le).trans_eq (Real.rpow_one _))
          (Real.rpow_nonneg hn _)
      have hGc := continuous_of_continuous_comp_torusProj
        (contDiff_torus_slice hG' (hJ (hsub hs))).continuous
      let z := (min s (N ^ 2)⁻¹) ^ (-(m + 2) / 2)
      have hz : 0 ≤ z := Real.rpow_nonneg (le_min hs.1.le (by positivity)) _
      have hA : 0 ≤ A₁ * z := mul_nonneg (by dsimp [A₁]; positivity) hz
      obtain ⟨hgi, hgb⟩ := hpair₁ hN hA (by positivity) x hGc (hQ (hsub hs)) (fun y => by
        simpa [G', A₁, z, m] using
          schauderLocalizedRow_bound hΛ hD₁ hN hrows₁ w hw i.toList hv (hsub hs) ht.2 x y)
      refine ⟨hgi, hgb.trans ?_⟩
      calc
        _ = (P₁ * (A₁ * z) * N ^ (-2 + 2 / r.toReal) * X.toReal) * |s - a| ^ γ := by ring
        _ ≤ (P₁ * (A₁ * z) * N ^ (-2 + 2 / r.toReal) * X.toReal) *
            (512 * (min s (t - s)) ^ γ) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = _ := by dsimp only [F, weight, z]; ring
    have hqMeas : AEStronglyMeasurable (Function.uncurry Q) (schauderCylinder T) := by
      have haInt := hf.mono_measure (schauderSourceMeasure_le (Ioc 0 a) (Ioc_subset_Ioc_right ha.2))
      have haMeas : AEStronglyMeasurable (schauderPrimitive f a) volume := by
        change AEStronglyMeasurable (fun y => ∫ u in (0 : ℝ)..a, f u y) volume
        simpa only [intervalIntegral.integral_of_le ha.1, Function.uncurry_def] using
          haInt.integral_prod_right.aestronglyMeasurable
      exact (schauderPrimitive_aestronglyMeasurable hf).sub
        (haMeas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    let μ := (volume.restrict J).prod (volume : Measure Torus2)
    have hμ : μ = volume.restrict (J ×ˢ univ) := Measure.restrict_prod_eq_prod_univ J
    have hgm : AEStronglyMeasurable (Function.uncurry G') μ := hμ ▸
      hcont'.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
    have hV : Integrable (fun p : ℝ × Torus2 => G' p.1 p.2 (Q p.1 p.2)) μ := by
      have hm : AEStronglyMeasurable (fun p : ℝ × Torus2 => G' p.1 p.2 (Q p.1 p.2)) μ :=
        (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
          (hgm.prodMk (hqMeas.mono_measure (schauderSourceMeasure_le J hJ)))
      refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
      · refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
        by_cases hw : s ∈ W
        · exact (hpair s hw).1
        · simp only [G', schauderLocalizedRow_eq_zero hχ hN hs ht.2 hw, zero_apply]
          exact integrable_zero _ _ _
      · have hwi := (integrable_indicator_iff hmW).mpr (hweight.const_mul F)
        refine hwi.integrableOn.mono_nonneg hm.norm.integral_prod_right' ?_ ?_
        · exact ae_of_all _ fun _ => integral_nonneg fun _ => norm_nonneg _
        · refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
          by_cases hw : s ∈ W
          · simpa only [indicator_of_mem hw] using (hpair s hw).2
          · simp only [G', schauderLocalizedRow_eq_zero hχ hN hs ht.2 hw, zero_apply,
              norm_zero, integral_zero, indicator_of_notMem hw, le_refl]
    obtain ⟨M, hM⟩ := hM w hw
    obtain ⟨hleft, hnorm⟩ := schauderLocalizedWord_norm hχ hK hB i hiC hg w ht x
      (fun s hs y => hM t ht x s y hs.1 hs.2)
    have hV' : IntegrableOn (fun p : ℝ × Torus2 => G' p.1 p.2 (Q p.1 p.2))
        (Ioo 0 t ×ˢ univ) := by
      rw [IntegrableOn, ← show μ = volume.restrict (Ioo 0 t ×ˢ univ) from hμ]
      exact hV
    have hparts : (∫ s in J, ∫ y, G s y (f s y)) =
        -(∫ p in J ×ˢ univ, G' p.1 p.2 (Q p.1 p.2)) :=
      schauderIntegral_primitive_parts ht.1 ht.2 ha hf G G' hcont hcont' hderiv
        hupper hleft hV' hboundary
    have hrestrict : (∫ s in J, ∫ y, G' s y (Q s y)) = ∫ s in W, ∫ y, G' s y (Q s y) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub ?_
      intro s hs
      simp only [G', schauderLocalizedRow_eq_zero hχ hN hs.1 ht.2 hs.2, zero_apply, integral_zero]
    rw [hwords w hw t ht x, ← ofReal_norm, hnorm, hparts, norm_neg, ← hμ, integral_prod _ hV]
    change ENNReal.ofReal ‖∫ s in J, ∫ y, G' s y (Q s y)‖ ≤ _
    rw [hrestrict]
    have hb : ‖∫ s in W, ∫ y, G' s y (Q s y)‖ ≤
        N ^ ((parabolicOrder w : ℝ) + m - 2 + δ) * (C * Λ.toReal * X.toReal) := by
      calc
        _ ≤ ∫ s in W, F * weight s :=
          norm_integral_le_of_norm_le (hweight.const_mul F)
            (ae_restrict_of_forall_mem hmW fun s hs =>
              (norm_integral_le_integral_norm _).trans (hpair s hs).2)
        _ ≤ F * (L * N ^ (m - 2 * γ)) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left hmoment hF
        _ = _ := by
          have hpow : N ^ (parabolicOrder w + 2) * N ^ (-2 + 2 / r.toReal) *
              N ^ (m - 2 * γ) = N ^ ((parabolicOrder w : ℝ) + m - 2 + δ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hN, ← Real.rpow_add hN]
            simp only [Nat.cast_add, Nat.cast_ofNat]
            congr 1
            dsimp [γ, δ]
            ring
          rw [← hpow]
          dsimp only [F, A₁, C]
          ring
    refine (ENNReal.ofReal_le_ofReal hb).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal hΛ, ENNReal.ofReal_toReal hX]
  refine (schauderScaledBlockNorm_le_of_words hN α m δ hInt hClass hW).trans_eq ?_
  rw [schauderTemporalScale, ENNReal.ofReal_mul schauderWordCount_pos.le]
  dsimp only [δ, X]
  ac_rfl

end LocalizedEstimates

section EndpointTemporal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- TeX L8383–8384 and L8535–8555. Commute target words through the block
integral, move the single spatial input derivative by parts, and integrate
the lag-window majorant against the almost everywhere slice supremum. -/
theorem schauderEndpointBound_of_localizedRows (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (α : ℝ) {D c : ℝ} (hD : 0 < D) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T N : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {K : OperatorKernel (NoiseSpace 𝔤 V)} {Λ : ℝ≥0∞},
      0 < T → 0 < N → IsYMFlowOn S (Ioc 0 T) B → 1 ≤ Λ → IsPositiveGapSmooth K T →
      localizedRowBounds (yAct S) B K χ T N Λ 0 D c →
      endpointBounds (yAct S) B K χ T α N Λ C := by
  obtain ⟨C, hC, hblock⟩ := schauderSliceBlock_bound (act := yAct S) hD hc (r := ⊤) le_top hχ
  refine ⟨C, hC, ?_⟩
  intro T N B K Λ hT hN hB hΛ hK hrows f
  let X := schauderJointSup T f
  have hΛ₀ : Λ ≠ 0 := ne_of_gt (zero_lt_one.trans_le hΛ)
  have hC₀ : ENNReal.ofReal C ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hC
  by_cases hX₀ : X = 0
  · have hzero := (eLpNorm_eq_zero_iff (by simp : (⊤ : ℝ≥0∞) ≠ 0)).mp hX₀
    refine ⟨?_, ?_⟩
    · rw [schauderScaledBlockNorm_eq_zero_of_ae α 0 hzero]
      exact zero_le
    intro hf i _
    rw [schauderScaledBlockNorm_eq_zero_of_ae α 1 (schauderAeZero_spatialInput (yAct S) B hf
      hzero i)]
    exact zero_le
  by_cases hΛtop : Λ = ⊤
  · have htop : ENNReal.ofReal C * Λ * X = ⊤ := by
      rw [hΛtop, ENNReal.mul_top hC₀, ENNReal.top_mul hX₀]
    exact ⟨htop ▸ le_top, fun _ _ _ => htop ▸ le_top⟩
  by_cases hX : X = ⊤
  · have htop : ENNReal.ofReal C * Λ * X = ⊤ := by
      rw [hX, ENNReal.mul_top (mul_ne_zero hC₀ hΛ₀)]
    exact ⟨htop ▸ le_top, fun _ _ _ => htop ▸ le_top⟩
  have hf : Integrable (Function.uncurry f) (schauderCylinder T) := by
    have hm : MemLp (Function.uncurry f) ⊤ (schauderCylinder T) := lt_top_iff_ne_top.mpr hX
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 T)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    exact hm.integrable le_top
  have hs := schauderAeSliceSup_le_jointSup f (lt_top_iff_ne_top.mpr hX)
  have hscale : schauderTemporalScale N 0 ⊤ = 1 := by simp [schauderTemporalScale]
  refine ⟨?_, ?_⟩
  · simpa only [hscale, mul_one, schauderDifferentiatedInput, Option.toList, List.length_nil,
      Nat.cast_zero] using
      hblock hT hN hB.1 hK hΛtop hX hrows α f none trivial hf hs
  · intro hfC i hi
    simpa only [hscale, mul_one, schauderDifferentiatedInput, Option.toList, List.length_singleton,
      Nat.cast_one] using
      hblock hT hN hB.1 hK hΛtop hX hrows α f (some i) ⟨hfC, hi⟩ hi hs

/-- TeX L8385–8386 and L8535–8612. At zero exponent apply spatial Hölder to
the time slices. At negative exponent subtract the primitive at the selected
base time and integrate by parts in time using the Hölder lag majorant. -/
theorem schauderTemporalBound_of_localizedRows (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (α : ℝ) {β : ℝ} (hβ : -2 < β) (hβ' : β ≤ 0)
    {r : ℝ≥0∞} (hr : 1 ≤ r) {D₀ c₀ D₁ c₁ : ℝ}
    (hD₀ : 0 < D₀) (hc₀ : 0 < c₀) (hD₁ : 0 < D₁) (hc₁ : 0 < c₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T N : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {K : OperatorKernel (NoiseSpace 𝔤 V)} {Λ : ℝ≥0∞},
      0 < T → 0 < N → IsYMFlowOn S (Ioc 0 T) B → 1 ≤ Λ → IsPositiveGapSmooth K T →
      localizedRowBounds (yAct S) B K χ T N Λ 0 D₀ c₀ →
      (β < 0 → localizedRowBounds (yAct S) B K χ T N Λ 1 D₁ c₁) →
      temporalBounds (yAct S) B K χ T α N β r Λ C := by
  have hfinite : ∃ C : ℝ, 0 < C ∧
      ∀ {T N : ℝ} {B : SchauderCylinderField (OneFormVal 𝔤)}
      {K : OperatorKernel (NoiseSpace 𝔤 V)} {Λ : ℝ≥0∞},
      0 < T → 0 < N → IsYMFlowOn S (Ioc 0 T) B → IsPositiveGapSmooth K T → Λ ≠ ⊤ →
      localizedRowBounds (yAct S) B K χ T N Λ 0 D₀ c₀ →
      (β < 0 → localizedRowBounds (yAct S) B K χ T N Λ 1 D₁ c₁) →
      ∀ (f : SchauderCylinderField (NoiseSpace 𝔤 V)) (i : SchauderInputDerivative),
      (i.toList.length : ℝ) < 2 + β →
      schauderDerivativeInputPremises (yAct S) B T f i →
      Integrable (Function.uncurry f) (schauderCylinder T) →
      Integrable (Function.uncurry (schauderDifferentiatedInput (yAct S) B f i))
        (schauderCylinder T) → timeRegLrENorm T (β / 2) r f ≠ ⊤ →
      schauderScaledBlockNorm (yAct S) B K χ T α N i.toList.length
        (schauderDifferentiatedInput (yAct S) B f i) ≤
          ENNReal.ofReal C * Λ * schauderTemporalScale N β r * timeRegLrENorm T (β / 2) r f := by
    rcases hβ'.lt_or_eq with hneg | rfl
    · obtain ⟨C, hC, hbound⟩ := schauderNegativeBlock_bound
        (act := yAct S) hD₀ hc₀ hD₁ hc₁ hβ hneg hr hχ
      exact ⟨C, hC, fun hT hN hB hK hΛ h₀ h₁ f i hi hiC hf hg hX =>
        hbound hT hN hB.1 hK hΛ h₀ (h₁ hneg) α f i hi hiC hf hg hX⟩
    · obtain ⟨C, hC, hbound⟩ := schauderSliceBlock_bound (act := yAct S) hD₀ hc₀ hr hχ
      refine ⟨C, hC, ?_⟩
      simp only [zero_div]
      intro T N B K Λ hT hN hB hK hΛ h₀ _ f i _ hiC _ hg hX
      apply hbound hT hN hB.1 hK hΛ hX h₀ α f i hiC hg
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 T)
        measurableSet_Ioc] with s hs
      simp only [timeRegLrENorm, lt_self_iff_false, ite_false, ite_true]
      exact le_iSup_of_le s (le_iSup_of_le (Ioc_subset_Icc_self hs) le_rfl)
  obtain ⟨C, hC, hbound⟩ := hfinite
  refine ⟨C, hC, ?_⟩
  intro T N B K Λ hT hN hB hΛ hK h₀ h₁ f
  let X := timeRegLrENorm T (β / 2) r f
  let R := ENNReal.ofReal C * Λ * schauderTemporalScale N β r
  have hC₀ : ENNReal.ofReal C ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hC
  have hΛ₀ : Λ ≠ 0 := ne_of_gt (zero_lt_one.trans_le hΛ)
  have hS₀ : schauderTemporalScale N β r ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hN _)
  have hb (i : SchauderInputDerivative) (hi : (i.toList.length : ℝ) < 2 + β)
      (hiC : schauderDerivativeInputPremises (yAct S) B T f i)
      (hf : Integrable (Function.uncurry f) (schauderCylinder T))
      (hg : Integrable (Function.uncurry (schauderDifferentiatedInput (yAct S) B f i))
        (schauderCylinder T)) :
      schauderScaledBlockNorm (yAct S) B K χ T α N i.toList.length
        (schauderDifferentiatedInput (yAct S) B f i) ≤ R * X := by
    by_cases hx : X = 0
    · have hz := schauderAeZero_of_timeReg_eq_zero hT (by linarith : -1 < β / 2)
        (by linarith : β / 2 ≤ 0) hr hf hx
      have hgz : Function.uncurry (schauderDifferentiatedInput (yAct S) B f i)
          =ᵐ[schauderCylinder T] 0 := by
        cases i with
        | none => exact hz
        | some i => exact schauderAeZero_spatialInput (yAct S) B hiC.1 hz i
      rw [schauderScaledBlockNorm_eq_zero_of_ae α _ hgz]
      exact zero_le
    by_cases hΛt : Λ = ⊤
    · have htop : R * X = ⊤ := by
        dsimp only [R]
        rw [hΛt, ENNReal.mul_top hC₀, ENNReal.top_mul hS₀, ENNReal.top_mul hx]
      rw [htop]
      exact le_top
    by_cases hXt : X = ⊤
    · rw [hXt, ENNReal.mul_top (mul_ne_zero (mul_ne_zero hC₀ hΛ₀) hS₀ : R ≠ 0)]
      exact le_top
    exact hbound hT hN hB hK hΛt h₀ h₁ f i hi hiC hf hg hXt
  refine ⟨?_, ?_⟩
  · intro hi hf
    simpa only [R, X, schauderDifferentiatedInput, Option.toList, List.length_nil, Nat.cast_zero]
      using hb none (by simpa [Option.toList] using hi) trivial hf hf
  · intro hi hiC hf i hg
    simpa only [R, X, schauderDifferentiatedInput, Option.toList, List.length_singleton,
      Nat.cast_one]
      using hb (some i) (by simpa [Option.toList] using hi) ⟨hiC, hg⟩ hf hg

end EndpointTemporal

end YangMillsGlobal.Proofs
