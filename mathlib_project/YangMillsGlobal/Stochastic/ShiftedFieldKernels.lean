/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.ShiftedLinearField
public import YangMillsGlobal.Stochastic.FluctuationGradientBounds

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.MixedFirstKernelGradients
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation

/-! # The concrete Q4 kernels

Internal helpers for issue #107 and `Yang-Mills_Global.tex` §10.3.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

/-! ## W5-B. The concrete Q4 kernels: `q`, `∇^k q`, curl/div and `p`

Convention (Q4, as in `ShiftedLinearField`): `B` is a Yang–Mills flow on `[a, a + 2]`, `q` (resp.
`p`) is the kernel of the translated flow `B(a + ·)` on `(0, 2]`, and the source kernel is
`𝔮_B(s, y; t, x) = q(s − a, y; t − a, x)`. The field kernel at field point `x` is
`s, y ↦ q(s − a, y; t − a, x)` on the noise window `(a, σ]`, `σ < t ≤ a + 2`. -/

section ShiftedFieldKernels

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem contDiffOn_shifted_fundamental_terminal
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {L : ℝ → (Torus2 → W) → Torus2 → W} {a t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L 2 p) (ht : t ≤ a + 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ) =>
      p (z.1.1 - a) (torusProj z.1.2) (t - a) (torusProj z.2))
      ((Ioo a t ×ˢ (univ : Set (Fin 2 → ℝ))) ×ˢ univ) :=
  hp.1.comp
    (((contDiff_fst.comp contDiff_fst).sub contDiff_const).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk (contDiff_const.prodMk contDiff_snd))).contDiffOn
    (fun _ hz => ⟨sub_pos.mpr hz.1.1.1, sub_lt_sub_right hz.1.1.2 a, by linarith⟩)

private theorem kernelSmoothOnTailsFrom_shifted_fundamental
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {L : ℝ → (Torus2 → W) → Torus2 → W} {a t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L 2 p) {σ : ℝ≥0} (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2)
    (x : Torus2) :
    KernelSmoothOnTailsFrom (fun s y => p (s - a) y (t - a) x) a σ := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  intro r hr
  refine ⟨Ioo a t, isOpen_Ioo, fun s hs => ⟨hr.1.trans_le hs.1, hs.2.trans_lt hσt⟩, ?_⟩
  exact (contDiffOn_shifted_fundamental_terminal hp ht).comp
    (contDiff_id.prodMk (contDiff_const (c := ξ))).contDiffOn (fun _ hz => ⟨hz, mem_univ _⟩)

private theorem exists_torusHeatKernel_bound_of_pos_lag {l u : ℝ} (hl : 0 < l) :
    ∃ D : ℝ, 0 < D ∧ ∀ d ∈ Icc l u, ∀ z : Torus2, torusHeatKernel d z ≤ D := by
  have hcont : Continuous (fun z : Ioi (0 : ℝ) × Torus2 => torusHeatKernel z.1 z.2) :=
    continuous_torusLift_slab contDiffOn_torusHeatKernel_lift.continuousOn
  have hcont' : ContinuousOn (fun z : ℝ × Torus2 => torusHeatKernel z.1 z.2)
      (Icc l u ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hcont.comp
      (((continuous_fst.comp continuous_subtype_val).subtype_mk
        (fun z => hl.trans_le z.property.1.1)).prodMk
        (continuous_snd.comp continuous_subtype_val))
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hcont'
  exact ⟨max 1 M, zero_lt_one.trans_le (le_max_left _ _), fun d hd z =>
    (le_abs_self _).trans ((hM (d, z) ⟨hd, mem_univ _⟩).trans (le_max_right _ _))⟩

omit [FiniteDimensional ℝ 𝔤] in
private theorem contDiffOn_shifted_background {a : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hBs : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc a (a + 2) ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B (a + z.1) (torusProj z.2))
      (Icc 0 2 ×ˢ univ) :=
  hBs.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
    (fun _ hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩)

private theorem isYMFlowOn_shifted_closed (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B) :
    IsYMFlowOn S (Icc 0 2) (fun τ => B (a + τ)) :=
  (exists_isCovHeatKernelCurv_comp_const_add S (by norm_num) hB).1

/-- Internal (L12450–12459, Q1, Q4; tail smoothness of the field kernel `𝔮_B(·, ·; t, x)`). The
kernel `s, y ↦ q(s − a, y; t − a, x)` is smooth on the tails `[r, σ]`, `a < r ≤ σ < t`: take
`U = (a, t)`; the frozen joint C^∞ of `q` on `{0 < s' < t' ≤ 2}` (`hq.1`) restricts to the slice
`t' = t − a`, composed with `s ↦ s − a`. -/
theorem kernelSmoothOnTailsFrom_isCovHeatKernelCurv_shift (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {σ : ℝ≥0} {t : ℝ}
    (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2) (x : Torus2) :
    KernelSmoothOnTailsFrom (fun s y => q (s - a) y (t - a) x) a σ := by
  exact kernelSmoothOnTailsFrom_shifted_fundamental hq hσt ht x

/-- Internal (L12435–12441 with `k = 0`, no jump; uniform in `x`). The field kernel is bounded on
the noise window uniformly in the field point: `‖q(s − a, y; t − a, x)‖ ≤ C` for `a < s ≤ σ`.
Preferred route, direct Gaussian domination:
`norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel` for `B(a + ·)` (`Gr` bounded since
`sup|F|` is bounded on the compact slab), then a sup of `torusHeatKernel` over lags in
`[t − σ, t − a]`, a compact range of positive lags. (Alternative: the composite at a fixed
`m ∈ (σ, t)`, as in `exists_norm_curlDivKernel_shift_le`.) -/
theorem exists_norm_isCovHeatKernelCurv_shift_le (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {σ : ℝ≥0} {t : ℝ}
    (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ∀ s ∈ Ioc a (σ : ℝ), ∀ y, ‖q (s - a) y (t - a) x‖ ≤ C := by
  let B' (r : ℝ) := B (a + r)
  have hB' : IsYMFlowOn S (Icc 0 2) B' := isYMFlowOn_shifted_closed S hB
  let J (s : ℝ) := ∫ r in s..(t - a), ⨆ z : Torus2, ‖curvature S (B' r) z 0 1‖
  let c := 2 * ‖S.bracket.toContinuousBilinearMap‖
  have hc : 0 ≤ c := by dsimp [c]; positivity
  obtain ⟨D, hD, hheat⟩ := exists_torusHeatKernel_bound_of_pos_lag
    (u := t - a) (sub_pos.mpr hσt)
  refine ⟨Real.exp (c * J 0) * D, by positivity, fun x s hs y => ?_⟩
  have hs' : 0 < s - a := sub_pos.mpr hs.1
  have hst' : s - a < t - a := sub_lt_sub_right (hs.2.trans_lt hσt) _
  have ht' : t - a ≤ 2 := by linarith
  have hJ : J (s - a) ≤ J 0 :=
    intervalIntegral_iSup_curvature_norm_mono_left S hs'.le hst'
      ((hB'.1.of_le (by simp)).mono (Set.prod_mono (Icc_subset_Icc_right ht') Subset.rfl))
  have hd : t - s ∈ Icc (t - σ) (t - a) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hdom := Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel
    S (hB'.mono Ioc_subset_Icc_self) hq hs' hst' ht' y x
  rw [sub_sub_sub_cancel_right] at hdom
  exact hdom.trans (mul_le_mul
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hJ hc))
    (hheat _ hd _) (torusHeatKernel_pos (sub_pos.mpr (hs.2.trans_lt hσt)) _).le
    (Real.exp_pos _).le)

/-- Internal (L13146–13261; continuity of the field kernel in the field point). For
`a < s ≤ σ < t ≤ a + 2`, `x ↦ q(s − a, y; t − a, x)` is continuous
(`continuous_fundamentalSol_terminal_slice`). -/
theorem continuous_isCovHeatKernelCurv_shift_target (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {σ : ℝ≥0} {t : ℝ}
    (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2) :
    ∀ s ∈ Ioc a (σ : ℝ), ∀ y, Continuous fun x => q (s - a) y (t - a) x := by
  intro s hs y
  have hc := continuous_fundamentalSol_terminal_slice hq (show t - a ≤ 2 by linarith)
  exact hc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id) :
    Continuous (fun x => (⟨s - a, sub_pos.mpr hs.1,
      sub_lt_sub_right (hs.2.trans_lt hσt) a⟩, y, x) : Torus2 → Ioo (0 : ℝ) (t - a) × _))

/-- Internal (L12484 and Q1, the composite identity for `𝔮_B`; Q4). For `a < s < m < t ≤ a + 2`,
`𝔮_B(s, y; t, x) = ∫_z 𝔮_B(m, z; t, x) 𝔮_B(s, y; m, z) dz`; at `m = σ` this identifies the
direct kernel with the Q1 composite through `σ`. `isCovHeatKernelCurv_bracket_comp` for the
translated flow (`exists_isCovHeatKernelCurv_comp_const_add`). -/
theorem isCovHeatKernelCurv_shift_eq_integral_comp (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {m t : ℝ}
    (hmt : m < t) (ht : t ≤ a + 2) :
    ∀ s ∈ Ioo a m, ∀ y x,
      q (s - a) y (t - a) x = ∫ z, (q (m - a) z (t - a) x).comp (q (s - a) y (m - a) z) := by
  intro s hs y x
  exact Proofs.isCovHeatKernelCurv_bracket_comp S
    ((isYMFlowOn_shifted_closed S hB).mono Ioc_subset_Icc_self) hq (sub_pos.mpr hs.1)
    (sub_lt_sub_right hs.2 a) (sub_lt_sub_right hmt a) (by linarith) y x

/-- Internal (L13231–13236). A lifted terminal partial plus a fixed connection is smooth. -/
theorem contDiffOn_shiftedTerminalGradient_lift (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {t : ℝ} (ht : t ≤ a + 2)
    (C : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (k : Fin 2) (x : Torus2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      torusPartial k (q (z.1 - a) (torusProj z.2) (t - a)) x +
        C.comp (q (z.1 - a) (torusProj z.2) (t - a) x)) (Ioo a t ×ˢ univ) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let U := Ioo a t ×ˢ (univ : Set (Fin 2 → ℝ))
  let Q (z : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ)) :=
    q (z.1.1 - a) (torusProj z.1.2) (t - a) (torusProj z.2)
  let w : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ) := (0, Pi.single k 1)
  have hU : IsOpen (U ×ˢ (univ : Set (Fin 2 → ℝ))) :=
    (isOpen_Ioo.prod isOpen_univ).prod isOpen_univ
  have hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q (U ×ˢ univ) :=
    contDiffOn_shifted_fundamental_terminal hq ht
  have hfreeze : MapsTo (fun z : ℝ × (Fin 2 → ℝ) => (z, ξ)) U (U ×ˢ univ) :=
    fun _ hz => ⟨hz, mem_univ _⟩
  have hd := hQ.fderiv_of_isOpen hU (by simp : (↑(⊤ : ℕ∞) : ℕ∞ω) + 1 ≤ ↑(⊤ : ℕ∞))
  have hpartial := (hd.clm_apply (contDiffOn_const (c := w))).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn hfreeze
  have hval := hQ.comp (contDiff_id.prodMk contDiff_const).contDiffOn hfreeze
  refine (hpartial.add ((contDiffOn_const (c := C)).clm_comp hval)).congr ?_
  intro z hz
  have hDiff := (hQ.differentiableOn (by simp) (z, ξ) (hfreeze hz)).differentiableAt
    (hU.mem_nhds (hfreeze hz))
  have hSlice := hDiff.hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right (𝕜 := ℝ) z ξ)
  change HasFDerivAt (q (z.1 - a) (torusProj z.2) (t - a) ∘ torusProj) _ ξ at hSlice
  change torusPartial k (q (z.1 - a) (torusProj z.2) (t - a)) (torusProj ξ) +
      C.comp (Q (z, ξ)) = fderiv ℝ Q (z, ξ) w + C.comp (Q (z, ξ))
  rw [torusPartial_torusProj hSlice.differentiableAt, hSlice.fderiv]
  rfl

/-- Internal (L13231–13236, Q1, Q4; tail smoothness of `∇^k_{B(t)} 𝔮_B(·, ·; t, x)`). The
terminal-gradient kernel `s, y ↦ ∇^k q(s − a, y; t − a, x)` is smooth on the tails of `(a, σ]`.
No background hypothesis is needed: at fixed `t` and `x` the connection factor
`oneFormKernelConnection S.bracket (B t) k x` is a constant operator in `(s, y)`, so on
`(a, t) × ℝ²` the lifted kernel is `torusPartial k (q (s − a) η (t − a)) x + C ∘ q(…, x)`, smooth
from `hq.1` by the slice argument of `contDiffOn_shiftedTerminalGradient_lift` (this file), as in
`kernelSmoothOnTailsFrom_curlDivKernel_shift`. -/
theorem kernelSmoothOnTailsFrom_terminalGradientKernel_shift (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {σ : ℝ≥0} {t : ℝ}
    (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2) (k : Fin 2) (x : Torus2) :
    KernelSmoothOnTailsFrom (fun s y =>
      curvatureTerminalGradientKernel S (fun τ => B (a + τ)) q k (s - a) y (t - a) x) a σ := by
  intro r hr
  refine ⟨Ioo a t, isOpen_Ioo, fun s hs => ⟨hr.1.trans_le hs.1, hs.2.trans_lt hσt⟩, ?_⟩
  exact contDiffOn_shiftedTerminalGradient_lift S hq ht
    (oneFormKernelConnection S.bracket (B (a + (t - a))) k x) k x

/-- Internal (L12435–12441 with `k = 1`, no jump; uniform in `x`). The terminal-gradient kernel
is bounded on the noise window uniformly in the field point. Preferred route, direct Gaussian
domination: the public `exists_norm_curvatureTerminalGradientKernel_le_comp` for `B(a + ·)` at
`r = (σ + t)/2 − a` (so `t − r ≤ 1` after shifting, as there), then a sup of `torusHeatKernel`
over lags `≥ c (t − σ) > 0` on a compact range. (Alternative: the composite identity
`terminalGradientKernel_shift_eq_integral_comp` at a fixed `m ∈ (σ, t)`, the first factor bounded
on `𝕋² × 𝕋²` by the joint continuity of `fluctuation_continuous_terminalGradient`, the second
integrating to at most `Gr`.) -/
theorem exists_norm_terminalGradientKernel_shift_le (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {σ : ℝ≥0} {t : ℝ}
    (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2) (k : Fin 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ∀ s ∈ Ioc a (σ : ℝ), ∀ y,
      ‖curvatureTerminalGradientKernel S (fun τ => B (a + τ)) q k (s - a) y (t - a) x‖ ≤ C := by
  let B' (u : ℝ) := B (a + u)
  let r : ℝ := ((σ : ℝ) + t) / 2 - a
  let d := t - a - r
  let J (s : ℝ) := ∫ u in s..(t - a), ⨆ z : Torus2, ‖curvature S (B' u) z 0 1‖
  let c := 4 * ‖S.bracket.toContinuousBilinearMap‖
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let H := 1 + weightedCurvatureGradient01L1 S S.bracket B' r (t - a)
  have hσr : (σ : ℝ) - a < r := by dsimp [r]; linarith
  have hrt : r < t - a := by dsimp [r]; linarith
  have hd : 0 < d := sub_pos.mpr hrt
  have ht' : t - a ≤ 2 := by linarith
  have hB' : IsYMFlowOn S (Icc 0 2) B' := isYMFlowOn_shifted_closed S hB
  obtain ⟨C, hC, hgrad⟩ := exists_norm_curvatureTerminalGradientKernel_le_comp
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨D, hD, hheat⟩ := exists_torusHeatKernel_bound_of_pos_lag
    (u := 8 * d + r) (show 0 < 8 * d by positivity)
  have hH : 0 < max 1 H := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C * Real.exp (c * J 0) * max 1 H / Real.sqrt d * D, by positivity, ?_⟩
  intro x s hs y
  have hd₁ : d ≤ 1 := by dsimp [d, r]; linarith [hs.1, hs.2]
  have hs' : 0 < s - a := sub_pos.mpr hs.1
  have hsr : s - a < r := (sub_le_sub_right hs.2 _).trans_lt hσr
  have hJ : J (s - a) ≤ J 0 :=
    intervalIntegral_iSup_curvature_norm_mono_left S hs'.le (hsr.trans hrt)
      ((hB'.1.of_le (by simp)).mono (Set.prod_mono (Icc_subset_Icc_right ht') Subset.rfl))
  have hlag : 8 * d + (r - (s - a)) ∈ Icc (8 * d) (8 * d + r) := ⟨by linarith, by linarith⟩
  have hdom := hgrad S (hB'.mono Ioc_subset_Icc_self) hq hs' hsr hrt ht' hd₁ k y x
  have hexp : Real.exp (c * J (s - a)) ≤ Real.exp (c * J 0) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hJ hc)
  have hcoef :
      C * Real.exp (c * J (s - a)) * H / Real.sqrt d ≤
        C * Real.exp (c * J 0) * max 1 H / Real.sqrt d := by
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    calc
      _ ≤ C * Real.exp (c * J (s - a)) * max 1 H :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC.le) hH.le
  exact hdom.trans (mul_le_mul hcoef (hheat _ hlag _)
    (torusHeatKernel_pos (by linarith) _).le (by positivity))

/-- Internal (L13231–13261; continuity of `∇^k 𝔮_B` in the field point). For `a < s ≤ σ < t`,
`x ↦ ∇^k q(s − a, y; t − a, x)` is continuous: `fluctuation_continuous_terminalGradient` for
the translated flow, `B(t)` continuous. -/
theorem continuous_terminalGradientKernel_shift_target (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {σ : ℝ≥0} {t : ℝ}
    (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2) (k : Fin 2) :
    ∀ s ∈ Ioc a (σ : ℝ), ∀ y, Continuous fun x =>
      curvatureTerminalGradientKernel S (fun τ => B (a + τ)) q k (s - a) y (t - a) x := by
  intro s hs y
  have ht' : t - a ≤ 2 := by linarith
  have htB : Continuous (B (a + (t - a))) :=
    continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice (f := fun τ => B (a + τ))
        (contDiffOn_shifted_background hB.1)
        (show t - a ∈ Icc (0 : ℝ) 2 from
          ⟨by linarith [hs.1, hs.2], ht'⟩)).continuous
  exact (fluctuation_continuous_terminalGradient S ht' htB hq k).comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id) :
      Continuous (fun x => (⟨s - a, sub_pos.mpr hs.1,
        sub_lt_sub_right (hs.2.trans_lt hσt) a⟩, y, x) : Torus2 → Ioo (0 : ℝ) (t - a) × _))

private theorem shiftedField_torusPartial_clm_comp
    {W F : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : W →L[ℝ] F) {f : Torus2 → W} (hf : ContDiff ℝ 1 (f ∘ torusProj))
    (k : Fin 2) (x : Torus2) :
    torusPartial k (D ∘ f) x = D (torusPartial k f x) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hf' := (hf.differentiable (by simp) ξ).hasFDerivAt
  have h := D.hasFDerivAt.comp ξ hf'
  change HasFDerivAt ((D ∘ f) ∘ torusProj) _ ξ at h
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hf'.differentiableAt,
    h.fderiv]
  rfl

private theorem shiftedField_torusPartial_integral
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {f : Torus2 → Torus2 → W}
    (hf : ContDiff ℝ 1 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      f (torusProj p.1) (torusProj p.2))) (j : Fin 2) (x : Torus2) :
    (torusPartial j (fun x => ∫ z, f x z) x = ∫ z, torusPartial j (fun x => f x z) x) ∧
      Continuous (fun z => torusPartial j (fun x => f x z) x) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let F (w : Fin 2 → ℝ) (z : Torus2) := f (torusProj w) z
  let D (w : Fin 2 → ℝ) (z : Torus2) := fderiv ℝ (fun v => F v z) w
  let G (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := F p.1 (torusProj p.2)
  let L := ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)
  have hG : ContDiff ℝ 1 G := hf
  have hL (w η : Fin 2 → ℝ) :
      HasFDerivAt (fun v => F v (torusProj η)) ((fderiv ℝ G (w, η)).comp L) w := by
    change HasFDerivAt (G ∘ fun v => (v, η)) _ w
    exact (hG.differentiable (by simp) (w, η)).hasFDerivAt.comp w
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) w η)
  have hF : Continuous (fun p : (Fin 2 → ℝ) × Torus2 => F p.1 p.2) :=
    (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp hG.continuous
  have hD : Continuous (fun p : (Fin 2 → ℝ) × Torus2 => D p.1 p.2) := by
    apply (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
    refine (((hG.continuous_fderiv (by simp)).clm_comp continuous_const :
      Continuous (fun p => (fderiv ℝ G p).comp L))).congr ?_
    intro p
    exact (hL p.1 p.2).fderiv.symm
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (x := ξ) (r := 1)).prod
    (isCompact_univ : IsCompact (univ : Set Torus2))).exists_bound_of_continuousOn hD.continuousOn
  have hFz (w : Fin 2 → ℝ) : Continuous (F w) := hF.comp (continuous_const.prodMk continuous_id)
  have hDz (w : Fin 2 → ℝ) : Continuous (D w) := hD.comp (continuous_const.prodMk continuous_id)
  have hDiff (w : Fin 2 → ℝ) (z : Torus2) : HasFDerivAt (F · z) (D w z) w := by
    obtain ⟨η, rfl⟩ := torusProj_surjective z
    rw [show D w (torusProj η) = _ from (hL w η).fderiv]
    exact hL w η
  have hI := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := D) (μ := (volume : Measure Torus2)) (bound := fun _ => M)
    (Metric.closedBall_mem_nhds ξ (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall (fun w => (hFz w).aestronglyMeasurable))
    ((hFz ξ).integrable_of_hasCompactSupport (.of_compactSpace _))
    (hDz ξ).aestronglyMeasurable
    (Eventually.of_forall (fun z w hw => hM (w, z) ⟨hw, mem_univ _⟩))
    (integrable_const _) (Eventually.of_forall (fun z w _ => hDiff w z))
  have hpoint (z : Torus2) :
      torusPartial j (fun x => f x z) (torusProj ξ) = D ξ z (Pi.single j 1) :=
    torusPartial_torusProj (h := fun x => f x z) (hDiff ξ z).differentiableAt j
  refine ⟨?_, ((hDz ξ).clm_apply continuous_const).congr (fun z => (hpoint z).symm)⟩
  change HasFDerivAt ((fun x => ∫ z, f x z) ∘ torusProj) _ ξ at hI
  rw [torusPartial_torusProj hI.differentiableAt, hI.fderiv,
    ContinuousLinearMap.integral_apply
      ((hDz ξ).integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact integral_congr_ae (Eventually.of_forall fun z => (hpoint z).symm)

private theorem shiftedField_covDTerminalKernel_comp_integral
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {A : Torus2 → Torus2 → W →L[ℝ] W}
    (hA : ContDiff ℝ 1 (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      A (torusProj z.1) (torusProj z.2)))
    {B : Torus2 → W →L[ℝ] W} (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (C : Torus2 → W →L[ℝ] W) (j : Fin 2) (x : Torus2) :
    covDTerminalKernel C j (fun x => ∫ z, (A z x).comp (B z)) x =
      ∫ z, (covDTerminalKernel C j (A z) x).comp (B z) := by
  let c := ContinuousLinearMap.compL ℝ W W W
  let F (x z : Torus2) := (A z x).comp (B z)
  let P (z : Torus2) := torusPartial j (fun x => F x z) x
  have hF : ContDiff ℝ 1 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      F (torusProj p.1) (torusProj p.2)) := by
    change ContDiff ℝ 1 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      c (A (torusProj p.2) (torusProj p.1)) (B (torusProj p.2)))
    exact (c.contDiff.comp (hA.comp (contDiff_snd.prodMk contDiff_fst))).clm_apply
      (hB.comp contDiff_snd)
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let X := torusProj ξ
  have hFx : Continuous (F X) := continuous_of_continuous_comp_torusProj
    (hF.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨hpartial, hP⟩ := shiftedField_torusPartial_integral hF j X
  have hPz (z : Torus2) : P z = (torusPartial j (A z) X).comp (B z) := by
    obtain ⟨η, rfl⟩ := torusProj_surjective z
    exact shiftedField_torusPartial_clm_comp (c.flip (B (torusProj η)))
      (hA.comp (contDiff_const.prodMk contDiff_id)) j X
  change torusPartial j (fun x => ∫ z, F x z) X + c (C X) (∫ z, F X z) = _
  rw [hpartial]
  rw [← (c (C X)).integral_comp_comm (hFx.integrable_of_hasCompactSupport (.of_compactSpace _))]
  change (∫ z, P z) + (∫ z, ((c (C X)) ∘ F X) z) = _
  rw [← integral_add (hP.integrable_of_hasCompactSupport (.of_compactSpace _))
    (((c (C X)).continuous.comp hFx).integrable_of_hasCompactSupport (.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards [] with z
  change P z + (C X).comp (F X z) = _
  rw [hPz, covDTerminalKernel, ContinuousLinearMap.add_comp, ← ContinuousLinearMap.comp_assoc]

/-- Internal (L12436–12439, `e:jump_heat_kernel_bound_derivatives` first line without jump, and
Q1 for the differentiated kernel; Q4). For `a < s < m < t ≤ a + 2`,
`∇^k 𝔮_B(s, y; t, x) = ∫_z ∇^k 𝔮_B(m, z; t, x) 𝔮_B(s, y; m, z) dz`.
`isCovHeatKernelCurv_bracket_comp` for the translated flow, then differentiation under the
integral (`shiftedField_covDTerminalKernel_comp_integral`, this file). -/
theorem terminalGradientKernel_shift_eq_integral_comp (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {m t : ℝ}
    (hmt : m < t) (ht : t ≤ a + 2) (k : Fin 2) :
    ∀ s ∈ Ioo a m, ∀ y x,
      curvatureTerminalGradientKernel S (fun τ => B (a + τ)) q k (s - a) y (t - a) x =
        ∫ z, (curvatureTerminalGradientKernel S (fun τ => B (a + τ)) q k (m - a) z (t - a) x).comp
          (q (s - a) y (m - a) z) := by
  intro s hs y x
  have hs' : 0 < s - a := sub_pos.mpr hs.1
  have hm' := sub_lt_sub_right hs.2 a
  have hmt' := sub_lt_sub_right hmt a
  have ht' : t - a ≤ 2 := by linarith
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  have hA : ContDiff ℝ 1 (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      q (m - a) (torusProj z.1) (t - a) (torusProj z.2)) :=
    (hq.1.of_le (by simp)).comp_contDiff
      (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
      (fun _ => ⟨hs'.trans hm', hmt', ht'⟩)
  have hQ : ContDiff ℝ 1 (q (s - a) (torusProj η) (m - a) ∘ torusProj) :=
    (hq.1.of_le (by simp)).comp_contDiff
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
      (fun _ => ⟨hs', hm', hmt'.le.trans ht'⟩)
  unfold curvatureTerminalGradientKernel
  rw [show q (s - a) (torusProj η) (t - a) = _ from
    funext (isCovHeatKernelCurv_shift_eq_integral_comp S hB hq hmt ht s hs (torusProj η))]
  exact shiftedField_covDTerminalKernel_comp_integral hA hQ _ k x

private theorem shiftedField_oneFormKernelConnection_apply (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (k : Fin 2) (x : Torus2) (v : OneFormVal 𝔤) (i : Fin 2) :
    oneFormKernelConnection S.bracket A k x v i = S.bracket (A x k) (v i) := by
  classical
  change ∑ j : Fin 2, S.bracket (if j = i then A x k else 0) (v j) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

/-- Internal (L12471–12479 and Q5f; the curl/div kernel in terms of the terminal gradients). For
the direct curl/div kernel `K` of `ShiftedLinearField` with `A = B(t)`, for `a < s < t`:
`K(s, y) v = (∇⁰𝔮 v)₁ − (∇¹𝔮 v)₀` in component `0` (the curl) and `(∇⁰𝔮 v)₀ + (∇¹𝔮 v)₁` in
component `1` (minus the codifferential), with `∇^k 𝔮 = ∇^k q(s − a, y; t − a, x)`. Unfold
`covariantCurl`, `covCodiff`, `covD`, `curvatureTerminalGradientKernel`, `covDTerminalKernel`
and `oneFormKernelConnection` (diagonal action), with `torusPartial` of the CLM-valued column
applied to `v` (`Proofs.covDTerminalKernel_apply`) and `a + (t − a) = t`. -/
theorem curlDivKernel_shift_eq_terminalGradientKernel (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {t : ℝ} (ht : t ≤ a + 2)
    (x : Torus2) {K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ s ∈ Ioo a t, ∀ y v,
      K s y v 0 = covariantCurl S (B t) (fun x' => q (s - a) y (t - a) x' v) x ∧
      K s y v 1 = -covCodiff S.bracket (B t) (fun x' => q (s - a) y (t - a) x' v) x) :
    ∀ s ∈ Ioo a t, ∀ y v,
      K s y v 0 =
          (curvatureTerminalGradientKernel S (fun τ => B (a + τ)) q 0 (s - a) y (t - a) x v) 1 -
          (curvatureTerminalGradientKernel S (fun τ => B (a + τ)) q 1 (s - a) y (t - a) x v) 0 ∧
        K s y v 1 =
          (curvatureTerminalGradientKernel S (fun τ => B (a + τ)) q 0 (s - a) y (t - a) x v) 0 +
          (curvatureTerminalGradientKernel S (fun τ => B (a + τ)) q 1 (s - a) y (t - a) x v) 1 := by
  intro s hs y v
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  let Q := q (s - a) (torusProj η) (t - a)
  have hQ : ContDiff ℝ 1 (Q ∘ torusProj) :=
    (hq.1.of_le (by simp)).comp_contDiff
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
      (fun _ => ⟨sub_pos.mpr hs.1, sub_lt_sub_right hs.2 a, by linarith⟩)
  have hQv : ContDiff ℝ 1 ((fun z => Q z v) ∘ torusProj) := by
    change ContDiff ℝ 1 ((ContinuousLinearMap.apply ℝ (OneFormVal 𝔤) v) ∘ (Q ∘ torusProj))
    exact (ContinuousLinearMap.apply ℝ (OneFormVal 𝔤) v).contDiff.comp hQ
  have heq (k i : Fin 2) :
      curvatureTerminalGradientKernel S (fun τ => B (a + τ)) q k
          (s - a) (torusProj η) (t - a) x v i =
        covD S.bracket (B t) k (fun z => Q z v i) x := by
    change covDTerminalKernel (oneFormKernelConnection S.bracket (B (a + (t - a))) k)
      k Q x v i = _
    rw [show a + (t - a) = t by ring, Proofs.covDTerminalKernel_apply _ hQ]
    change torusPartial k (fun z => Q z v) x i +
      oneFormKernelConnection S.bracket (B t) k x (Q x v) i = _
    rw [shiftedField_oneFormKernelConnection_apply S]
    unfold covD
    congr 1
    exact (shiftedField_torusPartial_clm_comp (PiLp.proj (𝕜 := ℝ) 2 _ i) hQv k x).symm
  simpa only [heq, covariantCurl, covCodiff, Fin.sum_univ_two, neg_neg] using
    hK s hs (torusProj η) v

/-- Internal (L12435–12441, uniform in `x`; the curl/div field kernel). A family `K_x` of direct
curl/div kernels with `A = B(t)` is bounded on the noise window uniformly in `x`:
`curlDivKernel_shift_eq_terminalGradientKernel` and `exists_norm_terminalGradientKernel_shift_le`
(`‖K_x(s, y)‖ ≤ 2 max_k ‖∇^k 𝔮‖`, coordinates by `PiLp` norms). -/
theorem exists_norm_curlDivKernel_shift_le_uniform (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {σ : ℝ≥0} {t : ℝ}
    (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2)
    {K : Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ x, ∀ s ∈ Ioo a t, ∀ y v,
      K x s y v 0 = covariantCurl S (B t) (fun x' => q (s - a) y (t - a) x' v) x ∧
      K x s y v 1 = -covCodiff S.bracket (B t) (fun x' => q (s - a) y (t - a) x' v) x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ∀ s ∈ Ioc a (σ : ℝ), ∀ y, ‖K x s y‖ ≤ C := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_norm_terminalGradientKernel_shift_le S hB hq hσt ht 0
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_terminalGradientKernel_shift_le S hB hq hσt ht 1
  refine ⟨C₀ + C₁, add_pos hC₀ hC₁, fun x s hs y => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have h := curlDivKernel_shift_eq_terminalGradientKernel S hq ht x (hK x)
    s ⟨hs.1, hs.2.trans_lt hσt⟩ y v
  let U (k : Fin 2) :=
    curvatureTerminalGradientKernel S (fun τ => B (a + τ)) q k (s - a) y (t - a) x
  let u₀ : OneFormVal 𝔤 := WithLp.toLp 2 ![U 0 v 1, U 0 v 0]
  let u₁ : OneFormVal 𝔤 := WithLp.toLp 2 ![-U 1 v 0, U 1 v 1]
  have hsum : K x s y v = u₀ + u₁ := by
    apply PiLp.ext
    exact Fin.forall_fin_two.mpr ⟨h.1.trans (sub_eq_add_neg _ _), h.2⟩
  have hn₀ : ‖u₀‖ = ‖U 0 v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    exact add_comm _ _
  have hn₁ : ‖u₁‖ = ‖U 1 v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    change ‖-U 1 v 0‖ ^ 2 + ‖U 1 v 1‖ ^ 2 = _
    rw [norm_neg]
  calc
    ‖K x s y v‖ ≤ ‖u₀‖ + ‖u₁‖ := hsum ▸ norm_add_le u₀ u₁
    _ ≤ C₀ * ‖v‖ + C₁ * ‖v‖ := by
      rw [hn₀, hn₁]
      exact add_le_add
        (((U 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right (h₀ x s hs y) (norm_nonneg _)))
        (((U 1).le_opNorm v).trans (mul_le_mul_of_nonneg_right (h₁ x s hs y) (norm_nonneg _)))
    _ = (C₀ + C₁) * ‖v‖ := (add_mul _ _ _).symm

/-- Internal (L13227–13261 and Q5f; continuity of the curl/div kernel in the field point).
`curlDivKernel_shift_eq_terminalGradientKernel` and
`continuous_terminalGradientKernel_shift_target` (`OneFormVal` built from two continuous
coordinates, `ContinuousLinearMap.ext`-free via `PiLp` continuity of each `v`-column and finite
dimension). -/
theorem continuous_curlDivKernel_shift_target (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {σ : ℝ≥0} {t : ℝ}
    (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2)
    {K : Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ x, ∀ s ∈ Ioo a t, ∀ y v,
      K x s y v 0 = covariantCurl S (B t) (fun x' => q (s - a) y (t - a) x' v) x ∧
      K x s y v 1 = -covCodiff S.bracket (B t) (fun x' => q (s - a) y (t - a) x' v) x) :
    ∀ s ∈ Ioc a (σ : ℝ), ∀ y, Continuous fun x => K x s y := by
  intro s hs y
  apply continuous_clm_apply.mpr
  intro v
  have hc (k i : Fin 2) : Continuous (fun x =>
      curvatureTerminalGradientKernel S (fun τ => B (a + τ)) q k (s - a) y (t - a) x v i) :=
    (PiLp.proj (𝕜 := ℝ) 2 _ i).continuous.comp
      ((continuous_terminalGradientKernel_shift_target S hB hq hσt ht k s hs y).clm_apply
        continuous_const)
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.continuous.comp
  apply continuous_pi
  have heq (x : Torus2) := curlDivKernel_shift_eq_terminalGradientKernel S hq ht x
    (hK x) s ⟨hs.1, hs.2.trans_lt hσt⟩ y v
  change ∀ i : Fin 2, Continuous (fun x => K x s y v i)
  rw [Fin.forall_fin_two]
  exact ⟨((hc 0 1).sub (hc 1 0)).congr (fun x => (heq x).1.symm),
    ((hc 0 0).add (hc 1 1)).congr (fun x => (heq x).2.symm)⟩

section Higgs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (L13169–13181, Q1, Q4; tail smoothness of the Higgs kernel `𝔭_B(·, ·; t, x)`). The
scalar kernel `s, y ↦ p(s − a, y; t − a, x)` of the translated background is smooth on the tails
of `(a, σ]`, from the frozen joint smoothness of `p` (`hp.1`) on `{0 < s' < t' ≤ 2}`. -/
theorem kernelSmoothOnTailsFrom_isCovHeatKernel_shift (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act 2 (fun τ => B (a + τ)) p) {σ : ℝ≥0} {t : ℝ}
    (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2) (x : Torus2) :
    KernelSmoothOnTailsFrom (fun s y => p (s - a) y (t - a) x) a σ := by
  exact kernelSmoothOnTailsFrom_shifted_fundamental hp hσt ht x

/-- Internal (L12428–12432, the diamagnetic bound, uniform in `x`). For a skew action and a
background smooth on `[a, a + 2] × 𝕋²`, the Higgs field kernel is bounded on the noise window
uniformly in `x`. Preferred route, direct domination:
`norm_isCovHeatKernel_le_torusHeatKernel_of_skew` for `B(a + ·)` (`C¹` slices from `hBs`), then
a sup of `torusHeatKernel` over lags in `[t − σ, t − a]`. (Alternative: `isCovHeatKernel_comp`
at a fixed `m ∈ (σ, t)`.) In the source instantiation `act = (ContinuousLinearMap.coeLM ℝ).comp
S.ρStar` and `hskew` is `S.inner_rhoStar_left` (`Heat/KernelUniqueness`). -/
theorem exists_norm_isCovHeatKernel_shift_le (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hBs : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc a (a + 2) ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act 2 (fun τ => B (a + τ)) p) {σ : ℝ≥0} {t : ℝ}
    (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ∀ s ∈ Ioc a (σ : ℝ), ∀ y, ‖p (s - a) y (t - a) x‖ ≤ C := by
  obtain ⟨D, hD, hheat⟩ := exists_torusHeatKernel_bound_of_pos_lag
    (u := t - a) (sub_pos.mpr hσt)
  refine ⟨D, hD, fun x s hs y => ?_⟩
  have hs' : 0 < s - a := sub_pos.mpr hs.1
  have hst' : s - a < t - a := sub_lt_sub_right (hs.2.trans_lt hσt) _
  have ht' : t - a ≤ 2 := by linarith
  have hslice (r : ℝ) (hr : r ∈ Ioo (s - a) (t - a)) :
      ContDiff ℝ 1 (B (a + r) ∘ torusProj) :=
    (contDiff_torusLift_slice (f := fun τ => B (a + τ)) (contDiffOn_shifted_background hBs)
      (show r ∈ Icc (0 : ℝ) 2 from ⟨hs'.le.trans hr.1.le, hr.2.le.trans ht'⟩)).of_le
      (by simp : (1 : ℕ∞ω) ≤ ↑(⊤ : ℕ∞))
  have hdom := Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew
    act hskew hp hs' hst' ht' hslice y x
  rw [sub_sub_sub_cancel_right] at hdom
  exact hdom.trans (hheat _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _)

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (L13169–13181; continuity of the Higgs kernel in the field point),
`continuous_fundamentalSol_terminal_slice`. -/
theorem continuous_isCovHeatKernel_shift_target (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act 2 (fun τ => B (a + τ)) p) {σ : ℝ≥0} {t : ℝ}
    (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2) :
    ∀ s ∈ Ioc a (σ : ℝ), ∀ y, Continuous fun x => p (s - a) y (t - a) x := by
  intro s hs y
  have hc := continuous_fundamentalSol_terminal_slice hp (show t - a ≤ 2 by linarith)
  exact hc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id) :
    Continuous (fun x => (⟨s - a, sub_pos.mpr hs.1,
      sub_lt_sub_right (hs.2.trans_lt hσt) a⟩, y, x) : Torus2 → Ioo (0 : ℝ) (t - a) × _))

/-- Internal (Q1 for the Higgs component, the composite identity for `𝔭_B`; Q4). For
`a < s < m < t ≤ a + 2`, `𝔭_B(s, y; t, x) = ∫_z 𝔭_B(m, z; t, x) 𝔭_B(s, y; m, z) dz`
(`isCovHeatKernel_comp` for the translated background). -/
theorem isCovHeatKernel_shift_eq_integral_comp (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hBs : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc a (a + 2) ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act 2 (fun τ => B (a + τ)) p) {m t : ℝ} (hmt : m < t)
    (ht : t ≤ a + 2) :
    ∀ s ∈ Ioo a m, ∀ y x,
      p (s - a) y (t - a) x = ∫ z, (p (m - a) z (t - a) x).comp (p (s - a) y (m - a) z) := by
  intro s hs y x
  have hm' : 0 ≤ m - a := sub_nonneg.mpr (hs.1.trans hs.2).le
  exact Proofs.isCovHeatKernel_comp act hskew hp (sub_pos.mpr hs.1) (sub_lt_sub_right hs.2 a)
    (sub_lt_sub_right hmt a) (by linarith)
    ((contDiffOn_shifted_background hBs).mono
      (Set.prod_mono (Icc_subset_Icc_left hm') Subset.rfl)) y x

end Higgs

/-! ### Deterministic slab translations (Q4) -/

/-- Internal (Q4, translation of the noise slab). `(s, y) ↦ (s − a, y)` carries Lebesgue measure
on `(a, b] × 𝕋²` to Lebesgue measure on `(0, b − a] × 𝕋²`: `Measure.volume_eq_prod`,
`measurePreserving_sub_right` on `ℝ` times the identity (`MeasurePreserving.prod`), and
`MeasurePreserving.restrict_preimage` (the preimage of `(0, b − a]` is `(a, b]`). This transfers
the deterministic kernel bounds, stated for flows anchored at `0`, to the Q4 slab. -/
theorem measurePreserving_sub_fst_restrict_slab (a b : ℝ) :
    MeasurePreserving (fun z : ℝ × Torus2 => (z.1 - a, z.2))
      ((volume : Measure (ℝ × Torus2)).restrict (Prod.fst ⁻¹' Ioc a b))
      ((volume : Measure (ℝ × Torus2)).restrict (Prod.fst ⁻¹' Ioc 0 (b - a))) := by
  have hprod : MeasurePreserving (fun z : ℝ × Torus2 => (z.1 - a, z.2))
      volume volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_sub_right volume a).prod (MeasurePreserving.id volume)
  have hpre : (fun z : ℝ × Torus2 => (z.1 - a, z.2)) ⁻¹' (Prod.fst ⁻¹' Ioc 0 (b - a)) =
      Prod.fst ⁻¹' Ioc a b := by
    ext z
    change 0 < z.1 - a ∧ z.1 - a ≤ b - a ↔ a < z.1 ∧ z.1 ≤ b
    rw [sub_pos, sub_le_sub_iff_right]
  simpa only [hpre] using hprod.restrict_preimage
    (measurableSet_Ioc.preimage measurable_fst :
      MeasurableSet (Prod.fst ⁻¹' Ioc 0 (b - a) : Set (ℝ × Torus2)))

/-- Internal (Q4, translation of the doubled noise slab, for the second-chaos kernels). The map
`((s₁, y₁), (s₂, y₂)) ↦ ((s₁ − a, y₁), (s₂ − a, y₂))` carries Lebesgue measure on
`((a, b] × 𝕋²)²` to Lebesgue measure on `((0, b − a] × 𝕋²)²`:
`measurePreserving_sub_fst_restrict_slab` on both factors (`MeasurePreserving.prod`), with
`Measure.volume_eq_prod` and `Measure.prod_restrict`. -/
theorem measurePreserving_sub_fst_restrict_slab_prod (a b : ℝ) :
    MeasurePreserving
      (fun z : (ℝ × Torus2) × (ℝ × Torus2) => ((z.1.1 - a, z.1.2), (z.2.1 - a, z.2.2)))
      ((volume : Measure ((ℝ × Torus2) × (ℝ × Torus2))).restrict
        ((Prod.fst ⁻¹' Ioc a b) ×ˢ (Prod.fst ⁻¹' Ioc a b)))
      ((volume : Measure ((ℝ × Torus2) × (ℝ × Torus2))).restrict
        ((Prod.fst ⁻¹' Ioc 0 (b - a)) ×ˢ (Prod.fst ⁻¹' Ioc 0 (b - a)))) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict]
  exact (measurePreserving_sub_fst_restrict_slab a b).prod
    (measurePreserving_sub_fst_restrict_slab a b)

/-- Internal (Q4, translation of `𝓕_{[s,t],1}`). The weighted curvature-gradient control of the
translated flow on `[s − a, t − a]` is that of `B` on `[s, t]`:
`intervalIntegral.integral_comp_add_left` (`r − (s − a) = (a + r) − s`). -/
theorem weightedCurvatureGradient01L1_comp_const_add (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (a s t : ℝ) :
    weightedCurvatureGradient01L1 S S.bracket (fun τ => B (a + τ)) (s - a) (t - a) =
      weightedCurvatureGradient01L1 S S.bracket B s t := by
  unfold weightedCurvatureGradient01L1
  let f (r : ℝ) := Real.sqrt (r - s) * (2 * ‖S.bracket.toContinuousBilinearMap‖ *
    (⨆ z : Torus2, ‖covariantGradient S.bracket (B r)
      (fun y => curvature S (B r) y 0 1) z‖))
  calc
    _ = ∫ r in (s - a)..(t - a), f (a + r) := by
      apply intervalIntegral.integral_congr
      intro r _
      dsimp only [f]
      rw [show r - (s - a) = (a + r) - s by ring]
    _ = ∫ r in s..t, f r := by
      rw [intervalIntegral.integral_comp_add_left,
        show a + (s - a) = s by ring, show a + (t - a) = t by ring]

end ShiftedFieldKernels

section ShiftedFieldPropagation

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem shiftedField_norm_sub_le_of_torusPartial_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Torus2 → F} (hQ : ContDiff ℝ 1 (Q ∘ torusProj))
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ z, ‖Q z‖ ≤ C)
    {N : Fin 2 → ℝ} (hN : ∀ k, 0 ≤ N k)
    (hPartial : ∀ k z, ‖torusPartial k Q z‖ ≤ N k) (x x' : Torus2) :
    ‖Q x - Q x'‖ ≤ max C (∑ k, N k) * dist x x' := by
  have hQc : Continuous Q := continuous_of_continuous_comp_torusProj hQ.continuous
  have hDc : Continuous (torusSpatialDerivative Q) := by
    apply continuous_of_continuous_comp_torusProj
    convert hQ.continuous_fderiv (by simp) using 1
    exact funext fun ξ => torusSpatialDerivative_torusProj (hQ.differentiable (by simp) ξ)
  let f : torusC1Submodule F :=
    ⟨(⟨Q, hQc⟩, ⟨torusSpatialDerivative Q, hDc⟩), fun ξ => by
      change HasFDerivAt (Q ∘ torusProj) (torusSpatialDerivative Q (torusProj ξ)) ξ
      rw [torusSpatialDerivative_torusProj (hQ.differentiable (by simp) ξ)]
      exact (hQ.differentiable (by simp) ξ).hasFDerivAt⟩
  have hSum : 0 ≤ ∑ k, N k := Finset.sum_nonneg fun k _ => hN k
  have hDf (z : Torus2) : ‖torusSpatialDerivative Q z‖ ≤ ∑ k, N k := by
    apply ContinuousLinearMap.opNorm_le_bound _ hSum
    intro ξ
    calc
      ‖torusSpatialDerivative Q z ξ‖ = ‖∑ k, ξ k • torusPartial k Q z‖ := by
        simp [torusSpatialDerivative]
      _ ≤ ∑ k, ‖ξ k • torusPartial k Q z‖ := norm_sum_le _ _
      _ ≤ _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun k _ => by
          rw [norm_smul, mul_comm (N k)]
          exact mul_le_mul (norm_le_pi_norm ξ k) (hPartial k z)
            (norm_nonneg _) (norm_nonneg _)
  have hf : ‖f‖ ≤ max C (∑ k, N k) := by
    change max ‖(⟨Q, hQc⟩ : C(Torus2, F))‖
      ‖(⟨torusSpatialDerivative Q, hDc⟩ : C(Torus2, (Fin 2 → ℝ) →L[ℝ] F))‖ ≤ _
    exact max_le_max ((ContinuousMap.norm_le _ hC₀).2 hC) ((ContinuousMap.norm_le _ hSum).2 hDf)
  have hLip := (lipschitzWith_torusC1Value f).dist_le_mul x x'
  simp only [torusC1ValueCLM_apply, coe_nnnorm] at hLip
  change dist (Q x) (Q x') ≤ ‖f‖ * dist x x' at hLip
  rw [dist_eq_norm] at hLip
  exact hLip.trans (mul_le_mul_of_nonneg_right hf dist_nonneg)

/-- Internal (L12433–12441 with `k = 0`, no jump; Lipschitz in the field point, uniformly on the
noise window). For `a < s ≤ σ < t ≤ a + 2`,
`‖q(s − a, y; t − a, x) − q(s − a, y; t − a, x')‖ ≤ D · dist x x'`. Route: the composite at
`m = (σ + t)/2` (`isCovHeatKernelCurv_shift_eq_integral_comp`); the outer kernel
`q(m − a, z; t − a, ·)` is `C¹` on the compact positive-lag slice (`hq.1`), hence Lipschitz on
`𝕋²` (mean value on the lift, `torusProj` 1-Lipschitz per coordinate); the inner kernel has
`sup_{s, y} ∫_z ‖q(s − a, y; m − a, z)‖ dz < ∞` by
`Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel` (the `Gr` factor is bounded on the
compact slab, as in `exists_norm_isCovHeatKernelCurv_shift_le`).
The proof bounds the ordinary derivative via the terminal covariant derivative and
uses `lipschitzWith_torusC1Value`, which applies the mean value theorem on near-minimizing lifts. -/
theorem exists_lipschitz_isCovHeatKernelCurv_shift_target (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q) {σ : ℝ≥0} {t : ℝ}
    (hσt : (σ : ℝ) < t) (ht : t ≤ a + 2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x x' : Torus2, ∀ s ∈ Ioc a (σ : ℝ), ∀ y,
      ‖q (s - a) y (t - a) x - q (s - a) y (t - a) x'‖ ≤ D * dist x x' := by
  classical
  by_cases! haσ : (σ : ℝ) ≤ a
  · exact ⟨0, le_rfl, fun _ _ _ hs _ => (hs.1.not_ge (hs.2.trans haσ)).elim⟩
  let A (k : Fin 2) := oneFormKernelConnection S.bracket (B t) k
  have hBt : Continuous (B t) := by
    apply continuous_of_continuous_comp_torusProj
    exact hB.1.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun ξ => ⟨⟨(haσ.trans hσt).le, ht⟩, mem_univ ξ⟩)
  have hA (k : Fin 2) : Continuous (A k) := by
    let diag : 𝔤 →L[ℝ] (Fin 2 → Fin 2 → 𝔤) := ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.pi fun j => if j = i then ContinuousLinearMap.id ℝ 𝔤 else 0
    refine (((Proofs.curvatureHeatAction S.bracket).comp diag).continuous.comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).continuous.comp hBt)).congr ?_
    intro x
    change Proofs.curvatureHeatAction S.bracket (diag (B t x k)) =
      Proofs.curvatureHeatAction S.bracket (fun i j => if j = i then B t x k else 0)
    congr 1
    funext i j
    by_cases h : j = i <;> simp [diag, h]
  have hAbd (k : Fin 2) : ∃ M : ℝ, ∀ z : Torus2, ‖A k z‖ ≤ M := by
    have hc : Continuous fun z => ‖A k z‖ := Continuous.norm (f := A k) (hA k)
    obtain ⟨M, hM⟩ := (isCompact_range hc).bddAbove
    exact ⟨M, fun z => hM (mem_range_self z)⟩
  choose M hM using hAbd
  obtain ⟨C, hC₀, hC⟩ := exists_norm_isCovHeatKernelCurv_shift_le S hB hq hσt ht
  choose L hL₀ hL using fun k => exists_norm_terminalGradientKernel_shift_le S hB hq hσt ht k
  let N (k : Fin 2) := L k + max (M k) 0 * C
  have hN (k : Fin 2) : 0 ≤ N k := by have := hL₀ k; dsimp [N]; positivity
  refine ⟨max C (∑ k, N k), le_trans hC₀.le (le_max_left _ _), ?_⟩
  intro x x' s hs y
  let Q := q (s - a) y (t - a)
  have hQ : ContDiff ℝ 1 (Q ∘ torusProj) := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    exact (hq.1.of_le (by simp)).comp_contDiff
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
      (fun _ => ⟨sub_pos.mpr hs.1, sub_lt_sub_right (hs.2.trans_lt hσt) a, by linarith⟩)
  have hPartial (k : Fin 2) (z : Torus2) : ‖torusPartial k Q z‖ ≤ N k := by
    have h := hL k z s hs y
    change ‖torusPartial k Q z +
      (oneFormKernelConnection S.bracket (B (a + (t - a))) k z).comp (Q z)‖ ≤ L k at h
    rw [show a + (t - a) = t by ring] at h
    change ‖torusPartial k Q z + (A k z).comp (Q z)‖ ≤ L k at h
    have hComp : ‖(A k z).comp (Q z)‖ ≤ max (M k) 0 * C :=
      ((A k z).opNorm_comp_le _).trans
        (mul_le_mul ((hM k z).trans (le_max_left _ _)) (hC z s hs y)
          (norm_nonneg _) (le_max_right _ _))
    let T := (A k z).comp (Q z)
    calc
      ‖torusPartial k Q z‖ = ‖(torusPartial k Q z + T) - T‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖torusPartial k Q z + T‖ + ‖T‖ := norm_sub_le (torusPartial k Q z + T) T
      _ ≤ N k := add_le_add h hComp
  exact shiftedField_norm_sub_le_of_torusPartial_le hQ hC₀.le (fun z => hC z s hs y)
    hN hPartial x x'

end ShiftedFieldPropagation

end YangMillsGlobal
