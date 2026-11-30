/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelCovariantRowBounds

import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# The regulator's zero strips and the terminal integral

The frozen mollifier has two constant regions. The derivative is zero
on both regions, including their endpoints. In the pathwise formula,
this lets us trim either zero strip without assumptions on the kernel
outside its positive-time domain.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

private theorem rhoEps_eq_div (ρ : ℝ → ℝ) (ε τ : ℝ) :
    rhoEps ρ ε τ = ρ (τ / ε ^ 2) := by
  unfold rhoEps
  rw [show (-2 : ℤ) = -(2 : ℤ) from rfl, zpow_neg, zpow_ofNat, div_eq_mul_inv, mul_comm]

private theorem contDiff_rhoEps {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (rhoEps ρ ε) :=
  hρ.1.comp (contDiff_const.mul contDiff_id)

private theorem deriv_eq_zero_of_eqOn_const {f : ℝ → ℝ} {s : Set ℝ} {x c : ℝ}
    (h : EqOn f (fun _ => c) s) (hx : x ∈ s)
    (hd : DifferentiableAt ℝ f x) (hs : UniqueDiffWithinAt ℝ s x) :
    deriv f x = 0 := by
  have hc : HasDerivWithinAt f (0 : ℝ) s x :=
    (hasDerivWithinAt_const x s c).congr_of_mem h hx
  rw [← hd.derivWithin hs]
  exact hc.derivWithin hs

/-- The rescaled derivative vanishes up to and including the end of
the regulator's lower constant region. -/
theorem deriv_rhoEps_eq_zero_of_mem_Icc {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : τ ∈ Icc (0 : ℝ) (ε ^ 2)) :
    deriv (rhoEps ρ ε) τ = 0 := by
  have hε₂ : 0 < ε ^ 2 := pow_pos hε _
  have he : EqOn (rhoEps ρ ε) (fun _ => 0) (Icc (0 : ℝ) (ε ^ 2)) := by
    intro t ht
    rw [rhoEps_eq_div]
    exact hρ.2.2.1 _ ⟨div_nonneg ht.1 hε₂.le, (div_le_one₀ hε₂).2 ht.2⟩
  exact deriv_eq_zero_of_eqOn_const he hτ
    ((contDiff_rhoEps hρ ε).differentiable (by simp) τ) (uniqueDiffOn_Icc hε₂ τ hτ)

/-- The rescaled derivative also vanishes on the upper constant region. -/
theorem deriv_rhoEps_eq_zero_of_two_sq_le {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 2 * ε ^ 2 ≤ τ) :
    deriv (rhoEps ρ ε) τ = 0 := by
  have hε₂ : 0 < ε ^ 2 := pow_pos hε _
  have he : EqOn (rhoEps ρ ε) (fun _ => 1) (Ici (2 * ε ^ 2)) := by
    intro t ht
    rw [rhoEps_eq_div]
    exact hρ.2.2.2.2.1 _ ((le_div_iff₀ hε₂).2 ht)
  exact deriv_eq_zero_of_eqOn_const he hτ
    ((contDiff_rhoEps hρ ε).differentiable (by simp) τ) (uniqueDiffOn_Ici _ τ hτ)

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private theorem pairKernel_zero (u : TestDual Y) :
    pairKernel u (fun _ => (0 : Y →L[ℝ] Y)) = 0 := by
  have hc : ContDiff ℝ (⊤ : ℕ∞)
      ((fun _ : Torus2 => (0 : Y →L[ℝ] Y)) ∘ torusProj) := contDiff_const
  simpa only [zero_smul] using pairKernel_smul_of_contDiff u (fun _ => 0) hc 0

omit [FiniteDimensional ℝ Y] in
private theorem integral_Ioc_eq_of_ae_zero_off (f : ℝ → Y) {a b c d : ℝ}
    (hsubset : Ioc c d ⊆ Ioc a b)
    (hzero : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc a b → s ∉ Ioc c d → f s = 0) :
    (∫ s in Ioc a b, f s) = ∫ s in Ioc c d, f s := by
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [hzero] with s hs
  by_cases hsmall : s ∈ Ioc c d
  · rw [indicator_of_mem hsmall, indicator_of_mem (hsubset hsmall)]
  · rw [indicator_of_notMem hsmall]
    by_cases hlarge : s ∈ Ioc a b
    · rw [indicator_of_mem hlarge, hs hlarge hsmall]
    · exact indicator_of_notMem hlarge _

private theorem pairKernel_deriv_eq_zero_on_Ioo
    (w : ℝ → TestDual Y) (J : ℝ → Torus2 → Y →L[ℝ] Y) {a b : ℝ}
    (hz : ∀ s ∈ Icc a b, ∀ y, J s y = 0) {s : ℝ} (hs : s ∈ Ioo a b) :
    pairKernel (w s) (fun y => deriv (fun t => J t y) s) = 0 := by
  have hder : (fun y => deriv (fun t => J t y) s) = fun _ => 0 := by
    funext y
    have h : EqOn (fun t => J t y) (fun _ => 0) (Ioo a b) :=
      fun t ht => hz t ⟨ht.1.le, ht.2.le⟩ y
    simpa only [deriv_const] using h.deriv isOpen_Ioo hs
  rw [hder, pairKernel_zero]

/-- A terminal region on which the operator vanishes can be removed
from the actual frozen pathwise integral. -/
theorem noisePathIntegral_eq_of_zero_upper_strip
    (w : ℝ → TestDual Y) (J : ℝ → Torus2 → Y →L[ℝ] Y) {r u b : ℝ}
    (hru : r ≤ u) (hub : u ≤ b) (hz : ∀ s ∈ Icc u b, ∀ y, J s y = 0) :
    noisePathIntegral w J r b = noisePathIntegral w J r u := by
  let D (s : ℝ) := pairKernel (w s) (fun y => deriv (fun t => J t y) s)
  have hI : (∫ s in r..b, D s) = ∫ s in r..u, D s := by
    rw [intervalIntegral.integral_of_le (hru.trans hub), intervalIntegral.integral_of_le hru]
    refine integral_Ioc_eq_of_ae_zero_off D (fun _ h => ⟨h.1, h.2.trans hub⟩) ?_
    filter_upwards [(volume : Measure ℝ).ae_ne b] with s hsb
    intro hs hsu
    have hu : u < s := lt_of_not_ge fun h => hsu ⟨hs.1, h⟩
    exact pairKernel_deriv_eq_zero_on_Ioo w J hz ⟨hu, hs.2.lt_of_ne hsb⟩
  have hb : J b = fun _ => 0 := funext (hz b ⟨hub, le_rfl⟩)
  have hu : J u = fun _ => 0 := funext (hz u ⟨le_rfl, hub⟩)
  simp only [noisePathIntegral, hb, hu, pairKernel_zero]
  rw [hI]

/-- An initial region on which the operator vanishes can likewise be
removed from the actual frozen pathwise integral. -/
theorem noisePathIntegral_eq_of_zero_lower_strip
    (w : ℝ → TestDual Y) (J : ℝ → Torus2 → Y →L[ℝ] Y) {r l b : ℝ}
    (hrl : r ≤ l) (hlb : l ≤ b) (hz : ∀ s ∈ Icc r l, ∀ y, J s y = 0) :
    noisePathIntegral w J r b = noisePathIntegral w J l b := by
  let D (s : ℝ) := pairKernel (w s) (fun y => deriv (fun t => J t y) s)
  have hI : (∫ s in r..b, D s) = ∫ s in l..b, D s := by
    rw [intervalIntegral.integral_of_le (hrl.trans hlb), intervalIntegral.integral_of_le hlb]
    refine integral_Ioc_eq_of_ae_zero_off D (fun _ h => ⟨hrl.trans_lt h.1, h.2⟩) ?_
    filter_upwards [(volume : Measure ℝ).ae_ne l] with s hsl
    intro hs hnot
    have hl : s ≤ l := le_of_not_gt fun hh => hnot ⟨hh, hs.2⟩
    exact pairKernel_deriv_eq_zero_on_Ioo w J hz ⟨hs.1, hl.lt_of_ne hsl⟩
  have hr : J r = fun _ => 0 := funext (hz r ⟨le_rfl, hrl⟩)
  have hl : J l = fun _ => 0 := funext (hz l ⟨hrl, le_rfl⟩)
  simp only [noisePathIntegral, hr, hl, pairKernel_zero]
  rw [hI]

/-- The last strip of length at most `ε²` is exactly zero in the
regularized frozen integral, including its endpoint pairings. -/
theorem noisePathIntegral_regularizedCovariantHeatKernel_eq_of_upper
    (w : ℝ → TestDual Y) (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε r u b : ℝ} (hε : 0 < ε)
    (x : Torus2) (hru : r ≤ u) (hub : u ≤ b) (hgap : b - u ≤ ε ^ 2) :
    noisePathIntegral w (regularizedCovariantHeatKernel K ρ ε b x) r b =
      noisePathIntegral w (regularizedCovariantHeatKernel K ρ ε b x) r u := by
  apply noisePathIntegral_eq_of_zero_upper_strip w _ hru hub
  intro s hs y
  rw [regularizedCovariantHeatKernel,
    deriv_rhoEps_eq_zero_of_mem_Icc hρ hε ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩,
    zero_smul]

/-- Source times at lag at least `2 ε²` can be removed from the
regularized frozen integral. -/
theorem noisePathIntegral_regularizedCovariantHeatKernel_eq_of_lower
    (w : ℝ → TestDual Y) (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε r l b : ℝ} (hε : 0 < ε)
    (x : Torus2) (hrl : r ≤ l) (hlb : l ≤ b) (hgap : 2 * ε ^ 2 ≤ b - l) :
    noisePathIntegral w (regularizedCovariantHeatKernel K ρ ε b x) r b =
      noisePathIntegral w (regularizedCovariantHeatKernel K ρ ε b x) l b := by
  apply noisePathIntegral_eq_of_zero_lower_strip w _ hrl hlb
  intro s hs y
  rw [regularizedCovariantHeatKernel,
    deriv_rhoEps_eq_zero_of_two_sq_le hρ hε (hgap.trans (by linarith [hs.2])), zero_smul]

/-- The actual deterministic matrix row vanishes near source time zero
when the terminal lag lies beyond the upper constant region. -/
theorem cylindricalKernelRow_regularizedCovariantHeatKernel_eq_zero_of_two_sq_le
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε b : ℝ} (hε : 0 < ε)
    (x : Torus2) (j : Fin (Module.finrank ℝ Y)) (z : ℝ × Torus2)
    (hgap : 2 * ε ^ 2 ≤ b - z.1) :
    cylindricalKernelRow (regularizedCovariantHeatKernel K ρ ε b x) j z = 0 := by
  rw [cylindricalKernelRow_regularizedCovariantHeatKernel,
    deriv_rhoEps_eq_zero_of_two_sq_le hρ hε hgap, zero_smul]

/-- At sufficiently late terminal times the frozen initial-face limit
is stationary once the lower cutoff is inside the regulator's zero strip. -/
theorem tendsto_noisePathIntegral_regularizedCovariantHeatKernel_at_zero
    (w : ℝ → TestDual Y) (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε l b : ℝ} (hε : 0 < ε)
    (x : Torus2) (hl : 0 < l) (hlb : l ≤ b) (hgap : 2 * ε ^ 2 ≤ b - l) :
    Tendsto (fun r => noisePathIntegral w (regularizedCovariantHeatKernel K ρ ε b x) r b)
      (𝓝[>] (0 : ℝ)) (𝓝 (noisePathIntegral w (regularizedCovariantHeatKernel K ρ ε b x) l b)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hl)] with r hr
  exact (noisePathIntegral_regularizedCovariantHeatKernel_eq_of_lower w K hρ hε x
    hr.le hlb hgap).symm


/-- If the whole integration interval lies in the regulator's terminal
zero strip, the regularized frozen integral is zero. -/
theorem noisePathIntegral_regularizedCovariantHeatKernel_eq_zero_of_short
    (w : ℝ → TestDual Y) (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε r b : ℝ} (hε : 0 < ε)
    (x : Torus2) (hrb : r ≤ b) (hgap : b - r ≤ ε ^ 2) :
    noisePathIntegral w (regularizedCovariantHeatKernel K ρ ε b x) r b = 0 := by
  rw [noisePathIntegral_regularizedCovariantHeatKernel_eq_of_upper
    w K hρ hε x le_rfl hrb hgap]
  simp only [noisePathIntegral, sub_self, intervalIntegral.integral_same]

/-- The full initial row equals its restriction to a positive-gap,
positive-source-time window when both omitted strips are in the
regulator's constant regions. This is a pointwise identity. -/
theorem cylindricalKernelRowOn_regularizedCovariantHeatKernel_eq_positive_window
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε r u b : ℝ} (hε : 0 < ε)
    (x : Torus2) (j : Fin (Module.finrank ℝ Y)) (hr : 0 ≤ r) (hub : u ≤ b)
    (hleft : 2 * ε ^ 2 ≤ b - r) (hright : b - u ≤ ε ^ 2) :
    cylindricalKernelRowOn (regularizedCovariantHeatKernel K ρ ε b x) j 0 b =
      cylindricalKernelRowOn (regularizedCovariantHeatKernel K ρ ε b x) j r u := by
  let A : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) b
  let B : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc r u
  let R := cylindricalKernelRow (regularizedCovariantHeatKernel K ρ ε b x) j
  funext z
  change A.indicator R z = B.indicator R z
  by_cases hz : z ∈ B
  · have ha : z ∈ A := ⟨hr.trans_lt hz.1, hz.2.trans hub⟩
    rw [indicator_of_mem ha, indicator_of_mem hz]
  · rw [indicator_of_notMem hz]
    by_cases ha : z ∈ A
    · rw [indicator_of_mem ha]
      by_cases hz₀ : z.1 ≤ r
      · exact cylindricalKernelRow_regularizedCovariantHeatKernel_eq_zero_of_two_sq_le
          K hρ hε x j z (hleft.trans (by linarith))
      · have hu : u < z.1 := lt_of_not_ge fun h => hz ⟨lt_of_not_ge hz₀, h⟩
        dsimp only [R]
        rw [cylindricalKernelRow_regularizedCovariantHeatKernel,
          deriv_rhoEps_eq_zero_of_mem_Icc hρ hε ⟨sub_nonneg.2 ha.2, by linarith⟩, zero_smul]
    · exact indicator_of_notMem ha _

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {W : Ω → ℝ → TestDual Y} [IsProbabilityMeasure P]

/-- With positive lower cutoff fixed, the actual regularized frozen
integral up to its full terminal time has a jointly measurable continuous
version. Its supremum increments retain the box moment estimate. -/
theorem IsCylindricalWiener.exists_continuous_unitBox_regularizedFundamentalNoise_terminal
    [MeasurableSpace Y] [BorelSpace Y] (hW : IsCylindricalWiener 𝓕 P W) (d : ℕ)
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T r₀ : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    (hr₀ : 0 < r₀) (hrT : r₀ ≤ T)
    (b : (Fin d → unitInterval) → Icc r₀ T) (x : (Fin d → unitInterval) → Fin 2 → ℝ)
    (hcell : ∀ a j, x a j ∈ Icc 0 (2 * Real.pi))
    (A B : ℝ≥0) (hb : LipschitzWith A b) (hx : LipschitzWith B x)
    {p₀ : ℝ} (hp₀ : 2 ≤ p₀) (hpdim : (d : ℝ) / p₀ < 1 / 2) :
    ∃ V : (Fin d → unitInterval) × Ω → Y, Measurable V ∧
      (∀ ω, Continuous (fun a => V (a, ω))) ∧
      (∀ a, (fun ω => V (a, ω)) =ᵐ[P] fun ω =>
        noisePathIntegral (W ω) (regularizedCovariantHeatKernel K ρ ε (b a) (torusProj (x a)))
          r₀ (b a)) ∧
      ∀ a, ∃ C : ℝ≥0, ∀ p : ℝ, p₀ ≤ p →
        eLpNorm (fun ω => ⨆ a', ‖V (a', ω) - V (a, ω)‖ₑ) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Real.sqrt (p + 2) * (C : ℝ)) := by
  let X := Fin d → unitInterval
  let δ := ε ^ 2 / 2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ₂ : δ ≤ ε ^ 2 := by dsimp only [δ]; linarith [sq_nonneg ε]
  by_cases hT : r₀ + δ ≤ T
  · let b' (a : X) : Icc r₀ T :=
      ⟨max (r₀ + δ) (b a : ℝ),
        (le_add_of_nonneg_right hδ.le).trans (le_max_left _ _), max_le hT (b a).2.2⟩
    let u (a : X) : Icc r₀ T :=
      ⟨(b' a : ℝ) - δ, (le_sub_iff_add_le).2 (le_max_left _ _),
        (sub_le_self _ hδ.le).trans (b' a).2.2⟩
    have hbReal : LipschitzWith A (fun a => (b a : ℝ)) :=
      LipschitzWith.of_dist_le_mul fun a a' => by
        simpa only [Subtype.dist_eq] using hb.dist_le_mul a a'
    have hConst : LipschitzWith A (fun _ : X => r₀ + δ) :=
      (LipschitzWith.const _).weaken zero_le
    have hMax : LipschitzWith A (fun a => max (r₀ + δ) (b a : ℝ)) := by
      simpa only [max_self] using hConst.max hbReal
    have hb' : LipschitzWith A b' := LipschitzWith.of_dist_le_mul fun a a' => by
      simpa only [b', Subtype.dist_eq] using hMax.dist_le_mul a a'
    have hu : LipschitzWith A u := LipschitzWith.of_dist_le_mul fun a a' => by
      rw [Subtype.dist_eq]
      change dist ((b' a : ℝ) - δ) ((b' a' : ℝ) - δ) ≤ _
      rw [dist_sub_right]
      exact hMax.dist_le_mul a a'
    have hgap (a : X) : (u a : ℝ) + δ ≤ b' a := by
      change (b' a : ℝ) - δ + δ ≤ b' a
      linarith
    obtain ⟨V, hV, hc, he, hm⟩ :=
      hW.exists_continuous_unitBox_regularizedFundamentalNoise d hK hρ ε hr₀ hrT hδ
        u b' x hgap hcell A A B hu hb' hx hp₀ hpdim
    refine ⟨V, hV, hc, fun a => (he a).trans ?_, hm⟩
    filter_upwards with ω
    by_cases ha : r₀ + δ ≤ (b a : ℝ)
    · have hba : (b' a : ℝ) = b a := max_eq_right ha
      have hs : (u a : ℝ) ≤ b' a := (sub_le_self _ hδ.le)
      have hd : (b' a : ℝ) - u a ≤ ε ^ 2 := by
        change (b' a : ℝ) - ((b' a : ℝ) - δ) ≤ _
        linarith
      have h := noisePathIntegral_regularizedCovariantHeatKernel_eq_of_upper
        (W ω) K hρ hε (torusProj (x a)) (u a).2.1 hs hd
      simpa only [hba] using h.symm
    · have ha' := (le_of_not_ge ha)
      have hux : (u a : ℝ) = r₀ := by
        change max (r₀ + δ) (b a : ℝ) - δ = r₀
        rw [max_eq_left ha']
        ring
      rw [hux]
      simp only [noisePathIntegral, sub_self, intervalIntegral.integral_same]
      have hShort : (b a : ℝ) - r₀ ≤ ε ^ 2 := by linarith
      exact (noisePathIntegral_regularizedCovariantHeatKernel_eq_zero_of_short
        (W ω) K hρ hε (torusProj (x a)) (b a).2.1 hShort).symm
  · refine ⟨fun _ => 0, measurable_const, fun _ => continuous_const, ?_, ?_⟩
    · intro a
      filter_upwards with ω
      have hShort : (b a : ℝ) - r₀ ≤ ε ^ 2 := by
        linarith [(b a).2.2, lt_of_not_ge hT]
      exact (noisePathIntegral_regularizedCovariantHeatKernel_eq_zero_of_short
        (W ω) K hρ hε (torusProj (x a)) (b a).2.1 hShort).symm
    · intro a
      refine ⟨0, fun p hp => ?_⟩
      simp


/-- At a terminal time greater than `2 ε²`, the full initial rows
are square-integrable and belong to the closed step domain. The frozen
initial-face integral agrees with their vector cylindrical integral. -/
theorem IsCylindricalWiener.exists_ae_regularizedInitial_eq_cylindricalVectorIntegral
    (hW : IsCylindricalWiener 𝓕 P W)
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T b : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    (hLate : 2 * ε ^ 2 < b) (hbT : b ≤ T) (x : Fin 2 → ℝ) :
    let J := regularizedCovariantHeatKernel K ρ ε b (torusProj x)
    ∃ F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ j, (F j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn J j 0 b) ∧
      ((fun ω => noisePathIntegral (W ω) J 0 b) =ᵐ[P] hW.cylindricalVectorIntegral F) ∧
      ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) J r b) (𝓝[>] (0 : ℝ))
        (𝓝 (hW.cylindricalVectorIntegral F ω)) := by
  let J := regularizedCovariantHeatKernel K ρ ε b (torusProj x)
  have hb : 0 < b := (by positivity : 0 ≤ 2 * ε ^ 2).trans_lt hLate
  let r := (b - 2 * ε ^ 2) / 2
  let u := b - ε ^ 2 / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  have hru : r ≤ u := by dsimp only [r, u]; linarith [sq_nonneg ε]
  have hub : u < b := by
    dsimp only [u]
    linarith [pow_pos hε 2]
  have hleft : 2 * ε ^ 2 ≤ b - r := by dsimp only [r]; linarith
  have hright : b - u ≤ ε ^ 2 := by dsimp only [u]; linarith [sq_nonneg ε]
  let rr : ℝ≥0 := ⟨r, hr.le⟩
  let uu : ℝ≥0 := ⟨u, hr.le.trans hru⟩
  have hI : Icc (rr : ℝ) (uu : ℝ) ⊆ Ioo (0 : ℝ) b :=
    fun _ hz => ⟨hr.trans_le hz.1, hz.2.trans_lt hub⟩
  obtain ⟨F, hF, he⟩ := hW.exists_ae_noisePathIntegral_eq_cylindricalVectorIntegral
    (K := J) (r := rr) (t := uu) isOpen_Ioo (NNReal.coe_le_coe.1 hru) hI
    (contDiffOn_regularizedCovariantHeatKernel_source hK hρ ε hbT x)
  have hpath : (fun ω => noisePathIntegral (W ω) J 0 b) =ᵐ[P] hW.cylindricalVectorIntegral F := by
    apply EventuallyEq.trans _ he
    filter_upwards with ω
    exact (noisePathIntegral_regularizedCovariantHeatKernel_eq_of_lower
      (W ω) K hρ hε (torusProj x) hr.le (hru.trans hub.le) hleft).trans
      (noisePathIntegral_regularizedCovariantHeatKernel_eq_of_upper
        (W ω) K hρ hε (torusProj x) hru hub.le hright)
  refine ⟨F, fun j => ?_, hpath, ?_⟩
  · rw [cylindricalKernelRowOn_regularizedCovariantHeatKernel_eq_positive_window
      K hρ hε (torusProj x) j hr.le hub.le hleft hright]
    exact hF j
  · filter_upwards [hpath] with ω hω
    have hlim := tendsto_noisePathIntegral_regularizedCovariantHeatKernel_at_zero
      (W ω) K hρ hε (torusProj x) hr (hru.trans hub.le) hleft
    have h := noisePathIntegral_regularizedCovariantHeatKernel_eq_of_lower
      (W ω) K hρ hε (torusProj x) hr.le (hru.trans hub.le) hleft
    rw [← h, hω] at hlim
    exact hlim


/-- On a box uniformly inside the late terminal region, one continuous
version gives the initial-face noise at each fixed parameter, with the
full lower-cutoff limit and the same supremum increment estimate. -/
theorem IsCylindricalWiener.exists_continuous_unitBox_regularizedFundamentalNoise_initial
    [MeasurableSpace Y] [BorelSpace Y] (hW : IsCylindricalWiener 𝓕 P W) (d : ℕ)
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T r₀ : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    (hr₀ : 0 < r₀) (hrT : r₀ ≤ T)
    (b : (Fin d → unitInterval) → Icc r₀ T) (x : (Fin d → unitInterval) → Fin 2 → ℝ)
    (hLate : ∀ a, 2 * ε ^ 2 ≤ (b a : ℝ) - r₀)
    (hcell : ∀ a j, x a j ∈ Icc 0 (2 * Real.pi))
    (A B : ℝ≥0) (hb : LipschitzWith A b) (hx : LipschitzWith B x)
    {p₀ : ℝ} (hp₀ : 2 ≤ p₀) (hpdim : (d : ℝ) / p₀ < 1 / 2) :
    let J (a : Fin d → unitInterval) :=
      regularizedCovariantHeatKernel K ρ ε (b a) (torusProj (x a))
    ∃ V : (Fin d → unitInterval) × Ω → Y, Measurable V ∧
      (∀ ω, Continuous (fun a => V (a, ω))) ∧
      (∀ a, ∀ᵐ ω ∂P, noisePathIntegral (W ω) (J a) 0 (b a) = V (a, ω) ∧
        Tendsto (fun r => noisePathIntegral (W ω) (J a) r (b a))
          (𝓝[>] (0 : ℝ)) (𝓝 (V (a, ω)))) ∧
      ∀ a, ∃ C : ℝ≥0, ∀ p : ℝ, p₀ ≤ p →
        eLpNorm (fun ω => ⨆ a', ‖V (a', ω) - V (a, ω)‖ₑ) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Real.sqrt (p + 2) * (C : ℝ)) := by
  obtain ⟨V, hV, hc, he, hm⟩ :=
    hW.exists_continuous_unitBox_regularizedFundamentalNoise_terminal d hK hρ hε hr₀ hrT
      b x hcell A B hb hx hp₀ hpdim
  refine ⟨V, hV, hc, fun a => ?_, hm⟩
  filter_upwards [he a] with ω hω
  have hEq := noisePathIntegral_regularizedCovariantHeatKernel_eq_of_lower
    (W ω) K hρ hε (torusProj (x a)) hr₀.le (b a).2.1 (hLate a)
  refine ⟨hEq.trans hω.symm, ?_⟩
  rw [hω]
  exact tendsto_noisePathIntegral_regularizedCovariantHeatKernel_at_zero
    (W ω) K hρ hε (torusProj (x a)) hr₀ (b a).2.1 (hLate a)


end YangMillsGlobal
