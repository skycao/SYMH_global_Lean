/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import YangMillsGlobal.Stochastic.CylindricalKernelParametricPower
import YangMillsGlobal.Stochastic.CylindricalKernelLowerCutoffFrom
import YangMillsGlobal.Stochastic.CylindricalKernelContinuousModification
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.Positivity

/-!
# Parametric Wiener integrals on a proper slab

The deterministic row estimates shift the origin used in the power envelope.
The cylindrical integrals continue to use the original Wiener process.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Translating both deterministic rows leaves their distance unchanged,
so the two moving-window estimate applies to a power envelope measured
from the actual starting time of the slab. -/
theorem edist_cylindricalKernelRows_varyingWindows_le_shiftedPower
    (K J : ℝ → Torus2 → Y →L[ℝ] Y) (j : Fin (Module.finrank ℝ Y))
    {o a b c d γ : ℝ} (ha : o ≤ a) (hc : o ≤ c) (hab : a ≤ b) (hcd : c ≤ d)
    (hγ₀ : 0 ≤ γ) (hγ : γ < 1 / 2) (B D : ℝ≥0)
    (f g : Lp Y 2 (volume : Measure (ℝ × Torus2)))
    (hf : f =ᵐ[volume] cylindricalKernelRowOn K j a b)
    (hg : g =ᵐ[volume] cylindricalKernelRowOn J j c d)
    (hK : ∀ s ∈ Ioc a b, ∀ y, ‖K s y‖ ≤ (B : ℝ) * (s - o) ^ (-γ))
    (hJ : ∀ s ∈ Ioc c d, ∀ y, ‖J s y‖ ≤ (B : ℝ) * (s - o) ^ (-γ))
    (hD : ∀ s ∈ Ioc (max a c) (min b d), ∀ y, ‖K s y - J s y‖ ≤ (D : ℝ) * (s - o) ^ (-γ)) :
    let v := ((volume : Measure Torus2) univ / ENNReal.ofReal (1 - 2 * γ)) ^ (1 / 2 : ℝ)
    edist f g ≤
      (D : ℝ≥0∞) * v * ENNReal.ofReal (min b d - max a c) ^ (1 / 2 - γ : ℝ) +
        (B : ℝ≥0∞) * v *
          (ENNReal.ofReal |a - c| ^ (1 / 2 - γ : ℝ) +
            ENNReal.ofReal |b - d| ^ (1 / 2 - γ : ℝ)) := by
  intro v
  let μ := (volume : Measure (ℝ × Torus2))
  let σ : ℝ × Torus2 → ℝ × Torus2 := Prod.map (· + o) id
  have hσ : MeasurePreserving σ μ μ := by
    change MeasurePreserving σ (volume : Measure (ℝ × Torus2)) volume
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_add_right (volume : Measure ℝ) o).prod (MeasurePreserving.id _)
  let tr : Lp Y 2 μ →+ Lp Y 2 μ := Lp.compMeasurePreserving σ hσ
  have htr : Isometry tr := Lp.isometry_compMeasurePreserving hσ
  let shift (A : ℝ → Torus2 → Y →L[ℝ] Y) (s : ℝ) := A (s + o)
  have hrow (A : ℝ → Torus2 → Y →L[ℝ] Y) (s t : ℝ) :
      cylindricalKernelRowOn (shift A) j (s - o) (t - o) = cylindricalKernelRowOn A j s t ∘ σ := by
    funext z
    have hmem : z ∈ (Prod.fst ⁻¹' Ioc (s - o) (t - o) : Set (ℝ × Torus2)) ↔
        σ z ∈ (Prod.fst ⁻¹' Ioc s t : Set (ℝ × Torus2)) := by
      change (s - o < z.1 ∧ z.1 ≤ t - o) ↔ (s < z.1 + o ∧ z.1 + o ≤ t)
      rw [sub_lt_iff_lt_add, le_sub_iff_add_le]
    change (Prod.fst ⁻¹' Ioc (s - o) (t - o)).indicator (cylindricalKernelRow (shift A) j) z =
      (Prod.fst ⁻¹' Ioc s t).indicator (cylindricalKernelRow A j) (σ z)
    by_cases hz : z ∈ (Prod.fst ⁻¹' Ioc (s - o) (t - o) : Set (ℝ × Torus2))
    · rw [indicator_of_mem hz, indicator_of_mem (hmem.1 hz)]
      rfl
    · rw [indicator_of_notMem hz, indicator_of_notMem fun h => hz (hmem.2 h)]
  have hRep (A : ℝ → Torus2 → Y →L[ℝ] Y) (s t : ℝ) (F : Lp Y 2 μ)
      (hF : F =ᵐ[μ] cylindricalKernelRowOn A j s t) :
      tr F =ᵐ[μ] cylindricalKernelRowOn (shift A) j (s - o) (t - o) := by
    rw [hrow]
    exact (Lp.coeFn_compMeasurePreserving F hσ).trans (hσ.quasiMeasurePreserving.ae_eq_comp hF)
  have hBound (A : ℝ → Torus2 → Y →L[ℝ] Y) (x y : ℝ) (C : ℝ≥0)
      (hA : ∀ s ∈ Ioc x y, ∀ z, ‖A s z‖ ≤ (C : ℝ) * (s - o) ^ (-γ)) :
      ∀ s ∈ Ioc (x - o) (y - o), ∀ z, ‖shift A s z‖ ≤ (C : ℝ) * s ^ (-γ) := by
    intro s hs z
    have hs' : s + o ∈ Ioc x y := ⟨sub_lt_iff_lt_add.1 hs.1, le_sub_iff_add_le.1 hs.2⟩
    simpa only [shift, add_sub_cancel_right] using hA (s + o) hs' z
  have hD' : ∀ s ∈ Ioc (max (a - o) (c - o)) (min (b - o) (d - o)), ∀ z,
      ‖shift K s z - shift J s z‖ ≤ (D : ℝ) * s ^ (-γ) := by
    rw [max_sub_sub_right, min_sub_sub_right]
    exact hBound (fun s z => K s z - J s z) (max a c) (min b d) D hD
  have h := edist_cylindricalKernelRows_varyingWindows_le_power (shift K) (shift J) j
    (sub_nonneg.2 ha) (sub_nonneg.2 hc) (sub_le_sub_right hab _) (sub_le_sub_right hcd _)
    hγ₀ hγ B D (tr f) (tr g) (hRep K a b f hf) (hRep J c d g hg)
    (hBound K a b B hK) (hBound J c d B hJ) hD'
  simpa only [htr.edist_eq, max_sub_sub_right, min_sub_sub_right,
    sub_sub_sub_cancel_right, v] using h

/-- A fixed start and Lipschitz terminal endpoints give Hölder continuity
of the closed deterministic rows when the kernel differences have the same
shifted power envelope. -/
theorem exists_holderWith_cylindricalKernelRows_fixedStart_of_shiftedPower
    {X : Type*} [PseudoMetricSpace X] {a T : ℝ}
    (u : X → Icc a T) (K : X → ℝ → Torus2 → Y →L[ℝ] Y)
    (F : X → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (A B D R : ℝ≥0) (hu : LipschitzWith A u)
    (hR : ∀ x y : X, edist x y ≤ (R : ℝ≥0∞)) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ < 1 / 2)
    (hF : ∀ x j, (F x j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (K x) j a (u x))
    (hK : ∀ x, ∀ s ∈ Ioc a (u x : ℝ), ∀ z, ‖K x s z‖ ≤ (B : ℝ) * (s - a) ^ (-γ))
    (hD : ∀ x y, ∀ s ∈ Ioc a (min (u x : ℝ) (u y : ℝ)),
      ∀ z, ‖K x s z - K y s z‖ ≤ (D : ℝ) * dist x y * (s - a) ^ (-γ)) :
    ∃ C : ℝ≥0, ∀ j, HolderWith C ((1 / 2 - γ : ℝ).toNNReal) (fun x => F x j) := by
  let α := 1 / 2 - γ
  let ν := (volume : Measure Torus2) univ
  let v := (ν / ENNReal.ofReal (1 - 2 * γ)) ^ (1 / 2 : ℝ)
  let c := (D : ℝ≥0∞) * v * ENNReal.ofReal (T - a) ^ α * (R : ℝ≥0∞) ^ (1 - α) +
    (B : ℝ≥0∞) * v * (A : ℝ≥0∞) ^ α
  have hα : 0 < α := sub_pos.mpr hγ
  have hα' : 0 ≤ 1 - α := by dsimp [α]; linarith only [hγ₀]
  have hν : ν ≠ ∞ := measure_ne_top _ _
  have hden : ENNReal.ofReal (1 - 2 * γ) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hv : v ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (ENNReal.div_ne_top hν hden)).ne
  have hc : c ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hv)
        (ENNReal.rpow_lt_top_of_nonneg hα.le ENNReal.ofReal_ne_top).ne)
      (ENNReal.rpow_lt_top_of_nonneg hα' ENNReal.coe_ne_top).ne,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hv)
        (ENNReal.rpow_lt_top_of_nonneg hα.le ENNReal.coe_ne_top).ne⟩
  refine ⟨c.toNNReal, fun j x y => ?_⟩
  rw [ENNReal.coe_toNNReal hc, Real.coe_toNNReal _ hα.le]
  have hd : edist x y ≤ edist x y ^ α * (R : ℝ≥0∞) ^ (1 - α) := by
    calc
      edist x y = edist x y ^ α * edist x y ^ (1 - α) := by
        rw [← ENNReal.rpow_add_of_nonneg α (1 - α) hα.le hα',
          show α + (1 - α) = 1 by ring, ENNReal.rpow_one]
      _ ≤ _ := mul_le_mul_right (ENNReal.rpow_le_rpow (hR x y) hα') _
  have hO : ENNReal.ofReal (min (u x : ℝ) (u y : ℝ) - a) ^ α ≤
      ENNReal.ofReal (T - a) ^ α :=
    ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (sub_le_sub_right ((min_le_left (u x : ℝ) (u y : ℝ)).trans (u x).2.2) a)) hα.le
  have hu' := hu x y
  rw [edist_dist (u x) (u y), Subtype.dist_eq, Real.dist_eq] at hu'
  have hStrip : ENNReal.ofReal |(u x : ℝ) - (u y : ℝ)| ^ α ≤
      (A : ℝ≥0∞) ^ α * edist x y ^ α :=
    (ENNReal.rpow_le_rpow hu' hα.le).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hα.le)
  have hStep := edist_cylindricalKernelRows_varyingWindows_le_shiftedPower
    (K x) (K y) j (o := a) le_rfl le_rfl (u x).2.1 (u y).2.1 hγ₀ hγ B (D * nndist x y)
    (F x j : Lp Y 2 (volume : Measure (ℝ × Torus2))) (F y j) (hF x j) (hF y j)
    (hK x) (hK y) (by simpa only [max_self, NNReal.coe_mul, coe_nndist] using hD x y)
  calc
    edist (F x j) (F y j) ≤
        ((D : ℝ≥0∞) * edist x y) * v * ENNReal.ofReal (min (u x : ℝ) (u y : ℝ) - a) ^ α +
        (B : ℝ≥0∞) * v * ENNReal.ofReal |(u x : ℝ) - (u y : ℝ)| ^ α := by
      change edist (F x j : Lp Y 2 (volume : Measure (ℝ × Torus2)))
        (F y j : Lp Y 2 (volume : Measure (ℝ × Torus2))) ≤ _
      rw [edist_nndist x y, ← ENNReal.coe_mul]
      simpa only [max_self, sub_self, abs_zero, ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_pos hα, zero_add, v, ν, α] using hStep
    _ ≤ ((D : ℝ≥0∞) * (edist x y ^ α * (R : ℝ≥0∞) ^ (1 - α))) * v *
          ENNReal.ofReal (T - a) ^ α +
        (B : ℝ≥0∞) * v * ((A : ℝ≥0∞) ^ α * edist x y ^ α) :=
      add_le_add (mul_le_mul' (mul_le_mul_left (mul_le_mul_right hd _) _) hO)
        (mul_le_mul_right hStrip _)
    _ = _ := by
      dsimp only [c]
      rw [add_mul]
      congr 1 <;> ac_rfl

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {W : Ω → ℝ → TestDual Y} [IsProbabilityMeasure P]

private theorem IsCylindricalWiener.exists_powerWindowRowsFrom
    [MeasurableSpace Y] [BorelSpace Y] (hW : IsCylindricalWiener 𝓕 P W)
    (K : ℝ → Torus2 → Y →L[ℝ] Y) {a : ℝ} {b : ℝ≥0} (ha : 0 ≤ a) (hab : a ≤ (b : ℝ))
    (hSmooth : a < (b : ℝ) → KernelSmoothOnTailsFrom K a b)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ < 1 / 2) (B : ℝ≥0)
    (hB : ∀ s ∈ Ioc a (b : ℝ), ∀ z, ‖K s z‖ ≤ (B : ℝ) * (s - a) ^ (-γ)) :
    ∃ F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ j, (F j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn K j a b) ∧
      (a < (b : ℝ) → ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) K r b)
        (𝓝[>] a) (𝓝 (hW.cylindricalVectorIntegral F ω))) ∧
      ((b : ℝ) = a → hW.cylindricalVectorIntegral F =ᵐ[P] 0) := by
  rcases hab.eq_or_lt with habEq | habLt
  · have heq : (b : ℝ) = a := habEq.symm
    refine ⟨fun _ => 0, fun j => ?_, fun h => (h.ne habEq).elim, fun _ => ?_⟩
    · simpa only [Submodule.coe_zero, cylindricalKernelRowOn, heq, Ioc_self,
        preimage_empty, indicator_empty, Pi.zero_def] using (Lp.coeFn_zero (E := Y) (p := 2)
          (μ := (volume : Measure (ℝ × Torus2))))
    · filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω hω
      simp only [IsCylindricalWiener.cylindricalVectorIntegral, map_zero, hω, Pi.zero_apply,
        zero_smul, Finset.sum_const_zero]
  · let hF (j : Fin (Module.finrank ℝ Y)) :=
      memLp_cylindricalKernelRowFrom_of_power ha habLt (hSmooth habLt) j hγ₀ hγ B hB
    let F (j : Fin (Module.finrank ℝ Y)) :=
      cylindricalKernelInputFrom ha habLt (hSmooth habLt) (hF j)
    refine ⟨F, fun j => (hF j).coeFn_toLp, fun _ => ?_, fun h => (habLt.ne h.symm).elim⟩
    obtain ⟨_, _, _, _, _, hLimit⟩ :=
      hW.exists_continuous_lowerCutoffFrom_noisePathIntegral_of_power
        ha habLt (hSmooth habLt) hγ₀ hγ B hB
    exact hLimit.mono fun _ hω => hω.2

/-- A continuous version in the terminal parameter on a proper slab.
For each fixed parameter, its value is the right cutoff limit of the
pathwise integral on the same Wiener space. -/
theorem IsCylindricalWiener.exists_continuous_varyingTerminal_noisePathIntegralFrom_of_power
    [MeasurableSpace Y] [BorelSpace Y] (hW : IsCylindricalWiener 𝓕 P W)
    {p q : ℝ} (hpq : p ≤ q) {a : ℝ} (ha : 0 ≤ a) {T : ℝ≥0}
    (u : Icc p q → Icc a (T : ℝ)) (K : Icc p q → ℝ → Torus2 → Y →L[ℝ] Y)
    (A B D : ℝ≥0) (hu : LipschitzWith A u)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ < 1 / 2)
    (hSmooth : ∀ x, a < (u x : ℝ) →
      KernelSmoothOnTailsFrom (K x) a ⟨u x, ha.trans (u x).2.1⟩)
    (hB : ∀ x, ∀ s ∈ Ioc a (u x : ℝ), ∀ z, ‖K x s z‖ ≤ (B : ℝ) * (s - a) ^ (-γ))
    (hD : ∀ x y, ∀ s ∈ Ioc a (min (u x : ℝ) (u y : ℝ)),
      ∀ z, ‖K x s z - K y s z‖ ≤ (D : ℝ) * dist x y * (s - a) ^ (-γ)) :
    ∃ V : Icc p q × Ω → Y, Measurable V ∧
      (∀ ω, Continuous (fun x => V (x, ω))) ∧
      (∀ x, a < (u x : ℝ) →
        ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) (K x) r (u x))
          (𝓝[>] a) (𝓝 (V (x, ω)))) ∧
      (∀ x, (u x : ℝ) = a → (fun ω => V (x, ω)) =ᵐ[P] 0) := by
  let b (x : Icc p q) : ℝ≥0 := ⟨u x, ha.trans (u x).2.1⟩
  have hRows (x : Icc p q) :=
    hW.exists_powerWindowRowsFrom (K x) (b := b x) ha (u x).2.1
      (hSmooth x) hγ₀ hγ B (hB x)
  choose F hF hLimit hZero using hRows
  have hR (x y : Icc p q) : edist x y ≤ ((q - p).toNNReal : ℝ≥0∞) := by
    rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal
      (abs_le.2 ⟨by linarith only [x.2.1, y.2.2], by linarith only [x.2.2, y.2.1]⟩)
  obtain ⟨C, hC⟩ := exists_holderWith_cylindricalKernelRows_fixedStart_of_shiftedPower
    u K F A B D (q - p).toNNReal hu hR hγ₀ hγ hF hB hD
  let α := (1 / 2 - γ : ℝ).toNNReal
  have hα : 0 < α := Real.toNNReal_pos.2 (sub_pos.mpr hγ)
  obtain ⟨V, hV, hCont, hVeq⟩ := hW.exists_continuous_modification_cylindricalVectorIntegral
    hpq F (fun _ => C) (fun _ => α) (fun _ => hα) hC
  refine ⟨V, hV, hCont, ?_, ?_⟩
  · intro x hx
    filter_upwards [hLimit x hx, hVeq x] with ω hω heq
    exact (congrArg (fun z : Y => Tendsto (fun r => noisePathIntegral (W ω) (K x) r (u x))
      (𝓝[>] a) (𝓝 z)) heq).mpr hω
  · intro x hx
    exact (hVeq x).trans (hZero x hx)

/-- Per-row Hölder bounds give the Euclidean row-distance bound used by the
box Kolmogorov criterion. -/
theorem sqrt_sum_norm_sub_sq_le_of_holderWith
    {A : Type*} [PseudoMetricSpace A] {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    (F : A → Fin m → E) {C α : ℝ≥0} (h : ∀ j, HolderWith C α (fun x => F x j))
    (x y : A) :
    Real.sqrt (∑ j, ‖F x j - F y j‖ ^ 2) ≤ Real.sqrt m * ((C : ℝ) * dist x y ^ (α : ℝ)) := by
  set M : ℝ := (C : ℝ) * dist x y ^ (α : ℝ) with hM
  have hM0 : 0 ≤ M := by positivity
  have hterm : ∀ j, ‖F x j - F y j‖ ≤ M := fun j => by
    rw [← dist_eq_norm]
    exact (h j).dist_le x y
  calc
    Real.sqrt (∑ j, ‖F x j - F y j‖ ^ 2) ≤ Real.sqrt (∑ _j : Fin m, M ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hterm j) 2)
    _ = Real.sqrt (m * M ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = Real.sqrt m * M := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hM0]


/-- Space–time version on a proper slab: parameters in a box (e.g. a Lipschitz
parametrisation of terminal time and torus cell), moving terminal `u`, fixed
start `a`. -/
theorem IsCylindricalWiener.exists_continuous_unitBox_varyingTerminal_noisePathIntegralFrom_of_power
    [MeasurableSpace Y] [BorelSpace Y] (hW : IsCylindricalWiener 𝓕 P W) (d : ℕ)
    {a : ℝ} (ha : 0 ≤ a) {T : ℝ≥0}
    (u : (Fin d → unitInterval) → Icc a (T : ℝ))
    (K : (Fin d → unitInterval) → ℝ → Torus2 → Y →L[ℝ] Y)
    (A B D : ℝ≥0) (hu : LipschitzWith A u)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ < 1 / 2)
    (hSmooth : ∀ x, a < (u x : ℝ) →
      KernelSmoothOnTailsFrom (K x) a ⟨u x, ha.trans (u x).2.1⟩)
    (hB : ∀ x, ∀ s ∈ Ioc a (u x : ℝ), ∀ z, ‖K x s z‖ ≤ (B : ℝ) * (s - a) ^ (-γ))
    (hD : ∀ x y, ∀ s ∈ Ioc a (min (u x : ℝ) (u y : ℝ)),
      ∀ z, ‖K x s z - K y s z‖ ≤ (D : ℝ) * dist x y * (s - a) ^ (-γ)) :
    ∃ V : (Fin d → unitInterval) × Ω → Y, Measurable V ∧
      (∀ ω, Continuous (fun x => V (x, ω))) ∧
      (∀ x, a < (u x : ℝ) →
        ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) (K x) r (u x))
          (𝓝[>] a) (𝓝 (V (x, ω)))) ∧
      (∀ x, (u x : ℝ) = a → (fun ω => V (x, ω)) =ᵐ[P] 0) := by
  let b (x : Fin d → unitInterval) : ℝ≥0 := ⟨u x, ha.trans (u x).2.1⟩
  have hRows (x : Fin d → unitInterval) :=
    hW.exists_powerWindowRowsFrom (K x) (b := b x) ha (u x).2.1
      (hSmooth x) hγ₀ hγ B (hB x)
  choose F hF hLimit hZero using hRows
  have hR (x y : Fin d → unitInterval) : edist x y ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_one, edist_dist, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply (dist_pi_le_iff zero_le_one).2
    intro j
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [(x j).2.1, (y j).2.2], by linarith [(x j).2.2, (y j).2.1]⟩
  obtain ⟨C, hC⟩ := exists_holderWith_cylindricalKernelRows_fixedStart_of_shiftedPower
    u K F A B D 1 hu hR hγ₀ hγ hF hB hD
  have hα : 0 < 1 / 2 - γ := sub_pos.mpr hγ
  have hαc : (((1 / 2 - γ : ℝ).toNNReal : ℝ≥0) : ℝ) = 1 / 2 - γ :=
    Real.coe_toNNReal _ hα.le
  obtain ⟨V, hV, hCont, hVeq⟩ :=
    hW.exists_continuous_modification_unitBox_cylindricalVectorIntegral d F
      (γ := 1 / 2 - γ) (C := Real.sqrt (Module.finrank ℝ Y) * (C : ℝ)) hα (by positivity)
      (fun x y => by
        have h := sqrt_sum_norm_sub_sq_le_of_holderWith F hC x y
        rw [hαc] at h
        simpa only [mul_assoc] using h)
  refine ⟨V, hV, hCont, ?_, ?_⟩
  · intro x hx
    filter_upwards [hLimit x hx, hVeq x] with ω hω heq
    exact (congrArg (fun z : Y => Tendsto (fun r => noisePathIntegral (W ω) (K x) r (u x))
      (𝓝[>] a) (𝓝 z)) heq).mpr hω
  · intro x hx
    exact (hVeq x).trans (hZero x hx)


end YangMillsGlobal
