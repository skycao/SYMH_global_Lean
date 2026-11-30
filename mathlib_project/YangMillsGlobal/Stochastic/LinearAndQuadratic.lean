/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.NoiseRegularization
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Fin
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Deterministic step integrands for cylindrical noise

The overlap energy of a finite interval representation is the squared
`L²` norm of its time-space integrand. The temporal integral uses Lebesgue
measure and the spatial integral uses the torus volume of the cylindrical
noise law.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace YangMillsGlobal

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {n : ℕ}

private noncomputable def intervalTerm (s t : ℝ≥0) (φ : testFunctions) (v : Y)
    (z : ℝ × Torus2) : Y :=
  (Ioc (s : ℝ) (t : ℝ)).indicator (1 : ℝ → ℝ) z.1 • ((φ : Torus2 → ℝ) z.2 • v)

/-- The actual time-space integrand associated to a finite interval sum.
It vanishes for negative times. -/
@[expose] noncomputable def cylindricalIntervalIntegrand (s t : Fin n → ℝ≥0)
    (φ : Fin n → testFunctions) (v : Fin n → Y) (z : ℝ × Torus2) : Y :=
  ∑ i, (Ioc (s i : ℝ) (t i : ℝ)).indicator (1 : ℝ → ℝ) z.1 •
    ((φ i : Torus2 → ℝ) z.2 • v i)

private theorem continuous_spatialTest (φ : testFunctions) (v : Y) :
    Continuous (fun x => (φ : Torus2 → ℝ) x • v) := by
  have hφ : ContDiff ℝ (⊤ : ℕ∞) ((φ : Torus2 → ℝ) ∘ torusProj) := φ.property
  exact (continuous_of_continuous_comp_torusProj hφ.continuous).smul continuous_const

private theorem stronglyMeasurable_intervalTerm (s t : ℝ≥0) (φ : testFunctions) (v : Y) :
    StronglyMeasurable (intervalTerm s t φ v) := by
  have htime : StronglyMeasurable ((Ioc (s : ℝ) (t : ℝ)).indicator (1 : ℝ → ℝ)) :=
    (stronglyMeasurable_const (b := (1 : ℝ))).indicator measurableSet_Ioc
  exact (htime.comp_measurable measurable_fst).smul
    ((continuous_spatialTest φ v).stronglyMeasurable.comp_measurable measurable_snd)

private theorem inner_intervalTerm {s t s' t' : ℝ≥0} {φ φ' : testFunctions} {v v' : Y}
    (z : ℝ × Torus2) :
    inner ℝ (intervalTerm s t φ v z) (intervalTerm s' t' φ' v' z) =
      (Ioc (↑(max s s') : ℝ) (↑(min t t') : ℝ)).indicator (1 : ℝ → ℝ) z.1 *
        inner ℝ ((φ : Torus2 → ℝ) z.2 • v) ((φ' : Torus2 → ℝ) z.2 • v') := by
  have hmem : z.1 ∈ Ioc (↑(max s s') : ℝ) (↑(min t t') : ℝ) ↔
      z.1 ∈ Ioc (s : ℝ) (t : ℝ) ∧ z.1 ∈ Ioc (s' : ℝ) (t' : ℝ) := by
    simp only [mem_Ioc, NNReal.coe_max, NNReal.coe_min, max_lt_iff, le_min_iff]
    tauto
  by_cases h : z.1 ∈ Ioc (s : ℝ) (t : ℝ) <;>
    by_cases h' : z.1 ∈ Ioc (s' : ℝ) (t' : ℝ) <;>
    simp only [intervalTerm, Set.indicator, hmem, h, h'] <;> simp

private theorem integrable_Ioc_indicator_one (s t : ℝ≥0) :
    Integrable ((Ioc (s : ℝ) (t : ℝ)).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc

private theorem integrable_inner_intervalTerm (s t s' t' : ℝ≥0) (φ φ' : testFunctions)
    (v v' : Y) :
    Integrable (fun z => inner ℝ (intervalTerm s t φ v z) (intervalTerm s' t' φ' v' z)) := by
  simp only [inner_intervalTerm, Measure.volume_eq_prod]
  have hc : Continuous (fun x => inner ℝ ((φ : Torus2 → ℝ) x • v) ((φ' : Torus2 → ℝ) x • v')) :=
    (continuous_spatialTest φ v).inner (continuous_spatialTest φ' v')
  have hx := hc.integrable_of_hasCompactSupport (μ := (volume : Measure Torus2))
    (HasCompactSupport.of_compactSpace _)
  exact (integrable_Ioc_indicator_one (max s s') (min t t')).mul_prod hx

private theorem norm_sq_intervalIntegrand (s t : Fin n → ℝ≥0)
    (φ : Fin n → testFunctions) (v : Fin n → Y) (z : ℝ × Torus2) :
    ‖cylindricalIntervalIntegrand s t φ v z‖ ^ 2 =
      ∑ i, ∑ j, inner ℝ (intervalTerm (s i) (t i) (φ i) (v i) z)
        (intervalTerm (s j) (t j) (φ j) (v j) z) := by
  change ‖∑ i, intervalTerm (s i) (t i) (φ i) (v i) z‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum]

/-- Finite interval integrands are square-integrable on the product of
Lebesgue time and torus volume. -/
theorem memLp_cylindricalIntervalIntegrand (s t : Fin n → ℝ≥0)
    (φ : Fin n → testFunctions) (v : Fin n → Y) :
    MemLp (cylindricalIntervalIntegrand s t φ v) 2 volume := by
  have hm : StronglyMeasurable (cylindricalIntervalIntegrand s t φ v) := by
    convert Finset.stronglyMeasurable_sum Finset.univ
      (fun i _ => stronglyMeasurable_intervalTerm (s i) (t i) (φ i) (v i)) using 1
    funext z
    simp only [cylindricalIntervalIntegrand, Finset.sum_apply, intervalTerm]
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
  simp only [norm_sq_intervalIntegrand]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_inner_intervalTerm _ _ _ _ _ _ _ _

private theorem integral_Ioc_indicator_one (s t : ℝ≥0) :
    (∫ r : ℝ, (Ioc (s : ℝ) (t : ℝ)).indicator (1 : ℝ → ℝ) r) = (↑(t - s) : ℝ) := by
  rw [integral_indicator_one measurableSet_Ioc, measureReal_def, Real.volume_Ioc]
  by_cases h : s ≤ t
  · rw [NNReal.coe_sub h]
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))
  · have h' : t ≤ s := le_of_not_ge h
    rw [tsub_eq_zero_of_le h', NNReal.coe_zero]
    rw [ENNReal.toReal_ofReal', max_eq_right (sub_nonpos.mpr (NNReal.coe_le_coe.mpr h'))]

/-- The interval overlap energy is the squared (L^2) norm of the actual
time-space integrand, computed by integrating its pointwise squared norm. -/
theorem integral_sq_norm_cylindricalIntervalIntegrand (s t : Fin n → ℝ≥0)
    (φ : Fin n → testFunctions) (v : Fin n → Y) :
    (∫ z : ℝ × Torus2, ‖cylindricalIntervalIntegrand s t φ v z‖ ^ 2) =
      cylindricalIntervalEnergy s t φ v := by
  simp only [norm_sq_intervalIntegrand, cylindricalIntervalEnergy]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_inner_intervalTerm (s i) (t i) (s j) (t j) (φ i) (φ j) (v i) (v j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ =>
    integrable_inner_intervalTerm (s i) (t i) (s j) (t j) (φ i) (φ j) (v i) (v j))]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Measure.volume_eq_prod, inner_intervalTerm]
  simpa only [integral_Ioc_indicator_one] using
    integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure Torus2))
      ((Ioc (↑(max (s i) (s j)) : ℝ) (↑(min (t i) (t j)) : ℝ)).indicator 1)
      (fun x => inner ℝ ((φ i : Torus2 → ℝ) x • v i) ((φ j : Torus2 → ℝ) x • v j))

private theorem norm_sq_toLp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : α → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- The deterministic step integrand as an almost-everywhere equivalence class. -/
@[expose] noncomputable def cylindricalIntervalIntegrandLp (s t : Fin n → ℝ≥0)
    (φ : Fin n → testFunctions) (v : Fin n → Y) : Lp Y 2 (volume : Measure (ℝ × Torus2)) :=
  (memLp_cylindricalIntervalIntegrand s t φ v).toLp (cylindricalIntervalIntegrand s t φ v)

/-- In (L^2) the overlap energy equals the squared norm of the integrand. -/
theorem norm_sq_cylindricalIntervalIntegrandLp (s t : Fin n → ℝ≥0)
    (φ : Fin n → testFunctions) (v : Fin n → Y) :
    ‖cylindricalIntervalIntegrandLp s t φ v‖ ^ 2 = cylindricalIntervalEnergy s t φ v :=
  (norm_sq_toLp (memLp_cylindricalIntervalIntegrand s t φ v)).trans
    (integral_sq_norm_cylindricalIntervalIntegrand s t φ v)

private structure IntervalStep (Y : Type*) where
  size : ℕ
  start : Fin size → ℝ≥0
  stop : Fin size → ℝ≥0
  test : Fin size → testFunctions
  coefficient : Fin size → Y
  ordered : ∀ i, start i ≤ stop i

namespace IntervalStep

private def append (a b : IntervalStep Y) : IntervalStep Y where
  size := a.size + b.size
  start := Fin.append a.start b.start
  stop := Fin.append a.stop b.stop
  test := Fin.append a.test b.test
  coefficient := Fin.append a.coefficient b.coefficient
  ordered := Fin.addCases
    (fun i => by simpa only [Fin.append_left] using a.ordered i)
    (fun i => by simpa only [Fin.append_right] using b.ordered i)

private def smul (c : ℝ) (a : IntervalStep Y) : IntervalStep Y :=
  {a with coefficient := fun i => c • a.coefficient i}

private noncomputable def integrandLp (a : IntervalStep Y) :
    Lp Y 2 (volume : Measure (ℝ × Torus2)) :=
  cylindricalIntervalIntegrandLp a.start a.stop a.test a.coefficient

private theorem coe_integrandLp (a : IntervalStep Y) :
    a.integrandLp =ᵐ[volume] cylindricalIntervalIntegrand a.start a.stop a.test a.coefficient :=
  (memLp_cylindricalIntervalIntegrand a.start a.stop a.test a.coefficient).coeFn_toLp

private theorem integrandLp_append (a b : IntervalStep Y) :
    (a.append b).integrandLp = a.integrandLp + b.integrandLp := by
  apply Lp.ext
  filter_upwards [(a.append b).coe_integrandLp, a.coe_integrandLp, b.coe_integrandLp,
    Lp.coeFn_add a.integrandLp b.integrandLp] with z hab ha hb h
  rw [hab, h, Pi.add_apply, ha, hb]
  dsimp only [cylindricalIntervalIntegrand, append]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private theorem integrandLp_smul (c : ℝ) (a : IntervalStep Y) :
    (a.smul c).integrandLp = c • a.integrandLp := by
  apply Lp.ext
  filter_upwards [(a.smul c).coe_integrandLp, a.coe_integrandLp,
    Lp.coeFn_smul c a.integrandLp] with z hac ha h
  rw [hac, h, Pi.smul_apply, ha]
  simp only [cylindricalIntervalIntegrand, smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_smul]
  congr 1
  ring

end IntervalStep

/-- The submodule of (L^2) represented by finite deterministic time
intervals and smooth scalar spatial tests times constant vectors. -/
@[expose] noncomputable def cylindricalIntervalSteps (Y : Type*)
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] :
    Submodule ℝ (Lp Y 2 (volume : Measure (ℝ × Torus2))) where
  carrier := {f | ∃ (n : ℕ) (s t : Fin n → ℝ≥0) (φ : Fin n → testFunctions) (v : Fin n → Y),
    (∀ i, s i ≤ t i) ∧ f = cylindricalIntervalIntegrandLp s t φ v}
  zero_mem' := by
    refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, ?_⟩
    unfold cylindricalIntervalIntegrandLp
    apply Lp.ext
    have hzero := Lp.coeFn_zero (E := Y) (p := 2) (μ := (volume : Measure (ℝ × Torus2)))
    have hstep := (memLp_cylindricalIntervalIntegrand (Fin.elim0 : Fin 0 → ℝ≥0)
      Fin.elim0 Fin.elim0 (Fin.elim0 : Fin 0 → Y)).coeFn_toLp
    filter_upwards [hzero, hstep] with z hz h
    rw [hz, h]
    simp [cylindricalIntervalIntegrand]
  add_mem' := by
    rintro _ _ ⟨n₁, s₁, t₁, φ₁, v₁, h₁, rfl⟩ ⟨n₂, s₂, t₂, φ₂, v₂, h₂, rfl⟩
    let a : IntervalStep Y := ⟨n₁, s₁, t₁, φ₁, v₁, h₁⟩
    let b : IntervalStep Y := ⟨n₂, s₂, t₂, φ₂, v₂, h₂⟩
    let d := a.append b
    exact ⟨d.size, d.start, d.stop, d.test, d.coefficient, d.ordered, (a.integrandLp_append b).symm⟩
  smul_mem' := by
    rintro c _ ⟨n, s, t, φ, v, h, rfl⟩
    let a : IntervalStep Y := ⟨n, s, t, φ, v, h⟩
    let d := a.smul c
    exact ⟨d.size, d.start, d.stop, d.test, d.coefficient, d.ordered, (a.integrandLp_smul c).symm⟩

/-- Every ordered interval representation defines an element of the step submodule. -/
theorem cylindricalIntervalIntegrandLp_mem_steps {s t : Fin n → ℝ≥0} (hst : ∀ i, s i ≤ t i)
    (φ : Fin n → testFunctions) (v : Fin n → Y) :
    cylindricalIntervalIntegrandLp s t φ v ∈ cylindricalIntervalSteps Y :=
  ⟨n, s, t, φ, v, hst, rfl⟩

private theorem exists_intervalStep (f : cylindricalIntervalSteps Y) :
    ∃ a : IntervalStep Y, a.integrandLp = f.1 := by
  rcases f.2 with ⟨m, s, t, φ, v, hst, hf⟩
  exact ⟨⟨m, s, t, φ, v, hst⟩, hf.symm⟩

private noncomputable def intervalStepOf (f : cylindricalIntervalSteps Y) : IntervalStep Y :=
  (exists_intervalStep f).choose

private theorem integrandLp_intervalStepOf (f : cylindricalIntervalSteps Y) :
    (intervalStepOf f).integrandLp = f.1 :=
  (exists_intervalStep f).choose_spec

section Wiener

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [FiniteDimensional ℝ Y]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}
  [IsProbabilityMeasure P]

/-- The stochastic sum viewed in (L^2(P)). -/
@[expose] noncomputable def IsCylindricalWiener.cylindricalIntervalIntegralLp
    (hW : IsCylindricalWiener 𝓕 P W) {s t : Fin n → ℝ≥0} (hst : ∀ i, s i ≤ t i)
    (φ : Fin n → testFunctions) (v : Fin n → Y) : Lp ℝ 2 P :=
  (hW.memLp_two_integral_sq_cylindricalIntervalIntegral hst φ v).1.toLp
    (cylindricalIntervalIntegral s t φ v ∘ testedWienerPath W)

/-- The stochastic sum has the (L^2) norm of its deterministic integrand. -/
theorem IsCylindricalWiener.norm_cylindricalIntervalIntegralLp
    (hW : IsCylindricalWiener 𝓕 P W) {s t : Fin n → ℝ≥0} (hst : ∀ i, s i ≤ t i)
    (φ : Fin n → testFunctions) (v : Fin n → Y) :
    ‖hW.cylindricalIntervalIntegralLp hst φ v‖ = ‖cylindricalIntervalIntegrandLp s t φ v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_cylindricalIntervalIntegrandLp, IsCylindricalWiener.cylindricalIntervalIntegralLp,
    norm_sq_toLp]
  simpa only [Real.norm_eq_abs, sq_abs, Function.comp_apply] using
    (hW.memLp_two_integral_sq_cylindricalIntervalIntegral hst φ v).2

namespace IntervalStep

private noncomputable def integralLp (a : IntervalStep Y) (hW : IsCylindricalWiener 𝓕 P W) :
    Lp ℝ 2 P :=
  hW.cylindricalIntervalIntegralLp a.ordered a.test a.coefficient

private theorem coe_integralLp (a : IntervalStep Y) (hW : IsCylindricalWiener 𝓕 P W) :
    a.integralLp hW =ᵐ[P]
      cylindricalIntervalIntegral a.start a.stop a.test a.coefficient ∘ testedWienerPath W :=
  (hW.memLp_two_integral_sq_cylindricalIntervalIntegral a.ordered a.test a.coefficient).1.coeFn_toLp

private theorem integralLp_append (hW : IsCylindricalWiener 𝓕 P W) (a b : IntervalStep Y) :
    (a.append b).integralLp hW = a.integralLp hW + b.integralLp hW := by
  apply Lp.ext
  filter_upwards [(a.append b).coe_integralLp hW, a.coe_integralLp hW, b.coe_integralLp hW,
    Lp.coeFn_add (a.integralLp hW) (b.integralLp hW)] with ω hab ha hb h
  rw [hab, h, Pi.add_apply, ha, hb]
  simp only [Function.comp_apply, cylindricalIntervalIntegral, append, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right]

private theorem integralLp_smul (hW : IsCylindricalWiener 𝓕 P W) (c : ℝ)
    (a : IntervalStep Y) : (a.smul c).integralLp hW = c • a.integralLp hW := by
  apply Lp.ext
  filter_upwards [(a.smul c).coe_integralLp hW, a.coe_integralLp hW,
    Lp.coeFn_smul c (a.integralLp hW)] with ω hac ha h
  rw [hac, h, Pi.smul_apply, ha]
  simp only [Function.comp_apply, cylindricalIntervalIntegral, smul, testedWienerPath,
    real_inner_smul_right, ← mul_sub, ← Finset.mul_sum, smul_eq_mul]

private theorem norm_integralLp (hW : IsCylindricalWiener 𝓕 P W) (a : IntervalStep Y) :
    ‖a.integralLp hW‖ = ‖a.integrandLp‖ :=
  hW.norm_cylindricalIntervalIntegralLp a.ordered a.test a.coefficient

private theorem integralLp_congr (hW : IsCylindricalWiener 𝓕 P W) {a b : IntervalStep Y}
    (h : a.integrandLp = b.integrandLp) : a.integralLp hW = b.integralLp hW := by
  have hn := (a.append (b.smul (-1))).norm_integralLp hW
  rw [integralLp_append, integrandLp_append, integralLp_smul, integrandLp_smul, h,
    neg_one_smul, neg_one_smul, add_neg_cancel, norm_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (by simpa only [sub_eq_add_neg] using hn))

end IntervalStep

/-- Any two finite interval representations of the same (L^2) integrand
give the same stochastic integral in (L^2(P)). -/
theorem IsCylindricalWiener.cylindricalIntervalIntegralLp_eq_of_ae_eq
    (hW : IsCylindricalWiener 𝓕 P W) {s t : Fin n → ℝ≥0} (hst : ∀ i, s i ≤ t i)
    (φ : Fin n → testFunctions) (v : Fin n → Y)
    {m : ℕ} {s' t' : Fin m → ℝ≥0} (hst' : ∀ i, s' i ≤ t' i)
    (φ' : Fin m → testFunctions) (v' : Fin m → Y)
    (h : cylindricalIntervalIntegrand s t φ v =ᵐ[volume] cylindricalIntervalIntegrand s' t' φ' v') :
    hW.cylindricalIntervalIntegralLp hst φ v = hW.cylindricalIntervalIntegralLp hst' φ' v' := by
  let a : IntervalStep Y := ⟨n, s, t, φ, v, hst⟩
  let b : IntervalStep Y := ⟨m, s', t', φ', v', hst'⟩
  exact IntervalStep.integralLp_congr (a := a) (b := b) hW
    (MemLp.toLp_congr (memLp_cylindricalIntervalIntegrand s t φ v)
      (memLp_cylindricalIntervalIntegrand s' t' φ' v') h)

/-- Deterministic integration against the cylindrical Wiener process on the
submodule of temporal steps with smooth spatial tests. -/
noncomputable def IsCylindricalWiener.cylindricalIntervalIntegration
    (hW : IsCylindricalWiener 𝓕 P W) : cylindricalIntervalSteps Y →ₗᵢ[ℝ] Lp ℝ 2 P where
  toFun f := (intervalStepOf f).integralLp hW
  map_add' f g := by
    rw [← IntervalStep.integralLp_append]
    apply IntervalStep.integralLp_congr
    rw [integrandLp_intervalStepOf, IntervalStep.integrandLp_append,
      integrandLp_intervalStepOf, integrandLp_intervalStepOf]
    rfl
  map_smul' c f := by
    rw [RingHom.id_apply, ← IntervalStep.integralLp_smul]
    apply IntervalStep.integralLp_congr
    rw [integrandLp_intervalStepOf, IntervalStep.integrandLp_smul, integrandLp_intervalStepOf]
    rfl
  norm_map' f := by
    change ‖(intervalStepOf f).integralLp hW‖ = ‖f‖
    rw [IntervalStep.norm_integralLp, integrandLp_intervalStepOf]
    rfl

/-- The linear isometry evaluates to the stochastic sum in any ordered
interval representation. -/
theorem IsCylindricalWiener.cylindricalIntervalIntegration_apply
    (hW : IsCylindricalWiener 𝓕 P W) {s t : Fin n → ℝ≥0} (hst : ∀ i, s i ≤ t i)
    (φ : Fin n → testFunctions) (v : Fin n → Y) :
    hW.cylindricalIntervalIntegration
        ⟨cylindricalIntervalIntegrandLp s t φ v, cylindricalIntervalIntegrandLp_mem_steps hst φ v⟩ =
      hW.cylindricalIntervalIntegralLp hst φ v := by
  let a : IntervalStep Y := ⟨n, s, t, φ, v, hst⟩
  exact IntervalStep.integralLp_congr (b := a) hW (integrandLp_intervalStepOf _)

end Wiener

end YangMillsGlobal
