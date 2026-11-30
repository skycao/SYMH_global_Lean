/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.PositiveTimeEvolutionKernelJointC1
import YangMillsGlobal.Heat.PositiveTimeHigherTimeSpaceRegularity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Smoothness of the canonical positive-gap kernel -/

public section

open MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace YangMillsGlobal

private abbrev Direction := Fin 2 → ℝ

private abbrev TimeSpace := ℝ × Direction

section Transport

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

private noncomputable abbrev mapTorus (L : V →L[ℝ] W) : C(Torus2, V) →L[ℝ] C(Torus2, W) :=
  L.compLeftContinuous ℝ Torus2

omit [CompleteSpace V] [CompleteSpace W] in
private noncomputable def mapTorusSlab {a b : ℝ} (L : V →L[ℝ] W)
    (u : C(Icc a b, C(Torus2, V))) : C(Icc a b, C(Torus2, W)) :=
  ⟨fun t => mapTorus L (u t), (mapTorus L).continuous.comp u.continuous⟩

private theorem map_integral_scalar_torus (L : V →L[ℝ] W)
    (k : Torus2 → ℝ) (f : Torus2 → V)
    (hk : Continuous k) (hf : Continuous f) :
    L (∫ y, k y • f y) = ∫ y, k y • L (f y) := by
  have hI : Integrable (fun y => k y • f y) volume :=
    (hk.smul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← L.integral_comp_comm hI]
  simp only [map_smul]

private theorem map_flatHeatEvolution (L : V →L[ℝ] W) (r : ℝ≥0) (f : C(Torus2, V)) :
    mapTorus L (flatHeatEvolution r f) = flatHeatEvolution r (mapTorus L f) := by
  by_cases hr : (0 : ℝ) < r
  · apply ContinuousMap.ext
    intro x
    change L (flatHeatEvolution r f x) = flatHeatEvolution r (mapTorus L f) x
    rw [flatHeatEvolution_apply_pos_kernel_sub hr, flatHeatEvolution_apply_pos_kernel_sub hr]
    exact map_integral_scalar_torus L (fun y => torusHeatKernel r (x - y)) f
      ((continuous_torusHeatKernel hr).comp (continuous_const.sub continuous_id)) f.continuous
  · have hr₀ : r = 0 := NNReal.eq (le_antisymm (le_of_not_gt hr) r.property)
    simp only [hr₀, flatHeatEvolution_zero, ContinuousLinearMap.id_apply]

private theorem map_flatHeatEvolutionPartial (L : V →L[ℝ] W) (j : Fin 2)
    {r : ℝ} (hr : 0 < r) (f : C(Torus2, V)) :
    mapTorus L (flatHeatEvolutionPartial j r f) =
      flatHeatEvolutionPartial j r (mapTorus L f) := by
  have hKernel : ContDiff ℝ 1 (torusHeatKernel r ∘ torusProj) := by
    have hm : ContDiff ℝ 1 (fun x : Direction => (r, x)) := contDiff_const.prodMk contDiff_id
    exact contDiffOn_univ.mp
      ((contDiffOn_torusHeatKernel_lift.of_le (by simp)).comp hm.contDiffOn
        fun _ _ => ⟨hr, mem_univ _⟩)
  apply ContinuousMap.ext
  intro x
  change L (flatHeatEvolutionPartial j r f x) = flatHeatEvolutionPartial j r (mapTorus L f) x
  rw [flatHeatEvolutionPartial_apply_pos j hr, flatHeatEvolutionPartial_apply_pos j hr]
  exact map_integral_scalar_torus L (fun y => torusPartial j (torusHeatKernel r) (x - y)) f
    ((continuous_torusPartial hKernel j).comp (continuous_const.sub continuous_id)) f.continuous

private noncomputable def parameterHeatOperator (i : Option (Fin 2)) (r : ℝ) :
    C(Torus2, V) →L[ℝ] C(Torus2, V) :=
  i.elim (flatHeatEvolution (Real.toNNReal r)) (fun j => flatHeatEvolutionPartial j r)

private theorem parameterHeatOperator_none :
    parameterHeatOperator (V := V) none = fun r => flatHeatEvolution (Real.toNNReal r) := rfl

private theorem parameterHeatOperator_some (j : Fin 2) :
    parameterHeatOperator (V := V) (some j) = flatHeatEvolutionPartial j := rfl

private theorem parameterHeatOperator_continuous (i : Option (Fin 2)) :
    Continuous (fun z : Ioi (0 : ℝ) × C(Torus2, V) => parameterHeatOperator i z.1 z.2) := by
  cases i with
  | none =>
    exact continuous_flatHeatEvolution_apply.comp
      ((continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd)
  | some j => exact continuous_flatHeatEvolutionPartial_apply j

private theorem exists_norm_parameterHeatOperator_le (i : Option (Fin 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r →
      ‖parameterHeatOperator (V := V) i r‖ ≤ C * (1 + r ^ (-(1 / 2 : ℝ))) := by
  cases i with
  | none =>
    refine ⟨1, zero_le_one, fun r hr => ?_⟩
    rw [parameterHeatOperator_none, one_mul]
    exact (norm_flatHeatEvolution_le_one _).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _))
  | some j =>
    obtain ⟨C, hC, hBound⟩ := exists_norm_flatHeatEvolutionPartial_le (E := V) j
    exact ⟨C, hC, fun r hr => (hBound r hr).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC)⟩

private theorem map_parameterHeatOperator (L : V →L[ℝ] W) (i : Option (Fin 2))
    {r : ℝ} (hr : 0 < r) (f : C(Torus2, V)) :
    mapTorus L (parameterHeatOperator i r f) = parameterHeatOperator i r (mapTorus L f) := by
  cases i with
  | none => exact map_flatHeatEvolution L _ f
  | some j => exact map_flatHeatEvolutionPartial L j hr f

private theorem map_heatVolterra {a b : ℝ} (hab : a ≤ b) (L : V →L[ℝ] W)
    (i : Option (Fin 2)) (v : C(Icc a b, C(Torus2, V))) (t : Icc a b) :
    mapTorus L (weightedHeatVolterraIntegral (parameterHeatOperator i) 0 a (IccExtend hab v) t) =
      weightedHeatVolterraIntegral (parameterHeatOperator i) 0 a
        (fun s => mapTorus L (IccExtend hab v s)) t := by
  obtain ⟨C, hC, hBound⟩ := exists_norm_parameterHeatOperator_le (V := V) i
  have hSize (s : ℝ) (hs : s ∈ Ioo a (t : ℝ)) :
      Real.sqrt (s - a) * ‖IccExtend hab v s‖ ≤ Real.sqrt ((t : ℝ) - a) * ‖v‖ :=
    mul_le_mul (Real.sqrt_le_sqrt (sub_le_sub_right hs.2.le a))
      (v.norm_coe_le_norm (projIcc a b hab s)) (norm_nonneg _) (Real.sqrt_nonneg _)
  have hI := (sqrtWeight_heatVolterraIntegral_le (parameterHeatOperator_continuous (V := V) i) hC
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v)) t.property.1 hBound
    v.continuous.Icc_extend' hSize).1
  simp only [weightedHeatVolterraIntegral, zero_mul, neg_zero, Real.exp_zero, one_smul]
  rw [← (mapTorus L).intervalIntegral_comp_comm hI]
  exact intervalIntegral.integral_congr_Ioo_of_le t.property.1
    (fun s hs => map_parameterHeatOperator L i (sub_pos.mpr hs.2) (IccExtend hab v s))

private theorem map_weightedHeatSlabRhs {a b : ℝ} (hab : a ≤ b) (L : V →L[ℝ] W)
    (B : Fin 2 → C(Icc a b × Torus2, V →L[ℝ] V)) (c : C(Icc a b × Torus2, V →L[ℝ] V))
    (B' : Fin 2 → C(Icc a b × Torus2, W →L[ℝ] W)) (c' : C(Icc a b × Torus2, W →L[ℝ] W))
    (hB : ∀ j p v, L (B j p v) = B' j p (L v)) (hc : ∀ p v, L (c p v) = c' p (L v))
    (f : C(Torus2, V)) (u : C(Icc a b, C(Torus2, V))) (t : Icc a b) :
    mapTorus L (weightedHeatSlabRhs hab B c 0 f u t) =
      weightedHeatSlabRhs hab B' c' 0 (mapTorus L f) (mapTorusSlab L u) t := by
  have hCoefficient (P : C(Icc a b × Torus2, V →L[ℝ] V))
      (Q : C(Icc a b × Torus2, W →L[ℝ] W))
      (h : ∀ p v, L (P p v) = Q p (L v)) :
      (fun s => mapTorus L (IccExtend hab (heatSlabCoefficientCLM P u) s)) =
        IccExtend hab (heatSlabCoefficientCLM Q (mapTorusSlab L u)) := by
    funext s
    apply ContinuousMap.ext
    intro x
    let t := projIcc a b hab s
    change L (heatSlabCoefficientCLM P u t x) =
      heatSlabCoefficientCLM Q (mapTorusSlab L u) t x
    rw [heatSlabCoefficientCLM_apply, heatSlabCoefficientCLM_apply]
    exact h (projIcc a b hab s, x) (u (projIcc a b hab s) x)
  have h₀ := map_heatVolterra hab L none (heatSlabCoefficientCLM c u) t
  have hⱼ (j : Fin 2) := map_heatVolterra hab L (some j) (heatSlabCoefficientCLM (B j) u) t
  simp only [parameterHeatOperator_none, hCoefficient c c' hc] at h₀
  simp only [parameterHeatOperator_some, hCoefficient _ _ (hB _)] at hⱼ
  simp only [weightedHeatSlabRhs, zero_mul, neg_zero, Real.exp_zero, one_smul, map_add, map_sum,
    map_flatHeatEvolution, h₀, hⱼ]

end Transport

private abbrev KernelParameter (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  C(Torus2, E →L[ℝ] E)

noncomputable local instance kernelParameterNormedAddCommGroup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup C(Torus2, E →L[ℝ] E) :=
  inferInstanceAs (NormedAddCommGroup C(Torus2, E →L[ℝ] E))

noncomputable local instance kernelParameterNormedSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ C(Torus2, E →L[ℝ] E) :=
  inferInstanceAs (NormedSpace ℝ C(Torus2, E →L[ℝ] E))

local instance kernelParameterCompleteSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    CompleteSpace C(Torus2, E →L[ℝ] E) :=
  inferInstanceAs (CompleteSpace C(Torus2, E →L[ℝ] E))

section ParameterCoefficient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def parameterCoefficient :
    (E →L[ℝ] E) →L[ℝ] KernelParameter E →L[ℝ] KernelParameter E :=
  (ContinuousLinearMap.mul ℝ (KernelParameter E)).comp (ContinuousLinearMap.const ℝ Torus2)

private noncomputable def parameterColumnEval (y : Torus2) (e : E) :
    KernelParameter E →L[ℝ] E :=
  (ContinuousLinearMap.apply ℝ E e).comp (ContinuousMap.evalCLM ℝ y)

private theorem parameterColumnEval_coefficient (y : Torus2) (e : E)
    (P : E →L[ℝ] E) (v : KernelParameter E) :
    parameterColumnEval y e (parameterCoefficient P v) = P (parameterColumnEval y e v) := rfl

private theorem contDiffOn_parameterCoefficient {a b : ℝ} {k : ℕ∞ω}
    {P : ℝ → Torus2 → E →L[ℝ] E}
    (hP : ContDiffOn ℝ k (fun p : TimeSpace => P p.1 (torusProj p.2)) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ k (fun p : TimeSpace => parameterCoefficient (P p.1 (torusProj p.2)))
      (Icc a b ×ˢ univ) := by
  have hL := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := k) (E := E →L[ℝ] E)
    (F := KernelParameter E →L[ℝ] KernelParameter E) (parameterCoefficient (E := E))
  exact hL.comp_contDiffOn hP

private noncomputable def kernelParameterDatum (K : C(Torus2 × Torus2, E →L[ℝ] E)) :
    C(Torus2, KernelParameter E) :=
  (K.comp ⟨fun p : Torus2 × Torus2 => (p.2, p.1),
    continuous_snd.prodMk continuous_fst⟩).curry

end ParameterCoefficient

section ParameterBlock

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem map_kernelParameterDatum (K : C(Torus2 × Torus2, E →L[ℝ] E))
    (y : Torus2) (e : E) :
    mapTorus (V := KernelParameter E) (parameterColumnEval y e) (kernelParameterDatum K) =
      torusKernelInputColumn K y e :=
  ContinuousMap.ext fun _ => rfl

private theorem parameterMild_column {m b : ℝ} (hmb : m < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 1 (fun p : TimeSpace => B j p.1 (torusProj p.2))
      (Icc m b ×ˢ univ))
    (hc : ContDiffOn ℝ 1 (fun p : TimeSpace => c p.1 (torusProj p.2)) (Icc m b ×ˢ univ))
    (K : C(Torus2 × Torus2, E →L[ℝ] E))
    (u : C(Icc m b, C(Torus2, KernelParameter E)))
    (hu : IsLiftedDivergenceHeatSlabMild hmb
      (fun j t x => parameterCoefficient (B j t x)) (fun t x => parameterCoefficient (c t x))
      (fun j => contDiffOn_parameterCoefficient (hB j)) (contDiffOn_parameterCoefficient hc)
      (kernelParameterDatum K) u)
    (y : Torus2) (e : E) :
    mapTorusSlab (V := KernelParameter E) (parameterColumnEval y e) u =
      liftedHeatPathCLM hmb B c hB hc (torusKernelInputColumn K y e) := by
  let L : KernelParameter E →L[ℝ] E := parameterColumnEval y e
  let B' (j : Fin 2) := torusC1SlabCoefficientValue
    (torusC1SlabOfContDiffOn hmb (f := fun t x => parameterCoefficient (B j t x))
      (contDiffOn_parameterCoefficient (hB j)))
  let c' := torusC1SlabCoefficientValue
    (torusC1SlabOfContDiffOn hmb (f := fun t x => parameterCoefficient (c t x))
      (contDiffOn_parameterCoefficient hc))
  let B₀ (j : Fin 2) := torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hmb (hB j))
  let c₀ := torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hmb hc)
  have hB₀ (j : Fin 2) (p : Icc m b × Torus2) (v : KernelParameter E) :
      L (B' j p v) = B₀ j p (L v) := by
    rcases p with ⟨t, x⟩
    simp only [B', B₀, torusC1SlabCoefficientValue_apply, torusC1SlabOfContDiffOn_apply, L]
    exact parameterColumnEval_coefficient y e (B j t x) v
  have hc₀ (p : Icc m b × Torus2) (v : KernelParameter E) : L (c' p v) = c₀ p (L v) := by
    rcases p with ⟨t, x⟩
    simp only [c', c₀, torusC1SlabCoefficientValue_apply, torusC1SlabOfContDiffOn_apply, L]
    exact parameterColumnEval_coefficient y e (c t x) v
  apply heatSlabMild_unique hmb.le B₀ c₀ (torusKernelInputColumn K y e) _
    (isLiftedHeatSlabMild_liftedHeatPathCLM hmb B c hB hc _)
  intro t
  change mapTorus (V := KernelParameter E) L (u t) = _
  rw [hu t, map_weightedHeatSlabRhs (V := KernelParameter E) hmb.le L B' c' B₀ c₀ hB₀ hc₀]
  simp only [L, map_kernelParameterDatum]

/-- With the source time fixed, the forward block is jointly smooth in
output time and lifted output position into continuous input-point kernels.
The statement includes the terminal face, using any strict restart inside the
slab. -/
theorem exists_smooth_liftedHeatKernel_outputBlock {a m b : ℝ} (ham : a < m) (hmb : m < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ∃ F : (ℝ × (Fin 2 → ℝ)) → C(Torus2, E →L[ℝ] E),
      ContDiffOn ℝ ∞ F (Ioc m b ×ˢ univ) ∧
      ∀ (t : Ioc m b) (x : Fin 2 → ℝ) (y : Torus2),
        F (t, x) y = liftedHeatKernelAtOutputTime B c (fun j => (hB j).of_le (by simp))
          (hc.of_le (by simp)) ⟨t, ham.trans t.property.1, t.property.2⟩ (y, torusProj x) := by
  let hB₃ (j : Fin 2) := (hB j).of_le (show (3 : ℕ∞ω) ≤ ∞ by simp)
  let hc₂ := hc.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  let K := liftedHeatKernelAtOutputTime B c hB₃ hc₂ ⟨m, ham, hmb.le⟩
  have hSub : Icc m b ×ˢ (univ : Set Direction) ⊆ Icc a b ×ˢ univ :=
    Set.prod_mono (Icc_subset_Icc ham.le le_rfl) Subset.rfl
  let hB₀ (j : Fin 2) := (hB j).mono hSub
  let hc₀ := hc.mono hSub
  let D (j : Fin 2) (t : ℝ) (x : Torus2) : KernelParameter E →L[ℝ] KernelParameter E :=
    parameterCoefficient (B j t x)
  let d (t : ℝ) (x : Torus2) : KernelParameter E →L[ℝ] KernelParameter E :=
    parameterCoefficient (c t x)
  have hD (j : Fin 2) := contDiffOn_parameterCoefficient (hB₀ j)
  have hd := contDiffOn_parameterCoefficient hc₀
  obtain ⟨S, hS⟩ := exists_valueEvolutionCLM (E := KernelParameter E) hmb.le
    (fun j => torusC1SlabCoefficientValue
      (torusC1SlabOfContDiffOn hmb (f := D j) ((hD j).of_le (by simp))))
    (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hmb (f := d) (hd.of_le (by simp))))
  let u := S (kernelParameterDatum K)
  have hu : IsLiftedDivergenceHeatSlabMild hmb D d
      (fun j => (hD j).of_le (by simp)) (hd.of_le (by simp)) (kernelParameterDatum K) u :=
    hS (kernelParameterDatum K)
  refine ⟨fun p => IccExtend hmb.le u p.1 (torusProj p.2),
    contDiffOn_infty_liftedDivergenceHeatSlabMild_positive hmb D d hD hd _ u hu, ?_⟩
  intro t x y
  have ht : (t : ℝ) ∈ Icc m b := ⟨t.property.1.le, t.property.2⟩
  change IccExtend hmb.le u (t : ℝ) (torusProj x) y =
    liftedHeatKernelAtOutputTime B c hB₃ hc₂
      ⟨t, ham.trans t.property.1, t.property.2⟩ (y, torusProj x)
  rw [IccExtend_of_mem hmb.le u ht]
  apply ContinuousLinearMap.ext
  intro e
  have hU := parameterMild_column hmb B c (fun j => (hB₀ j).of_le (by simp))
    (hc₀.of_le (by simp)) K u hu y e
  have hK := liftedHeatKernelTimeColumn_eq_outgoing ham hmb B c hB₃ hc₂ y e t
  rw [liftedHeatKernelTimeColumn_of_mem B c hB₃ hc₂ y e
    ⟨ham.trans t.property.1, t.property.2⟩,
    liftedHeatKernelTimeColumn_of_mem B c hB₃ hc₂ y e ⟨ham, hmb.le⟩] at hK
  have hEq := congrArg (fun v : C(Icc m b, C(Torus2, E)) => v ⟨t, ht⟩ (torusProj x)) hU
  exact hEq.trans (congrArg (fun f : C(Torus2, E) => f (torusProj x)) hK).symm

end ParameterBlock

section KernelComposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem contDiffOn_infty_reversedAdjointPotential {a b : ℝ} (hab : a < b)
    {B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E} {c : ℝ → Torus2 → E →L[ℝ] E}
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun p : TimeSpace => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : TimeSpace => c p.1 (torusProj p.2)) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : TimeSpace => reversedAdjointPotential B c p.1 (torusProj p.2))
      (Icc (-b) (-a) ×ˢ univ) := by
  rw [contDiffOn_infty]
  intro k
  exact contDiffOn_reversedAdjointPotential hab
    (fun j => by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp (hB j)) k.succ)
    ((contDiffOn_infty.mp hc) k)

/-- With the output time fixed, the input block is jointly smooth in source
time and lifted source position into continuous output-point kernels. The
left time face is included. -/
theorem exists_smooth_liftedHeatKernel_inputBlock {a l m : ℝ} (hal : a < l) (hlm : l < m)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a m ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a m ×ˢ univ)) :
    ∃ F : (ℝ × (Fin 2 → ℝ)) → C(Torus2, E →L[ℝ] E),
      ContDiffOn ℝ ∞ F (Ico a l ×ˢ univ) ∧
      ∀ (s : Ico a l) (y : Fin 2 → ℝ) (x : Torus2),
        F (s, y) x = liftedHeatKernelAtSourceTime B c (fun j => (hB j).of_le (by simp))
          (hc.of_le (by simp)) ⟨s, s.property.1, s.property.2.trans hlm⟩ (torusProj y, x) := by
  have ham := hal.trans hlm
  let hBr := contDiffOn_reversedAdjointDrift hB
  let hCr := contDiffOn_infty_reversedAdjointPotential ham hB hc
  obtain ⟨G, hG, hEval⟩ := exists_smooth_liftedHeatKernel_outputBlock
    (neg_lt_neg hlm) (neg_lt_neg hal) (reversedAdjointDrift B)
    (reversedAdjointPotential B c) hBr hCr
  let R : TimeSpace →L[ℝ] TimeSpace :=
    (-ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ Direction)
  let A : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  let Q : KernelParameter E →L[ℝ] KernelParameter E := A.compLeftContinuous ℝ Torus2
  have hR : MapsTo R (Ico a l ×ˢ (univ : Set Direction)) (Ioc (-l) (-a) ×ˢ univ) :=
    fun p hp => ⟨⟨neg_lt_neg hp.1.2, neg_le_neg hp.1.1⟩, mem_univ _⟩
  have hSmooth : ContDiffOn ℝ ∞ (fun p : TimeSpace => Q (G (R p))) (Ico a l ×ˢ univ) :=
    Q.contDiff.comp_contDiffOn (hG.comp R.contDiff.contDiffOn hR)
  refine ⟨fun p => Q (G (R p)), hSmooth, ?_⟩
  intro s y x
  let sr : Ioc (-l) (-a) := ⟨-(s : ℝ), neg_lt_neg s.property.2, neg_le_neg s.property.1⟩
  let hB₃ (j : Fin 2) := (hB j).of_le (show (3 : ℕ∞ω) ≤ ∞ by simp)
  let hc₂ := hc.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  let hSub : Icc (s : ℝ) m ×ˢ (univ : Set Direction) ⊆ Icc a m ×ˢ univ :=
    Set.prod_mono (Icc_subset_Icc s.property.1 le_rfl) Subset.rfl
  change ContinuousLinearMap.adjoint (G (sr, y) x) =
    liftedHeatKernelAtSourceTime B c hB₃ hc₂
      ⟨s, s.property.1, s.property.2.trans hlm⟩ (torusProj y, x)
  rw [hEval sr y x]
  have h := congrArg (fun K : C(Torus2 × Torus2, E →L[ℝ] E) => K (x, torusProj y))
    (liftedHeatKernel_reversedAdjoint (s.property.2.trans hlm) B c
      (fun j => (hB₃ j).mono hSub) (hc₂.mono hSub))
  change liftedHeatKernelAtOutputTime (reversedAdjointDrift B) (reversedAdjointPotential B c)
    (fun j => (hBr j).of_le (by simp)) (hCr.of_le (by simp))
    ⟨sr, (neg_lt_neg hlm).trans sr.property.1, sr.property.2⟩ (x, torusProj y) =
    ContinuousLinearMap.adjoint
      (liftedHeatKernelAtSourceTime B c hB₃ hc₂
        ⟨s, s.property.1, s.property.2.trans hlm⟩ (torusProj y, x)) at h
  rw [h, ContinuousLinearMap.adjoint_adjoint]

omit [FiniteDimensional ℝ E] in
private theorem integrable_kernelParameter (u : KernelParameter E) : Integrable u volume :=
  u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private noncomputable def kernelParameterIntegral : KernelParameter E →L[ℝ] E →L[ℝ] E where
  toFun f := ∫ z, f z
  map_add' f g := integral_add (integrable_kernelParameter f) (integrable_kernelParameter g)
  map_smul' r f := integral_smul r f
  cont := continuous_torusFieldIntegral

private theorem contDiffOn_infty_liftedHeatKernel_patch {a l m n b : ℝ}
    (hal : a < l) (hlm : l < m) (hmn : m < n) (hnb : n < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun p : TimeSpace => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : TimeSpace => c p.1 (torusProj p.2)) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ ∞
      (liftedHeatKernelOnRealTimeSpace B c (fun j => (hB j).of_le (by simp)) (hc.of_le (by simp)))
      ((Ico a l ×ˢ univ) ×ˢ (Ioc n b ×ˢ univ)) := by
  have hLeft : Icc a m ×ˢ (univ : Set Direction) ⊆ Icc a b ×ˢ univ :=
    Set.prod_mono (Icc_subset_Icc le_rfl (hmn.trans hnb).le) Subset.rfl
  have hRight : Icc m b ×ˢ (univ : Set Direction) ⊆ Icc a b ×ˢ univ :=
    Set.prod_mono (Icc_subset_Icc (hal.trans hlm).le le_rfl) Subset.rfl
  let hBI (j : Fin 2) := (hB j).mono hLeft
  let hcI := hc.mono hLeft
  let hBO (j : Fin 2) := (hB j).mono hRight
  let hcO := hc.mono hRight
  obtain ⟨I, hI, hIEq⟩ := exists_smooth_liftedHeatKernel_inputBlock hal hlm B c hBI hcI
  obtain ⟨O, hO, hOEq⟩ := exists_smooth_liftedHeatKernel_outputBlock hmn hnb B c hBO hcO
  let P : Set (TimeSpace × TimeSpace) := (Ico a l ×ˢ univ) ×ˢ (Ioc n b ×ˢ univ)
  have hIn : ContDiffOn ℝ ∞ (fun p : TimeSpace × TimeSpace => I p.1) P :=
    hI.comp contDiff_fst.contDiffOn fun _ hp => hp.1
  have hOut : ContDiffOn ℝ ∞ (fun p : TimeSpace × TimeSpace => O p.2) P :=
    hO.comp contDiff_snd.contDiffOn fun _ hp => hp.2
  have hDifferentiable := (kernelParameterIntegral (E := E)).contDiff.comp_contDiffOn (hOut.mul hIn)
  apply hDifferentiable.congr
  intro p hp
  let s : Ico a l := ⟨p.1.1, hp.1.1⟩
  let t : Ioc n b := ⟨p.2.1, hp.2.1⟩
  have hsm : (s : ℝ) < m := s.property.2.trans hlm
  have hmt : m < (t : ℝ) := hmn.trans t.property.1
  have hGap : a ≤ p.1.1 ∧ p.1.1 < p.2.1 ∧ p.2.1 ≤ b :=
    ⟨s.property.1, hsm.trans hmt, t.property.2⟩
  let hSub : Icc (s : ℝ) (t : ℝ) ×ˢ (univ : Set Direction) ⊆ Icc a b ×ˢ univ :=
    Set.prod_mono (Icc_subset_Icc hGap.1 hGap.2.2) Subset.rfl
  let hBq (j : Fin 2) := ((hB j).of_le (show (3 : ℕ∞ω) ≤ ∞ by simp)).mono hSub
  let hcq := (hc.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).mono hSub
  rw [liftedHeatKernelOnRealTimeSpace, dite_eq_left hGap]
  change liftedHeatKernel (hsm.trans hmt) B c hBq hcq (torusProj p.1.2, torusProj p.2.2) =
    ∫ z, (O (t, p.2.2) z).comp (I (s, p.1.2) z)
  rw [liftedHeatKernel_eq_comp hsm hmt B c hBq hcq, torusKernelComp_apply]
  apply integral_congr_ae
  filter_upwards with z
  rw [hOEq t p.2.2 z, hIEq s p.1.2 z]
  rfl

/-- The actual canonical kernel is jointly smooth in both time variables and
both lifted spatial variables on the positive-gap domain of a closed slab. -/
theorem contDiffOn_infty_liftedHeatKernelOnRealTimeSpace {a b : ℝ}
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ ∞
      (liftedHeatKernelOnRealTimeSpace B c (fun j => (hB j).of_le (by simp)) (hc.of_le (by simp)))
      {p | a ≤ p.1.1 ∧ p.1.1 < p.2.1 ∧ p.2.1 ≤ b} := by
  intro p hp
  obtain ⟨m, hsm, hmt⟩ := exists_between hp.2.1
  obtain ⟨l, hsl, hlm⟩ := exists_between hsm
  obtain ⟨n, hmn, hnt⟩ := exists_between hmt
  have hPatch := contDiffOn_infty_liftedHeatKernel_patch (hp.1.trans_lt hsl) hlm hmn
    (hnt.trans_le hp.2.2) B c hB hc
  let U : Set (TimeSpace × TimeSpace) := {q | q.1.1 < l ∧ n < q.2.1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_fst.fst continuous_const).inter
      (isOpen_lt continuous_const continuous_snd.fst)
  have hpU : p ∈ U := ⟨hsl, hnt⟩
  have hpPatch : p ∈ (Ico a l ×ˢ (univ : Set Direction)) ×ˢ (Ioc n b ×ˢ univ) :=
    ⟨⟨⟨hp.1, hsl⟩, mem_univ _⟩, ⟨⟨hnt, hp.2.2⟩, mem_univ _⟩⟩
  have hSub : {q : TimeSpace × TimeSpace | a ≤ q.1.1 ∧ q.1.1 < q.2.1 ∧ q.2.1 ≤ b} ∩ U ⊆
      (Ico a l ×ˢ (univ : Set Direction)) ×ˢ (Ioc n b ×ˢ univ) := fun q hq =>
    ⟨⟨⟨hq.1.1, hq.2.1⟩, mem_univ q.1.2⟩, ⟨⟨hq.2.2, hq.1.2.2⟩, mem_univ q.2.2⟩⟩
  exact (contDiffWithinAt_inter (hU.mem_nhds hpU)).mp ((hPatch p hpPatch).mono hSub)

end KernelComposition

end YangMillsGlobal

end
