/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Noise.StoppedWiener
public import YangMillsGlobal.Frozen.Noise.NoiseSpace

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Probability.Independence.InfinitePi
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Cylindrical noise laws conditioned on partial history

The Gaussian law of a finite family of cylindrical tests splits across the connection
and Higgs components by orthogonality in the frozen noise space. The full Higgs path
and the second-half connection path retain their independent laws when the observed
history includes the first-half connection path.
-/

public section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal Topology

namespace YangMillsGlobal

variable {Ω 𝔤 V : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)} {n : ℕ}

private theorem integrable_test_sum_norm_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : Fin n → testFunctions) (a : Fin n → E) :
    Integrable (fun x : Torus2 => ‖∑ i, (φ i : Torus2 → ℝ) x • a i‖ ^ 2) := by
  have hc (i : Fin n) : Continuous (φ i : Torus2 → ℝ) := by
    have h : ContDiff ℝ (⊤ : ℕ∞) ((φ i : Torus2 → ℝ) ∘ torusProj) := (φ i).property
    exact continuous_of_continuous_comp_torusProj h.continuous
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  exact (continuous_finsetSum _ fun i _ => (hc i).smul continuous_const).norm.pow 2

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem sum_pairing_norm_sq (φ : Fin n → testFunctions)
    (a : Fin n → OneFormVal 𝔤) (b : Fin n → V) (x : Torus2) :
    ‖∑ i, (φ i : Torus2 → ℝ) x • WithLp.toLp 2 (a i, b i)‖ ^ 2 =
      ‖∑ i, (φ i : Torus2 → ℝ) x • a i‖ ^ 2 + ‖∑ i, (φ i : Torus2 → ℝ) x • b i‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖WithLp.fstₗ 2 ℝ (OneFormVal 𝔤) V
    (∑ i, (φ i : Torus2 → ℝ) x • WithLp.toLp 2 (a i, b i))‖ ^ 2 +
    ‖WithLp.sndₗ 2 ℝ (OneFormVal 𝔤) V
    (∑ i, (φ i : Torus2 → ℝ) x • WithLp.toLp 2 (a i, b i))‖ ^ 2 = _
  simp only [map_sum, map_smul, WithLp.fstₗ_apply, WithLp.sndₗ_apply,
    WithLp.toLp_fst, WithLp.toLp_snd]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem pairing_variance_add (d : ℝ) (hd : 0 ≤ d) (φ : Fin n → testFunctions)
    (a : Fin n → OneFormVal 𝔤) (b : Fin n → V) :
    Real.toNNReal (d * ∫ x, ‖∑ i, (φ i : Torus2 → ℝ) x • WithLp.toLp 2 (a i, b i)‖ ^ 2) =
      Real.toNNReal (d * ∫ x,
        ‖∑ i, (φ i : Torus2 → ℝ) x • WithLp.toLp 2 (a i, (0 : V))‖ ^ 2) +
      Real.toNNReal (d * ∫ x,
        ‖∑ i, (φ i : Torus2 → ℝ) x • WithLp.toLp 2 ((0 : OneFormVal 𝔤), b i)‖ ^ 2) := by
  simp_rw [sum_pairing_norm_sq]
  simp only [smul_zero, Finset.sum_const_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, zero_add]
  rw [integral_add (integrable_test_sum_norm_sq φ a) (integrable_test_sum_norm_sq φ b),
    mul_add, Real.toNNReal_add]
  · exact mul_nonneg hd (integral_nonneg fun _ => sq_nonneg _)
  · exact mul_nonneg hd (integral_nonneg fun _ => sq_nonneg _)

/-- Finite joint tests of a deterministic increment split into independent connection and Higgs
vectors. A common family of spatial tests can contain tests for either component with zero
coefficients in the other component. -/
theorem IsCylindricalWiener.indepFun_testedWienerIncrement_components
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {s t : ℝ≥0} (hst : s ≤ t) (φ : Fin n → testFunctions)
    (a : Fin n → OneFormVal 𝔤) (b : Fin n → V) :
    testedWienerIncrement W s t φ (fun i => WithLp.toLp 2 (a i, 0)) ⟂ᵢ[P]
      testedWienerIncrement W s t φ (fun i => WithLp.toLp 2 (0, b i)) := by
  let A (i : Fin n) : NoiseSpace 𝔤 V := WithLp.toLp 2 (a i, 0)
  let B (i : Fin n) : NoiseSpace 𝔤 V := WithLp.toLp 2 (0, b i)
  let X := testedWienerIncrement W s t φ A
  let Z := testedWienerIncrement W s t φ B
  have hmX : Measurable X := (hW.measurable_testedWienerIncrement hst φ A).mono (𝓕.le t) le_rfl
  have hmZ : Measurable Z := (hW.measurable_testedWienerIncrement hst φ B).mono (𝓕.le t) le_rfl
  change X ⟂ᵢ[P] Z
  apply (indepFun_iff_map_prod_eq_prod_map_map hmX.aemeasurable hmZ.aemeasurable).mpr
  apply charFun_eq_prod_iff.mp
  intro θ
  have hpair := hmX.prodMk hmZ
  have hto := WithLp.measurable_toLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  rw [Measure.map_map hto hpair,
    charFun_map_eq_charFun_map_inner_one (hto.comp hpair).aemeasurable,
    charFun_map_eq_charFun_map_inner_one hmX.aemeasurable,
    charFun_map_eq_charFun_map_inner_one hmZ.aemeasurable]
  let c (i : Fin n) := θ.fst i • a i
  let d (i : Fin n) := θ.snd i • b i
  have hleft : (fun ω => inner ℝ ((WithLp.toLp 2 ∘ fun ω => (X ω, Z ω)) ω) θ) =
      fun ω => ∑ i, inner ℝ (W ω t (φ i) - W ω s (φ i)) (WithLp.toLp 2 (c i, d i)) := by
    funext ω
    rw [WithLp.prod_inner_apply]
    change inner ℝ (X ω) θ.fst + inner ℝ (Z ω) θ.snd = _
    unfold X Z
    rw [testedWienerIncrement_inner, testedWienerIncrement_inner, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [A, B, c, d, WithLp.prod_inner_apply]
  rw [hleft]
  simp_rw [X, Z, testedWienerIncrement_inner]
  have ha (i : Fin n) : θ.fst i • A i = WithLp.toLp 2 (c i, (0 : V)) := by
    unfold A c
    rw [← WithLp.toLp_smul]
    exact congrArg (WithLp.toLp 2) (Prod.ext rfl (smul_zero _))
  have hb (i : Fin n) : θ.snd i • B i = WithLp.toLp 2 ((0 : OneFormVal 𝔤), d i) := by
    unfold B d
    rw [← WithLp.toLp_smul]
    exact congrArg (WithLp.toLp 2) (Prod.ext (smul_zero _) rfl)
  change charFun (P.map (fun ω => ∑ i, inner ℝ (W ω t (φ i) - W ω s (φ i))
      (WithLp.toLp 2 (c i, d i)))) 1 =
    charFun (P.map (fun ω => ∑ i, inner ℝ (W ω t (φ i) - W ω s (φ i))
      (θ.fst i • A i))) 1 *
    charFun (P.map (fun ω => ∑ i, inner ℝ (W ω t (φ i) - W ω s (φ i))
      (θ.snd i • B i))) 1
  simp_rw [ha, hb]
  rw [hW.gaussian s t hst, hW.gaussian s t hst, hW.gaussian s t hst,
    pairing_variance_add _ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
  simp only [charFun_gaussianReal, Complex.ofReal_one, one_mul, Complex.ofReal_zero,
    zero_mul, one_pow, mul_one, zero_sub, NNReal.coe_add, Complex.ofReal_add,
    add_div, neg_add, Complex.exp_add]

/-- The stopped history at the start of a step joined with connection observations through its
planned midpoint. Clipping each observation at the midpoint records the path on that interval. -/
@[expose, instance_reducible] noncomputable def connectionPartialHistory {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)) (d : Ω → ℝ≥0) :
    MeasurableSpace Ω :=
  hτ.measurableSpace ⊔ ⨆ (r : ℝ≥0) (φ : testFunctions), (borel (OneFormVal 𝔤)).comap
    (fun ω => (shiftNoise W τ ω (min r (d ω)) φ).fst)

/-- The partial history is included in the full history at the planned midpoint. -/
theorem IsCylindricalWiener.connectionPartialHistory_le_delayed
    (hW : IsCylindricalWiener 𝓕 P W) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {d : Ω → ℝ≥0} (hd : Measurable[hτ.measurableSpace] d) :
    connectionPartialHistory hτ W d ≤ (stoppingTime_add_stoppedDelay hτ hd).measurableSpace := by
  let : MeasurableSpace (NoiseSpace 𝔤 V) := borel (NoiseSpace 𝔤 V)
  let : BorelSpace (NoiseSpace 𝔤 V) := ⟨rfl⟩
  let : MeasurableSpace (OneFormVal 𝔤) := borel (OneFormVal 𝔤)
  let : BorelSpace (OneFormVal 𝔤) := ⟨rfl⟩
  let π := stoppingTime_add_stoppedDelay hτ hd
  apply sup_le (hτ.measurableSpace_mono π (stoppingTime_le_add_delay τ d))
  refine iSup_le fun r => iSup_le fun φ => ?_
  have hr : Measurable[hτ.measurableSpace] (fun ω => min r (d ω)) := by
    let : MeasurableSpace Ω := hτ.measurableSpace
    exact measurable_const.min hd
  let πr := stoppingTime_add_stoppedDelay hτ hr
  have hle : (fun ω => τ ω + (min r (d ω) : WithTop ℝ≥0)) ≤
      fun ω => τ ω + (d ω : WithTop ℝ≥0) := fun ω =>
    add_le_add_right (WithTop.coe_le_coe.mpr (min_le_right _ _)) _
  have hval := hW.measurable_shiftNoise_at_stoppedDelay hτ hr φ
  have hfst : Continuous (fun y : NoiseSpace 𝔤 V => y.fst) :=
    WithLp.continuous_fst 2 (OneFormVal 𝔤) V
  let : MeasurableSpace Ω := π.measurableSpace
  exact measurable_iff_comap_le.mp
    (hfst.measurable.comp (hval.mono (πr.measurableSpace_mono π hle) le_rfl))

/-- The joint tested law restarted at the planned midpoint remains valid after conditioning on
the connection observations through that midpoint and the previous stopped history. -/
theorem IsCylindricalWiener.map_restrict_testedWienerSteps_partialHistory
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {d : Ω → ℝ≥0} (hd : Measurable[hτ.measurableSpace] d)
    {k : ℕ} {u : Fin (k + 1) → ℝ≥0} (hu : Monotone u)
    (φ : Fin n → testFunctions) (v : Fin n → NoiseSpace 𝔤 V)
    {A : Set Ω} (hA : MeasurableSet[connectionPartialHistory hτ W d] A) :
    (P.restrict A).map (fun ω i => testedWienerSteps
        (shiftNoise W (fun ω => τ ω + (d ω : WithTop ℝ≥0))) u φ v i ω) =
      P A • (P.map (fun ω i => testedWienerSteps W u φ v i ω)) := by
  apply hW.map_restrict_testedWienerSteps_shiftNoise (stoppingTime_add_stoppedDelay hτ hd)
    _ hu φ v (hW.connectionPartialHistory_le_delayed hτ hd _ hA)
  exact hfin.mono fun ω hω => WithTop.add_ne_top.mpr ⟨hω, WithTop.coe_ne_top⟩

end YangMillsGlobal

namespace YangMillsGlobal

section HistoryKernel

variable {Ω E H Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
  [MeasurableSpace H] [MeasurableSpace Z] {P : Measure Ω} [IsFiniteMeasure P]
  {ν : Measure E} [IsFiniteMeasure ν]

/-- A history-dependent measurable parameter can be paired with a noise law that is constant
over the history. The equality holds under restriction to every history event. -/
theorem map_restrict_historyKernel {M : Set.Iic mΩ}
    {X : Ω → E} (hX : Measurable X) {θ : Ω → H} (hθ : Measurable[M.val] θ)
    (hlaw : ∀ {B : Set Ω}, MeasurableSet[M.val] B → (P.restrict B).map X = P B • ν)
    {K : H × E → Z} (hK : Measurable K)
    {A : Set Ω} (hA : MeasurableSet[M.val] A) :
    (P.restrict A).map (fun ω => K (θ ω, X ω)) =
      (((P.restrict A).map θ).prod ν).map K := by
  have hθ' : Measurable θ := hθ.mono M.property le_rfl
  have hp : Measurable (fun ω => (θ ω, X ω)) := hθ'.prodMk hX
  have hprod : (P.restrict A).map (fun ω => (θ ω, X ω)) =
      ((P.restrict A).map θ).prod ν := by
    symm
    apply Measure.prod_eq
    intro s t hs ht
    have hB : MeasurableSet[M.val] ((θ ⁻¹' s) ∩ A) := (hθ hs).inter hA
    have heq : (fun ω => (θ ω, X ω)) ⁻¹' (s ×ˢ t) ∩ A =
        (X ⁻¹' t) ∩ ((θ ⁻¹' s) ∩ A) := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_prod]
      tauto
    rw [Measure.map_apply hp (hs.prod ht), Measure.restrict_apply (hp (hs.prod ht)), heq,
      ← Measure.restrict_apply (hX ht), ← Measure.map_apply hX ht, hlaw hB,
      Measure.smul_apply, smul_eq_mul, Measure.map_apply hθ' hs, Measure.restrict_apply (hθ' hs)]
  rw [← hprod, Measure.map_map hK hp]
  rfl

end HistoryKernel

section ComponentArrays

variable {Ω 𝔤 V : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)} {k n : ℕ}

private theorem iIndepFun_bool {E : Type*} [mE : MeasurableSpace E]
    [IsProbabilityMeasure P] {f : Bool → Ω → E}
    (hind : f false ⟂ᵢ[P] f true) : iIndepFun f P := by
  let m (b : Bool) : MeasurableSpace Ω := mE.comap (f b)
  let h (b : Bool) : MeasurableSpace Ω := if b then m false else ⊥
  apply (iIndepFun_iff_iIndep _ _ P).mpr
  apply iIndep_of_indep_prior (h := h)
  · intro i j hji
    cases i <;> cases j
    · exact (lt_irrefl false hji).elim
    · exact ((by decide : ¬ ((true : Bool) < false)) hji).elim
    · exact le_rfl
    · exact (lt_irrefl true hji).elim
  · intro i
    cases i
    · exact indep_bot_right (m false)
    · exact hind.symm

private noncomputable def splitTestVector (x : EuclideanSpace ℝ (Fin (n + n))) (b : Bool) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => x (if b then i.natAdd n else i.castAdd n))

private theorem measurable_splitTestVector (b : Bool) :
    Measurable (splitTestVector (n := n) · b) := by
  apply (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp
  exact Measurable.of_eval fun i =>
    (measurable_pi_apply (if b then i.natAdd n else i.castAdd n)).comp (WithLp.measurable_ofLp 2 _)

private theorem indep_components_of_stepArrays {E : Type*} [MeasurableSpace E]
    [IsProbabilityMeasure P] {X : Fin k → Bool → Ω → E}
    (hm : ∀ i b, Measurable (X i b)) (h : iIndepFun (fun i ω b => X i b ω) P)
    (hsep : ∀ i, X i false ⟂ᵢ[P] X i true) :
    (fun ω i => X i false ω) ⟂ᵢ[P] (fun ω i => X i true ω) := by
  have hall := iIndepFun_uncurry' hm h (fun i => iIndepFun_bool (hsep i))
  let L : Set (Fin k × Bool) := {p | p.2 = false}
  let R : Set (Fin k × Bool) := {p | p.2 = true}
  have hd : Disjoint L R := by
    rw [Set.disjoint_left]
    intro p hL hR
    exact Bool.false_ne_true (hL.symm.trans hR)
  have hsep' := hall.indepFun_set L R hd (fun p => hm p.1 p.2)
  let πL (f : L → E) (i : Fin k) := f ⟨(i, false), rfl⟩
  let πR (f : R → E) (i : Fin k) := f ⟨(i, true), rfl⟩
  exact hsep'.comp
    (show Measurable πL from Measurable.of_eval fun i =>
      measurable_pi_apply (⟨(i, false), rfl⟩ : L))
    (show Measurable πR from Measurable.of_eval fun i =>
      measurable_pi_apply (⟨(i, true), rfl⟩ : R))

/-- The entire finite arrays of consecutive connection and Higgs increments are independent. -/
theorem IsCylindricalWiener.indepFun_testedWienerSteps_components
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {u : Fin (k + 1) → ℝ≥0} (hu : Monotone u)
    (φ : Fin n → testFunctions) (a : Fin n → OneFormVal 𝔤) (b : Fin n → V) :
    (fun ω i => testedWienerSteps W u φ (fun j => WithLp.toLp 2 (a j, 0)) i ω) ⟂ᵢ[P]
      (fun ω i => testedWienerSteps W u φ (fun j => WithLp.toLp 2 (0, b j)) i ω) := by
  let A (i : Fin n) : NoiseSpace 𝔤 V := WithLp.toLp 2 (a i, 0)
  let B (i : Fin n) : NoiseSpace 𝔤 V := WithLp.toLp 2 (0, b i)
  let T := testedWienerSteps W u (Fin.append φ φ) (Fin.append A B)
  let X (i : Fin k) (b : Bool) (ω : Ω) := splitTestVector (T i ω) b
  have hL (i : Fin k) : X i false = testedWienerSteps W u φ A i := by
    funext ω
    apply congrArg (WithLp.toLp 2)
    funext j
    simp only [T, Bool.false_eq_true, ite_false, testedWienerSteps,
      testedWienerIncrement, WithLp.ofLp_toLp, Fin.append_left]
  have hR (i : Fin k) : X i true = testedWienerSteps W u φ B i := by
    funext ω
    apply congrArg (WithLp.toLp 2)
    funext j
    simp only [T, ite_true, testedWienerSteps, testedWienerIncrement,
      WithLp.ofLp_toLp, Fin.append_right]
  have hT (i : Fin k) : Measurable (T i) :=
    (hW.measurable_testedWienerIncrement (hu (Fin.castSucc_le_succ i)) _ _).mono
      (𝓕.le (u i.succ)) le_rfl
  have hm (i : Fin k) (b : Bool) : Measurable (X i b) :=
    (measurable_splitTestVector b).comp (hT i)
  have hI : iIndepFun (fun i ω b => X i b ω) P :=
    (hW.iIndepFun_testedWienerSteps hu (Fin.append φ φ) (Fin.append A B)).comp
      (fun _ z b => splitTestVector z b)
      (fun _ => Measurable.of_eval fun b => measurable_splitTestVector b)
  have hind (i : Fin k) : X i false ⟂ᵢ[P] X i true := by
    rw [hL, hR]
    exact hW.indepFun_testedWienerIncrement_components (hu (Fin.castSucc_le_succ i)) φ a b
  have h := indep_components_of_stepArrays hm hI hind
  have heqL : (fun ω i => X i false ω) = fun ω i => testedWienerSteps W u φ A i ω := by
    funext ω i
    rw [hL]
  have heqR : (fun ω i => X i true ω) = fun ω i => testedWienerSteps W u φ B i ω := by
    funext ω i
    rw [hR]
  rwa [heqL, heqR] at h

private noncomputable def splitStepArrays (x : Fin k → EuclideanSpace ℝ (Fin (n + n))) :
    (Fin k → EuclideanSpace ℝ (Fin n)) × (Fin k → EuclideanSpace ℝ (Fin n)) :=
  (fun i => splitTestVector (x i) false, fun i => splitTestVector (x i) true)

private theorem measurable_splitStepArrays : Measurable (splitStepArrays (k := k) (n := n)) :=
  (Measurable.of_eval fun i => (measurable_splitTestVector false).comp
    (measurable_pi_apply i)).prodMk
    (Measurable.of_eval fun i => (measurable_splitTestVector true).comp (measurable_pi_apply i))

omit mΩ [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem splitStepArrays_comp_testedWienerSteps
    (u : Fin (k + 1) → ℝ≥0) (φ : Fin n → testFunctions)
    (a : Fin n → OneFormVal 𝔤) (b : Fin n → V) :
    splitStepArrays ∘ (fun ω i => testedWienerSteps W u (Fin.append φ φ)
      (Fin.append (fun j => WithLp.toLp 2 (a j, 0)) (fun j => WithLp.toLp 2 (0, b j))) i ω) =
    fun ω =>
      (fun i => testedWienerSteps W u φ (fun j => WithLp.toLp 2 (a j, 0)) i ω,
        fun i => testedWienerSteps W u φ (fun j => WithLp.toLp 2 (0, b j)) i ω) := by
  funext ω
  apply Prod.ext
  · funext i
    apply congrArg (WithLp.toLp 2)
    funext j
    simp only [Bool.false_eq_true, ite_false, testedWienerSteps,
      testedWienerIncrement, WithLp.ofLp_toLp, Fin.append_left]
  · funext i
    apply congrArg (WithLp.toLp 2)
    funext j
    simp only [ite_true, testedWienerSteps, testedWienerIncrement,
      WithLp.ofLp_toLp, Fin.append_right]

/-- Restarting at an a.s. finite stopping time retains the product law of the finite connection
and Higgs increment arrays, even after restriction to an event of the stopped history. -/
theorem IsCylindricalWiener.map_restrict_testedWienerSteps_components_shiftNoise
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {u : Fin (k + 1) → ℝ≥0} (hu : Monotone u)
    (φ : Fin n → testFunctions) (a : Fin n → OneFormVal 𝔤) (b : Fin n → V)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (P.restrict A).map (fun ω =>
      (fun i => testedWienerSteps (shiftNoise W τ) u φ (fun j => WithLp.toLp 2 (a j, 0)) i ω,
        fun i => testedWienerSteps (shiftNoise W τ) u φ (fun j => WithLp.toLp 2 (0, b j)) i ω)) =
      P A • ((P.map (fun ω i => testedWienerSteps W u φ
        (fun j => WithLp.toLp 2 (a j, 0)) i ω)).prod
        (P.map (fun ω i => testedWienerSteps W u φ (fun j => WithLp.toLp 2 (0, b j)) i ω))) := by
  let L (j : Fin n) : NoiseSpace 𝔤 V := WithLp.toLp 2 (a j, 0)
  let R (j : Fin n) : NoiseSpace 𝔤 V := WithLp.toLp 2 (0, b j)
  have hM {m : ℕ} (ψ : Fin m → testFunctions) (v : Fin m → NoiseSpace 𝔤 V) :
      Measurable (fun ω i => testedWienerSteps W u ψ v i ω) :=
    Measurable.of_eval fun i =>
      (hW.measurable_testedWienerIncrement (hu (Fin.castSucc_le_succ i)) ψ v).mono
        (𝓕.le (u i.succ)) le_rfl
  have hs := hW.measurable_testedWienerSteps_shiftNoise hτ u (Fin.append φ φ) (Fin.append L R)
  rw [← splitStepArrays_comp_testedWienerSteps (W := shiftNoise W τ) u φ a b,
    ← Measure.map_map measurable_splitStepArrays hs,
    hW.map_restrict_testedWienerSteps_shiftNoise hτ hfin hu _ _ hA,
    Measure.map_smul _ measurable_splitStepArrays.aemeasurable,
    Measure.map_map measurable_splitStepArrays (hM _ _),
    splitStepArrays_comp_testedWienerSteps u φ a b]
  exact congrArg (fun μ => P A • μ) <|
    (hW.indepFun_testedWienerSteps_components hu φ a b).map_prod_eq_prod_map_map
      (hM φ L).aemeasurable (hM φ R).aemeasurable

end ComponentArrays

section ProductHistoryLaw

variable {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E] [mF : MeasurableSpace F]
  {P : Measure Ω} [IsProbabilityMeasure P] {νE : Measure E} [IsProbabilityMeasure νE]
  {νF : Measure F} [IsProbabilityMeasure νF]

private theorem map_restrict_snd_of_productLaw {M : Set.Iic mΩ}
    {X : Ω → E} {Y : Ω → F} (hX : Measurable X) (hY : Measurable Y)
    (hlaw : ∀ {A : Set Ω}, MeasurableSet[M.val] A →
      (P.restrict A).map (fun ω => (X ω, Y ω)) = P A • (νE.prod νF))
    {A : Set Ω} (hA : MeasurableSet[M.val ⊔ mE.comap X] A) :
    (P.restrict A).map Y = P A • νF := by
  let π : Set (Set Ω) := {B | ∃ U S, MeasurableSet[M.val] U ∧ MeasurableSet S ∧ B = U ∩ X ⁻¹' S}
  have hπ : IsPiSystem π := by
    rintro B ⟨U, S, hU, hS, rfl⟩ C ⟨V, T, hV, hT, rfl⟩ _
    refine ⟨U ∩ V, S ∩ T, hU.inter hV, hS.inter hT, ?_⟩
    ext ω
    simp only [mem_inter_iff, mem_preimage]
    tauto
  have hgen : M.val ⊔ mE.comap X = MeasurableSpace.generateFrom π := by
    apply le_antisymm
    · apply sup_le
      · intro U hU
        apply MeasurableSpace.measurableSet_generateFrom
        exact ⟨U, univ, hU, MeasurableSet.univ, by simp⟩
      · rintro _ ⟨S, hS, rfl⟩
        apply MeasurableSpace.measurableSet_generateFrom
        exact ⟨univ, S, @MeasurableSet.univ Ω M.val, hS, by simp⟩
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨U, S, hU, hS, rfl⟩
      have hl : M.val ≤ M.val ⊔ mE.comap X := le_sup_left
      have hr : mE.comap X ≤ M.val ⊔ mE.comap X := le_sup_right
      exact (hl _ hU).inter (hr _ ⟨S, hS, rfl⟩)
  have hprod {U : Set Ω} (hU : MeasurableSet[M.val] U) {S : Set E} (hS : MeasurableSet S)
      {T : Set F} (hT : MeasurableSet T) :
      P ((Y ⁻¹' T) ∩ (U ∩ X ⁻¹' S)) = P U * (νE S * νF T) := by
    have h := congrArg (fun μ : Measure (E × F) => μ (S ×ˢ T)) (hlaw hU)
    have h' : ((P.restrict U).map (fun ω => (X ω, Y ω))) (S ×ˢ T) =
        (P U • (νE.prod νF)) (S ×ˢ T) := h
    rw [Measure.map_apply (hX.prodMk hY) (hS.prod hT),
      Measure.restrict_apply ((hX.prodMk hY) (hS.prod hT)),
      Measure.smul_apply, smul_eq_mul, Measure.prod_prod] at h'
    convert h' using 2
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_prod]
    tauto
  have hYmap : P.map Y = νF := by
    ext T hT
    rw [Measure.map_apply hY hT]
    simpa only [preimage_univ, univ_inter, inter_univ, measure_univ, one_mul] using
      hprod (@MeasurableSet.univ Ω M.val) (MeasurableSet.univ : MeasurableSet (univ : Set E)) hT
  have hindπ : IndepSets {B : Set Ω | MeasurableSet[mF.comap Y] B} π P := by
    rw [IndepSets_iff]
    rintro _ _ ⟨T, hT, rfl⟩ ⟨U, S, hU, hS, rfl⟩
    have hUS : P (U ∩ X ⁻¹' S) = P U * νE S := by
      simpa only [preimage_univ, univ_inter, measure_univ, mul_one] using
        hprod hU hS (MeasurableSet.univ : MeasurableSet (univ : Set F))
    rw [← Measure.map_apply hY hT, hYmap, hUS, hprod hU hS hT]
    ac_rfl
  have hs : M.val ⊔ mE.comap X ≤ mΩ :=
    sup_le M.property (measurable_iff_comap_le.mp hX)
  have hind := hindπ.indep (measurable_iff_comap_le.mp hY) hs
    (@MeasurableSpace.isPiSystem_measurableSet Ω (mF.comap Y)) hπ
    (@MeasurableSpace.generateFrom_measurableSet Ω (mF.comap Y)).symm hgen
  ext T hT
  rw [Measure.map_apply hY hT, Measure.restrict_apply (hY hT), Measure.smul_apply, smul_eq_mul,
    (Indep_iff _ _ P).mp hind _ _ ⟨T, hT, rfl⟩ hA, ← Measure.map_apply hY hT, hYmap,
    mul_comm]

end ProductHistoryLaw

section ComponentPaths

variable {Ω 𝔤 V : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)} {k n c h : ℕ}

private theorem map_restrict_testedWienerValues_components_shiftNoise
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {u : Fin (k + 1) → ℝ≥0} (hu : Monotone u) (h0 : u 0 = 0)
    (φ : Fin n → testFunctions) (a : Fin n → OneFormVal 𝔤) (b : Fin n → V)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (P.restrict A).map (fun ω =>
      (testedWienerValues (shiftNoise W τ) u φ (fun j => WithLp.toLp 2 (a j, 0)) ω,
        testedWienerValues (shiftNoise W τ) u φ (fun j => WithLp.toLp 2 (0, b j)) ω)) =
      P A • ((P.map (testedWienerValues W u φ (fun j => WithLp.toLp 2 (a j, 0)))).prod
        (P.map (testedWienerValues W u φ (fun j => WithLp.toLp 2 (0, b j))))) := by
  let L (j : Fin n) : NoiseSpace 𝔤 V := WithLp.toLp 2 (a j, 0)
  let R (j : Fin n) : NoiseSpace 𝔤 V := WithLp.toLp 2 (0, b j)
  let C := cumulativeTestedWienerSteps (k := k) (n := n)
  have hmC : Measurable C := measurable_cumulativeTestedWienerSteps
  have hM (v : Fin n → NoiseSpace 𝔤 V) :
      Measurable (fun ω i => testedWienerSteps W u φ v i ω) :=
    Measurable.of_eval fun i =>
      (hW.measurable_testedWienerIncrement (hu (Fin.castSucc_le_succ i)) φ v).mono
        (𝓕.le (u i.succ)) le_rfl
  have hs (v : Fin n → NoiseSpace 𝔤 V) :=
    hW.measurable_testedWienerSteps_shiftNoise hτ u φ v
  have hc (U : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)) (hU : ∀ ω, U ω 0 = 0) :
      Prod.map C C ∘ (fun ω =>
        (fun i => testedWienerSteps U u φ L i ω, fun i => testedWienerSteps U u φ R i ω)) =
        fun ω => (testedWienerValues U u φ L ω, testedWienerValues U u φ R ω) := by
    rw [← cumulativeTestedWienerSteps_eq_testedWienerValues u h0 φ L hU,
      ← cumulativeTestedWienerSteps_eq_testedWienerValues u h0 φ R hU]
    rfl
  change (P.restrict A).map (fun ω =>
    (testedWienerValues (shiftNoise W τ) u φ L ω, testedWienerValues (shiftNoise W τ) u φ R ω)) = _
  rw [← hc (shiftNoise W τ) (fun ω => shiftNoise_zero ω),
    ← Measure.map_map (hmC.prodMap hmC) ((hs L).prodMk (hs R)),
    hW.map_restrict_testedWienerSteps_components_shiftNoise hτ hfin hu φ a b hA,
    Measure.map_smul _ (hmC.prodMap hmC).aemeasurable,
    ← Measure.map_prod_map _ _ hmC hmC, Measure.map_map hmC (hM L),
    Measure.map_map hmC (hM R),
    cumulativeTestedWienerSteps_eq_testedWienerValues u h0 φ L hW.zero,
    cumulativeTestedWienerSteps_eq_testedWienerValues u h0 φ R hW.zero]

private noncomputable def testedConnectionSamples (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V))
    (r : Fin c → ℝ≥0) (φ : Fin c → testFunctions) (v : Fin c → OneFormVal 𝔤) :
    Ω → Fin c → ℝ := fun ω i => inner ℝ (W ω (r i) (φ i)).fst (v i)

private noncomputable def testedHiggsSamples (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V))
    (r : Fin h → ℝ≥0) (φ : Fin h → testFunctions) (v : Fin h → V) :
    Ω → Fin h → ℝ := fun ω i => inner ℝ (W ω (r i) (φ i)).snd (v i)

private theorem map_restrict_testedSamples_components_shiftNoise
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (r : Fin c → ℝ≥0) (φ : Fin c → testFunctions) (a : Fin c → OneFormVal 𝔤)
    (s : Fin h → ℝ≥0) (ψ : Fin h → testFunctions) (b : Fin h → V)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (P.restrict A).map (fun ω =>
      (testedConnectionSamples (shiftNoise W τ) r φ a ω,
        testedHiggsSamples (shiftNoise W τ) s ψ b ω)) =
      P A • ((P.map (testedConnectionSamples W r φ a)).prod
        (P.map (testedHiggsSamples W s ψ b))) := by
  obtain ⟨k, u, hu, h0, j, l, hj, hl⟩ := exists_orderedWienerSchedule r s
  let t := Fin.append φ ψ
  let L := Fin.append a (fun _ : Fin h => (0 : OneFormVal 𝔤))
  let R := Fin.append (fun _ : Fin c => (0 : V)) b
  let aL (i : Fin (c + h)) : NoiseSpace 𝔤 V := WithLp.toLp 2 (L i, 0)
  let bR (i : Fin (c + h)) : NoiseSpace 𝔤 V := WithLp.toLp 2 (0, R i)
  let p (x : Fin (k + 1) → EuclideanSpace ℝ (Fin (c + h))) (i : Fin c) :=
    x (j i) (i.castAdd h)
  let q (x : Fin (k + 1) → EuclideanSpace ℝ (Fin (c + h))) (i : Fin h) :=
    x (l i) (i.natAdd c)
  have hp : Measurable p := Measurable.of_eval fun i =>
    (measurable_pi_apply (i.castAdd h)).comp
      ((WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply (j i)))
  have hq : Measurable q := Measurable.of_eval fun i =>
    (measurable_pi_apply (i.natAdd c)).comp
      ((WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply (l i)))
  have hp_eq (U : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)) :
      p ∘ testedWienerValues U u t aL = testedConnectionSamples U r φ a := by
    funext ω i
    have hi := congrFun hj i
    change u (j i) = r i at hi
    simp [p, t, aL, L, testedWienerValues, testedConnectionSamples, hi,
      WithLp.prod_inner_apply, Fin.append_left, Function.comp_apply]
  have hq_eq (U : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)) :
      q ∘ testedWienerValues U u t bR = testedHiggsSamples U s ψ b := by
    funext ω i
    have hi := congrFun hl i
    change u (l i) = s i at hi
    simp [q, t, bR, R, testedWienerValues, testedHiggsSamples, hi,
      WithLp.prod_inner_apply, Fin.append_right, Function.comp_apply]
  have hpair (U : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)) :
      Prod.map p q ∘ (fun ω => (testedWienerValues U u t aL ω,
          testedWienerValues U u t bR ω)) =
        fun ω => (testedConnectionSamples U r φ a ω, testedHiggsSamples U s ψ b ω) := by
    rw [← hp_eq U, ← hq_eq U]
    rfl
  have hmeas (y : Fin (c + h) → NoiseSpace 𝔤 V) :
      Measurable (testedWienerValues W u t y) :=
    hW.measurable_testedWienerValues u t y
  have hms (y : Fin (c + h) → NoiseSpace 𝔤 V) :
      Measurable (testedWienerValues (shiftNoise W τ) u t y) :=
    hW.measurable_testedWienerValues_shiftNoise hτ u t y
  rw [← hpair (shiftNoise W τ), ← Measure.map_map (hp.prodMap hq) ((hms aL).prodMk (hms bR)),
    map_restrict_testedWienerValues_components_shiftNoise hW hτ hfin hu h0 t L R hA,
    Measure.map_smul _ (hp.prodMap hq).aemeasurable, ← Measure.map_prod_map _ _ hp hq,
    Measure.map_map hp (hmeas aL), Measure.map_map hq (hmeas bR), hp_eq, hq_eq]

private abbrev ConnectionTest (𝔤 : Type*) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] :=
  ℝ≥0 × testFunctions × OneFormVal 𝔤

private noncomputable def readConnection (U : Ω → ℝ → TestDual (NoiseSpace 𝔤 V))
    (j : ConnectionTest 𝔤) (ω : Ω) : ℝ :=
  inner ℝ (U ω j.1 j.2.1).fst j.2.2

@[instance_reducible] private noncomputable def restartedConnectionHistory
    (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)) (τ : Ω → WithTop ℝ≥0) : MeasurableSpace Ω :=
  ⨆ j : ConnectionTest 𝔤, (borel ℝ).comap (readConnection (shiftNoise W τ) j)

private theorem measurable_readConnection_shiftNoise (hW : IsCylindricalWiener 𝓕 P W)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (j : ConnectionTest 𝔤) :
    Measurable (readConnection (shiftNoise W τ) j) := by
  let : MeasurableSpace (NoiseSpace 𝔤 V) := borel (NoiseSpace 𝔤 V)
  let : BorelSpace (NoiseSpace 𝔤 V) := ⟨rfl⟩
  have hc := (WithLp.continuous_fst 2 (OneFormVal 𝔤) V).inner (𝕜 := ℝ)
    (continuous_const : Continuous fun _ : NoiseSpace 𝔤 V => j.2.2)
  exact hc.measurable.comp (hW.measurable_shiftNoise hτ j.1 j.2.1)

private theorem measurable_testedHiggsSamples_shiftNoise (hW : IsCylindricalWiener 𝓕 P W)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (s : Fin h → ℝ≥0) (ψ : Fin h → testFunctions) (b : Fin h → V) :
    Measurable (testedHiggsSamples (shiftNoise W τ) s ψ b) := by
  let : MeasurableSpace (NoiseSpace 𝔤 V) := borel (NoiseSpace 𝔤 V)
  let : BorelSpace (NoiseSpace 𝔤 V) := ⟨rfl⟩
  apply Measurable.of_eval
  intro i
  have hc := (WithLp.continuous_snd 2 (OneFormVal 𝔤) V).inner (𝕜 := ℝ)
    (continuous_const : Continuous fun _ : NoiseSpace 𝔤 V => b i)
  exact hc.measurable.comp (hW.measurable_shiftNoise hτ (s i) (ψ i))

private theorem indep_testedHiggsSamples_connectionFuture (hW : IsCylindricalWiener 𝓕 P W)
    [IsProbabilityMeasure P] {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (s : Fin h → ℝ≥0) (ψ : Fin h → testFunctions) (b : Fin h → V) :
    Indep ((inferInstance : MeasurableSpace (Fin h → ℝ)).comap
      (testedHiggsSamples (shiftNoise W τ) s ψ b))
      (hτ.measurableSpace ⊔ restartedConnectionHistory W τ) P := by
  classical
  let C (j : ConnectionTest 𝔤) := (borel ℝ).comap (readConnection (shiftNoise W τ) j)
  let G (T : Finset (ConnectionTest 𝔤)) := hτ.measurableSpace ⊔ ⨆ j ∈ T, C j
  let XH := testedHiggsSamples (shiftNoise W τ) s ψ b
  have hmH := measurable_testedHiggsSamples_shiftNoise hW hτ s ψ b
  have hmC (j : ConnectionTest 𝔤) : C j ≤ mΩ :=
    measurable_iff_comap_le.mp (measurable_readConnection_shiftNoise hW hτ j)
  have hmG (T : Finset (ConnectionTest 𝔤)) : G T ≤ mΩ :=
    sup_le hτ.measurableSpace_le (iSup_le fun j => iSup_le fun _ => hmC j)
  have hmono : Monotone G := by
    intro T S h
    apply sup_le_sup_left _ _
    exact iSup_le fun j => iSup_le fun hj =>
      le_iSup_of_le j (le_iSup (fun _ : j ∈ S => C j) (h hj))
  have hs : hτ.measurableSpace ⊔ restartedConnectionHistory W τ = ⨆ T, G T := by
    apply le_antisymm
    · apply sup_le
      · exact le_iSup_of_le ∅ le_sup_left
      · apply iSup_le
        intro j
        exact le_iSup_of_le {j}
          ((le_iSup_of_le j (le_iSup (fun _ : j ∈ ({j} : Finset _) => C j)
            (Finset.mem_singleton_self j))).trans le_sup_right)
    · exact iSup_le fun T => sup_le_sup_left
        (iSup_le fun j => iSup_le fun _ => le_iSup C j) _
  rw [hs]
  apply (indep_iSup_of_monotone (m := G) (m1 := (inferInstance : MeasurableSpace
    (Fin h → ℝ)).comap XH) (μ := P) (fun T => ?_) hmG
    (measurable_iff_comap_le.mp hmH) hmono).symm
  let e := (Fintype.equivFin (↑T)).symm
  let D (i : Fin (Fintype.card (↑T))) := (e i).val
  let r (i : Fin (Fintype.card (↑T))) := (D i).1
  let φ (i : Fin (Fintype.card (↑T))) := (D i).2.1
  let a (i : Fin (Fintype.card (↑T))) := (D i).2.2
  let XC := testedConnectionSamples (shiftNoise W τ) r φ a
  have hmX : Measurable XC := Measurable.of_eval fun i =>
    measurable_readConnection_shiftNoise hW hτ (D i)
  have hm_le : G T ≤ hτ.measurableSpace ⊔
      (inferInstance : MeasurableSpace (Fin (Fintype.card (↑T)) → ℝ)).comap XC := by
    apply sup_le_sup_left _ _
    refine iSup_le fun j => iSup_le fun hj => ?_
    let i := e.symm ⟨j, hj⟩
    have hi : D i = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
    have hle := MeasurableSpace.comap_le_comap_pi (g := fun i ω => XC ω i) i
    change (borel ℝ).comap (readConnection (shiftNoise W τ) (D i)) ≤ _ at hle
    rw [hi] at hle
    exact hle
  have hPair {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :=
    map_restrict_testedSamples_components_shiftNoise hW hτ hfin r φ a s ψ b hA
  refine Indep.symm (indep_of_map_restrict_law (M := ⟨G T, hmG T⟩) hmH
    (ν := P.map (testedHiggsSamples W s ψ b)) ?_)
  intro A hA
  exact map_restrict_snd_of_productLaw (M := ⟨hτ.measurableSpace, hτ.measurableSpace_le⟩)
    hmX hmH (fun hA => hPair hA) (hm_le _ hA)

private theorem measurable_connectionValue_at_historyTime
    (hW : IsCylindricalWiener 𝓕 P W) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {d : Ω → ℝ≥0} (hd : Measurable[hτ.measurableSpace] d) (φ : testFunctions) :
    Measurable[hτ.measurableSpace ⊔ restartedConnectionHistory W τ, borel (OneFormVal 𝔤)]
      (fun ω => (shiftNoise W τ ω (d ω) φ).fst) := by
  have hcontinuous (ω : Ω) := hW.continuous_shiftNoise τ ω φ
  let : MeasurableSpace (OneFormVal 𝔤) := borel (OneFormVal 𝔤)
  let : BorelSpace (OneFormVal 𝔤) := ⟨rfl⟩
  let G := hτ.measurableSpace ⊔ restartedConnectionHistory W τ
  let U (t : ℝ≥0) (ω : Ω) := (shiftNoise W τ ω t φ).fst
  have hcU (ω : Ω) : Continuous fun t => U t ω :=
    (WithLp.continuous_fst 2 (OneFormVal 𝔤) V).comp (hcontinuous ω)
  let : MeasurableSpace Ω := G
  let b := stdOrthonormalBasis ℝ (OneFormVal 𝔤)
  have hU (t : ℝ≥0) : Measurable (U t) := by
    have heq : U t = fun ω => ∑ i, inner ℝ (U t ω) (b i) • b i := by
      funext ω
      symm
      calc
        _ = ∑ i, inner ℝ (b i) (U t ω) • b i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [real_inner_comm]
        _ = U t ω := b.sum_repr' _
    rw [heq]
    apply Finset.measurable_sum
    intro i _
    have hle : (borel ℝ).comap (readConnection (shiftNoise W τ) (t, φ, b i)) ≤ G :=
      (le_iSup (fun j : ConnectionTest 𝔤 =>
        (borel ℝ).comap (readConnection (shiftNoise W τ) j)) (t, φ, b i)).trans le_sup_right
    have hi : Measurable (readConnection (shiftNoise W τ) (t, φ, b i)) :=
      measurable_iff_comap_le.mpr hle
    exact hi.smul measurable_const
  have hj : Measurable (Function.uncurry U) :=
    measurable_uncurry_of_continuous_of_measurable hcU hU
  have hdel : Measurable d := hd.mono le_sup_left le_rfl
  exact hj.comp (hdel.prodMk measurable_id)

private theorem connectionPartialHistory_le_connectionFuture
    (hW : IsCylindricalWiener 𝓕 P W) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {d : Ω → ℝ≥0} (hd : Measurable[hτ.measurableSpace] d) :
    connectionPartialHistory hτ W d ≤ hτ.measurableSpace ⊔ restartedConnectionHistory W τ := by
  refine sup_le le_sup_left (iSup_le fun r => iSup_le fun φ => ?_)
  have hr : Measurable[hτ.measurableSpace] (fun ω => min r (d ω)) := by
    let : MeasurableSpace Ω := hτ.measurableSpace
    exact measurable_const.min hd
  exact measurable_iff_comap_le.mp (measurable_connectionValue_at_historyTime hW hτ hr φ)

private theorem map_restrict_testedHiggsSamples_connectionFuture
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (s : Fin h → ℝ≥0) (ψ : Fin h → testFunctions) (b : Fin h → V)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace ⊔ restartedConnectionHistory W τ] A) :
    (P.restrict A).map (testedHiggsSamples (shiftNoise W τ) s ψ b) =
      P A • P.map (testedHiggsSamples W s ψ b) := by
  let X := testedHiggsSamples (shiftNoise W τ) s ψ b
  have hmX : Measurable X := measurable_testedHiggsSamples_shiftNoise hW hτ s ψ b
  have hind := indep_testedHiggsSamples_connectionFuture hW hτ hfin s ψ b
  let Y := testedConnectionSamples (shiftNoise W τ) (c := 0)
    Fin.elim0 Fin.elim0 Fin.elim0
  have hmY : Measurable Y := Measurable.of_eval fun i => Fin.elim0 i
  have hpair {B : Set Ω} (hB : MeasurableSet[hτ.measurableSpace] B) :=
    map_restrict_testedSamples_components_shiftNoise hW hτ hfin
      (c := 0) Fin.elim0 Fin.elim0 Fin.elim0 s ψ b hB
  have huniv := map_restrict_snd_of_productLaw (M := ⟨hτ.measurableSpace, hτ.measurableSpace_le⟩)
    hmY hmX (fun hB => hpair hB) (@MeasurableSet.univ Ω _)
  have hmap : P.map X = P.map (testedHiggsSamples W s ψ b) := by simpa using huniv
  ext T hT
  rw [Measure.map_apply hmX hT, Measure.restrict_apply (hmX hT), Measure.smul_apply, smul_eq_mul,
    (Indep_iff _ _ P).mp hind _ _ ⟨T, hT, rfl⟩ hA,
    ← Measure.map_apply hmX hT, hmap, mul_comm]

/-- The Higgs component of the cylindrical path, evaluated against all scalar tests. -/
@[expose] noncomputable def testedHiggsPath
    (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V))
    (ω : Ω) (i : ℝ≥0 × testFunctions × V) : ℝ :=
  inner ℝ (W ω i.1 i.2.1).snd i.2.2

private theorem measurable_testedHiggsPath (hW : IsCylindricalWiener 𝓕 P W) :
    Measurable (testedHiggsPath W) := by
  let : MeasurableSpace (NoiseSpace 𝔤 V) := borel (NoiseSpace 𝔤 V)
  let : BorelSpace (NoiseSpace 𝔤 V) := ⟨rfl⟩
  apply Measurable.of_eval
  intro i
  have hc := (WithLp.continuous_snd 2 (OneFormVal 𝔤) V).inner (𝕜 := ℝ)
    (continuous_const : Continuous fun _ : NoiseSpace 𝔤 V => i.2.2)
  exact hc.measurable.comp ((hW.adapted i.1 i.2.1).mono (𝓕.le i.1) le_rfl)

private theorem measurable_testedHiggsPath_shiftNoise (hW : IsCylindricalWiener 𝓕 P W)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    Measurable (testedHiggsPath (shiftNoise W τ)) := by
  let : MeasurableSpace (NoiseSpace 𝔤 V) := borel (NoiseSpace 𝔤 V)
  let : BorelSpace (NoiseSpace 𝔤 V) := ⟨rfl⟩
  apply Measurable.of_eval
  intro i
  have hc := (WithLp.continuous_snd 2 (OneFormVal 𝔤) V).inner (𝕜 := ℝ)
    (continuous_const : Continuous fun _ : NoiseSpace 𝔤 V => i.2.2)
  exact hc.measurable.comp (hW.measurable_shiftNoise hτ i.1 i.2.1)

private theorem map_restrict_testedHiggsPath_connectionFuture
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace ⊔ restartedConnectionHistory W τ] A) :
    (P.restrict A).map (testedHiggsPath (shiftNoise W τ)) = P A • P.map (testedHiggsPath W) := by
  classical
  apply measure_eq_of_map_finset_restrict
  intro T
  let e := Fintype.equivFin (↑T)
  let r (i : Fin (Fintype.card (↑T))) := (e.symm i).val.1
  let φ (i : Fin (Fintype.card (↑T))) := (e.symm i).val.2.1
  let v (i : Fin (Fintype.card (↑T))) := (e.symm i).val.2.2
  let Q (x : Fin (Fintype.card (↑T)) → ℝ) (j : T) := x (e j)
  have hmQ : Measurable Q := Measurable.of_eval fun j => measurable_pi_apply (e j)
  have heq (U : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)) :
      Q ∘ testedHiggsSamples U r φ v = T.restrict ∘ testedHiggsPath U := by
    funext ω j
    simp [Q, testedHiggsSamples, testedHiggsPath, Function.comp_apply, r, φ, v, Finset.restrict]
  have hmX : Measurable (testedHiggsSamples W r φ v) :=
    Measurable.of_eval fun i => (measurable_pi_apply (e.symm i).val).comp
      (measurable_testedHiggsPath hW)
  rw [Measure.map_map (Finset.measurable_restrict T) (measurable_testedHiggsPath_shiftNoise hW hτ),
    Measure.map_smul _ (Finset.measurable_restrict T).aemeasurable,
    Measure.map_map (Finset.measurable_restrict T) (measurable_testedHiggsPath hW),
    ← heq (shiftNoise W τ), ← heq W,
    ← Measure.map_map hmQ (measurable_testedHiggsSamples_shiftNoise hW hτ r φ v),
    ← Measure.map_map hmQ hmX,
    map_restrict_testedHiggsSamples_connectionFuture hW hτ hfin r φ v hA,
    Measure.map_smul _ hmQ.aemeasurable]

/-- The full Higgs cylindrical law at the start of the step is unchanged after conditioning on
the previous stopped history and the connection observations through the planned midpoint. -/
theorem IsCylindricalWiener.map_restrict_testedHiggsPath_partialHistory
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {d : Ω → ℝ≥0} (hd : Measurable[hτ.measurableSpace] d)
    {A : Set Ω} (hA : MeasurableSet[connectionPartialHistory hτ W d] A) :
    (P.restrict A).map (testedHiggsPath (shiftNoise W τ)) = P A • P.map (testedHiggsPath W) :=
  map_restrict_testedHiggsPath_connectionFuture hW hτ hfin
    (connectionPartialHistory_le_connectionFuture hW hτ hd _ hA)

/-- The connection component of the cylindrical path, evaluated against all scalar tests. -/
@[expose] noncomputable def testedConnectionPath
    (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V))
    (ω : Ω) (j : ℝ≥0 × testFunctions × OneFormVal 𝔤) : ℝ :=
  inner ℝ (W ω j.1 j.2.1).fst j.2.2

omit mΩ [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem shiftNoise_add_stoppedDelay {τ : Ω → WithTop ℝ≥0} (d : Ω → ℝ≥0)
    (r : ℝ≥0) (ω : Ω) :
    shiftNoise W (fun ω => τ ω + (d ω : WithTop ℝ≥0)) ω r =
      shiftNoise W τ ω (↑(d ω + r) : ℝ) - shiftNoise W τ ω (d ω) := by
  by_cases h : τ ω = ⊤
  · have hp : τ ω + (d ω : WithTop ℝ≥0) = ⊤ := by rw [h, WithTop.top_add]
    unfold shiftNoise
    dsimp only
    rw [hp, h]
    change (0 : TestDual (NoiseSpace 𝔤 V)) = 0 - 0
    rw [sub_zero]
  · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp h
    have hp : τ ω + (d ω : WithTop ℝ≥0) = (↑(u + d ω) : WithTop ℝ≥0) := by
      rw [← hu]
      exact (WithTop.coe_add _ _).symm
    unfold shiftNoise
    dsimp only
    rw [hp, ← hu]
    change W ω ((↑(u + d ω) : ℝ) + r) - W ω (↑(u + d ω) : ℝ) =
      (W ω ((u : ℝ) + ↑(d ω + r)) - W ω u) - (W ω ((u : ℝ) + d ω) - W ω u)
    simp only [NNReal.coe_add, add_assoc, sub_sub_sub_cancel_right]

private theorem measurable_readConnection_at_historyTime
    (hW : IsCylindricalWiener 𝓕 P W) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {d : Ω → ℝ≥0} (hd : Measurable[hτ.measurableSpace] d) (j : testFunctions × OneFormVal 𝔤) :
    Measurable[hτ.measurableSpace ⊔ restartedConnectionHistory W τ] (fun ω =>
      readConnection (shiftNoise W τ) (d ω, j) ω) := by
  have h := measurable_connectionValue_at_historyTime hW hτ hd j.1
  let : MeasurableSpace (OneFormVal 𝔤) := borel (OneFormVal 𝔤)
  let : BorelSpace (OneFormVal 𝔤) := ⟨rfl⟩
  let G := hτ.measurableSpace ⊔ restartedConnectionHistory W τ
  let : MeasurableSpace Ω := G
  exact (continuous_id.inner
    (continuous_const : Continuous fun _ : OneFormVal 𝔤 => j.2)).measurable.comp h

private theorem measurable_testedConnectionPath_delayed_connectionFuture
    (hW : IsCylindricalWiener 𝓕 P W) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {d : Ω → ℝ≥0} (hd : Measurable[hτ.measurableSpace] d) :
    Measurable[hτ.measurableSpace ⊔ restartedConnectionHistory W τ]
      (testedConnectionPath (shiftNoise W (fun ω => τ ω + (d ω : WithTop ℝ≥0)))) := by
  have hdel (r : ℝ≥0) : Measurable[hτ.measurableSpace] (fun ω => d ω + r) := by
    let : MeasurableSpace Ω := hτ.measurableSpace
    exact hd.add_const r
  have hf (j : ConnectionTest 𝔤) :=
    measurable_readConnection_at_historyTime hW hτ (hdel j.1) j.2
  have hg (j : ConnectionTest 𝔤) :=
    measurable_readConnection_at_historyTime hW hτ hd j.2
  let G := hτ.measurableSpace ⊔ restartedConnectionHistory W τ
  let : MeasurableSpace Ω := G
  apply Measurable.of_eval
  intro j
  have heq : (fun ω =>
      testedConnectionPath (shiftNoise W (fun ω => τ ω + (d ω : WithTop ℝ≥0))) ω j) =
      fun ω => readConnection (shiftNoise W τ) (d ω + j.1, j.2) ω -
        readConnection (shiftNoise W τ) (d ω, j.2) ω := by
    funext ω
    unfold testedConnectionPath
    rw [shiftNoise_add_stoppedDelay, LinearMap.sub_apply, WithLp.sub_fst, inner_sub_left]
    rfl
  rw [heq]
  exact (hf j).sub (hg j)

private theorem map_restrict_testedConnectionPath_partialHistory
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {d : Ω → ℝ≥0} (hd : Measurable[hτ.measurableSpace] d)
    {A : Set Ω} (hA : MeasurableSet[connectionPartialHistory hτ W d] A) :
    (P.restrict A).map (testedConnectionPath (shiftNoise W (fun ω => τ ω + (d ω : WithTop ℝ≥0)))) =
      P A • P.map (testedConnectionPath W) := by
  let π : Ω → WithTop ℝ≥0 := fun ω => τ ω + (d ω : WithTop ℝ≥0)
  have hπ := stoppingTime_add_stoppedDelay hτ hd
  have hπfin : ∀ᵐ ω ∂P, π ω ≠ ⊤ :=
    hfin.mono fun ω hω => WithTop.add_ne_top.mpr ⟨hω, WithTop.coe_ne_top⟩
  let Q (x : (ℝ≥0 × testFunctions × NoiseSpace 𝔤 V) → ℝ) (j : ConnectionTest 𝔤) :=
    x (j.1, j.2.1, WithLp.toLp 2 (j.2.2, 0))
  have hmQ : Measurable Q := Measurable.of_eval fun j =>
    measurable_pi_apply (j.1, j.2.1, WithLp.toLp 2 (j.2.2, 0))
  have heq (U : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)) :
      Q ∘ testedWienerPath U = testedConnectionPath U := by
    funext ω j
    simp [Q, testedWienerPath, testedConnectionPath, WithLp.prod_inner_apply, Function.comp_apply]
  change (P.restrict A).map (testedConnectionPath (shiftNoise W π)) = _
  rw [← heq (shiftNoise W π), ← heq W,
    ← Measure.map_map hmQ (hW.measurable_testedWienerPath_shiftNoise hπ),
    ← Measure.map_map hmQ hW.measurable_testedWienerPath,
    hW.map_restrict_testedWienerPath_shiftNoise hπ hπfin
      (hW.connectionPartialHistory_le_delayed hτ hd _ hA),
    Measure.map_smul _ hmQ.aemeasurable]

/-- The connection path restarted at the planned midpoint and the Higgs path restarted at
the step start have their original joint product law after conditioning on the partial history. -/
theorem IsCylindricalWiener.map_restrict_testedComponentPaths_partialHistory
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {d : Ω → ℝ≥0} (hd : Measurable[hτ.measurableSpace] d)
    {A : Set Ω} (hA : MeasurableSet[connectionPartialHistory hτ W d] A) :
    (P.restrict A).map (fun ω =>
      (testedConnectionPath (shiftNoise W (fun ω => τ ω + (d ω : WithTop ℝ≥0))) ω,
        testedHiggsPath (shiftNoise W τ) ω)) =
      P A • (P.map (testedConnectionPath W)).prod (P.map (testedHiggsPath W)) := by
  have hle : hτ.measurableSpace ⊔ restartedConnectionHistory W τ ≤ mΩ :=
    sup_le hτ.measurableSpace_le (iSup_le fun j => measurable_iff_comap_le.mp
      (measurable_readConnection_shiftNoise hW hτ j))
  have h := map_restrict_historyKernel (M := ⟨_, hle⟩)
    (measurable_testedHiggsPath_shiftNoise hW hτ)
    (measurable_testedConnectionPath_delayed_connectionFuture hW hτ hd)
    (fun hB => map_restrict_testedHiggsPath_connectionFuture hW hτ hfin hB)
    (K := id) measurable_id (connectionPartialHistory_le_connectionFuture hW hτ hd _ hA)
  simpa only [id_eq, Measure.map_id, Measure.prod_smul_left,
    map_restrict_testedConnectionPath_partialHistory hW hτ hfin hd hA] using h

/-- A measurable test or kernel with a parameter chosen in the partial history sees the same
two noise laws as when its parameter is fixed and the noises are sampled independently. -/
theorem IsCylindricalWiener.map_restrict_historyKernel_partialHistory
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {d : Ω → ℝ≥0} (hd : Measurable[hτ.measurableSpace] d)
    {B Z : Type*} [MeasurableSpace B] [MeasurableSpace Z] {θ : Ω → B}
    (hθ : Measurable[connectionPartialHistory hτ W d] θ)
    {K : B × ((ℝ≥0 × testFunctions × OneFormVal 𝔤) → ℝ) ×
      ((ℝ≥0 × testFunctions × V) → ℝ) → Z} (hK : Measurable K)
    {A : Set Ω} (hA : MeasurableSet[connectionPartialHistory hτ W d] A) :
    (P.restrict A).map (fun ω => K (θ ω,
      testedConnectionPath (shiftNoise W (fun ω => τ ω + (d ω : WithTop ℝ≥0))) ω,
      testedHiggsPath (shiftNoise W τ) ω)) =
      (((P.restrict A).map θ).prod
        ((P.map (testedConnectionPath W)).prod (P.map (testedHiggsPath W)))).map K := by
  have hle : hτ.measurableSpace ⊔ restartedConnectionHistory W τ ≤ mΩ :=
    sup_le hτ.measurableSpace_le (iSup_le fun j => measurable_iff_comap_le.mp
      (measurable_readConnection_shiftNoise hW hτ j))
  have hpart := connectionPartialHistory_le_connectionFuture hW hτ hd
  have hconn :=
    (measurable_testedConnectionPath_delayed_connectionFuture hW hτ hd).mono hle le_rfl
  exact map_restrict_historyKernel (M := ⟨_, hpart.trans hle⟩)
    (hconn.prodMk (measurable_testedHiggsPath_shiftNoise hW hτ)) hθ
    (fun hB => hW.map_restrict_testedComponentPaths_partialHistory hτ hfin hd hB) hK hA

end ComponentPaths

end YangMillsGlobal
