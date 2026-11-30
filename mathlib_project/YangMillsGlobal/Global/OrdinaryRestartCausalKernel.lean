/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryCertificate
public import YangMillsGlobal.Global.OrdinaryRestart

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import YangMillsGlobal.Gauge.FourierDensity
import YangMillsGlobal.Global.MeasurableRestartState
import YangMillsGlobal.Global.OrdinaryRestartMeasurability

/-! # A measurable causal ordinary restart from rational checkpoints and tested limits -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- Internal (#100; H13). Abstract criterion for the measurable causal closed-step kernel. -/
@[expose] def measurable_causal_closedStep_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] (ϰ : ℝ) (χ ρ : ℝ → ℝ)
    (cap : X → ℝ≥0) (d : X → Prepared S) (Bext : X → ℝ → Torus2 → Conn),
    ∀ G : ℚ → Set (X × TestedWienerPath Noise),
    (∀ q, MeasurableSet (G q)) →
    (∀ b x x' (r : ℝ≥0), (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ r → x i = x' i) →
      ∀ q : ℚ, 0 < q → (q : ℝ) ≤ r → ((b, x) ∈ G q ↔ (b, x') ∈ G q)) →
    ∀ (Aapprox : ℕ → ℝ≥0 → X × TestedWienerPath Noise → TestDual Conn)
      (Happrox : ℕ → ℝ≥0 → X × TestedWienerPath Noise → TestDual V),
      (∀ m φ, Measurable[_, borel Conn]
        (fun y : ℝ≥0 × (X × TestedWienerPath Noise) => Aapprox m y.1 y.2 φ) ∧
        Measurable[_, borel V]
        (fun y : ℝ≥0 × (X × TestedWienerPath Noise) => Happrox m y.1 y.2 φ)) →
      (∀ b x x' (t : ℝ≥0), (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ t → x i = x' i) →
        ∀ m, Aapprox m t (b, x) = Aapprox m t (b, x') ∧
          Happrox m t (b, x) = Happrox m t (b, x')) →
      Measurable cap →
      ∃ (D : X × TestedWienerPath Noise → ℝ≥0)
        (A : ℝ≥0 → X × TestedWienerPath Noise → TestDual Conn)
        (H : ℝ≥0 → X × TestedWienerPath Noise → TestDual V),
        Measurable D ∧
        (∀ b x, D (b, x) = certifiedLifetime (cap b)
          (fun t => {x' | ∀ q : ℚ, 0 < q → (q : ℝ) < t → (b, x') ∈ G q}) x) ∧
        (∀ b x x' (r : ℝ≥0), (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ r → x i = x' i) →
          D (b, x) < r → D (b, x') < r) ∧
        (∀ φ, Measurable[_, borel Conn]
          (fun y : ℝ≥0 × (X × TestedWienerPath Noise) => A y.1 y.2 φ) ∧
          Measurable[_, borel V]
          (fun y : ℝ≥0 × (X × TestedWienerPath Noise) => H y.1 y.2 φ)) ∧
        (∀ b x x' (t : ℝ≥0), (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ t → x i = x' i) →
          A t (b, x) = A t (b, x') ∧ H t (b, x) = H t (b, x')) ∧
        (∀ b x t (a : TestDual Conn) (h : TestDual V),
          a ∈ negHolderSpace (-kappaOf ϰ) → h ∈ negHolderSpace (-kappaOf ϰ) →
          Tendsto (fun m => negHolderNorm (-kappaOf ϰ) (Aapprox m t (b, x) - a))
            atTop (𝓝 0) →
          Tendsto (fun m => negHolderNorm (-kappaOf ϰ) (Happrox m t (b, x) - h))
            atTop (𝓝 0) →
          A t (b, x) = a ∧ H t (b, x) = h) ∧
        ∀ b (w : ℝ → TestDual Noise) (x : TestedWienerPath Noise),
          (∀ q : ℚ, 0 < q → (q : ℝ) ≤ cap b →
            ((b, x) ∈ G q ↔ certifiedAt S ϰ (cap b) (Real.toNNReal q) χ ρ (d b) (Bext b) w)) →
          (∀ t t' : ℝ≥0, 0 < t' → t' ≤ t → t ≤ cap b →
            certifiedAt S ϰ (cap b) t χ ρ (d b) (Bext b) w →
            certifiedAt S ϰ (cap b) t' χ ρ (d b) (Bext b) w) →
          D (b, x) = ordinaryLifetime S ϰ (cap b) χ ρ (d b) (Bext b) w

/-- Internal (#100; H13). Every positive rational checkpoint strictly before the horizon holds. -/
private def rationalCheckpoints {Ω : Type*} (G : ℚ → Set Ω) (t : ℝ≥0) : Set Ω :=
  {y | ∀ q : ℚ, 0 < q → (q : ℝ) < t → y ∈ G q}

/-- Internal (#100; H13). The checkpoint event is a countable intersection. -/
private theorem measurableSet_rationalCheckpoints {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {G : ℚ → Set Ω} (hG : ∀ q, MeasurableSet[mΩ] (G q)) (t : ℝ≥0) :
    MeasurableSet[mΩ] (rationalCheckpoints G t) := by
  classical
  let C (q : ℚ) : Set Ω := if 0 < q ∧ (q : ℝ) < t then G q else univ
  have hC (q : ℚ) : MeasurableSet[mΩ] (C q) := by
    dsimp [C]
    split_ifs
    · exact hG q
    · exact MeasurableSet.univ
  have heq : rationalCheckpoints G t = ⋂ q, C q := by
    ext y
    simp only [rationalCheckpoints, mem_ofPred_eq, mem_iInter]
    constructor
    · intro h q
      by_cases hq : 0 < q ∧ (q : ℝ) < t
      · simpa only [C, ite_eq_left hq] using h q hq.1 hq.2
      · simp [C, hq]
    · intro h q hq0 hqt
      simpa only [C, ite_eq_left (And.intro hq0 hqt)] using h q
  rw [heq]
  exact MeasurableSet.iInter hC

/-- Internal (#100; H13). Shortening the horizon drops checkpoints. -/
private theorem rationalCheckpoints_mono_horizon {Ω : Type*} {G : ℚ → Set Ω}
    {t u : ℝ≥0} (htu : t ≤ u) : rationalCheckpoints G u ⊆ rationalCheckpoints G t :=
  fun _ h q hq0 hqt => h q hq0 (hqt.trans_le (NNReal.coe_le_coe.mpr htu))

/-- Internal (#100; H13). The checkpoint and downward-closed certificate suprema agree. -/
private theorem certifiedLifetime_rationalCheckpoints_eq {Ω : Type*}
    {G : ℚ → Set Ω} {good : ℝ≥0 → Set Ω} {y : Ω} {cap : ℝ≥0}
    (hG : ∀ q : ℚ, 0 < q → (q : ℝ) ≤ cap → (y ∈ G q ↔ y ∈ good (Real.toNNReal q)))
    (hdown : ∀ t t' : ℝ≥0, 0 < t' → t' ≤ t → t ≤ cap → y ∈ good t → y ∈ good t') :
    certifiedLifetime cap (rationalCheckpoints G) y = certifiedLifetime cap good y := by
  apply le_antisymm
  · apply csSup_le'
    intro t (ht : 0 < t ∧ t ≤ cap ∧ y ∈ rationalCheckpoints G t)
    by_contra! hlt
    obtain ⟨q, hqD, hqt⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hlt)
    have hq0' : 0 < (q : ℝ) := (NNReal.coe_nonneg _).trans_lt hqD
    have hq0 : 0 < q := by exact_mod_cast hq0'
    have hqcap := hqt.le.trans (NNReal.coe_le_coe.mpr ht.2.1)
    have hqc := Real.coe_toNNReal (q : ℝ) hq0'.le
    have hcert := (hG q hq0 hqcap).mp (ht.2.2 q hq0 hqt)
    have hle := le_certifiedLifetime (Real.toNNReal_pos.mpr hq0')
      (NNReal.coe_le_coe.mp (hqc.symm ▸ hqcap)) hcert
    exact hqD.not_ge (hqc ▸ NNReal.coe_le_coe.mpr hle)
  · apply csSup_le'
    intro t (ht : 0 < t ∧ t ≤ cap ∧ y ∈ good t)
    refine le_certifiedLifetime ht.1 ht.2.1 ?_
    intro q hq0 hqt
    have hq0' : 0 < (q : ℝ) := by exact_mod_cast hq0
    have hqc := Real.coe_toNNReal (q : ℝ) hq0'.le
    exact (hG q hq0 (hqt.le.trans (NNReal.coe_le_coe.mpr ht.2.1))).mpr
      (hdown t _ (Real.toNNReal_pos.mpr hq0') (NNReal.coe_le_coe.mp (hqc.symm ▸ hqt.le))
        ht.2.1 ht.2.2)

section Limits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Internal (#100; H13). A tested coefficient recovered from time-one heat flow is bounded by
the extended negative Hölder norm, with a constant depending on the test's frequency. -/
private theorem norm_coefficient_le_negHolderNorm {α : ℝ} {u : TestDual E}
    (hN : negHolderNorm α u ≠ ⊤) {θ : Torus2 → ℝ} (hθ : ∀ x, |θ x| ≤ 1)
    (c : E) (L : ℝ) (hrec : IsDistribution u →
      ∫ x, θ x • heatFlow 1 u x = Real.exp (-L) • c) :
    ‖c‖ ≤ (Real.exp L * (volume : Measure Torus2).real univ) *
      (negHolderNorm α u).toReal := by
  have hfin : α < 0 ∧ IsDistribution u := by
    by_contra h
    exact hN (by simp [negHolderNorm, h])
  have hheat (x : Torus2) : ‖heatFlow 1 u x‖ ≤ (negHolderNorm α u).toReal := by
    have h := le_negHolderNorm_of_isDistribution hfin.1 hfin.2 ⟨zero_lt_one, le_rfl⟩ x
    rw [Real.one_rpow, ENNReal.ofReal_one, one_mul, ← ofReal_norm,
      ENNReal.ofReal_le_iff_le_toReal hN] at h
    exact h
  have hint := norm_integral_le_of_norm_le_const (μ := (volume : Measure Torus2))
    (ae_of_all _ fun x => calc
      ‖θ x • heatFlow 1 u x‖ = |θ x| * ‖heatFlow 1 u x‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * (negHolderNorm α u).toReal :=
        mul_le_mul (hθ x) (hheat x) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _)
  rw [hrec hfin.2, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hint
  calc
    ‖c‖ = Real.exp L * (Real.exp (-L) * ‖c‖) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le).trans_eq (by ac_rfl)

/-- Internal (#100; H13). Norm convergence implies convergence against a mode whenever its
coefficient is recovered from the time-one heat flow. -/
private theorem tendsto_coefficient_of_negHolderNorm {α : ℝ} {u : ℕ → TestDual E}
    {a : TestDual E} (hN : Tendsto (fun m => negHolderNorm α (u m - a)) atTop (𝓝 0))
    (φ : testFunctions) {θ : Torus2 → ℝ} (hθ : ∀ x, |θ x| ≤ 1) (L : ℝ)
    (hrec : ∀ {v : TestDual E}, IsDistribution v →
      ∫ x, θ x • heatFlow 1 v x = Real.exp (-L) • v φ) :
    Tendsto (fun m => u m φ) atTop (𝓝 (a φ)) := by
  have hReal : Tendsto (fun m => (negHolderNorm α (u m - a)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hN
  have hEval : Tendsto (fun m => (u m - a) φ) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun m => (Real.exp L * (volume : Measure Torus2).real univ) *
      (negHolderNorm α (u m - a)).toReal) ?_ ?_
    · filter_upwards [hN.eventually (Iio_mem_nhds ENNReal.zero_lt_top)] with m hm
      exact norm_coefficient_le_negHolderNorm (mem_Iio.mp hm).ne hθ _ L hrec
    · simpa only [mul_zero] using hReal.const_mul (Real.exp L * (volume : Measure Torus2).real univ)
  simpa only [zero_add, LinearMap.sub_apply, sub_add_cancel] using
    hEval.add (tendsto_const_nhds (x := a φ))

variable {Y X : Type*}

/-- Internal (#100; H13). Extend the Fourier reconstructions of the basis evaluations linearly. -/
private noncomputable def testedClosedStepLimit
    (F : ℕ → X × TestedWienerPath Y → TestDual E) (y : X × TestedWienerPath Y) : TestDual E :=
  let b := Module.Basis.ofVectorSpace ℝ testFunctions
  b.constr ℝ fun i => ∑' k : Fin 2 → ℤ,
    (2 * Real.pi)⁻¹ ^ 2 •
      (testCosCoeff (b i) k • restartLimitKernel (fun m z => F m z (trigCos k)) y +
        testSinCoeff (b i) k • restartLimitKernel (fun m z => F m z (trigSin k)) y)

/-- Internal (#100; H13). Equal sequences give the same tested restart limit. -/
private theorem testedClosedStepLimit_congr {F : ℕ → X × TestedWienerPath Y → TestDual E}
    {y y' : X × TestedWienerPath Y} (hF : ∀ m, F m y = F m y') :
    testedClosedStepLimit F y = testedClosedStepLimit F y' := by
  have hlimit (φ : testFunctions) : restartLimitKernel (fun m z => F m z φ) y =
      restartLimitKernel (fun m z => F m z φ) y' := by
    have hseq : (fun m => F m y φ) = fun m => F m y' φ :=
      funext fun m => congrArg (fun v : TestDual E => v φ) (hF m)
    classical
    change (if ∃ v : E, Tendsto (fun m => F m y φ) atTop (𝓝 v)
      then limUnder atTop (fun m => F m y φ) else 0) =
      (if ∃ v : E, Tendsto (fun m => F m y' φ) atTop (𝓝 v)
      then limUnder atTop (fun m => F m y' φ) else 0)
    rw [hseq]
  simp only [testedClosedStepLimit, hlimit]

variable [MeasurableSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [CompleteSpace E] [SecondCountableTopology E]

/-- Internal (#100; H13). Each test evaluation is a finite combination of measurable series. -/
private theorem measurable_testedClosedStepLimit
    {F : ℕ → X × TestedWienerPath Y → TestDual E}
    (hF : ∀ m φ, Measurable[_, borel E] (fun y => F m y φ)) (φ : testFunctions) :
    Measurable[_, borel E] (fun y => testedClosedStepLimit F y φ) := by
  borelize E
  simp only [testedClosedStepLimit, Module.Basis.constr_apply, Finsupp.sum]
  apply Finset.measurable_fun_sum
  intro i _
  apply Measurable.const_smul
  apply Measurable.tsum
  intro k
  refine Measurable.const_smul (Measurable.add ?_ ?_) _
  · exact (measurable_restartLimitKernel fun m => hF m (trigCos k)).const_smul _
  · exact (measurable_restartLimitKernel fun m => hF m (trigSin k)).const_smul _

/-- Internal (#100; H13). The reconstructed linear map agrees with a negative Hölder limit. -/
private theorem testedClosedStepLimit_eq_of_negHolderNorm
    {F : ℕ → X × TestedWienerPath Y → TestDual E} {y : X × TestedWienerPath Y}
    {α : ℝ} {a : TestDual E} (ha : IsDistribution a)
    (hN : Tendsto (fun m => negHolderNorm α (F m y - a)) atTop (𝓝 0)) :
    testedClosedStepLimit F y = a := by
  borelize E
  have hcos (k : Fin 2 → ℤ) : restartLimitKernel (fun m z => F m z (trigCos k)) y =
      a (trigCos k) := by
    apply restartLimitKernel_eq_of_tendsto
    refine tendsto_coefficient_of_negHolderNorm hN (trigCos k)
      (θ := fun x => Real.Angle.cos (freqAngle k x)) ?_
      ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) (fun hv => ?_)
    · intro x
      exact Real.Angle.induction_on (freqAngle k x) fun θ => by
        rw [Real.Angle.cos_coe]
        exact Real.abs_cos_le_one θ
    · simpa only [neg_mul, one_mul] using hv.integral_cos_smul_heatFlow zero_lt_one k
  have hsin (k : Fin 2 → ℤ) : restartLimitKernel (fun m z => F m z (trigSin k)) y =
      a (trigSin k) := by
    apply restartLimitKernel_eq_of_tendsto
    refine tendsto_coefficient_of_negHolderNorm hN (trigSin k)
      (θ := fun x => Real.Angle.sin (freqAngle k x)) ?_
      ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) (fun hv => ?_)
    · intro x
      exact Real.Angle.induction_on (freqAngle k x) fun θ => by
        rw [Real.Angle.sin_coe]
        exact Real.abs_sin_le_one θ
    · simpa only [neg_mul, one_mul] using hv.integral_sin_smul_heatFlow zero_lt_one k
  unfold testedClosedStepLimit
  apply Module.Basis.constr_eq
  intro i
  let φ := Module.Basis.ofVectorSpace ℝ testFunctions i
  simp only [hcos, hsin, ← map_smul, ← map_add]
  change (∑' k, a (testFourierTerm φ k)) = a φ
  refine HasSum.tsum_eq (L := SummationFilter.unconditional _) ?_
  obtain ⟨j, C, hC⟩ := ha
  change Tendsto (fun s : Finset (Fin 2 → ℤ) => ∑ k ∈ s, a (testFourierTerm φ k))
    atTop (𝓝 (a φ))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (g := fun s =>
    C * cNorm j ((φ : Torus2 → ℝ) - ∑ k ∈ s, (testFourierTerm φ k : Torus2 → ℝ)))
    (fun _ => norm_nonneg _) (fun s => ?_) ?_
  · rw [norm_sub_rev]
    simpa only [map_sub, map_sum, Submodule.coe_sub, Submodule.coe_sum] using
      hC (φ - ∑ k ∈ s, testFourierTerm φ k)
  · simpa only [mul_zero] using (tendsto_cNorm_sub_sum_testFourierTerm φ j).const_mul C

end Limits

/-- Internal (#100; H13). Checkpoints give the duration and tested limits give both fields. -/
theorem measurable_causal_closedStep_internal_thm (S : YMHSetting n 𝔤 V) :
    measurable_causal_closedStep_internal S := by
  intro X mX ϰ χ ρ cap d Bext G hG hGcausal Aapprox Happrox hMeas hCausal hcap
  let D (y : X × TestedWienerPath Noise) := certifiedLifetime (cap y.1) (rationalCheckpoints G) y
  let FA (m : ℕ) (z : (ℝ≥0 × X) × TestedWienerPath Noise) := Aapprox m z.1.1 (z.1.2, z.2)
  let FH (m : ℕ) (z : (ℝ≥0 × X) × TestedWienerPath Noise) := Happrox m z.1.1 (z.1.2, z.2)
  refine ⟨D, fun t y => testedClosedStepLimit FA ((t, y.1), y.2),
    fun t y => testedClosedStepLimit FH ((t, y.1), y.2), ?_, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact measurable_certifiedLifetime (hcap.comp measurable_fst)
      (fun q _ => measurableSet_rationalCheckpoints hG (Real.toNNReal q))
      (fun _ _ _ _ htu _ h => rationalCheckpoints_mono_horizon htu h)
  · intro b x x' r hagree hlt
    refine certifiedLifetime_lt_of_good_iff (good := rationalCheckpoints G)
      (fun _ _ _ htu _ h => rationalCheckpoints_mono_horizon htu h) ?_ hlt
    intro t _ htr
    have hG' (q : ℚ) (hq : 0 < q) (hqt : (q : ℝ) < t) :=
      hGcausal b x x' r hagree q hq (hqt.le.trans (NNReal.coe_le_coe.mpr htr.le))
    exact ⟨fun h q hq hqt => (hG' q hq hqt).mp (h q hq hqt),
      fun h q hq hqt => (hG' q hq hqt).mpr (h q hq hqt)⟩
  · let pack (y : ℝ≥0 × (X × TestedWienerPath Noise)) := ((y.1, y.2.1), y.2.2)
    let unpack (z : (ℝ≥0 × X) × TestedWienerPath Noise) := (z.1.1, (z.1.2, z.2))
    have hp : Measurable pack :=
      (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
    have hu : Measurable unpack :=
      measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
    intro φ
    exact ⟨(measurable_testedClosedStepLimit (F := FA)
        (fun m ψ => (hMeas m ψ).1.comp hu) φ).comp hp,
      (measurable_testedClosedStepLimit (F := FH)
        (fun m ψ => (hMeas m ψ).2.comp hu) φ).comp hp⟩
  · intro b x x' t hagree
    exact ⟨testedClosedStepLimit_congr (fun m => (hCausal b x x' t hagree m).1),
      testedClosedStepLimit_congr (fun m => (hCausal b x x' t hagree m).2)⟩
  · intro b x t a h ha hh hA hH
    exact ⟨testedClosedStepLimit_eq_of_negHolderNorm ha.1 hA,
      testedClosedStepLimit_eq_of_negHolderNorm hh.1 hH⟩
  · intro b w x hcompat hdown
    let good (t : ℝ≥0) : Set (X × TestedWienerPath Noise) :=
      {y | certifiedAt S ϰ (cap y.1) t χ ρ (d y.1) (Bext y.1) w}
    exact certifiedLifetime_rationalCheckpoints_eq (good := good) hcompat hdown

end YangMillsGlobal

end
