/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundMild
public import YangMillsGlobal.YMFlow.RoughBackgroundNormalizedForce
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.InvNorm.GaugeInvNormMeasurability
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Measurable selection of the initial rough flat mild slab -/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace YangMillsGlobal

/-- Internal (#100; H7 measurable preparation). Enumeration of absolute dyadic lengths in
decreasing order. -/
@[expose] noncomputable def absoluteDyadic_internal (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

/-- Internal (#100; H7 measurable preparation). Positivity of every candidate absolute length. -/
theorem absoluteDyadic_pos_internal (k : ℕ) : 0 < absoluteDyadic_internal k := by
  unfold absoluteDyadic_internal
  positivity

/-- Internal (#100; H7 measurable preparation). Every candidate fits in the unit interval. -/
theorem absoluteDyadic_le_one_internal (k : ℕ) : absoluteDyadic_internal k ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

/-- Internal (#100; H7 measurable preparation). Fixed-index measurable selection, with the
exact first passing test. -/
theorem measurable_firstPassingIndex_internal {P : Type*} [MeasurableSpace P]
    (test : P → ℕ → Prop) (hex : ∀ p, ∃ k, test p k)
    (hm : ∀ k, MeasurableSet {p | test p k}) :
    ∃ k : P → ℕ, Measurable k ∧
      ∀ p, test p (k p) ∧ ∀ j < k p, ¬ test p j := by
  classical
  exact ⟨fun p => Nat.find (hex p), measurable_find hex hm,
    fun p => ⟨Nat.find_spec (hex p), fun _ hj => Nat.find_min (hex p) hj⟩⟩

section MeasurableInitialSlab

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

local notation "Values" => C(Torus2, E)
local notation "Directions" => ((Fin 2 → ℝ) →L[ℝ] E)
local notation "Jets" => TorusJetFields E
local notation "UnitSlab" => Icc (0 : ℝ) 1
local notation "Slab" k => Icc (0 : ℝ) (absoluteDyadic_internal k)

/-- Internal (#100; H7 measurable preparation). Operator norm on spatial derivatives. -/
noncomputable local instance jetDirectionGroup : NormedAddCommGroup Directions :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

/-- Internal (#100; H7 measurable preparation). Real normed space of spatial derivatives. -/
noncomputable local instance jetDirectionSpace : NormedSpace ℝ Directions :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

/-- Internal (#100; H7 measurable preparation). Real normed space of spatial values. -/
noncomputable local instance jetValueSpace : NormedSpace ℝ Values := inferInstance

/-- Internal (#100; H7 measurable preparation). Sup norm on spatial derivative fields. -/
noncomputable local instance jetDerivativeGroup :
    NormedAddCommGroup C(Torus2, Directions) := inferInstance

/-- Internal (#100; H7 measurable preparation). Real normed space of spatial derivative fields. -/
noncomputable local instance jetDerivativeSpace :
    NormedSpace ℝ C(Torus2, Directions) := inferInstance

/-- Internal (#100; H7 measurable preparation). Product norm on first jet fields. -/
noncomputable local instance jetFieldsGroup : NormedAddCommGroup Jets := inferInstance

/-- Internal (#100; H7 measurable preparation). Real normed space of first jet fields. -/
noncomputable local instance jetFieldsSpace : NormedSpace ℝ Jets := inferInstance

/-- Internal (#100; H7 measurable preparation). Real normed space of slab value paths. -/
noncomputable local instance slabValuesSpace (T : ℝ) :
    NormedSpace ℝ C(Icc (0 : ℝ) T, Values) := inferInstance

/-- Internal (#100; H7 measurable preparation). Real normed space of slab jet paths. -/
noncomputable local instance slabJetsSpace (T : ℝ) :
    NormedSpace ℝ C(Icc (0 : ℝ) T, Jets) := inferInstance

/-- Internal (#100; H7 measurable preparation). Sup norm on slab jet paths. -/
noncomputable local instance slabJetsGroup (T : ℝ) :
    NormedAddCommGroup C(Icc (0 : ℝ) T, Jets) := inferInstance

/-- Internal (#100; H7 measurable preparation). Operator norm of the slab Duhamel map. -/
noncomputable local instance slabDuhamelNorm (T : ℝ) :
    Norm (C(Icc (0 : ℝ) T, Values) →L[ℝ] C(Icc (0 : ℝ) T, Jets)) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ)

/-- Internal (#100; H7 measurable preparation). Measurability at a fixed heat time and point
uses only the tested Fourier coefficients. -/
private theorem measurable_roughSlab_heatFlow {P : Type*} [mP : MeasurableSpace P]
    [SecondCountableTopology E] [mE : MeasurableSpace E] [BorelSpace E]
    (u : P → TestDual E) (hu : ∀ φ, Measurable[mP, mE] fun p => u p φ)
    (t : ℝ) (x : Torus2) : Measurable[mP, mE] fun p => heatFlow t (u p) x := by
  unfold heatFlow
  apply Measurable.const_smul
  apply Measurable.tsum
  intro j
  exact (((hu (trigCos j)).const_smul _).add ((hu (trigSin j)).const_smul _)).const_smul _

/-- Internal (#100; H7 measurable preparation). Tested measurability reconstructs the weighted
free jet on the unit interval. -/
private theorem exists_measurable_roughSlab_unitDatum {P : Type*} [mP : MeasurableSpace P]
    [SecondCountableTopology E] [mE : MeasurableSpace E] [BorelSpace E]
    {κ : ℝ} (hκ : 0 < κ) (u : P → TestDual E) (hu : ∀ p, u p ∈ negHolderSpace (-κ))
    (hum : ∀ φ, Measurable[mP, mE] fun p => u p φ) :
    ∃ (A : P → C(UnitSlab, Jets)) (J : P → UnitSlab → torusC1Submodule E),
      Measurable A ∧ ∀ p, A p ⟨0, le_rfl, zero_le_one⟩ = 0 ∧
        ∀ t, A p t = roughJetWeight (κ / 2) t (J p t) ∧
          (0 < (t : ℝ) → ∀ x, (J p t).1.1 x = heatFlow t (u p) x) := by
  choose J A hA₀ hAJ hJ using
    fun p => exists_weighted_flatHeatFirstJetDatum hκ zero_le_one le_rfl (hu p)
  refine ⟨A, J, ContinuousMap.measurable_iff_eval.mpr fun t => ?_,
    fun p => ⟨hA₀ p, fun t => ⟨hAJ p t, hJ p t⟩⟩⟩
  rcases eq_or_lt_of_le t.2.1 with ht | ht
  · have ht' : t = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext ht.symm
    simp only [ht', hA₀]
    exact measurable_const
  · let F (p : P) (x : Torus2) := (J p t).1.1 x
    have hF (x : Torus2) : Measurable[mP, mE] (fun p => F p x) := by
      simpa only [F, hJ _ _ ht] using measurable_roughSlab_heatFlow u hum t x
    have hDiff (p : P) : Differentiable ℝ (F p ∘ torusProj) :=
      fun y => ((J p t).2 y).differentiableAt
    have hDeriv (x : Torus2) :
        Measurable[mP, borel Directions] fun p => (J p t).1.2 x := by
      have heq (p : P) : (J p t).1.2 x = torusSpatialDerivative (F p) x := by
        obtain ⟨y, rfl⟩ := torusProj_surjective x
        exact ((J p t).2 y).fderiv.symm.trans (torusSpatialDerivative_proj (hDiff p y)).symm
      simp only [heq, torusSpatialDerivative]
      apply Finset.measurable_sum
      intro j _
      exact ((ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) E)
        (ContinuousLinearMap.proj j)).continuous.measurable.comp
          (measurable_torusPartial hF hDiff j x)
    simp only [hAJ, roughJetWeight]
    exact ((ContinuousMap.measurable_iff_eval.mpr hF).const_smul ((t : ℝ) ^ (κ / 2))).prodMk
      ((ContinuousMap.measurable_iff_eval.mpr hDeriv).const_smul ((t : ℝ) ^ (κ / 2 + 1 / 2)))

omit [CompleteSpace E] in
/-- Internal (#100; H7 measurable preparation). Moving cap times are measurable under
evaluation of the continuous forcing. -/
private theorem measurable_roughSlab_force {P : Type*} [mP : MeasurableSpace P]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (N : P → C(UnitSlab × Jets, Values))
    (hN : ∀ z, Measurable[mP, borel Values] fun p => N p z) :
    Measurable fun z : P × (UnitSlab × Jets) => N z.1 z.2 := by
  have hm := measurable_uncurry_of_continuous_of_measurable
    (u := fun z p => N p z) (fun p => (N p).continuous) hN
  exact hm.comp measurable_swap

/-- Internal (#100; H7 measurable preparation). The fixed-length branch solves the mild
equation with forcing evaluated at physical time divided by the sample's cap. -/
private theorem exists_measurable_roughSlab_branch {P : Type*} [mP : MeasurableSpace P]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {d : ℝ}
    (T₀ L : P → ℝ) (hTm : Measurable T₀) (hT : ∀ p, 0 < T₀ p)
    (hd : ∀ p, d ≤ T₀ p) (hL : ∀ p, 0 ≤ L p)
    (Q : C(Icc (0 : ℝ) d, Values) →L[ℝ] C(Icc (0 : ℝ) d, Jets))
    (A : P → C(Icc (0 : ℝ) d, Jets)) (hAm : Measurable A)
    (N : P → C(UnitSlab × Jets, Values))
    (hNm : Measurable fun z : P × (UnitSlab × Jets) => N z.1 z.2)
    (hN₀ : ∀ p t, N p (t, 0) = 0)
    (hLip : ∀ p t u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ‖N p (t, u) - N p (t, v)‖ ≤ L p * ‖u - v‖)
    (hBall : ∀ p, ‖A p‖ + ‖Q‖ * L p ≤ 1) (hSmall : ∀ p, ‖Q‖ * L p < 1) :
    ∃ (v : P → C(Icc (0 : ℝ) d, Jets)) (g : P → C(Icc (0 : ℝ) d, Values)),
      Measurable v ∧ Measurable g ∧
      (∀ p, ‖v p‖ ≤ 1 ∧ v p = A p + Q (g p)) ∧
      ∀ p (s : Icc (0 : ℝ) d), ∃ t : UnitSlab,
        (t : ℝ) = (s : ℝ) / T₀ p ∧ g p s = N p (t, v p s) := by
  let cap (p : P) (s : Icc (0 : ℝ) d) := projIcc 0 1 zero_le_one ((s : ℝ) / T₀ p)
  have hcap (p : P) (s : Icc (0 : ℝ) d) : (cap p s : ℝ) = (s : ℝ) / T₀ p := by
    apply congrArg Subtype.val (projIcc_of_mem zero_le_one _)
    exact ⟨div_nonneg s.2.1 (hT p).le, (div_le_one (hT p)).2 (s.2.2.trans (hd p))⟩
  have hcapm (s : Icc (0 : ℝ) d) : Measurable fun p => cap p s :=
    continuous_projIcc.measurable.comp (measurable_const.div hTm)
  let N' (p : P) : C(Icc (0 : ℝ) d × Jets, Values) :=
    (N p).comp ⟨fun z => (cap p z.1, z.2),
      (continuous_projIcc.comp ((continuous_subtype_val.comp continuous_fst).div_const _)).prodMk
        continuous_snd⟩
  have hN'm (z : Icc (0 : ℝ) d × Jets) : Measurable fun p => N' p z :=
    hNm.comp (measurable_id.prodMk ((hcapm z.1).prodMk measurable_const))
  obtain ⟨v, hvm, hv⟩ := measurable_slabMildPath_of_lipschitz_internal
    (fun _ => 1) L (fun _ => zero_le_one) hL (fun _ => Q) A N'
    (fun _ => measurable_const) hAm hN'm (fun p s => hN₀ p (cap p s))
    (fun p s => hLip p (cap p s)) (fun p => by simpa only [mul_one] using hBall p) hSmall
  let g (p : P) := (N' p).comp ((ContinuousMap.id _).prodMk (v p))
  have hgm : Measurable g := ContinuousMap.measurable_iff_eval.mpr fun s =>
    hNm.comp (measurable_id.prodMk ((hcapm s).prodMk ((ContinuousMap.measurable_eval s).comp hvm)))
  exact ⟨v, g, hvm, hgm, fun p => ⟨(hv p).1, (hv p).2.1⟩,
    fun p s => ⟨cap p s, hcap p s, rfl⟩⟩

omit [CompleteSpace E] in
/-- Internal (#100; H7 measurable preparation). Tested representation of a jointly measurable
continuous spatial field is measurable. -/
private theorem measurable_roughSlab_represented {X : Type*} [mX : MeasurableSpace X]
    [SecondCountableTopology E] [mE : MeasurableSpace E] [BorelSpace E]
    (F : X → Values) (hF : Measurable F) (φ : testFunctions) :
    Measurable[mX, mE] fun z => torusContinuousTestDual (F z) φ := by
  have hm : Measurable[mX.prod inferInstance, mE] (fun z : X × Torus2 => F z.1 z.2) :=
    continuous_eval.measurable.comp ((hF.comp measurable_fst).prodMk measurable_snd)
  have hg := ((continuous_testFunction φ).measurable.comp measurable_snd).smul hm
  exact (hg.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Torus2))).measurable

/-- Internal (#100; H7 measurable preparation). Measurable form of the initial rough flat
mild solver. The forcing `N` uses cap-normalized time. The selected paths `U` and `f`
use slab-normalized time. -/
theorem measurable_roughFlatMild_internal
    {P : Type*} [MeasurableSpace P] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {κ b : ℝ}
    (hκ : 0 < κ) (hb : b < 1)
    (T₀ L : P → ℝ) (hT₀ : ∀ p, 0 < T₀ p) (_hT₁ : ∀ p, T₀ p ≤ 1)
    (hL : ∀ p, 0 ≤ L p) (hTm : Measurable T₀) (hLm : Measurable L)
    (u₀ : P → TestDual E) (hu₀ : ∀ p, u₀ p ∈ negHolderSpace (-κ))
    (hu₀m : ∀ φ, Measurable fun p => u₀ p φ)
    (N : P → C(UnitSlab × Jets, Values))
    (hNm : ∀ z, Measurable fun p => N p z) (hN₀ : ∀ p t, N p (t, 0) = 0)
    (hLip : ∀ p t u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ‖N p (t, u) - N p (t, v)‖ ≤ L p * ‖u - v‖) :
  ∃ C : ℝ, 0 ≤ C ∧
  ∃ Q : ∀ k : ℕ, C(Slab k, Values) →L[ℝ] C(Slab k, Jets),
    (∀ k, ‖Q k‖ ≤ C * (absoluteDyadic_internal k) ^ (1 + κ / 2 - b)) ∧
    (∀ k (f : C(Slab k, Values)) (t : Slab k),
      Q k f t = roughJetWeight (κ / 2) t
        (roughFlatJetDuhamel (absoluteDyadic_pos_internal k).le b f t)) ∧
  ∃ A : ∀ k : ℕ, P → C(Slab k, Jets),
    (∀ k, Measurable (A k)) ∧
    (∀ k p, ∃ J₀ : (Slab k) → torusC1Submodule E,
      A k p ⟨0, le_rfl, (absoluteDyadic_pos_internal k).le⟩ = 0 ∧
      ∀ t : Slab k, A k p t = roughJetWeight (κ / 2) t (J₀ t) ∧
        (0 < (t : ℝ) → ∀ x, (J₀ t).1.1 x = heatFlow t (u₀ p) x)) ∧
  ∃ k : P → ℕ, Measurable k ∧ Measurable (absoluteDyadic_internal ∘ k) ∧
    (∀ p, IsLeast {j | absoluteDyadic_internal j ≤ T₀ p ∧
      ‖A j p‖ + ‖Q j‖ * L p ≤ 1 ∧ ‖Q j‖ * L p < 1} (k p)) ∧
  ∃ (U : P → C(UnitSlab, Jets)) (f : P → C(UnitSlab, Values)) (W : P → ℝ → TestDual E),
    Measurable U ∧ Measurable f ∧
    (∀ φ, Measurable fun z : P × ℝ => W z.1 z.2 φ) ∧
    ∀ p, let d := absoluteDyadic_internal (k p)
      ∃ hd : d ∈ Ioc (0 : ℝ) (T₀ p),
      ∃ (scale : C(UnitSlab, Icc (0 : ℝ) d)) (capTime : C(UnitSlab, UnitSlab)),
        (∀ t, (scale t : ℝ) = d * t) ∧
        (∀ t, (capTime t : ℝ) = (scale t : ℝ) / T₀ p) ∧
      ∃ (v : C(Icc (0 : ℝ) d, Jets)) (g : C(Icc (0 : ℝ) d, Values))
        (J : Icc (0 : ℝ) d → torusC1Submodule E),
        U p = v.comp scale ∧ f p = g.comp scale ∧
        v ⟨0, le_rfl, hd.1.le⟩ = 0 ∧ ‖v‖ ≤ 1 ∧
        v = A (k p) p + Q (k p) g ∧
        (∀ t, v t = roughJetWeight (κ / 2) t (J t)) ∧
        (∀ t, f p t = N p (capTime t, U p t)) ∧
        (∀ t : Ioc (0 : ℝ) d, ∀ x : Torus2,
          (J ⟨t, t.2.1.le, t.2.2⟩).1.1 x = heatFlow t (u₀ p) x +
            (roughFlatJetDuhamel hd.1.le b g t).1.1 x) ∧
        IsContNegHolderOn (-κ) (Icc 0 d) (W p) ∧ W p 0 = u₀ p ∧
        ∀ t : Ioc (0 : ℝ) d, IsRepresentedBy (W p t) (J ⟨t, t.2.1.le, t.2.2⟩).1.1 := by
  classical
  let d := absoluteDyadic_internal
  have hd (j : ℕ) : 0 < d j := absoluteDyadic_pos_internal j
  have hd₁ (j : ℕ) : d j ≤ 1 := absoluteDyadic_le_one_internal j
  have hdLim : Tendsto d atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hγ : 0 ≤ κ / 2 := by positivity
  obtain ⟨C, hC, hD⟩ := exists_roughFlatJetDuhamelCLM (E := E) (κ / 2) b hγ hb
  choose Q hQ hQeq using fun j : ℕ => hD (hd j).le (hd₁ j)
  obtain ⟨A₁, J₁, hA₁m, hA₁⟩ :=
    exists_measurable_roughSlab_unitDatum hκ u₀ hu₀ hu₀m
  let inc (j : ℕ) : C(Slab j, UnitSlab) :=
    ⟨fun t => ⟨t, t.2.1, t.2.2.trans (hd₁ j)⟩, continuous_subtype_val.subtype_mk _⟩
  let A (j : ℕ) (p : P) := (A₁ p).comp (inc j)
  have hAm (j : ℕ) : Measurable (A j) :=
    (ContinuousMap.continuous_precomp (inc j)).measurable.comp hA₁m
  have hA₀ (j : ℕ) (p : P) : A j p ⟨0, le_rfl, (hd j).le⟩ = 0 := (hA₁ p).1
  let J₀ (j : ℕ) (p : P) (t : Slab j) := J₁ p (inc j t)
  have hAJ (j : ℕ) (p : P) (t : Slab j) :
      A j p t = roughJetWeight (κ / 2) t (J₀ j p t) := ((hA₁ p).2 (inc j t)).1
  have hJ₀ (j : ℕ) (p : P) (t : Slab j) (ht : 0 < (t : ℝ)) (x : Torus2) :
      (J₀ j p t).1.1 x = heatFlow t (u₀ p) x := ((hA₁ p).2 (inc j t)).2 ht x
  refine ⟨C, hC, Q, hQ, hQeq, A, hAm,
    fun j p => ⟨J₀ j p, hA₀ j p, fun t => ⟨hAJ j p t, hJ₀ j p t⟩⟩, ?_⟩
  let test (p : P) (j : ℕ) :=
    d j ≤ T₀ p ∧ ‖A j p‖ + ‖Q j‖ * L p ≤ 1 ∧ ‖Q j‖ * L p < 1
  have hex (p : P) : ∃ j, test p j := by
    let a := IccExtend zero_le_one (A₁ p)
    have ha₀ : a 0 = 0 := by
      change IccExtend zero_le_one (A₁ p) 0 = 0
      rw [IccExtend_left, (hA₁ p).1]
    obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp
      (A₁ p).continuous.Icc_extend'.continuousAt (1 / 2) (by norm_num)
    let α := 1 + κ / 2 - b
    have hα : 0 < α := by dsimp [α]; linarith
    have hsmall : Tendsto (fun j => C * (d j) ^ α * L p) atTop (𝓝 0) := by
      have hc := ((Real.continuous_rpow_const hα.le).const_mul C).mul_const (L p)
      simpa only [Function.comp_def, Real.zero_rpow hα.ne', mul_zero, zero_mul] using
        (hc.tendsto 0).comp hdLim
    have hevent : ∀ᶠ j in atTop, test p j := by
      filter_upwards [hdLim.eventually_lt_const (lt_min hδ (hT₀ p)),
        hsmall.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with j hj hq
      have hSeed : ‖A j p‖ ≤ 1 / 2 := by
        apply (ContinuousMap.norm_le _ (by norm_num)).2
        intro t
        have ht : dist (t : ℝ) 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
          exact t.2.2.trans_lt (hj.trans_le (min_le_left _ _))
        have h := hnear ht
        change dist (a (t : ℝ)) (a 0) < 1 / 2 at h
        rw [ha₀, dist_zero_right, show a (t : ℝ) = A j p t from
          IccExtend_of_mem zero_le_one (A₁ p) (inc j t).2] at h
        exact h.le
      have hKernel := (mul_le_mul_of_nonneg_right (hQ j) (hL p)).trans_lt hq
      exact ⟨hj.le.trans (min_le_right _ _), by linarith, by linarith⟩
    exact hevent.exists
  have htest (j : ℕ) : MeasurableSet {p | test p j} :=
    (measurableSet_le measurable_const hTm).inter
      ((measurableSet_le ((hAm j).norm.add (hLm.const_mul ‖Q j‖)) measurable_const).inter
        (measurableSet_lt (hLm.const_mul ‖Q j‖) measurable_const))
  obtain ⟨k, hkm, hk⟩ := measurable_firstPassingIndex_internal test hex htest
  let length (p : P) := d (k p)
  have hlength : Measurable length := (measurable_of_countable d).comp hkm
  refine ⟨k, hkm, hlength, fun p => ⟨(hk p).1, fun j hj => le_of_not_gt
    (fun hj' => (hk p).2 j hj' hj)⟩, ?_⟩
  let Fiber (j : ℕ) := {p : P | k p = j}
  have hOn (j : ℕ) (p : Fiber j) : test p.1 j :=
    Eq.mp (congrArg (test p.1) (show k p.1 = j from p.2)) (hk p.1).1
  have hF (j : ℕ) : MeasurableSet (Fiber j) := hkm (measurableSet_singleton j)
  have hN := measurable_roughSlab_force N hNm
  choose v g hvm hgm hv hg using fun j =>
    exists_measurable_roughSlab_branch (d := d j)
      (fun p : Fiber j => T₀ p.1) (fun p => L p.1) (hTm.comp measurable_subtype_coe)
      (fun p => hT₀ p.1) (fun p => (hOn j p).1) (fun p => hL p.1)
      (Q j) (fun p => A j p.1) ((hAm j).comp measurable_subtype_coe) (fun p => N p.1)
      (hN.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
      (fun p => hN₀ p.1) (fun p => hLip p.1)
      (fun p => (hOn j p).2.1) (fun p => (hOn j p).2.2)
  let scale (j : ℕ) : C(UnitSlab, Slab j) :=
    ⟨fun t => ⟨d j * t, mul_nonneg (hd j).le t.2.1, mul_le_of_le_one_right (hd j).le t.2.2⟩,
      (continuous_subtype_val.const_mul _).subtype_mk _⟩
  let paths (j : ℕ) (p : Fiber j) : C(UnitSlab, Jets) × C(UnitSlab, Values) :=
    ((v j p).comp (scale j), (g j p).comp (scale j))
  let selected (p : P) := paths (k p) ⟨p, rfl⟩
  have hselected : Measurable selected := by
    -- Each fixed-length solution is used only on the fiber where it was constructed.
    let extend (j : ℕ) (p : P) := if h : p ∈ Fiber j then paths j ⟨p, h⟩ else 0
    have hextend (j : ℕ) : Measurable (extend j) :=
      (((ContinuousMap.continuous_precomp (scale j)).measurable.comp (hvm j)).prodMk
        ((ContinuousMap.continuous_precomp (scale j)).measurable.comp (hgm j))).dite
        measurable_const (hF j)
    have hm : Measurable (fun z : P × ℕ => extend z.2 z.1) :=
      measurable_from_prod_countable_left hextend
    simpa only [Function.comp_def, id_eq, extend, selected, Fiber, mem_ofPred_eq, dite_true] using
      hm.comp (measurable_id.prodMk hkm)
  let U (p : P) := (selected p).1
  let f (p : P) := (selected p).2
  let rescale (z : P × ℝ) := projIcc 0 1 zero_le_one (z.2 / length z.1)
  let field (z : P × ℝ) : Values := (z.2 ^ (κ / 2))⁻¹ • (U z.1 (rescale z)).1
  let W (p : P) (t : ℝ) : TestDual E :=
    if t = 0 then u₀ p
    else if t ∈ Ioc 0 (length p) then torusContinuousTestDual (field (p, t)) else 0
  have hrescale : Measurable rescale :=
    continuous_projIcc.measurable.comp (measurable_snd.div (hlength.comp measurable_fst))
  have hfield : Measurable field := by
    have hEval : Measurable (fun z : P × ℝ => U z.1 (rescale z)) :=
      continuous_eval.measurable.comp ((hselected.fst.comp measurable_fst).prodMk hrescale)
    exact (((Real.continuous_rpow_const hγ).measurable.comp measurable_snd).inv).smul hEval.fst
  have hWm (φ : testFunctions) : Measurable fun z : P × ℝ => W z.1 z.2 φ := by
    have heq : (fun z : P × ℝ => W z.1 z.2 φ) = fun z =>
        if z.2 = 0 then u₀ z.1 φ
        else if z.2 ∈ Ioc 0 (length z.1) then torusContinuousTestDual (field z) φ else 0 := by
      funext z
      by_cases hz : z.2 = 0
      · simp only [W, ite_eq_left hz]
      · by_cases ht : z.2 ∈ Ioc 0 (length z.1)
        · simp only [W, ite_eq_right hz, ite_eq_left ht]
        · simp only [W, ite_eq_right hz, ite_eq_right ht, LinearMap.zero_apply]
    rw [heq]
    exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
      ((hu₀m φ).comp measurable_fst)
      (Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (hlength.comp measurable_fst)))
        (measurable_roughSlab_represented field hfield φ) measurable_const)
  refine ⟨U, f, W, hselected.fst, hselected.snd, hWm, ?_⟩
  intro p
  let j := k p
  let q : Fiber j := ⟨p, rfl⟩
  let vp := v j q
  let gp := g j q
  have hcap := (hk p).1.1
  let capTime : C(UnitSlab, UnitSlab) :=
    ⟨fun t => projIcc 0 1 zero_le_one ((scale j t : ℝ) / T₀ p),
      continuous_projIcc.comp ((continuous_subtype_val.comp (scale j).continuous).div_const _)⟩
  have hcapTime (t : UnitSlab) : (capTime t : ℝ) = (scale j t : ℝ) / T₀ p := by
    apply congrArg Subtype.val (projIcc_of_mem zero_le_one _)
    exact ⟨div_nonneg (scale j t).2.1 (hT₀ p).le,
      (div_le_one (hT₀ p)).2 ((scale j t).2.2.trans hcap)⟩
  let J (t : Slab j) := J₀ j p t + roughFlatJetDuhamel (hd j).le b gp t
  have hfix : vp = A j p + Q j gp := (hv j q).2
  have hweight (t : Slab j) : vp t = roughJetWeight (κ / 2) t (J t) := by
    conv_lhs => rw [hfix]
    change A j p t + Q j gp t = roughJetWeight (κ / 2) t (J t)
    rw [hAJ, hQeq]
    apply Prod.ext <;> simp only [J, roughJetWeight, Prod.fst_add, Prod.snd_add] <;>
      change _ + _ = _ • (_ + _) <;> rw [smul_add]
  have hzero : vp ⟨0, le_rfl, (hd j).le⟩ = 0 := by
    rw [hfix]
    change A j p ⟨0, le_rfl, (hd j).le⟩ + Q j gp ⟨0, le_rfl, (hd j).le⟩ = 0
    rw [hA₀, zero_add, hQeq]
    simp only [roughFlatJetDuhamel, intervalIntegral.integral_same, roughJetWeight]
    exact Prod.ext (smul_zero _) (smul_zero _)
  have hforce (t : UnitSlab) : f p t = N p (capTime t, U p t) := by
    obtain ⟨s, hs, hgs⟩ := hg j q (scale j t)
    have heq : s = capTime t := Subtype.ext (hs.trans (hcapTime t).symm)
    exact heq ▸ hgs
  have hval (t : Ioc (0 : ℝ) (d j)) (x : Torus2) :
      (J ⟨t, t.2.1.le, t.2.2⟩).1.1 x =
        heatFlow t (u₀ p) x + (roughFlatJetDuhamel (hd j).le b gp t).1.1 x := by
    change (J₀ j p ⟨t, t.2.1.le, t.2.2⟩).1.1 x + _ = _
    rw [hJ₀ j p _ t.2.1 x]
  obtain ⟨R, hR₀, hR⟩ := exists_roughFlatDuhamel_valuePath (hd j).le (hd₁ j) hb gp
  obtain ⟨Z, hZ, hZ₀, hZrep⟩ :=
    exists_contNegHolderOn_flatHeatTrace_add_correction hκ (hd j).le (hd₁ j) (hu₀ p) R hR₀
  have hrep (t : Ioc (0 : ℝ) (d j)) :
      IsRepresentedBy (W p t) (J ⟨t, t.2.1.le, t.2.2⟩).1.1 := by
    let s : Slab j := ⟨t, t.2.1.le, t.2.2⟩
    have hs : scale j (rescale (p, t)) = s := by
      apply Subtype.ext
      change d j * (projIcc 0 1 zero_le_one ((t : ℝ) / d j) : ℝ) = t
      have ht : ((t : ℝ) / d j) ∈ Icc 0 1 :=
        ⟨div_nonneg t.2.1.le (hd j).le, (div_le_one (hd j)).2 t.2.2⟩
      rw [projIcc_of_mem zero_le_one ht]
      field_simp [(hd j).ne']
    have hfield' : field (p, t) = (J s).1.1 := by
      change ((t : ℝ) ^ (κ / 2))⁻¹ • (vp (scale j (rescale (p, t)))).1 = _
      rw [hs, hweight]
      change ((t : ℝ) ^ (κ / 2))⁻¹ • ((t : ℝ) ^ (κ / 2) • (J s).1.1) = _
      rw [smul_smul, inv_mul_cancel₀ (Real.rpow_pos_of_pos t.2.1 _).ne', one_smul]
    simpa only [W, ite_eq_right t.2.1.ne',
      ite_eq_left (show (t : ℝ) ∈ Ioc 0 (length p) from t.2),
      hfield'] using isRepresentedBy_torusContinuousTestDual (field (p, t))
  have hW₀ : W p 0 = u₀ p := ite_eq_left rfl
  have hEq : EqOn (W p) Z (Icc (0 : ℝ) (d j)) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with ht₀ | ht₀
    · rw [← ht₀, hW₀, hZ₀]
    · let s : Ioc (0 : ℝ) (d j) := ⟨t, ht₀, ht.2⟩
      apply (hrep s).testDual_eq
      have hRepr : (fun x => (J ⟨s, s.2.1.le, s.2.2⟩).1.1 x) =
          fun x => heatFlow s (u₀ p) x + R ⟨s, s.2.1.le, s.2.2⟩ x := by
        funext x
        rw [hval s x, hR]
      exact Eq.mp (congrArg (IsRepresentedBy (Z s)) hRepr.symm) (hZrep s)
  have hTrace : IsContNegHolderOn (-κ) (Icc 0 (d j)) (W p) := by
    refine ⟨fun t ht => hEq ht ▸ hZ.1 t ht, fun t ht => ?_⟩
    apply (hZ.2 t ht).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hEq hs, hEq ht]
  exact ⟨⟨hd j, hcap⟩, scale j, capTime, fun _ => rfl, hcapTime,
    vp, gp, J, rfl, rfl, hzero, (hv j q).1, hfix, hweight, hforce, hval, hTrace, hW₀, hrep⟩

section BackgroundForce

open scoped ContDiff

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "ConnJets" => TorusJetFields Conn
local notation "ConnValues" => C(Torus2, Conn)
local notation "PointJet" => (Conn × ((Fin 2 → ℝ) →L[ℝ] Conn))
local notation "Coefficients" => BackgroundForceParameters 𝔤

/-- Internal (#100; H7 measurable preparation). Finite-dimensional connection values. -/
local instance connFiniteDimensional : FiniteDimensional ℝ Conn :=
  Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (Fin 2 → 𝔤)).symm

/-- Internal (#100; H7 measurable preparation). Finite-dimensional spatial differentials. -/
local instance connDifferentialFiniteDimensional :
    FiniteDimensional ℝ ((Fin 2 → ℝ) →L[ℝ] Conn) := ContinuousLinearMap.finiteDimensional

/-- Internal (#100; H7 measurable preparation). Operator norm on real endomorphisms. -/
noncomputable local instance endomorphismGroup {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedAddCommGroup (F →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

/-- Internal (#100; H7 measurable preparation). Real normed space of endomorphisms. -/
noncomputable local instance endomorphismSpace {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (F →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

/-- Internal (#100; H7 measurable preparation). The weighted covariant component assembled
from a normalized spatial jet and the background value. -/
private noncomputable def roughSlabCovPartial (S : YMHSetting n 𝔤 V)
    (a : Coefficients) (z : PointJet) (j i : Fin 2) : 𝔤 :=
  z.2 (Pi.single j 1) i + a.2.2.2 2 • S.bracket (a.2.2.1 j) (z.1 i)

/-- Internal (#100; H7 measurable preparation). Pointwise form of the normalized flat force
in the drift, potential, background value, and four time weights. -/
private noncomputable def roughSlabForce (S : YMHSetting n 𝔤 V)
    (q : Coefficients × PointJet) : Conn :=
  q.1.2.2.2 0 • (∑ j, q.1.1 j (q.2.2 (Pi.single j 1))) + q.1.2.2.2 1 • q.1.2.1 q.2.1 +
    WithLp.toLp 2 (fun i => ∑ j,
      ((2 : ℝ) • S.bracket (q.2.1 j) (roughSlabCovPartial S q.1 q.2 j i) -
        S.bracket (q.2.1 j) (roughSlabCovPartial S q.1 q.2 i j) +
        q.1.2.2.2 3 • S.bracket (q.2.1 j) (S.bracket (q.2.1 j) (q.2.1 i))))

/-- Internal (#100; H7 measurable preparation). The normalized pointwise force is smooth
in the coefficients and both jet components. -/
private theorem contDiff_roughSlabForce (S : YMHSetting n 𝔤 V) :
    ContDiff ℝ 1 (roughSlabForce S) := by
  let D := Coefficients × PointJet
  let component (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have hU (i : Fin 2) : ContDiff ℝ 1 (fun q : D => q.2.1 i) :=
    (component i).contDiff.comp (contDiff_fst.comp contDiff_snd)
  have hB (i : Fin 2) : ContDiff ℝ 1 (fun q : D => q.1.2.2.1 i) :=
    (component i).contDiff.comp (by fun_prop)
  have hG (j : Fin 2) : ContDiff ℝ 1 (fun q : D => q.2.2 (Pi.single j (1 : ℝ))) := by
    let e : Fin 2 → ℝ := Pi.single j 1
    have he : ContDiff ℝ 1 (fun L : (Fin 2 → ℝ) →L[ℝ] Conn => L e) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := (Fin 2 → ℝ) →L[ℝ] Conn)
        (F := Conn) (ContinuousLinearMap.apply ℝ Conn e)
    exact he.comp (contDiff_snd.comp contDiff_snd)
  have hA (j : Fin 2) : ContDiff ℝ 1 (fun q : D => q.1.1 j) := by fun_prop
  have hC : ContDiff ℝ 1 (fun q : D => q.1.2.1) := by fun_prop
  have hW (i : Fin 4) : ContDiff ℝ 1 (fun q : D => q.1.2.2.2 i) := by fun_prop
  have hBr {f g : D → 𝔤} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
      ContDiff ℝ 1 (fun q => S.bracket (f q) (g q)) :=
    (S.bracket.toContinuousBilinearMap.contDiff.comp hf).clm_apply hg
  have hCov (j i : Fin 2) : ContDiff ℝ 1 (fun q : D => roughSlabCovPartial S q.1 q.2 j i) :=
    ((component i).contDiff.comp (hG j)).add ((hW 2).smul (hBr (hB j) (hU i)))
  have hDrift : ContDiff ℝ 1 (fun q : D => q.1.2.2.2 0 •
      (∑ j, q.1.1 j (q.2.2 (Pi.single j 1)))) :=
    (hW 0).smul (ContDiff.sum fun j _ => (hA j).clm_apply (hG j))
  have hPotential : ContDiff ℝ 1 (fun q : D => q.1.2.2.2 1 • q.1.2.1 q.2.1) :=
    (hW 1).smul (hC.clm_apply (contDiff_fst.comp contDiff_snd))
  have hNonlinear (i : Fin 2) : ContDiff ℝ 1 (fun q : D => ∑ j,
      ((2 : ℝ) • S.bracket (q.2.1 j) (roughSlabCovPartial S q.1 q.2 j i) -
        S.bracket (q.2.1 j) (roughSlabCovPartial S q.1 q.2 i j) +
        q.1.2.2.2 3 • S.bracket (q.2.1 j) (S.bracket (q.2.1 j) (q.2.1 i)))) := by
    apply ContDiff.sum
    intro j _
    exact (((hBr (hU j) (hCov j i)).const_smul (2 : ℝ)).sub (hBr (hU j) (hCov i j))).add
      ((hW 3).smul (hBr (hU j) (hBr (hU j) (hU i))))
  exact (hDrift.add hPotential).add
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.contDiff.comp
      (contDiff_pi.mpr hNonlinear))

/-- Internal (#100; H7 measurable preparation). The normalized force vanishes at the zero jet. -/
private theorem roughSlabForce_zero (S : YMHSetting n 𝔤 V) (a : Coefficients) :
    roughSlabForce S (a, 0) = 0 := by
  simp only [roughSlabForce, roughSlabCovPartial, Prod.fst_zero, Prod.snd_zero, zero_apply,
    PiLp.zero_apply, map_zero, smul_zero, zero_add, add_zero, sub_zero, Finset.sum_const_zero]
  rfl

/-- Internal (#100; H7 measurable preparation). The actual coefficients at physical time. -/
private noncomputable def roughSlabCoefficients (S : YMHSetting n 𝔤 V) (γ : ℝ)
    (B : ℝ → Torus2 → Conn) (t : ℝ) (x : Torus2) : Coefficients :=
  (fun j => covLapCurvFirstOrder S.bracket.toContinuousBilinearMap (B t) j x,
    covLapCurvZerothOrder S S.bracket.toContinuousBilinearMap (B t) x,
    B t x, ![t ^ γ, t ^ (γ + 1 / 2), t ^ (1 / 2 : ℝ), t ^ (1 / 2 - γ)])

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; H7 measurable preparation). Differentiating a spatial component of a
genuine jet agrees with projecting its first derivative. -/
private theorem roughSlab_component_partial (J : torusC1Submodule Conn) (j i : Fin 2)
    (x : Torus2) :
    J.1.2 x (Pi.single j 1) i = torusPartial j (fun y => J.1.1 y i) x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have h := L.hasFDerivAt.comp y (J.2 y)
  change HasFDerivAt ((fun x => J.1.1 x i) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, h.fderiv]
  rfl

/-- Internal (#100; H7 measurable preparation). On genuine weighted jets the polynomial
is exactly the weighted physical flat force. -/
private theorem roughSlabForce_eq (S : YMHSetting n 𝔤 V) {t γ : ℝ} (ht : 0 < t)
    (B : ℝ → Torus2 → Conn) (J : torusC1Submodule Conn) (x : Torus2) :
    let v := roughJetWeight γ t J
    roughSlabForce S (roughSlabCoefficients S γ B t x, (v.1 x, v.2 x)) =
      t ^ (2 * γ + 1 / 2) • backgroundFlatForcing S (B t) J.1.1 x := by
  let a := roughSlabCoefficients S γ B t x
  let δ := γ + 1 / 2
  let b := 2 * γ + 1 / 2
  let z : PointJet := (t ^ γ • J.1.1 x, t ^ δ • J.1.2 x)
  change roughSlabForce S (a, z) = _
  have hPower : t ^ γ * t ^ δ = t ^ b := by
    rw [← Real.rpow_add ht]
    congr 1
    dsimp [δ, b]
    ring
  have hPower' : t ^ δ * t ^ γ = t ^ b := (mul_comm _ _).trans hPower
  have hHalf : t ^ (1 / 2 : ℝ) * t ^ γ = t ^ δ := by
    rw [← Real.rpow_add ht, add_comm]
  have hCube : t ^ (1 / 2 - γ) * (t ^ γ * t ^ γ * t ^ γ) = t ^ b := by
    rw [← Real.rpow_add ht γ γ, ← Real.rpow_add ht (γ + γ) γ, ← Real.rpow_add ht]
    congr 1
    dsimp [b]
    ring
  have hD (j i : Fin 2) : roughSlabCovPartial S a z j i =
      t ^ δ • covD S.bracket (B t) j (fun y => J.1.1 y i) x := by
    change (t ^ δ • J.1.2 x) (Pi.single j 1) i +
      t ^ (1 / 2 : ℝ) • S.bracket (B t x j) ((t ^ γ • J.1.1 x) i) = _
    simp only [smul_apply, PiLp.smul_apply, map_smul, smul_smul, hHalf]
    rw [← smul_add, covD, roughSlab_component_partial]
  have hDrift : a.2.2.2 0 • (∑ j, a.1 j (z.2 (Pi.single j 1))) =
      t ^ b • ∑ j, covLapCurvFirstOrder S.bracket.toContinuousBilinearMap (B t) j x
        (torusPartial j J.1.1 x) := by
    change t ^ γ • (∑ j, a.1 j ((t ^ δ • J.1.2 x) (Pi.single j 1))) = _
    simp only [smul_apply, map_smul]
    rw [← Finset.smul_sum, smul_smul, hPower]
    simp only [torusPartial_eq_torusC1Submodule_snd]
    rfl
  have hPotential : a.2.2.2 1 • a.2.1 z.1 =
      t ^ b • covLapCurvZerothOrder S S.bracket.toContinuousBilinearMap (B t) x (J.1.1 x) := by
    change t ^ δ • a.2.1 (t ^ γ • J.1.1 x) = _
    rw [map_smul, smul_smul, hPower']
    rfl
  have hNonlinear : (WithLp.toLp 2 fun i => ∑ j,
      ((2 : ℝ) • S.bracket (z.1 j) (roughSlabCovPartial S a z j i) -
        S.bracket (z.1 j) (roughSlabCovPartial S a z i j) +
        a.2.2.2 3 • S.bracket (z.1 j) (S.bracket (z.1 j) (z.1 i)))) =
      t ^ b • backgroundDeturckForce S (B t) J.1.1 x := by
    apply PiLp.ext
    intro i
    have hz (j : Fin 2) : z.1 j = t ^ γ • J.1.1 x j := PiLp.smul_apply ..
    have hw : a.2.2.2 3 = t ^ (1 / 2 - γ) := rfl
    simp only [PiLp.smul_apply, backgroundDeturckForce, hz, hD, hw, map_smul,
      LinearMap.smul_apply, smul_smul, hPower', hCube, Finset.smul_sum, smul_add, smul_sub,
      mul_comm (2 : ℝ) (t ^ b)]
  rw [roughSlabForce, hDrift, hPotential, hNonlinear, backgroundFlatForcing, smul_add, smul_add]

/-- Internal (#100; H7 measurable preparation). A finite-dimensional operator with
measurable evaluations is measurable in the operator norm Borel space. -/
private theorem measurable_roughSlab_endomorphism {P F : Type*} [mP : MeasurableSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [mF : MeasurableSpace F] [BorelSpace F]
    (A : P → F →L[ℝ] F) (hA : ∀ v, Measurable[mP, mF] fun p => A p v) :
    Measurable[mP, borel (F →L[ℝ] F)] A := by
  classical
  let b := Module.finBasis ℝ F
  let coord (i : Fin (Module.finrank ℝ F)) :=
    (ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap
  have hEq : A = fun p => ∑ i, (coord i).smulRight (A p (b i)) := by
    funext p
    ext v
    calc
      _ = A p (∑ i, (coord i) v • b i) := congrArg (A p) (b.sum_equivFun v).symm
      _ = _ := by simp only [map_sum, map_smul, sum_apply, ContinuousLinearMap.smulRight_apply]
  rw [hEq]
  exact Finset.measurable_sum _ fun i _ =>
    ((ContinuousLinearMap.smulRightL ℝ F F) (coord i)).continuous.measurable.comp (hA (b i))

/-- Internal (#100; H7 measurable preparation). The actual coefficients vary continuously
on each cap-normalized closed time slab. -/
private theorem continuous_roughSlabCoefficients (S : YMHSetting n 𝔤 V)
    {γ T : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) (hT : 0 < T)
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Icc 0 T) B) :
    Continuous (fun z : UnitSlab × Torus2 => roughSlabCoefficients S γ B (T * z.1) z.2) := by
  let I := Icc (0 : ℝ) T
  let act := S.bracket.toContinuousBilinearMap
  let rescale (r : UnitSlab) : I :=
    ⟨T * r, mul_nonneg hT.le r.2.1, mul_le_of_le_one_right hT.le r.2.2⟩
  have hr : Continuous rescale := (continuous_subtype_val.const_mul T).subtype_mk _
  have hs : Continuous (fun z : UnitSlab × Torus2 => (rescale z.1, z.2)) :=
    (hr.comp continuous_fst).prodMk continuous_snd
  have hDrift (j : Fin 2) : Continuous (fun z : I × Torus2 =>
      covLapCurvFirstOrder act (B z.1) j z.2) :=
    continuous_torusLift_slab (f := fun t x => covLapCurvFirstOrder act (B t) j x)
      (contDiffOn_covLapCurvFirstOrder_lift act (hB.1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
        j).continuousOn
  have hPot : Continuous (fun z : I × Torus2 => covLapCurvZerothOrder S act (B z.1) z.2) :=
    continuous_torusLift_slab (f := fun t x => covLapCurvZerothOrder S act (B t) x)
      (contDiffOn_covLapCurvZerothOrder_lift S act (m := 0) hT
        (hB.1.of_le (by simp))).continuousOn
  have hParam (d : ℝ) (hd : 0 ≤ d) : Continuous (fun z : I × Torus2 => (z.1 : ℝ) ^ d) :=
    (Real.continuous_rpow_const hd).comp (continuous_subtype_val.comp continuous_fst)
  have hWeights : Continuous (fun z : I × Torus2 =>
      ![(z.1 : ℝ) ^ γ, (z.1 : ℝ) ^ (γ + 1 / 2), (z.1 : ℝ) ^ (1 / 2 : ℝ),
        (z.1 : ℝ) ^ (1 / 2 - γ)]) := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact hParam γ hγ
    · exact hParam (γ + 1 / 2) (add_nonneg hγ (by norm_num))
    · exact hParam (1 / 2) (by norm_num)
    · exact hParam (1 / 2 - γ) (sub_nonneg.mpr hγ')
  have hc : Continuous (fun z : I × Torus2 => roughSlabCoefficients S γ B z.1 z.2) :=
    (continuous_pi hDrift).prodMk
      (hPot.prodMk ((continuous_torusLift_slab hB.1.continuousOn).prodMk hWeights))
  exact hc.comp hs

/-- Internal (#100; H7 measurable preparation). Fixed cap-time and spatial evaluations of
the actual coefficients are measurable from the background evaluations alone. -/
private theorem measurable_roughSlabCoefficients {P : Type*} [mP : MeasurableSpace P]
    (S : YMHSetting n 𝔤 V) {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2)
    (T₀ : P → ℝ) (hT₀ : ∀ p, 0 < T₀ p) (hTm : Measurable T₀)
    (B : P → ℝ → Torus2 → Conn) (hB : ∀ p, IsYMFlowOn S (Icc 0 (T₀ p)) (B p))
    (hBm : ∀ (r : UnitSlab) x, Measurable[mP, borel Conn] fun p => B p (T₀ p * r) x)
    (r : UnitSlab) (x : Torus2) :
    Measurable[mP, borel Coefficients]
      (fun p => roughSlabCoefficients S γ (B p) (T₀ p * r) x) := by
  let : MeasurableSpace 𝔤 := borel 𝔤
  let : BorelSpace 𝔤 := ⟨rfl⟩
  let : MeasurableSpace Conn := borel Conn
  let : BorelSpace Conn := ⟨rfl⟩
  let : MeasurableSpace (Conn →L[ℝ] Conn) := borel _
  let : BorelSpace (Conn →L[ℝ] Conn) := ⟨rfl⟩
  let : SecondCountableTopology Conn := inferInstance
  let : SecondCountableTopology (Conn →L[ℝ] Conn) := inferInstance
  let A (p : P) := B p (T₀ p * r)
  let act := S.bracket.toContinuousBilinearMap
  let component (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have hValue (y : Torus2) (i : Fin 2) : Measurable[mP, borel 𝔤] (fun p => A p y i) :=
    (component i).continuous.measurable.comp (hBm r y)
  have hSmooth (p : P) : Differentiable ℝ (A p ∘ torusProj) := by
    have ht : T₀ p * (r : ℝ) ∈ Icc 0 (T₀ p) :=
      ⟨mul_nonneg (hT₀ p).le r.2.1, mul_le_of_le_one_right (hT₀ p).le r.2.2⟩
    exact (contDiff_torusLift_slice (hB p).1 ht).differentiable (by simp)
  have hPartial (j i : Fin 2) :
      Measurable[mP, borel 𝔤] (fun p => torusPartial j (fun y => A p y i) x) :=
    measurable_torusPartial (fun y => hValue y i)
      (fun p => (component i).differentiable.comp (hSmooth p)) j x
  have hBr {f g : P → 𝔤} (hf : Measurable[mP, borel 𝔤] f)
      (hg : Measurable[mP, borel 𝔤] g) : Measurable[mP, borel 𝔤] (fun p => act (f p) (g p)) :=
    ((act.continuous.comp continuous_fst).clm_apply continuous_snd).measurable.comp (hf.prodMk hg)
  have hCurv (i j : Fin 2) : Measurable[mP, borel 𝔤] (fun p => curvature S (A p) x i j) := by
    change Measurable (fun p => torusPartial i (fun y => A p y j) x -
      torusPartial j (fun y => A p y i) x + act (A p x i) (A p x j))
    exact ((hPartial i j).sub (hPartial j i)).add
      (hBr (hValue x i) (hValue x j))
  have hZeroth (v : 𝔤) :
      Measurable[mP, borel 𝔤] (fun p => covLapZerothOrder act (A p) x v) := by
    simp only [covLapZerothOrder, sum_apply, add_apply, ContinuousLinearMap.comp_apply]
    exact Finset.measurable_sum _ fun j _ =>
      (hBr (hPartial j j) measurable_const).add
        (hBr (hValue x j) (hBr (hValue x j) measurable_const))
  have hConn {F : P → Conn} (h : ∀ i, Measurable[mP, borel 𝔤] fun p => F p i) :
      Measurable[mP, borel Conn] F :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.continuous.measurable.comp
      (Measurable.of_eval h)
  have hDrift (j : Fin 2) : Measurable[mP, borel (Conn →L[ℝ] Conn)]
      (fun p => covLapCurvFirstOrder act (A p) j x) := by
    apply measurable_roughSlab_endomorphism
    intro v
    apply hConn
    intro i
    simp only [covLapCurvFirstOrder_apply, covLapFirstOrder, smul_apply]
    exact (hBr (hValue x j) (measurable_const (a := v i))).const_smul (2 : ℝ)
  have hPot : Measurable[mP, borel (Conn →L[ℝ] Conn)]
      (fun p => covLapCurvZerothOrder S act (A p) x) := by
    apply measurable_roughSlab_endomorphism
    intro v
    apply hConn
    intro i
    simp only [covLapCurvZerothOrder_apply]
    exact (hZeroth (v i)).add
      (Finset.measurable_sum _ fun j _ =>
        (hBr (hCurv i j) (measurable_const (a := v j))).const_smul (2 : ℝ))
  have hWeight (d : ℝ) (hd : 0 ≤ d) : Measurable (fun p => (T₀ p * (r : ℝ)) ^ d) :=
    (Real.continuous_rpow_const hd).measurable.comp (hTm.mul_const _)
  have hWeights : Measurable (fun p => ![(T₀ p * (r : ℝ)) ^ γ,
      (T₀ p * (r : ℝ)) ^ (γ + 1 / 2), (T₀ p * (r : ℝ)) ^ (1 / 2 : ℝ),
      (T₀ p * (r : ℝ)) ^ (1 / 2 - γ)]) := by
    apply Measurable.of_eval
    intro i
    fin_cases i
    · exact hWeight γ hγ
    · exact hWeight (γ + 1 / 2) (add_nonneg hγ (by norm_num))
    · exact hWeight (1 / 2) (by norm_num)
    · exact hWeight (1 / 2 - γ) (sub_nonneg.mpr hγ')
  have hm : Measurable (fun p => roughSlabCoefficients S γ (B p) (T₀ p * r) x) :=
    (Measurable.of_eval hDrift).prodMk (hPot.prodMk ((hBm r x).prodMk hWeights))
  exact hm.mono le_rfl (le_of_eq (BorelSpace.measurable_eq (α := Coefficients)).symm)

/-- Internal (#100; H7 measurable preparation). The sup norm of the derivative over a fixed
compact parameter domain gives a measurable Lipschitz bound on the pointwise jet ball. -/
private theorem exists_measurable_roughSlab_lipschitz
    {P I A Z W : Type*} [mP : MeasurableSpace P]
    [TopologicalSpace I] [SecondCountableTopology I] [CompactSpace I] [LocallyCompactSpace I]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : P → I → A) (ha : ∀ p, Continuous (a p))
    (ham : ∀ r, Measurable[mP, borel A] fun p => a p r)
    {F : A × Z → W} (hF : ContDiff ℝ 1 F) :
    ∃ L : P → ℝ, Measurable L ∧ (∀ p, 0 ≤ L p) ∧
      ∀ p r v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → ‖F (a p r, v) - F (a p r, w)‖ ≤ L p * ‖v - w‖ := by
  let K := Metric.closedBall (0 : Z) 1
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hDeriv : Continuous (fderiv ℝ F) := (contDiff_one_iff_fderiv.mp hF).2
  let M (p : P) : C(I × K, ℝ) :=
    ⟨fun q => ‖fderiv ℝ F (a p q.1, q.2)‖,
      (hDeriv.comp (((ha p).comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).norm⟩
  have hMm : Measurable M := ContinuousMap.measurable_iff_eval.mpr fun q =>
    ((hDeriv.comp (continuous_id.prodMk continuous_const)).norm.borel_measurable).comp (ham q.1)
  let L (p : P) : ℝ := ‖M p‖
  refine ⟨L, hMm.norm, fun p => norm_nonneg (M p), ?_⟩
  intro p r v w hv hw
  have hBound (z : Z) (hz : z ∈ K) : ‖fderiv ℝ F (a p r, z)‖ ≤ L p := by
    simpa only [M, ContinuousMap.coe_mk, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      (M p).norm_coe_le_norm (r, ⟨z, hz⟩)
  let H := ({a p r} : Set A) ×ˢ K
  have hH : Convex ℝ H := (convex_singleton _).prod (convex_closedBall _ _)
  have hb (q : A × Z) (hq : q ∈ H) : ‖fderiv ℝ F q‖ ≤ L p := by
    have heq : q.1 = a p r := hq.1
    simpa only [← heq, Prod.eta] using hBound q.2 hq.2
  have hv' : (a p r, v) ∈ H := ⟨mem_singleton _, by
    simpa only [K, Metric.mem_closedBall, dist_zero_right] using hv⟩
  have hw' : (a p r, w) ∈ H := ⟨mem_singleton _, by
    simpa only [K, Metric.mem_closedBall, dist_zero_right] using hw⟩
  have h := hH.norm_image_sub_le_of_norm_fderiv_le
    (fun q _ => hF.differentiable (by simp) q) hb hw' hv'
  simpa only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero,
    max_eq_right (norm_nonneg (v - w))] using h

/-- Internal (#100; H7 measurable preparation). The actual cap-normalized force has
measurable evaluations and a measurable unit-ball Lipschitz bound. -/
theorem exists_measurable_normalizedBackgroundForce_internal
    {P : Type*} [mP : MeasurableSpace P] (S : YMHSetting n 𝔤 V)
    {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2)
    (T₀ : P → ℝ) (hT₀ : ∀ p, 0 < T₀ p) (hTm : Measurable T₀)
    (B : P → ℝ → Torus2 → Conn) (hB : ∀ p, IsYMFlowOn S (Icc 0 (T₀ p)) (B p))
    (hBm : ∀ (r : UnitSlab) x, Measurable[mP, borel Conn] fun p => B p (T₀ p * r) x) :
    ∃ (N : P → C(UnitSlab × ConnJets, ConnValues)) (L : P → ℝ),
      Measurable L ∧ (∀ p, 0 ≤ L p) ∧
      (∀ z, Measurable[mP, borel ConnValues] fun p => N p z) ∧
      (∀ p r, N p (r, 0) = 0) ∧
      (∀ p r u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖N p (r, u) - N p (r, v)‖ ≤ L p * ‖u - v‖) ∧
      ∀ p (r : UnitSlab), 0 < (r : ℝ) → ∀ (J : torusC1Submodule Conn) x,
        let t := T₀ p * (r : ℝ)
        N p (r, roughJetWeight γ t J) x =
          t ^ (2 * γ + 1 / 2) • backgroundFlatForcing S (B p t) J.1.1 x := by
  let : MeasurableSpace Conn := borel Conn
  let : BorelSpace Conn := ⟨rfl⟩
  let a (p : P) (r : UnitSlab × Torus2) := roughSlabCoefficients S γ (B p) (T₀ p * r.1) r.2
  have ha (p : P) : Continuous (a p) :=
    continuous_roughSlabCoefficients S hγ hγ' (hT₀ p) (hB p)
  have ham (r : UnitSlab × Torus2) : Measurable[mP, borel Coefficients] (fun p => a p r) :=
    measurable_roughSlabCoefficients S hγ hγ' T₀ hT₀ hTm B hB hBm r.1 r.2
  have hF := contDiff_roughSlabForce S
  let D := UnitSlab × ConnJets
  let F (p : P) (q : D × Torus2) := roughSlabForce S
    (a p (q.1.1, q.2), (q.1.2.1 q.2, q.1.2.2 q.2))
  have hFc (p : P) : Continuous (F p) := by
    have haComp : Continuous (fun q : D × Torus2 => a p (q.1.1, q.2)) :=
      (ha p).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have h₁ : Continuous (fun q : D × Torus2 => q.1.2.1 q.2) :=
      continuous_eval.comp (continuous_fst.comp continuous_fst.snd |>.prodMk continuous_snd)
    have h₂ : Continuous (fun q : D × Torus2 => q.1.2.2 q.2) :=
      continuous_eval.comp (continuous_snd.comp continuous_fst.snd |>.prodMk continuous_snd)
    exact hF.continuous.comp (haComp.prodMk (h₁.prodMk h₂))
  let N₀ (p : P) (z : D) : ConnValues :=
    ⟨fun x => F p (z, x), (hFc p).comp (continuous_const.prodMk continuous_id)⟩
  let N (p : P) : C(D, ConnValues) :=
    ⟨N₀ p, ContinuousMap.continuous_of_continuous_uncurry _ (hFc p)⟩
  have hNm (z : D) : Measurable[mP, borel ConnValues] (fun p => N p z) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    exact (hF.continuous.comp (continuous_id.prodMk continuous_const)).borel_measurable.comp
      (ham (z.1, x))
  obtain ⟨L, hLm, hL, hPoint⟩ := exists_measurable_roughSlab_lipschitz a ha ham hF
  refine ⟨N, L, hLm, hL, hNm, ?_, ?_, ?_⟩
  · intro p r
    apply ContinuousMap.ext
    intro x
    exact roughSlabForce_zero S (a p (r, x))
  · intro p r u v hu hv
    refine (ContinuousMap.norm_le _ (mul_nonneg (hL p) (norm_nonneg _))).2 ?_
    intro x
    let ev (z : ConnJets) : PointJet := (z.1 x, z.2 x)
    have hev (z : ConnJets) : ‖ev z‖ ≤ ‖z‖ :=
      max_le_max (z.1.norm_coe_le_norm x) (z.2.norm_coe_le_norm x)
    change ‖roughSlabForce S (a p (r, x), ev u) - roughSlabForce S (a p (r, x), ev v)‖ ≤ _
    exact (hPoint p (r, x) _ _ ((hev u).trans hu) ((hev v).trans hv)).trans
      (mul_le_mul_of_nonneg_left (hev (u - v)) (hL p))
  · intro p r hr J x
    exact roughSlabForce_eq S (mul_pos (hT₀ p) hr) (B p) J x

/-- Internal (#100; H7 measurable preparation). A measurable initial slab for the actual
background DeTurck perturbation, with the physical flat mild equation and its little
negative Hölder trace on the selected closed slab. -/
theorem exists_measurable_backgroundDeturck_roughMild_internal
    {P : Type*} [mP : MeasurableSpace P] (S : YMHSetting n 𝔤 V)
    {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2)
    (T₀ : P → ℝ) (hT₀ : ∀ p, 0 < T₀ p) (hT₁ : ∀ p, T₀ p ≤ 1) (hTm : Measurable T₀)
    {B : P → ℝ → Torus2 → Conn} (hB : ∀ p, IsYMFlowOn S (Icc 0 (T₀ p)) (B p))
    (hBm : ∀ (r : UnitSlab) x, Measurable[mP, borel Conn] fun p => B p (T₀ p * r) x)
    {u₀ : P → TestDual Conn} (hu₀ : ∀ p, u₀ p ∈ negHolderSpace (-κ))
    (hu₀m : ∀ φ, Measurable[mP, borel Conn] fun p => u₀ p φ) :
    ∃ T : P → ℝ, Measurable T ∧
    ∃ (U : P → C(UnitSlab, ConnJets)) (f : P → C(UnitSlab, ConnValues))
      (W : P → ℝ → TestDual Conn),
      Measurable U ∧ Measurable f ∧
      (∀ φ, Measurable[mP.prod inferInstance, borel Conn] fun z : P × ℝ => W z.1 z.2 φ) ∧
      ∀ p, ∃ hT : T p ∈ Ioc (0 : ℝ) (T₀ p),
        ∃ (scale : C(UnitSlab, Icc (0 : ℝ) (T p)))
          (v : C(Icc (0 : ℝ) (T p), ConnJets)) (g : C(Icc (0 : ℝ) (T p), ConnValues))
          (J : Icc (0 : ℝ) (T p) → torusC1Submodule Conn),
          (∀ r, (scale r : ℝ) = T p * r) ∧ U p = v.comp scale ∧ f p = g.comp scale ∧
          v ⟨0, le_rfl, hT.1.le⟩ = 0 ∧
          (∀ t, v t = roughJetWeight (κ / 2) t (J t)) ∧
          (∀ t : Ioc (0 : ℝ) (T p), ∀ x : Torus2,
            let qt : Icc (0 : ℝ) (T p) := ⟨t, t.2.1.le, t.2.2⟩
            ((t : ℝ) ^ (-(κ + 1 / 2)) • g qt) x =
              backgroundFlatForcing S (B p t) (J qt).1.1 x ∧
            (J qt).1.1 x = heatFlow t (u₀ p) x +
              (roughFlatJetDuhamel hT.1.le (κ + 1 / 2) g t).1.1 x) ∧
          IsContNegHolderOn (-κ) (Icc 0 (T p)) (W p) ∧ W p 0 = u₀ p ∧
          ∀ t : Ioc (0 : ℝ) (T p), IsRepresentedBy (W p t) (J ⟨t, t.2.1.le, t.2.2⟩).1.1 := by
  let : MeasurableSpace Conn := borel Conn
  let : BorelSpace Conn := ⟨rfl⟩
  have hb : κ + 1 / 2 < 1 := by linarith
  have hγ : 0 ≤ κ / 2 := by positivity
  have hγ' : κ / 2 ≤ 1 / 2 := by linarith
  obtain ⟨N, L, hLm, hL, hNm, hN₀, hLip, hNEq⟩ :=
    exists_measurable_normalizedBackgroundForce_internal S hγ hγ' T₀ hT₀ hTm B hB hBm
  -- The fixed-length Picard branches use the Carathéodory adapter. On each branch
  -- the Duhamel operator is constant in the parameter, so its evaluations are measurable.
  obtain ⟨_, _, _, _, _, _, _, _, k, _, hkm, _, U, f, W, hUm, hfm, hWm, hSol⟩ :=
    measurable_roughFlatMild_internal hκ hb T₀ L hT₀ hT₁ hL hTm hLm u₀ hu₀ hu₀m N hNm hN₀ hLip
  refine ⟨absoluteDyadic_internal ∘ k, hkm, U, f, W, hUm, hfm, hWm, fun p => ?_⟩
  obtain ⟨hT, scale, capTime, hscale, hcap, v, g, J, hU, hf, hv₀, _, _, hv, hN,
    hDuh, hW, hW₀, hRep⟩ := hSol p
  refine ⟨hT, scale, v, g, J, hscale, hU, hf, hv₀, hv, ?_, hW, hW₀, hRep⟩
  intro t x
  refine ⟨?_, hDuh t x⟩
  let qt : Slab (k p) := ⟨t, t.2.1.le, t.2.2⟩
  let d := absoluteDyadic_internal (k p)
  have hd : 0 < d := hT.1
  let r : UnitSlab := ⟨(t : ℝ) / d,
    div_nonneg t.2.1.le hd.le, (div_le_one hd).2 t.2.2⟩
  have hqt : scale r = qt := by
    apply Subtype.ext
    rw [hscale]
    change d * ((t : ℝ) / d) = t
    field_simp [hd.ne']
  have htr : (capTime r : ℝ) = (t : ℝ) / T₀ p := by rw [hcap, hqt]
  have htpos : 0 < (capTime r : ℝ) := by rw [htr]; exact div_pos t.2.1 (hT₀ p)
  have ht : T₀ p * (capTime r : ℝ) = (t : ℝ) := by
    rw [htr]
    field_simp [(hT₀ p).ne']
  have hg : g qt = N p (capTime r, roughJetWeight (κ / 2) t (J qt)) := by
    have h := hN r
    rwa [hU, hf, ContinuousMap.comp_apply, ContinuousMap.comp_apply, hqt, hv] at h
  have hEq := hNEq p (capTime r) htpos (J qt) x
  dsimp only at hEq
  rw [ht, show 2 * (κ / 2) + 1 / 2 = κ + 1 / 2 by ring] at hEq
  change ((t : ℝ) ^ (-(κ + 1 / 2)) • g qt) x = _
  rw [ContinuousMap.smul_apply, hg, hEq, smul_smul, ← Real.rpow_add t.2.1,
    neg_add_cancel, Real.rpow_zero, one_smul]

end BackgroundForce

end MeasurableInitialSlab

end YangMillsGlobal

end
