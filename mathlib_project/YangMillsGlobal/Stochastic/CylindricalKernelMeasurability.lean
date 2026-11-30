/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelCovariance

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Jointly measurable cylindrical kernel integrals

An `L²`-valued measurable family with separable range has a jointly
measurable representative that agrees with the prescribed `L²` class
at each fixed parameter. We use this for scalar cylindrical integrals and
then assemble the vector version in the standard orthonormal basis.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {A Ω : Type*} [mA : MeasurableSpace A] [mΩ : MeasurableSpace Ω]

/-- A measurable real `L²` family with separable range admits a measurable
function on the parameter-sample product representing each section. -/
theorem exists_measurable_Lp_two_family {μ : Measure Ω} (F : A → Lp ℝ 2 μ)
    (hF : @Measurable _ _ mA (borel _) F) (hSep : IsSeparable (range F)) :
    ∃ J : A × Ω → ℝ, Measurable J ∧ ∀ a, (fun ω => J (a, ω)) =ᵐ[μ] F a := by
  classical
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  let : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  obtain ⟨s, hs, hclose⟩ := hSep
  obtain ⟨d, hd⟩ := (hs.insert 0).exists_eq_range (insert_nonempty 0 s)
  let ε (n : ℕ) : ℝ≥0 := (1 / 2 : ℝ≥0) ^ n
  have hchoose (n : ℕ) (a : A) : ∃ k, edist (F a) (d k) < ε n := by
    have h : F a ∈ closure (range d) := by
      rw [← hd]
      exact closure_mono (subset_insert 0 s) (hclose (mem_range_self a))
    have hε : 0 < (ε n : ℝ≥0∞) := by
      exact_mod_cast (show 0 < ε n by positivity)
    obtain ⟨u, ⟨k, rfl⟩, hu⟩ := EMetric.mem_closure_iff.1 h _ hε
    exact ⟨k, hu⟩
  let g (n : ℕ) (p : A × Ω) := d (Nat.find (hchoose n p.1)) p.2
  have hg (n : ℕ) : Measurable (g n) := by
    exact Measurable.find (fun k => (Lp.stronglyMeasurable (d k)).measurable.comp measurable_snd)
      (fun k => measurableSet_lt (measurable_edist_left.comp (hF.comp measurable_fst))
        measurable_const) (fun p => hchoose n p.1)
  have hlim (a : A) : ∀ᵐ ω ∂μ, Tendsto (fun n => g n (a, ω)) atTop (𝓝 (F a ω)) := by
    have hsum : (∑' n, eLpNorm (fun ω => g n (a, ω) - F a ω) 2 μ) ≠ ∞ := by
      have hεsum : (∑' n, (ε n : ℝ≥0∞)) ≠ ∞ :=
        ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_geometric (by norm_num))
      apply (lt_of_le_of_lt (tsum_le_tsum (fun n => ?_)) hεsum.lt_top).ne
      let i := Nat.find (hchoose n a)
      change eLpNorm (⇑(d i) - ⇑(F a)) 2 μ ≤ _
      rw [← Lp.edist_def, edist_comm]
      exact (Nat.find_spec (hchoose n a)).le
    filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num) hsum] with ω hω
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [dist_eq_norm] using hω.tendsto_atTop_zero
  let C : Set (A × Ω) := {p | ∃ x, Tendsto (fun n => g n p) atTop (𝓝 x)}
  have hC : MeasurableSet C :=
    StronglyMeasurable.measurableSet_exists_tendsto (fun n => (hg n).stronglyMeasurable)
  refine ⟨C.indicator (fun p => limUnder atTop (fun n => g n p)), ?_, ?_⟩
  · have hm := StronglyMeasurable.limUnder (l := atTop) (fun n => (hg n).stronglyMeasurable)
    exact hm.measurable.indicator hC
  · intro a
    filter_upwards [hlim a] with ω hω
    have hp : (a, ω) ∈ C := ⟨_, hω⟩
    exact (indicator_of_mem hp _).trans hω.limUnder_eq

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}
  [IsProbabilityMeasure P]

/-- A parameterized scalar cylindrical integral has a jointly measurable
version when the deterministic inputs are measurable with separable range. -/
theorem IsCylindricalWiener.exists_measurable_cylindricalIntegration_family
    (hW : IsCylindricalWiener 𝓕 P W) (F : A → cylindricalIntervalClosure Y)
    (hF : @Measurable _ _ mA (borel _) F) (hSep : IsSeparable (range F)) :
    ∃ J : A × Ω → ℝ, Measurable J ∧
      ∀ a, (fun ω => J (a, ω)) =ᵐ[P] (hW.cylindricalIntegration (F a) : Ω → ℝ) := by
  let : MeasurableSpace (cylindricalIntervalClosure Y) := borel _
  let : BorelSpace (cylindricalIntervalClosure Y) := ⟨rfl⟩
  let : MeasurableSpace (Lp ℝ 2 P) := borel _
  let : BorelSpace (Lp ℝ 2 P) := ⟨rfl⟩
  let I := hW.cylindricalIntegration
  apply exists_measurable_Lp_two_family (I ∘ F) (I.continuous.measurable.comp hF)
  rw [range_comp]
  exact hSep.image I.continuous

/-- The coordinate versions assemble to a jointly measurable vector integral.
The almost-everywhere agreement holds for each fixed deterministic parameter. -/
theorem IsCylindricalWiener.exists_measurable_cylindricalVectorIntegral_family
    [MeasurableSpace Y] [BorelSpace Y]
    (hW : IsCylindricalWiener 𝓕 P W)
    (F : A → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (hF : ∀ j, @Measurable _ _ mA (borel _) (fun a => F a j))
    (hSep : ∀ j, IsSeparable (range (fun a => F a j))) :
    ∃ J : A × Ω → Y, Measurable J ∧
      ∀ a, (fun ω => J (a, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F a) := by
  choose J hJ he using (fun j =>
    hW.exists_measurable_cylindricalIntegration_family (fun a => F a j) (hF j) (hSep j))
  let b := stdOrthonormalBasis ℝ Y
  refine ⟨fun p => ∑ j, J j p • b j, ?_, ?_⟩
  · exact Finset.measurable_sum Finset.univ (fun j _ =>
      (continuous_id.smul (continuous_const (y := b j))).measurable.comp (hJ j))
  · intro a
    filter_upwards [ae_all_iff.2 (fun j => he j a)] with ω hω
    exact Finset.sum_congr rfl fun j _ => congrArg (fun c : ℝ => c • b j) (hω j)

/-- Continuous rows on a compact parameter space give a jointly measurable
version of the vector integral. -/
theorem IsCylindricalWiener.exists_measurable_cylindricalVectorIntegral_family_of_continuous
    [TopologicalSpace A] [OpensMeasurableSpace A] [CompactSpace A]
    [MeasurableSpace Y] [BorelSpace Y]
    (hW : IsCylindricalWiener 𝓕 P W)
    (F : A → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (hF : ∀ j, Continuous (fun a => F a j)) :
    ∃ J : A × Ω → Y, Measurable J ∧
      ∀ a, (fun ω => J (a, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F a) := by
  let : MeasurableSpace (cylindricalIntervalClosure Y) := borel _
  let : BorelSpace (cylindricalIntervalClosure Y) := ⟨rfl⟩
  exact hW.exists_measurable_cylindricalVectorIntegral_family F (fun j => (hF j).measurable)
    (fun j => (isCompact_range (hF j)).isSeparable)

end YangMillsGlobal
