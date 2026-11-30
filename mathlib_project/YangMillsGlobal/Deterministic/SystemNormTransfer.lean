/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.System

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.OpenPos
import YangMillsGlobal.Heat.IteratedCovariantKernelGradients
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.TerminalForcedWordEstimates

/-! # Pointwise transfer for the deterministic continuity norm

Compare the mixed essential supremum of the ordered covariant words with their pointwise jet
supremum in §5 of `Yang-Mills_Global.tex` (L6831–6832, L6862–6866).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal

variable {𝔤 : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]

namespace Proofs

private theorem mixedTopNorm_eq_iSup_enorm {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} (hT : 0 < T) {f : ℝ → Torus2 → E}
    (hf : Continuous (fun q : Ioc 0 T × Torus2 => f q.1 q.2)) :
    eLpNorm (fun s => eLpNorm (f s) ⊤ volume) ⊤ (volume.restrict (Ioc 0 T)) =
      ⨆ (s ∈ Ioc 0 T) (x : Torus2), ‖f s x‖ₑ := by
  let inner := fun s => eLpNorm (f s) ⊤ volume
  let bound := eLpNormEssSup inner (volume.restrict (Ioc 0 T))
  have hspace (s : ℝ) (hs : s ∈ Ioc 0 T) : inner s = ⨆ x : Torus2, ‖f s x‖ₑ := by
    have hc : Continuous (f s) :=
      hf.comp ((continuous_const (y := (⟨s, hs⟩ : Ioc 0 T))).prodMk continuous_id)
    change eLpNorm (f s) ⊤ volume = _
    rw [eLpNorm_exponent_top hc.aestronglyMeasurable]
    refine le_antisymm (eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ (le_iSup _))) ?_
    refine iSup_le fun x => ?_
    let c := eLpNormEssSup (f s) volume
    have heq : (fun y => min ‖f s y‖ₑ c) =ᵐ[volume] (fun y => ‖f s y‖ₑ) :=
      (ae_le_eLpNormEssSup (f := f s)).mono fun _ hy => min_eq_left hy
    have hn := continuous_enorm.comp hc
    exact min_eq_left_iff.mp (congrFun
      ((Continuous.ae_eq_iff_eq volume (hn.min continuous_const) hn).mp heq) x)
  have htime (x : Torus2) : Continuous (fun s : Ioc 0 T => ‖f s x‖ₑ) :=
    continuous_enorm.comp (hf.comp (continuous_id.prodMk continuous_const))
  have hmeas : AEStronglyMeasurable inner (volume.restrict (Ioc 0 T)) := by
    apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioc
    have hs : LowerSemicontinuous (fun s : Ioc 0 T => ⨆ x : Torus2, ‖f s x‖ₑ) :=
      lowerSemicontinuous_iSup fun x => (htime x).lowerSemicontinuous
    change Measurable (fun s : Ioc 0 T => inner s)
    rw [show (fun s : Ioc 0 T => inner s) = (fun s : Ioc 0 T => ⨆ x : Torus2, ‖f s x‖ₑ) from
      funext fun s => hspace s.1 s.2]
    exact hs.measurable
  change eLpNorm inner ⊤ (volume.restrict (Ioc 0 T)) = _
  rw [eLpNorm_exponent_top hmeas]
  refine le_antisymm (eLpNormEssSup_le_of_ae_enorm_bound ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [enorm_eq_self, hspace s hs]
    exact le_iSup_of_le s (le_iSup (fun _ : s ∈ Ioc 0 T => ⨆ x : Torus2, ‖f s x‖ₑ) hs)
  · refine iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_
    have hc : ContinuousOn (fun s => ‖f s x‖ₑ) (Ioc 0 T) :=
      continuousOn_iff_continuous_domRestrict.mpr (htime x)
    have heq : (fun s => min ‖f s x‖ₑ bound) =ᵐ[volume.restrict (Ioc 0 T)]
        (fun s => ‖f s x‖ₑ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_le_eLpNormEssSup (f := inner)]
        with s hs hsb
      rw [enorm_eq_self, hspace s hs] at hsb
      exact min_eq_left ((le_iSup (fun y => ‖f s y‖ₑ) x).trans hsb)
    have hd : Ioc (0 : ℝ) T ⊆ closure (interior (Ioc 0 T)) := by
      rw [interior_Ioc, closure_Ioo hT.ne]
      exact Ioc_subset_Icc_self
    exact min_eq_left_iff.mp (Measure.eqOn_of_ae_eq heq (hc.inf continuousOn_const) hc hd ht)

/-- Internal (L6831–6832, L6862–6866). Use positive-slab continuity and full support
to compare the mixed norm with the pointwise sum of the ordered words. -/
theorem deterministicContinuityNorm_compare_pointwise_jets
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T a : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) :
    let P := ⨆ (j : Fin 3) (t ∈ Ioc 0 T) (x : Torus2),
      ENNReal.ofReal (t ^ ((((j : ℕ) : ℝ) + a) / 2) *
        deterministicForceJetSize act (B t) (u t) x j)
    P ≤ deterministicContinuityNorm act B T a u ∧
      deterministicContinuityNorm act B T a u ≤ 4 * P := by
  intro P
  let weight (j : Fin 3) (t : ℝ) := t ^ ((((j : ℕ) : ℝ) + a) / 2)
  let jet (j : Fin 3) (w : List (Fin 2)) (t : ℝ) (x : Torus2) :=
    weight j t • covariantDerivativeWord act (B t) (u t) w x
  let wordNorm (j : Fin 3) := weightedWordMixedNorm act B T ⊤ ⊤ (weight j) u
  let point (j : Fin 3) (t : ℝ) (x : Torus2) :=
    ENNReal.ofReal (weight j t * deterministicForceJetSize act (B t) (u t) x j)
  have hjet (j : Fin 3) (w : List (Fin 2)) :
      Continuous (fun q : Ioc 0 T × Torus2 => jet j w q.1 q.2) := by
    apply continuous_torusLift_slab
    intro q hq
    have ht : q.1 ∈ Ioc 0 T := hq.1
    have hhalf : q.1 / 2 < q.1 := half_lt_self ht.1
    have hslab : Icc (q.1 / 2) T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
      prod_mono (fun _ hs => ⟨(half_pos ht.1).trans_le hs.1, hs.2⟩) Subset.rfl
    have hw := contDiffOn_covariantDerivativeWord act (hhalf.trans_le ht.2)
      (hB.mono hslab) (hu.mono hslab) w
    have hn : Icc (q.1 / 2) T ×ˢ (univ : Set (Fin 2 → ℝ)) ∈ 𝓝[Ioc 0 T ×ˢ univ] q := by
      filter_upwards [nhdsWithin_le_nhds (continuous_fst.continuousAt.preimage_mem_nhds
        (Ici_mem_nhds hhalf)), self_mem_nhdsWithin] with y hy hy'
      exact ⟨⟨hy, hy'.1.2⟩, mem_univ _⟩
    exact (continuousWithinAt_fst.rpow_const (.inl ht.1.ne')).smul
      ((hw.continuousOn q ⟨⟨hhalf.le, ht.2⟩, mem_univ _⟩).mono_of_mem_nhdsWithin hn)
  have hWordNorm (j : Fin 3) (w : List (Fin 2)) :
      wordNorm j w = ⨆ (t ∈ Ioc 0 T) (x : Torus2), ‖jet j w t x‖ₑ :=
    mixedTopNorm_eq_iSup_enorm hT (hjet j w)
  have hsum (j : Fin 3) (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      point j t x = ((covariantDerivativeWords j).map (fun w => ‖jet j w t x‖ₑ)).sum := by
    have hn : 0 ≤ weight j t := Real.rpow_nonneg ht.1.le _
    dsimp only [point, deterministicForceJetSize]
    rw [← List.sum_map_mul_left]
    generalize covariantDerivativeWords (j : ℕ) = words
    induction words with
    | nil => simp
    | cons w words ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ENNReal.ofReal_add (mul_nonneg hn (norm_nonneg _)) (List.sum_nonneg (by
        intro y hy
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
        exact mul_nonneg hn (norm_nonneg _))), ih]
      have hword : ‖jet j w t x‖ₑ =
          ENNReal.ofReal (weight j t * ‖covariantDerivativeWord act (B t) (u t) w x‖) := by
        rw [← ofReal_norm (jet j w t x)]
        simp only [jet, norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
      rw [hword]
  have hP (j : Fin 3) (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      ((covariantDerivativeWords j).map (fun w => ‖jet j w t x‖ₑ)).sum ≤ P := by
    rw [← hsum j t ht x]
    exact le_iSup_of_le j (le_iSup_of_le t (le_iSup_of_le ht (le_iSup (point j t) x)))
  constructor
  · refine iSup_le fun j => iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_
    change point j t x ≤ _
    rw [hsum j t ht x]
    calc
      _ ≤ ((covariantDerivativeWords j).map (wordNorm j)).sum := by
        refine List.sum_le_sum fun w _ => ?_
        rw [hWordNorm]
        exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup (fun y => ‖jet j w t y‖ₑ) x))
      _ ≤ deterministicContinuityNorm act B T a u :=
        le_iSup (fun i : Fin 3 => ((covariantDerivativeWords i).map (wordNorm i)).sum) j
  · refine iSup_le fun j => ?_
    have hw (w : List (Fin 2)) (hw : w ∈ covariantDerivativeWords j) : wordNorm j w ≤ P := by
      rw [hWordNorm]
      refine iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_
      exact (List.single_le_sum (fun _ _ => bot_le) _
        (List.mem_map_of_mem (f := fun v => ‖jet j v t x‖ₑ) hw)).trans (hP j t ht x)
    change ((covariantDerivativeWords j).map (wordNorm j)).sum ≤ 4 * P
    calc
      _ ≤ (covariantDerivativeWords j).length • P := by
        have h := List.sum_le_length_nsmul ((covariantDerivativeWords j).map (wordNorm j)) P
          (fun _ hy => by
            obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hy
            exact hw w hw')
        rwa [List.length_map] at h
      _ ≤ 4 * P := by
        rw [nsmul_eq_mul, forcedWord_count_internal]
        gcongr
        fin_cases j <;> norm_num

end Proofs

end YangMillsGlobal

end
