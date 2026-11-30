/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.System

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.OpenPos
import YangMillsGlobal.Deterministic.ConnectionCorrection
import YangMillsGlobal.Deterministic.HiggsRemainderEstimates
import YangMillsGlobal.Deterministic.LargeHiggsTraceEstimates
import YangMillsGlobal.Deterministic.RestartEstimates
import YangMillsGlobal.Deterministic.SystemEstimates
import YangMillsGlobal.Deterministic.SystemNormTransfer
import YangMillsGlobal.Heat.CovariantRoughPropagation
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.IteratedCovariantKernelGradients
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.TerminalForcedWordEstimates
import YangMillsGlobal.SYMHEps.CoefficientGrowth
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantComparison

/-! # Closing the deterministic Higgs remainder estimate

Apply the terminal forcing bound to each positive prefix and close the scalar estimate
from the zero-trace startup (TeX L7059–7113).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem remainderTop_eq_iSup
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {μ : Measure X} [μ.IsOpenPosMeasure]
    {A : Type*} [TopologicalSpace A] [TopologicalSpace.PseudoMetrizableSpace A]
    [ContinuousENorm A] {u : X → A} {s : Set X}
    (hs : MeasurableSet s) (hd : s ⊆ closure (interior s)) (hu : ContinuousOn u s) :
    eLpNorm u ⊤ (μ.restrict s) = ⨆ x ∈ s, ‖u x‖ₑ := by
  rw [eLpNorm_exponent_top (hu.aestronglyMeasurable hs)]
  refine le_antisymm (eLpNormEssSup_le_of_ae_enorm_bound ?_) ?_
  · exact (ae_restrict_mem hs).mono fun x hx =>
      le_iSup_of_le x (le_iSup (fun _ : x ∈ s => ‖u x‖ₑ) hx)
  · let b := eLpNormEssSup u (μ.restrict s)
    have heq : (fun x => min ‖u x‖ₑ b) =ᵐ[μ.restrict s] (fun x => ‖u x‖ₑ) :=
      (ae_le_eLpNormEssSup (f := u)).mono fun _ hx => min_eq_left hx
    exact iSup_le fun x => iSup_le fun hx => min_eq_left_iff.mp
      (Measure.eqOn_of_ae_eq heq (hu.enorm.inf continuousOn_const) hu.enorm hd hx)

private theorem remainderMixedTop_eq_iSup {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : ℝ → Torus2 → E} (hT : 0 < T)
    (hf : Continuous (fun z : Ioc 0 T × Torus2 => f z.1 z.2)) :
    eLpNorm (fun s => eLpNorm (f s) ⊤ volume) ⊤ (volume.restrict (Ioc 0 T)) =
      ⨆ (s ∈ Ioc 0 T) (x : Torus2), ‖f s x‖ₑ := by
  let F : C(Ioc 0 T × Torus2, E) := ⟨_, hf⟩
  let g (s : ℝ) := eLpNorm (f s) ⊤ volume
  have hg (t : ℝ) (ht : t ∈ Ioc 0 T) : g t = ⨆ x : Torus2, ‖f t x‖ₑ := by
    have hc : Continuous (f t) := (F.curry ⟨t, ht⟩).continuous
    simpa only [g, Measure.restrict_univ, mem_univ, iSup_pos] using
      remainderTop_eq_iSup (μ := (volume : Measure Torus2)) MeasurableSet.univ
        (by simp) hc.continuousOn
  have hgc : ContinuousOn g (Ioc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_enorm.comp F.curry.continuous).congr fun t => ?_
    change ‖F.curry t‖ₑ = g t
    rw [ContinuousMap.enorm_eq_iSup_enorm, hg t t.property]
    rfl
  have hd : Ioc (0 : ℝ) T ⊆ closure (interior (Ioc 0 T)) := by
    rw [interior_Ioc, closure_Ioo hT.ne]
    exact Ioc_subset_Icc_self
  change eLpNorm g ⊤ _ = _
  rw [remainderTop_eq_iSup measurableSet_Ioc hd hgc]
  simp only [enorm_eq_self]
  exact iSup_congr fun t => iSup_congr fun ht => hg t ht

private theorem remainderRunning_continuousOn {T : ℝ} {g W : ℝ → ℝ}
    (hg : ContinuousOn g (Ioc 0 T))
    (hW : ∀ t ∈ Ioc 0 T, ∀ c : ℝ, W t ≤ c ↔ ∀ s ∈ Ioc 0 t, g s ≤ c) :
    ContinuousOn W (Ioc 0 T) := by
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨d, hd, hnear⟩ := Metric.continuousWithinAt_iff.mp (hg t ht) (ε / 3) (by positivity)
  refine ⟨d, hd, fun r hr hrnear => ?_⟩
  have hnear' (s : ℝ) (hs : s ∈ Ioc 0 T) (hsd : |s - t| < d) :
      |g s - g t| < ε / 3 := by
    simpa only [Real.dist_eq] using hnear hs (by simpa only [Real.dist_eq] using hsd)
  have hrnear' : |r - t| < d := by simpa only [Real.dist_eq] using hrnear
  have hforward : W r ≤ W t + ε / 3 := by
    apply (hW r hr _).mpr
    intro s hs
    by_cases hst : s ≤ t
    · have := (hW t ht _).mp le_rfl s ⟨hs.1, hst⟩
      linarith
    · have hs' := (hnear' s ⟨hs.1, hs.2.trans hr.2⟩ (by
        rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hst))]
        linarith [hs.2, (abs_lt.mp hrnear').2])).le
      have := (hW t ht _).mp le_rfl t ⟨ht.1, le_rfl⟩
      linarith [le_abs_self (g s - g t)]
  have hback : W t ≤ W r + 2 * (ε / 3) := by
    apply (hW t ht _).mpr
    intro s hs
    by_cases hsr : s ≤ r
    · have := (hW r hr _).mp le_rfl s ⟨hs.1, hsr⟩
      linarith
    · have hs' := abs_lt.mp (hnear' s ⟨hs.1, hs.2.trans ht.2⟩ (by
        rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
        linarith [lt_of_not_ge hsr, (abs_lt.mp hrnear').1]))
      have := (hW r hr _).mp le_rfl r ⟨hr.1, le_rfl⟩
      linarith [(abs_lt.mp (hnear' r hr hrnear')).1]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private theorem remainderRunning_bounds (S : YMHSetting n 𝔤 V) {T D δ : ℝ}
    (hD : 0 ≤ D) (hδ : 0 < δ)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {w : ℝ → Torus2 → V}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => w z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hDec : ∀ t ∈ Ioc 0 T, higgsRemainderNorm S t B w ≤ ENNReal.ofReal (D * t ^ δ)) :
    let W := fun t => (higgsRemainderNorm S t B w).toReal
    ContinuousOn W (Icc 0 T) ∧ W 0 = 0 ∧ HasUniformZeroInitialTrace T w ∧
      ∀ t ∈ Ioc 0 T, ENNReal.ofReal (W t) = higgsRemainderNorm S t B w ∧
        (∀ s ∈ Ioc 0 t, ∀ x, ‖w s x‖ ≤ W t ∧
          ∀ i : Fin 2, ‖covD (higgsAct S) (B s) i (w s) x‖ ≤ W t * s ^ (-(1 / 2 : ℝ))) ∧
        ∀ Q : ℝ, 0 ≤ Q →
          (∀ s ∈ Ioc 0 t, ∀ x, s ^ ((0 : ℝ) / 2) *
            deterministicForceJetSize (higgsAct S) (B s) (w s) x 0 ≤ Q ∧
            s ^ (1 / 2 : ℝ) * deterministicForceJetSize (higgsAct S) (B s) (w s) x 1 ≤ Q) →
          W t ≤ 3 * Q := by
  intro W
  let act := higgsAct S
  let v (a : List (Fin 2)) (s : ℝ) (x : Torus2) :=
    s ^ ((a.length : ℝ) / 2) • covariantDerivativeWord act (B s) (w s) a x
  let J (a : List (Fin 2)) (t : ℝ) := weightedWordMixedNorm act B t ⊤ ⊤
    (fun s => s ^ ((a.length : ℝ) / 2)) w a
  have hN (t : ℝ) : higgsRemainderNorm S t B w = J [] t + (J [0] t + J [1] t) := by
    simp [higgsRemainderNorm, weightedDerivativeMixedNorm, covariantDerivativeWords,
      J, act]
  have hJle (t : ℝ) :
      J [] t ≤ higgsRemainderNorm S t B w ∧ J [0] t ≤ higgsRemainderNorm S t B w ∧
        J [1] t ≤ higgsRemainderNorm S t B w := by
    rw [hN]
    exact ⟨le_self_add, le_self_add.trans le_add_self, le_add_self.trans le_add_self⟩
  have hJc (a : List (Fin 2)) :
      Continuous (fun z : Ioc 0 T × Torus2 => v a z.1 z.2) := by
    apply continuous_torusLift_slab (f := v a)
    refine (continuousOn_fst.rpow_const
      (s := Ioc 0 T ×ˢ (univ : Set (Fin 2 → ℝ))) fun _ hz => Or.inl hz.1.1.ne').smul ?_
    apply continuousOn_of_locally_continuousOn
    intro z hz
    have ha : z.1 / 2 < z.1 := half_lt_self hz.1.1
    have hsub : Icc (z.1 / 2) T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
      prod_mono (fun _ ht => ⟨(half_pos hz.1.1).trans_le ht.1, ht.2⟩) Subset.rfl
    refine ⟨Ioi (z.1 / 2) ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨ha, mem_univ _⟩, ?_⟩
    exact (contDiffOn_covariantDerivativeWord act (ha.trans_le hz.1.2)
      (hB.mono hsub) (hw.mono hsub) a).continuousOn.mono
        (fun _ ht => ⟨⟨ht.2.1.le, ht.1.1.2⟩, ht.1.2⟩)
  have hSup (a : List (Fin 2)) {t : ℝ} (ht : t ∈ Ioc 0 T) :
      J a t = ⨆ (s ∈ Ioc 0 t) (x : Torus2), ‖v a s x‖ₑ := by
    have hi : Continuous (fun s : Ioc 0 t =>
        (⟨s, Ioc_subset_Ioc_right ht.2 s.property⟩ : Ioc 0 T)) :=
      continuous_subtype_val.subtype_mk _
    exact remainderMixedTop_eq_iSup ht.1 ((hJc a).comp (hi.prodMap continuous_id))
  have hFin {t : ℝ} (ht : t ∈ Ioc 0 T) : higgsRemainderNorm S t B w ≠ ⊤ :=
    (lt_of_le_of_lt (hDec t ht) ENNReal.ofReal_lt_top).ne
  have hLower (a : List (Fin 2)) {t : ℝ} (ht : t ∈ Ioc 0 T) {s : ℝ} (hs : s ∈ Ioc 0 t)
      (x : Torus2) : ‖v a s x‖ₑ ≤ J a t := by
    rw [hSup a ht]
    exact le_iSup_of_le s (le_iSup_of_le hs (le_iSup (fun y => ‖v a s y‖ₑ) x))
  have hUpper (a : List (Fin 2)) {t Q : ℝ} (ht : t ∈ Ioc 0 T)
      (hQ : ∀ s ∈ Ioc 0 t, ∀ x, ‖v a s x‖ ≤ Q) : J a t ≤ ENNReal.ofReal Q := by
    rw [hSup a ht]
    exact iSup_le fun s => iSup_le fun hs => iSup_le fun x => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hQ s hs x)
  have hCont (a : List (Fin 2)) (ha : ∀ t, J a t ≤ higgsRemainderNorm S t B w) :
      ContinuousOn (J a) (Ioc 0 T) := by
    let F : C(Ioc 0 T × Torus2, V) := ⟨_, hJc a⟩
    let g (s : ℝ) := ⨆ x : Torus2, ‖v a s x‖
    have hg (s : Ioc 0 T) : ‖F.curry s‖ = g s := ContinuousMap.norm_eq_iSup_norm _
    have hgc : ContinuousOn g (Ioc 0 T) :=
      continuousOn_iff_continuous_domRestrict.mpr (F.curry.continuous.norm.congr hg)
    have hJfin {t : ℝ} (ht : t ∈ Ioc 0 T) : J a t ≠ ⊤ :=
      ne_top_of_le_ne_top (hFin ht) (ha t)
    refine (ENNReal.continuous_ofReal.comp_continuousOn
      (remainderRunning_continuousOn (W := fun t => (J a t).toReal) hgc ?_)).congr
        (fun t ht => (ENNReal.ofReal_toReal (hJfin ht)).symm)
    intro t ht c
    constructor
    · intro hc s hs
      have hs' := Ioc_subset_Ioc_right ht.2 hs
      refine le_trans ?_ hc
      rw [← hg ⟨s, hs'⟩, ← ENNReal.ofReal_le_iff_le_toReal (hJfin ht), ofReal_norm,
        ContinuousMap.enorm_eq_iSup_enorm]
      exact (iSup_le fun x => hLower a ht hs x)
    · intro hc
      have hc₀ : 0 ≤ c := (Real.iSup_nonneg fun _ => norm_nonneg _).trans (hc t ⟨ht.1, le_rfl⟩)
      rw [← ENNReal.ofReal_le_ofReal_iff hc₀, ENNReal.ofReal_toReal (hJfin ht)]
      refine hUpper a ht fun s hs x => ?_
      have hs' := Ioc_subset_Ioc_right ht.2 hs
      exact ((ContinuousMap.norm_coe_le_norm (F.curry ⟨s, hs'⟩) x).trans_eq
        (hg ⟨s, hs'⟩)).trans (hc s hs)
  have hW₀ : W 0 = 0 := by
    rw [show W 0 = (higgsRemainderNorm S 0 B w).toReal from rfl, hN]
    simp [J, weightedWordMixedNorm]
  have hWbound (t : ℝ) (ht : t ∈ Ioc 0 T) : W t ≤ D * t ^ δ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hDec t ht)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hD (Real.rpow_nonneg ht.1.le _)))
  have hWc : ContinuousOn W (Icc 0 T) := by
    have hNc : ContinuousOn (fun t => higgsRemainderNorm S t B w) (Ioc 0 T) :=
      ((hCont [] (fun t => (hJle t).1)).add ((hCont [0] (fun t => (hJle t).2.1)).add
        (hCont [1] (fun t => (hJle t).2.2)))).congr fun t _ => hN t
    intro t ht
    by_cases ht₀ : t = 0
    · subst t
      rw [ContinuousWithinAt, hW₀]
      refine squeeze_zero' (g := fun s => D * s ^ δ) (.of_forall fun _ => ENNReal.toReal_nonneg)
        ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with s hs
        rcases eq_or_lt_of_le hs.1 with rfl | h
        · simp [hW₀, Real.zero_rpow hδ.ne']
        · exact hWbound s ⟨h, hs.2⟩
      · simpa only [ContinuousWithinAt, Real.zero_rpow hδ.ne', mul_zero] using
          ((Real.continuous_rpow_const hδ.le).const_mul D).continuousWithinAt
            (s := Icc 0 T) (x := (0 : ℝ))
    · have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht₀)
      have hn : Ioc 0 T ∈ 𝓝[Icc 0 T] t := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hpos)] with s hs h
        exact ⟨h, hs.2⟩
      exact ((ENNReal.continuousAt_toReal (hFin ⟨hpos, ht.2⟩)).comp_continuousWithinAt
        (f := fun s => higgsRemainderNorm S s B w)
        (hNc t ⟨hpos, ht.2⟩)).mono_of_mem_nhdsWithin hn
  have hGrad (i : Fin 2) {s : ℝ} (hs : 0 < s) (x : Torus2) :
      ‖v [i] s x‖ = s ^ (1 / 2 : ℝ) * ‖covD act (B s) i (w s) x‖ := by
    change ‖s ^ ((↑(List.length [i]) : ℝ) / 2) • covD act (B s) i (w s) x‖ = _
    rw [List.length_singleton, Nat.cast_one, norm_smul, Real.norm_of_nonneg
      (Real.rpow_nonneg hs.le _)]
  have hVal {t s : ℝ} (ht : t ∈ Ioc 0 T) (hs : s ∈ Ioc 0 t) (x : Torus2) :
      ‖w s x‖ₑ ≤ higgsRemainderNorm S t B w := by
    simpa [v, covariantDerivativeWord] using (hLower [] ht hs x).trans (hJle t).1
  refine ⟨hWc, hW₀, ?_, fun t ht => ⟨ENNReal.ofReal_toReal (hFin ht), ?_, ?_⟩⟩
  · unfold HasUniformZeroInitialTrace
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun t => ENNReal.ofReal (D * t ^ δ)) ?_ (.of_forall fun _ => bot_le) ?_
    · have hd : ContinuousWithinAt (fun t : ℝ => D * t ^ δ) (Ioc 0 T) 0 :=
        ((Real.continuous_rpow_const hδ.le).const_mul D).continuousWithinAt
      simpa only [Real.zero_rpow hδ.ne', mul_zero, ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal hd
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact iSup_le fun x => ((hVal ht ⟨ht.1, le_rfl⟩ x).trans (hDec t ht))
  · intro s hs x
    refine ⟨(ENNReal.ofReal_le_iff_le_toReal (hFin ht)).mp ?_, fun i => ?_⟩
    · rw [ofReal_norm]
      exact hVal ht hs x
    have h := (hLower [i] ht hs x).trans (show J [i] t ≤ _ by
      fin_cases i
      · exact (hJle t).2.1
      · exact (hJle t).2.2)
    rw [← ofReal_norm, hGrad i hs.1 x] at h
    have hi := (ENNReal.ofReal_le_iff_le_toReal (hFin ht)).mp h
    rw [Real.rpow_neg hs.1.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hs.1 _)).mpr (by rwa [mul_comm])
  · intro Q hQ hJets
    have h₀ : J [] t ≤ ENNReal.ofReal Q :=
      hUpper [] ht fun s hs x => by
        simpa [v, deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord]
          using (hJets s hs x).1
    have h₁ (i : Fin 2) : J [i] t ≤ ENNReal.ofReal Q := by
      refine hUpper [i] ht fun s hs x => ?_
      rw [hGrad i hs.1 x]
      refine (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hs.1.le _)).trans
        ((hJets s hs x).2 : _ ≤ Q)
      have hi : [i] ∈ covariantDerivativeWords 1 := by
        fin_cases i <;> simp [covariantDerivativeWords]
      change ‖covariantDerivativeWord act (B s) (w s) [i] x‖ ≤ _
      exact List.single_le_sum (fun _ hy => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
        exact norm_nonneg _) _
        (List.mem_map_of_mem (f := fun a =>
          ‖covariantDerivativeWord act (B s) (w s) a x‖) hi)
    have hle : higgsRemainderNorm S t B w ≤ ENNReal.ofReal (3 * Q) := by
      rw [hN, show 3 * Q = Q + (Q + Q) by ring,
        ENNReal.ofReal_add hQ (add_nonneg hQ hQ), ENNReal.ofReal_add hQ hQ]
      exact add_le_add h₀ (add_le_add (h₁ 0) (h₁ 1))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by positivity))

private theorem remainder_le_rpow_unweight {t a z c : ℝ} (ht : 0 < t)
    (hz : t ^ a * z ≤ c) : z ≤ c * t ^ (-a) := by
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).mpr (by rwa [mul_comm])

private theorem remainderBackground_divergence_bound (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsDeterministicBackground S κ T B₀ B) :
    ∃ D : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ D := by
  let Q (i : Fin 2) := ⨆ t ∈ Ioc 0 T, ⨆ x : Torus2,
    ENNReal.ofReal (t ^ (1 + κ / 2)) *
      ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ₑ
  have hQ (i : Fin 2) : Q i ≠ ⊤ :=
    ((Finset.single_le_sum (f := Q) (fun _ _ => zero_le) (Finset.mem_univ i)).trans_lt hB.2.2).ne
  refine ⟨(Q 1).toReal + (Q 0).toReal, fun t ht x => ?_⟩
  have hD (i : Fin 2) : t ^ (1 + κ / 2) *
      ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ ≤ (Q i).toReal := by
    refine (ENNReal.ofReal_le_iff_le_toReal (hQ i)).mp ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm]
    exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup (fun y =>
      ENNReal.ofReal (t ^ (1 + κ / 2)) *
        ‖covD S.bracket (B t) i (fun z => curvature S (B t) z 0 1) y‖ₑ) x))
  rw [show (2 + κ) / 2 = 1 + κ / 2 by ring]
  refine (mul_le_mul_of_nonneg_left (norm_oneFormVal_le _) (Real.rpow_nonneg ht.1.le _)).trans ?_
  rw [mul_add, covDivCurvature_apply_zero, covDivCurvature_apply_one, norm_neg]
  exact add_le_add (hD 1) (hD 0)

private theorem remainderRoughHiggs_pointwise_bounds (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsDeterministicBackground S κ T B₀ B)
    {L : ℝ → Torus2 → V} {L₀ : TestDual V}
    (hL : IsCovHeatPropagation (higgsAct S) κ T B L₀ L) :
    let R := covHolderNorm (higgsAct S) κ (-κ) T B L₀
    R ≠ ⊤ → ∀ t ∈ Ioc 0 T, ∀ x,
      ‖L t x‖ ≤ R.toReal * t ^ (-(κ / 2)) ∧
      ∀ j : Fin 2, ‖covD (higgsAct S) (B t) j (L t) x‖ ≤
        R.toReal * t ^ (-((1 + κ) / 2)) := by
  intro R hR
  let D := fun s i => covD (higgsAct S) (B s) i
  have hL₀ : L₀ ∈ negHolderSpace (-κ) := by
    obtain ⟨U, hU, rfl, _⟩ := hL.2.1
    exact hU.1 0 ⟨le_rfl, hT.le⟩
  obtain ⟨_, _, huniq⟩ := exists_isCovHeatPropagation_with_estimate_of_roughEvolution S
    hκ hκ' hT hB.1.2.1 (remainderBackground_divergence_bound S hB) hL₀
  have hNorm : covHolderNormOf D (-κ) T L ≤ R :=
    le_iInf fun u => le_iInf fun hu => (covHolderNormOf_congr_Ioc _ _ _ (huniq L u hL hu)).le
  intro t ht x
  have hWeight (a : ℝ) (ha : 0 ≤ a) : min (t ^ a) 1 = t ^ a :=
    min_eq_left (Real.rpow_le_one ht.1.le (ht.2.trans hT₁) ha)
  refine ⟨remainder_le_rpow_unweight ht.1 ((ENNReal.ofReal_le_iff_le_toReal hR).mp ?_), fun j =>
    remainder_le_rpow_unweight ht.1 ((ENNReal.ofReal_le_iff_le_toReal hR).mp ?_)⟩
  · have h : ENNReal.ofReal (min (t ^ (-(-κ) / 2)) 1) * (⨆ y : Torus2, ‖L t y‖ₑ) ≤
        covHolderNormOf D (-κ) T L :=
      (le_iSup_of_le t (by rw [iSup_pos ht])).trans (le_max_left _ _)
    apply le_trans _ hNorm
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm]
    refine (mul_le_mul' le_rfl (le_iSup (fun y => ‖L t y‖ₑ) x)).trans ?_
    simpa only [neg_neg, hWeight (κ / 2) (by positivity)] using h
  · have h : ENNReal.ofReal (min (t ^ ((-(-κ) + 1) / 2)) 1) *
        (∑ j : Fin 2, ⨆ y : Torus2, ‖D t j (L t) y‖ₑ) ≤ covHolderNormOf D (-κ) T L :=
      (le_iSup_of_le t (by rw [iSup_pos ht])).trans (le_max_right _ _)
    apply le_trans _ hNorm
    rw [neg_neg, add_comm κ 1, hWeight _ (by positivity)] at h
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm]
    refine (mul_le_mul' le_rfl ?_).trans h
    exact (le_iSup (fun y => ‖D t j (L t) y‖ₑ) x).trans
      (Finset.single_le_sum (f := fun i => ⨆ y : Torus2, ‖D t i (L t) y‖ₑ)
        (fun _ _ => zero_le) (Finset.mem_univ j))

private theorem remainder_contDiffOn_deterministicHiggsForce (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hC : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => C z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => H z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      deterministicHiggsForce S (B z.1) (C z.1) (H z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := by
  apply contDiffOn_of_locally_contDiffOn
  intro z hz
  let a := z.1 / 2
  have ha : a < z.1 := half_lt_self hz.1.1
  have hsub : Icc a T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (fun _ ht => ⟨(half_pos hz.1.1).trans_le ht.1, ht.2⟩) Subset.rfl
  refine ⟨Ioi a ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨ha, mem_univ _⟩, ?_⟩
  refine ContDiffOn.mono (s := Icc a T ×ˢ univ) ?_
    (fun _ ht => ⟨⟨ht.2.1.le, ht.1.1.2⟩, ht.1.2⟩)
  have hρ (j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => S.ρStar (C p.1 (torusProj p.2) j)) (Icc a T ×ˢ univ) := by
    let ρj := S.ρStar.toContinuousLinearMap.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j)
    exact ρj.contDiff.comp_contDiffOn (hC.mono hsub)
  have hD (j : Fin 2) := contDiffOn_covD_torusLift (higgsAct S) (ha.trans_le hz.1.2)
    (m := (⊤ : ℕ∞)) (hB.mono hsub) (hH.mono hsub) j
  have hCube : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      ‖H p.1 (torusProj p.2)‖ ^ 2 • H p.1 (torusProj p.2)) (Icc a T ×ˢ univ) := by
    simpa only [real_inner_self_eq_norm_sq] using
      ((hH.mono hsub).inner ℝ (hH.mono hsub)).fun_smul (hH.mono hsub)
  unfold deterministicHiggsForce
  exact
    ((ContDiffOn.sum (s := Finset.univ)
      (fun j _ => ((hρ j).clm_apply (hD j)).const_smul (2 : ℝ))).add
      (ContDiffOn.sum (s := Finset.univ)
        (fun j _ => (hρ j).clm_apply ((hρ j).clm_apply (hH.mono hsub))))).sub hCube

private theorem remainderPrefixProfile_le {b T p q M P R W : ℝ}
    (hb : 0 < b) (hbT : b ≤ T) (hpq : p ≤ q) (hq : q < 1 / 4)
    (hM : 0 ≤ M) (hP : 0 ≤ P) (hR : 0 ≤ R) (hW : 0 ≤ W) :
    let U := fun t : ℝ => P * t ^ (-p)
    let Z := fun t : ℝ => R * t ^ (-q)
    let profile := fun t : ℝ =>
      (Real.sqrt t * M + t * M ^ 2) * (Z t + W) +
        t * ((U t ^ 2 * Z t + U t * Z t ^ 2 + Z t ^ 3) +
          (U t ^ 2 + Z t ^ 2) * W + (U t + Z t) * W ^ 2 + W ^ 3)
    profile b ≤ profile T := by
  intro U Z profile
  let terms (t : ℝ) :=
    M * R * t ^ (1 / 2 - q) + M * W * t ^ (1 / 2 : ℝ) +
    M ^ 2 * R * t ^ (1 - q) + M ^ 2 * W * t +
    P ^ 2 * R * t ^ (1 - (p + p + q)) + P * R ^ 2 * t ^ (1 - (p + q + q)) +
    R ^ 3 * t ^ (1 - (q + q + q)) +
    P ^ 2 * W * t ^ (1 - (p + p)) + R ^ 2 * W * t ^ (1 - (q + q)) +
    P * W ^ 2 * t ^ (1 - p) + R * W ^ 2 * t ^ (1 - q) + W ^ 3 * t
  have hEq (t : ℝ) (ht : 0 < t) : profile t = terms t := by
    simp only [profile, terms, U, Z, Real.sqrt_eq_rpow, sub_eq_add_neg, neg_add,
      Real.rpow_add ht, Real.rpow_one]
    ring
  rw [hEq b hb, hEq T (hb.trans_le hbT)]
  have hPow (a : ℝ) (ha : 0 ≤ a) : b ^ a ≤ T ^ a := Real.rpow_le_rpow hb.le hbT ha
  have h₁ := hPow (1 / 2 - q) (by linarith)
  have h₂ := hPow (1 / 2) (by norm_num)
  have h₃ := hPow (1 - q) (by linarith)
  have h₄ := hPow (1 - (p + p + q)) (by linarith)
  have h₅ := hPow (1 - (p + q + q)) (by linarith)
  have h₆ := hPow (1 - (q + q + q)) (by linarith)
  have h₇ := hPow (1 - (p + p)) (by linarith)
  have h₈ := hPow (1 - (q + q)) (by linarith)
  have h₉ := hPow (1 - p) (by linarith)
  dsimp only [terms]
  gcongr

private theorem exists_remainderScalar_bound {k d : ℝ} (hk : 0 < k) (hd : 1 ≤ d) :
    ∃ c₁ ∈ Ioc (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧
      ∀ {T c a u z : ℝ} {f : ℝ → ℝ},
        0 ≤ T → 0 ≤ c → c ≤ c₁ → 0 ≤ a → a ≤ d * c ^ 2 →
        0 ≤ u → 0 ≤ z → u + z ≤ d * c →
        ContinuousOn f (Icc 0 T) → f 0 = 0 → (∀ t ∈ Icc 0 T, 0 ≤ f t) →
        (∀ t ∈ Icc 0 T, f t ≤ k * (a * (z + f t) +
          ((u ^ 2 * z + u * z ^ 2 + z ^ 3) +
            (u ^ 2 + z ^ 2) * f t + (u + z) * f t ^ 2 + f t ^ 3))) →
        ∀ t ∈ Icc 0 T, f t ≤ K * c ^ 2 * z := by
  let B := 1 + k * (d + d ^ 2) + d + k
  have hd₀ := zero_le_one.trans hd
  have hB : 1 ≤ B := by dsimp [B]; linarith [mul_nonneg hk.le (show 0 ≤ d + d ^ 2 by positivity)]
  have hB₀ := zero_lt_one.trans_le hB
  have hBd : d ≤ B := by dsimp [B]; linarith [mul_nonneg hk.le (show 0 ≤ d + d ^ 2 by positivity)]
  have hBk : k ≤ B := by dsimp [B]; linarith [mul_nonneg hk.le (show 0 ≤ d + d ^ 2 by positivity)]
  have hBudget : k * (d + d ^ 2) ≤ B := by dsimp [B]; linarith
  have hB₁₃ : B ≤ B ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hB (by decide : 1 ≤ (3 : ℕ))
  let c₁ := 1 / (1000 * B ^ 3)
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hSmall : B ^ 3 * c₁ = 1 / 1000 := by dsimp [c₁]; field_simp
  have hc₁₁ : c₁ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (one_le_pow₀ hB : 1 ≤ B ^ 3) hc₁.le
    linarith
  refine ⟨c₁, ⟨hc₁, hc₁₁⟩, 4 * B, by positivity, ?_⟩
  intro T c a u z f hT hc hcc ha hac hu hz hData hf hf₀ hfN hfBound t ht
  have hc₁' := hcc.trans hc₁₁
  have hcSq : c ^ 2 ≤ c := by nlinarith [mul_nonneg hc (sub_nonneg.mpr hc₁')]
  have hcSmall : B ^ 3 * c ≤ 1 / 1000 := by
    rw [← hSmall]
    gcongr
  have hBa : k * d ≤ B := le_trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg d)) hk.le) hBudget
  have hP : u ^ 2 + z ^ 2 ≤ (d * c) ^ 2 := by
    have h := pow_le_pow_left₀ (add_nonneg hu hz) hData 2
    nlinarith [mul_nonneg hu hz]
  have hCubic : u ^ 2 * z + u * z ^ 2 + z ^ 3 ≤ (d * c) ^ 2 * z := by
    have h := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (add_nonneg hu hz) hData 2) hz
    nlinarith [mul_nonneg hu (sq_nonneg z)]
  have hBC : B * c ≤ 1 / 1000 :=
    (mul_le_mul_of_nonneg_right hB₁₃ hc).trans hcSmall
  have hLinear : k * (a + (u ^ 2 + z ^ 2)) ≤ 1 / 10 := calc
    _ ≤ k * (d * c ^ 2 + (d * c) ^ 2) := by gcongr
    _ = (k * (d + d ^ 2)) * c ^ 2 := by ring
    _ ≤ B * c := mul_le_mul hBudget hcSq (sq_nonneg c) hB₀.le
    _ ≤ _ := hBC.trans (by norm_num)
  have hConst : k * (a * z + (u ^ 2 * z + u * z ^ 2 + z ^ 3)) ≤ B * c ^ 2 * z := calc
    _ ≤ k * ((d * c ^ 2) * z + (d * c) ^ 2 * z) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hac hz) hCubic) hk.le
    _ = (k * (d + d ^ 2)) * c ^ 2 * z := by ring
    _ ≤ _ := by gcongr
  have hQuadratic : k * (u + z) ≤ 1 / 1000 := calc
    _ ≤ (k * d) * c := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hData hk.le
    _ ≤ B * c := mul_le_mul_of_nonneg_right hBa hc
    _ ≤ _ := hBC
  have hZ : z ≤ B * c := (le_add_of_nonneg_left hu).trans
    (hData.trans (mul_le_mul_of_nonneg_right hBd hc))
  -- The positive threshold also works when the rough datum has zero norm.
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := min (ε / 4) c₁
  let Q := B * c ^ 2 * z + η
  have hη : 0 < η := lt_min (by positivity) hc₁
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hQsmall : B * Q ≤ 1 / 500 := by
    have hηsmall : B * η ≤ 1 / 1000 := calc
      _ ≤ B ^ 3 * c₁ := mul_le_mul hB₁₃ (min_le_right _ _) hη.le (by positivity)
      _ = _ := hSmall
    have hForcing : B * (B * c ^ 2 * z) ≤ 1 / 1000 := calc
      _ ≤ B * (B * c ^ 2 * (B * c)) := by gcongr
      _ = B ^ 3 * (c ^ 2 * c) := by ring
      _ ≤ B ^ 3 * c := by
        gcongr
        calc
          c ^ 2 * c ≤ 1 * c := mul_le_mul_of_nonneg_right
            (pow_le_one₀ hc hc₁' : c ^ 2 ≤ 1) hc
          _ = c := one_mul c
      _ ≤ _ := hcSmall
    dsimp [Q]
    rw [mul_add]
    linarith
  have hQ₁ : Q ≤ 1 := by
    have h := le_mul_of_one_le_left hQ.le hB
    linarith
  have hKQ : Q * k ≤ 1 / 500 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hBk hQ.le).trans hQsmall
  have hSmallCore : 10 * Q * k * (u + z) + 30 * Q ^ 2 * k < 1 := by
    have h₁ : Q * (k * (u + z)) ≤ 1 * (1 / 1000) :=
      mul_le_mul hQ₁ hQuadratic (mul_nonneg hk.le (add_nonneg hu hz)) zero_le_one
    have h₂ : Q * (Q * k) ≤ 1 * (1 / 500) :=
      mul_le_mul hQ₁ hKQ (mul_nonneg hQ.le hk.le) zero_le_one
    nlinarith only [h₁, h₂]
  have hClose := remhiggsdet_closing_core (Q := Q) (K := k) (A := 0) (p := 0)
    (q := u + z) hT hf hf₀ (by simpa using hQ) (by norm_num)
    (by simpa using hSmallCore) ?_ t ht
  · have hηε : η ≤ ε / 4 := min_le_left _ _
    simp only [mul_zero, add_zero] at hClose
    dsimp [Q] at hClose
    linarith
  · intro s hs
    have hLin := mul_le_mul_of_nonneg_right hLinear (hfN s hs)
    have h := hfBound s hs
    dsimp [Q]
    nlinarith only [hLin, h, hConst, hη.le]

private theorem exists_remainderPrefix_bound (S : YMHSetting n 𝔤 V) {κ r : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hr : 2 ≤ r) (hκr : 1 / r ≤ κ / 2) :
    ∃ k kₕ : ℝ, 0 < k ∧ 0 < kₕ ∧
      ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
        {H L h : ℝ → Torus2 → V} {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
      IsDeterministicBackground S κ T B₀ B → IsDeterministicSystemSol S T B C H H₀ →
      IsHiggsDataSplit r H₀ h₀ Hrough₀ → IsLargeHiggs S r T B C h₀ h →
      IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ L →
      let X := curvNorm S B (fun t => curvature S (B t)) 0 T 1
      let R := covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀
      let M := deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C
      let w := higgsRemainder H L h
      let W := fun t => (higgsRemainderNorm S t B w).toReal
      let U := kₕ * (eLpNorm h₀ (ENNReal.ofReal r) volume).toReal * T ^ (-(1 / r))
      let Z := R.toReal * T ^ (-(κ / 2))
      X < ⊤ → R < ⊤ → M < ⊤ →
      deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ →
      deterministicContinuityNorm (higgsAct S) B T κ h < ⊤ →
      ContinuousOn W (Icc 0 T) ∧ W 0 = 0 ∧
      (∀ t ∈ Ioc 0 T, ENNReal.ofReal (W t) = higgsRemainderNorm S t B w) ∧
      ∀ t ∈ Ioc 0 T, W t ≤ k * (1 + X.toReal) *
        ((Real.sqrt T * M.toReal + T * M.toReal ^ 2) * (Z + W t) +
          T * ((U ^ 2 * Z + U * Z ^ 2 + Z ^ 3) +
            (U ^ 2 + Z ^ 2) * W t + (U + Z) * W t ^ 2 + W t ^ 3)) := by
  have hr₁ : 1 ≤ r := by linarith
  obtain ⟨kₕ, hkₕ, hLarge⟩ := exists_largeHiggs_bounds_of_lp_trace S hr
  obtain ⟨k₁, hk₁, hForce⟩ := exists_higgsRemainderTerminalForcing_le S hκ hκ' hr₁ hκr
  obtain ⟨k₂, hk₂, hWord⟩ := exists_scalar_zeroTrace_terminal_words_le S
  obtain ⟨k₃, hk₃, hLNorm⟩ := exists_roughLinearHiggsContinuityNorm_le S
  refine ⟨3 * k₂ * k₁, kₕ, by positivity, hkₕ, ?_⟩
  intro T hT hT₁ B₀ B C H L h H₀ Hrough₀ h₀ hB hSol hSplit hh hL X R M w W U Z
    hX hR hM hH hhn
  let act := higgsAct S
  let A := eLpNorm h₀ (ENNReal.ofReal r) volume
  let P := kₕ * A.toReal
  have hA : A ≠ ⊤ := hh.2.1.eLpNorm_ne_top
  have hBs := hB.1.2.1.1
  have hCs := hSol.2.1.1
  have hHs := hSol.2.2.1.1
  have hLs := hL.1.1
  have hhs := hh.1.1
  have hLn : deterministicContinuityNorm act B T κ L < ⊤ := by
    have hBound := hLNorm hκ hκ' hT hT₁ hB hL
    exact hBound.trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.pow_lt_top hX⟩)) hR)
  obtain ⟨D, hD, hDec⟩ := exists_higgsRemainderNorm_decay_of_finite_jets S hκ hκ' hr₁ hT₁
    hB hSol hSplit hL hh hM (by
      intro u hu
      simp only [mem_insert_iff, mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · exact hH
      · exact hLn
      · exact hhn)
  obtain ⟨hw, _⟩ := higgsRemainder_isClassical_with_weakZeroTrace S hκ hκ' hr₁ hB hSol hSplit hL hh
  obtain ⟨hWc, hW₀, hTrace, hRunning⟩ :=
    remainderRunning_bounds S hD.le (sub_pos.mpr hκ') hBs hw.1 hDec
  let G (t : ℝ) (x : Torus2) := deterministicHiggsForce S (B t) (C t) (H t) x -
    deterministicHiggsForce S (B t) (C t) (h t) x
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => G z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ) :=
    (remainder_contDiffOn_deterministicHiggsForce S hBs hCs hHs).sub
      (remainder_contDiffOn_deterministicHiggsForce S hBs hCs hhs)
  have hEq (t : ℝ) : H t = h t + L t + w t := by
    change H t = h t + L t + (H t - L t - h t)
    abel
  have hwG : IsClassicalSolOn (fun t f x => covLap act (B t) f x + G t x) (Ioc 0 T) w := by
    refine ⟨hw.1, fun t ht x => ?_⟩
    have hHt := contDiff_torusLift_slice (m := 1) (hHs.of_le (by simp)) (interior_subset ht)
    have hht := contDiff_torusLift_slice (m := 1) (hhs.of_le (by simp)) (interior_subset ht)
    have hsub : L t + w t = H t - h t := by rw [hEq t]; abel
    have hForceEq : higgsRemainderForce S (B t) (C t) (H t) (L t) (h t) (w t) x = G t x := by
      simp only [G, higgsRemainderForce, hsub, deterministicHiggsForce_eq_perturbation_sub_cube,
        deterministicHiggsPerturbation, covD_sub_of_contDiff (higgsAct S) (B t) hHt hht,
        Pi.sub_apply, map_sub, smul_sub, Finset.sum_sub_distrib]
      abel
    have hDeriv := hw.2 t ht x
    change HasDerivAt (fun s => w s x) (covLap act (B t) (w t) x +
      higgsRemainderForce S (B t) (C t) (H t) (L t) (h t) (w t) x) t at hDeriv
    rwa [hForceEq] at hDeriv
  have hTerm := hWord hT hT₁ hB.1.2.1 hwG hG hTrace hX
  have hRough := remainderRoughHiggs_pointwise_bounds S hκ hκ' hT hT₁ hB hL hR.ne
  have hLarge' := (hLarge hT hT₁ (B := B) (C := C)
    (by
      intro a ha
      simp only [mem_insert_iff, mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · exact hBs
      · exact hCs) hh).2.1
  have hHiggs (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) : ‖h t x‖ ≤ P * t ^ (-(1 / r)) := by
    apply remainder_le_rpow_unweight ht.1
    apply (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ P by dsimp [P]; positivity)).mp
    dsimp only [P]
    rw [ENNReal.ofReal_mul hkₕ.le, ENNReal.ofReal_toReal hA]
    exact hLarge' t ht x
  have hConn (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) : ‖C t x‖ ≤ M.toReal := by
    let actC := oneFormAct S.bracket
    have hCmp := (deterministicContinuityNorm_compare_pointwise_jets (a := 0)
      actC hT hBs hCs).1
    apply (ENNReal.ofReal_le_iff_le_toReal hM.ne).mp
    refine (le_iSup_of_le (0 : Fin 3) (le_iSup_of_le t
      (le_iSup_of_le ht (le_iSup_of_le x ?_)))).trans hCmp
    simp [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord]
  refine ⟨hWc, hW₀, fun t ht => (hRunning t ht).1, fun t ht => ?_⟩
  let profile :=
    (Real.sqrt T * M.toReal + T * M.toReal ^ 2) * (Z + W t) +
      T * ((U ^ 2 * Z + U * Z ^ 2 + Z ^ 3) +
        (U ^ 2 + Z ^ 2) * W t + (U + Z) * W t ^ 2 + W t ^ 3)
  let Q := k₂ * (1 + X.toReal) * (k₁ * profile)
  have hProfile : 0 ≤ profile := by
    dsimp [profile, U, Z, W]
    positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hForcing (b : ℝ) (hb : b ∈ Ioc 0 t) :
      terminalForcingNorm act B G 0 b 1 ≤ ENNReal.ofReal (k₁ * profile) := by
    have hsub : Ioo (0 : ℝ) b ⊆ Ioc 0 t := fun _ hs => ⟨hs.1, hs.2.le.trans hb.2⟩
    have hsub' : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
    have hP : 0 ≤ P := by dsimp [P]; positivity
    have hBound := hForce (T := b) (M := M.toReal) (P := P) (R := R.toReal) (W := W t)
      hb.1 ENNReal.toReal_nonneg hP ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      (B := B) (C := C) (h := h) (L := L) (w := w) (by
        intro s hs x i
        have hs' := hsub' (hsub hs)
        obtain ⟨hLval, hLgrad⟩ := hRough s hs' x
        obtain ⟨hwval, hwgrad⟩ := (hRunning t ht).2.1 s (hsub hs) x
        exact ⟨hConn s hs' x, hHiggs s hs' x, hLval, hLgrad i, hwval, hwgrad i⟩) (by
        intro s hs f hf
        simp only [mem_insert_iff, mem_singleton_iff] at hf
        have hs' := hsub' (hsub hs)
        rcases hf with rfl | rfl | rfl
        · exact contDiff_torusLift_slice (hhs.of_le (by simp)) hs'
        · exact contDiff_torusLift_slice (hLs.of_le (by simp)) hs'
        · exact contDiff_torusLift_slice (hw.1.of_le (by simp)) hs')
    have hG' : (fun s x => deterministicHiggsForce S (B s) (C s) (h s + L s + w s) x -
        deterministicHiggsForce S (B s) (C s) (h s) x) = G := by
      funext s x
      rw [← hEq s]
    rw [hG'] at hBound
    exact hBound.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (remainderPrefixProfile_le hb.1 (hb.2.trans ht.2) hκr (by linarith)
        ENNReal.toReal_nonneg hP ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hk₁.le))
  have hJets (b : ℝ) (hb : b ∈ Ioc 0 t) (j : ℕ) (hj : j ≤ 1) (x : Torus2) :
      b ^ ((j : ℝ) / 2) * deterministicForceJetSize act (B b) (w b) x j ≤ Q := by
    apply (ENNReal.ofReal_le_ofReal_iff hQ).mp
    have hPoint := hTerm b (Ioc_subset_Ioc_right ht.2 hb) 1 (by simp) j hj x
    simp only [Nat.sub_self, pow_one] at hPoint
    have hCurv : 1 + curvNorm S B (fun t => curvature S (B t)) 0 T 0 ≤ 1 + X :=
      add_le_add le_rfl (curvNorm_mono_k S B _ 0 T (by decide : 0 ≤ (1 : ℕ)))
    refine hPoint.trans ((mul_le_mul' (mul_le_mul' le_rfl hCurv) (hForcing b hb)).trans_eq ?_)
    simp only [Q, ENNReal.ofReal_mul hk₂.le, ENNReal.ofReal_mul (by positivity :
      0 ≤ k₂ * (1 + X.toReal)), ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
      ENNReal.ofReal_one, ENNReal.ofReal_toReal hX.ne]
  have h := (hRunning t ht).2.2 Q hQ
    (fun b hb x => ⟨by simpa only [Nat.cast_zero] using hJets b hb 0 (by decide) x,
      by simpa only [Nat.cast_one] using hJets b hb 1 le_rfl x⟩)
  exact h.trans_eq (by dsimp [Q]; ring)

private theorem remainderScaledSmallness {T p q g ℓ c m A R K kₕ : ℝ}
    (hT : 0 < T) (hℓ : 1 ≤ ℓ) (hℓg : ℓ ≤ g) (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (hm : 0 ≤ m) (hA : 0 ≤ A) (hR : 0 ≤ R) (hK : 0 ≤ K) (hkₕ : 0 ≤ kₕ)
    (hSmall : c = g * (T ^ (1 / 2 - p) * A + T ^ (1 / 2 - q) * R))
    (hM : m ≤ K * g * (T ^ (1 / 2 - 2 * p) * A ^ 2 + T ^ (1 / 2 - 2 * q) * R ^ 2)) :
    let s := ℓ * Real.sqrt T
    ℓ * (Real.sqrt T * m + T * m ^ 2) ≤ (K + K ^ 2) * c ^ 2 ∧
      s * (kₕ * A * T ^ (-p)) + s * (R * T ^ (-q)) ≤ (1 + kₕ) * c := by
  intro s
  let x := T ^ (1 / 2 - p) * A
  let y := T ^ (1 / 2 - q) * R
  let b := Real.sqrt T * m
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hg : 1 ≤ g := hℓ.trans hℓg
  have hℓ₀ := zero_lt_one.trans_le hℓ
  have hg₀ := zero_lt_one.trans_le hg
  have hPow (a : ℝ) : Real.sqrt T * T ^ a = T ^ (1 / 2 + a) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_add hT]
  have hSquare (p v : ℝ) : Real.sqrt T * (T ^ (1 / 2 - 2 * p) * v ^ 2) =
      (T ^ (1 / 2 - p) * v) ^ 2 := by
    rw [← mul_assoc, hPow, mul_pow, pow_two (T ^ (1 / 2 - p)), ← Real.rpow_add hT]
    congr 2
    ring
  have hB : b ≤ K * g * (x ^ 2 + y ^ 2) := calc
    _ ≤ Real.sqrt T * (K * g *
        (T ^ (1 / 2 - 2 * p) * A ^ 2 + T ^ (1 / 2 - 2 * q) * R ^ 2)) :=
      mul_le_mul_of_nonneg_left hM (Real.sqrt_nonneg _)
    _ = _ := by
      dsimp only [x, y]
      rw [mul_left_comm (Real.sqrt T), mul_add (Real.sqrt T), hSquare, hSquare]
  have hgB : g * b ≤ K * c ^ 2 := calc
    _ ≤ g * (K * g * (x ^ 2 + y ^ 2)) := mul_le_mul_of_nonneg_left hB hg₀.le
    _ ≤ g * (K * g * (x + y) ^ 2) := by
      gcongr
      nlinarith [mul_nonneg hx hy]
    _ = _ := by rw [hSmall]; ring
  have hℓB : ℓ * b ≤ K * c ^ 2 :=
    (mul_le_mul_of_nonneg_right hℓg hb).trans hgB
  have hbK : b ≤ K := calc
    _ ≤ ℓ * b := le_mul_of_one_le_left hb hℓ
    _ ≤ K * c ^ 2 := hℓB
    _ ≤ K := by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (pow_le_one₀ hc hc₁ : c ^ 2 ≤ 1) hK
  constructor
  · have hEq : ℓ * (Real.sqrt T * m + T * m ^ 2) = (ℓ * b) * (1 + b) := by
      dsimp only [b]
      linear_combination -(ℓ * m ^ 2) * Real.sq_sqrt hT.le
    rw [hEq]
    calc
      _ ≤ (K * c ^ 2) * (1 + K) :=
        mul_le_mul hℓB (add_le_add le_rfl hbK) (by positivity) (by positivity)
      _ = _ := by ring
  · have hx' : Real.sqrt T * (A * T ^ (-p)) = x := by
      rw [mul_left_comm, hPow, ← sub_eq_add_neg]
      exact mul_comm _ _
    have hy' : Real.sqrt T * (R * T ^ (-q)) = y := by
      rw [mul_left_comm, hPow, ← sub_eq_add_neg]
      exact mul_comm _ _
    calc
      _ = ℓ * (kₕ * x + y) := by
        rw [← hx', ← hy']
        dsimp only [s]
        ring
      _ ≤ ℓ * ((1 + kₕ) * (x + y)) := by
        apply mul_le_mul_of_nonneg_left _ hℓ₀.le
        nlinarith [mul_nonneg hkₕ hy]
      _ ≤ g * ((1 + kₕ) * (x + y)) := by gcongr
      _ = _ := by rw [hSmall]; ring

/-- Internal (L7059–7113). Close the scalar remainder estimate for the actual witnesses. -/
theorem exists_higgsRemainderNorm_le_of_system_bounds (S : YMHSetting n 𝔤 V)
    {κ r : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hr : 4 ≤ r) (hκr : 1 / r ≤ κ / 2)
    {Ksys : ℝ} (hKsys : 0 < Ksys) :
    ∃ c₁ ∈ Ioc (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧
      ∀ {C₀ T : ℝ}, 0 ≤ C₀ → 0 < T → T ≤ 1 →
      ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
        {H L h : ℝ → Torus2 → V} {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
      IsDeterministicBackground S κ T B₀ B → IsDeterministicSystemSol S T B C H H₀ →
      IsHiggsDataSplit r H₀ h₀ Hrough₀ → IsLargeHiggs S r T B C h₀ h →
      IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ L →
      deterministicContinuityNorm (higgsAct S) B T κ h < ⊤ →
      let F := fun t => curvature S (B t)
      let c := deterministicSmallness S C₀ κ r T B h₀ Hrough₀
      let A := eLpNorm h₀ (ENNReal.ofReal r) volume
      let R := covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀
      let M := deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C
      let P := deterministicContinuityNorm (higgsAct S) B T κ H
      c ≤ ENNReal.ofReal c₁ →
      M ≤ ENNReal.ofReal Ksys * gronwallPertLoss S C₀ T B 10 *
        (ENNReal.ofReal (T ^ (1 / 2 - 2 / r)) * A ^ 2 +
          ENNReal.ofReal (T ^ (1 / 2 - κ)) * R ^ 2) →
      P ≤ ENNReal.ofReal Ksys * (1 + curvNorm S B F 0 T 1) ^ 2 *
        (ENNReal.ofReal (T ^ (κ / 2 - 1 / r)) * A + R) →
      higgsRemainderNorm S T B (higgsRemainder H L h) ≤
        ENNReal.ofReal K * c ^ 2 * ENNReal.ofReal (T ^ (-κ / 2)) * R := by
  obtain ⟨k, kₕ, hk, hkₕ, hPrefix⟩ :=
    exists_remainderPrefix_bound S hκ hκ' (by linarith) hκr
  let d := (1 + kₕ) + (Ksys + Ksys ^ 2)
  have hd : 1 ≤ d := by dsimp [d]; linarith [sq_nonneg Ksys]
  obtain ⟨c₁, hc₁, K, hK, hScalar⟩ := exists_remainderScalar_bound hk hd
  refine ⟨c₁, hc₁, K, hK, ?_⟩
  intro C₀ T hC₀ hT hT₁ B₀ B C H L h H₀ Hrough₀ h₀ hB hSol hSplit hh hL hhn
    F c A R M P hs hM hP
  let X := curvNorm S B F 0 T 1
  let G := gronwallPertLoss S C₀ T B 10
  let ℓ := 1 + X.toReal
  -- Scaling the three Higgs amplitudes absorbs both the time and curvature factors.
  let s := ℓ * Real.sqrt T
  let U := kₕ * A.toReal * T ^ (-(1 / r))
  let Z := R.toReal * T ^ (-(κ / 2))
  let W := fun t => (higgsRemainderNorm S t B (higgsRemainder H L h)).toReal
  let a := ℓ * (Real.sqrt T * M.toReal + T * M.toReal ^ 2)
  have hℓ : 1 ≤ ℓ := by dsimp [ℓ]; exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hℓ₀ := zero_lt_one.trans_le hℓ
  have hs₀ : 0 < s := mul_pos hℓ₀ (Real.sqrt_pos.2 hT)
  have hCfin : c < ⊤ := hs.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨hCurv, hLoss⟩ := deterministicBackground_losses_lt_top S (C₀ := C₀)
    hκ hκ' hT hT₁ hB
  have hX : X < ⊤ := hCurv 1
  have hG : G < ⊤ := hLoss 10
  have hG₁ : 1 ≤ G :=
    (one_le_gronwallFactor hC₀ F 0 T).trans (gronwallFactor_le_gronwallPertLoss S C₀ T B 10)
  have hA : A ≠ ⊤ := hh.2.1.eLpNorm_ne_top
  have hR : R < ⊤ := by
    have hR' : ENNReal.ofReal (T ^ ((1 - κ) / 2)) * R < ⊤ := by
      refine lt_of_le_of_lt ?_ hCfin
      change _ ≤ G * (ENNReal.ofReal (T ^ (1 / 2 - 1 / r)) * A +
        ENNReal.ofReal (T ^ ((1 - κ) / 2)) * R)
      exact le_add_self.trans (le_mul_of_one_le_left bot_le hG₁)
    exact ENNReal.lt_top_of_mul_ne_top_right hR'.ne
      (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hT _))
  have hMfin : M < ⊤ := by
    refine hM.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG) ?_)
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hA.lt_top),
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hR)⟩
  have hPfin : P < ⊤ := by
    refine hP.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.pow_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hX⟩))) ?_)
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA.lt_top, hR⟩
  have hℓg : ℓ ≤ G.toReal := by
    have hle : 1 + X ≤ G := calc
      _ ≤ 1 + curvNorm S B F 0 T 2 := add_le_add le_rfl
        (curvNorm_mono_k S B F 0 T (by decide : (1 : ℕ) ≤ 2))
      _ ≤ (1 + curvNorm S B F 0 T 2) ^ 10 := by
        simpa only [pow_one] using
          pow_le_pow_right₀ (le_self_add : (1 : ℝ≥0∞) ≤ 1 + curvNorm S B F 0 T 2)
            (by decide : 1 ≤ (10 : ℕ))
      _ ≤ G := le_mul_of_one_le_left bot_le (one_le_gronwallFactor hC₀ F 0 T)
    simpa only [ENNReal.toReal_add ENNReal.one_ne_top hX.ne, ENNReal.toReal_one]
      using ENNReal.toReal_mono hG.ne hle
  have hSmall : c.toReal = G.toReal *
      (T ^ (1 / 2 - 1 / r) * A.toReal + T ^ (1 / 2 - κ / 2) * R.toReal) := by
    have hpow : (1 - κ) / 2 = 1 / 2 - κ / 2 := by ring
    change (G * (ENNReal.ofReal (T ^ (1 / 2 - 1 / r)) * A +
      ENNReal.ofReal (T ^ ((1 - κ) / 2)) * R)).toReal = _
    rw [hpow, ENNReal.toReal_mul, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hR.ne)]
    simp (disch := positivity) only [ENNReal.toReal_mul, ENNReal.toReal_ofReal]
  have hc₁' : c.toReal ≤ c₁ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
    rwa [ENNReal.toReal_ofReal hc₁.1.le] at h
  have hMReal : M.toReal ≤ Ksys * G.toReal *
      (T ^ (1 / 2 - 2 * (1 / r)) * A.toReal ^ 2 +
        T ^ (1 / 2 - 2 * (κ / 2)) * R.toReal ^ 2) := by
    have h : M ≤ ENNReal.ofReal (Ksys * G.toReal *
        (T ^ (1 / 2 - 2 * (1 / r)) * A.toReal ^ 2 +
          T ^ (1 / 2 - 2 * (κ / 2)) * R.toReal ^ 2)) := by
      simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_add, ENNReal.ofReal_pow,
        ENNReal.ofReal_toReal hG.ne, ENNReal.ofReal_toReal hA, ENNReal.ofReal_toReal hR.ne,
        show 2 * (1 / r) = 2 / r by ring, show 2 * (κ / 2) = κ by ring]
      exact hM
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  obtain ⟨ha, hData⟩ := remainderScaledSmallness hT hℓ hℓg ENNReal.toReal_nonneg
    (hc₁'.trans hc₁.2) ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    hKsys.le hkₕ.le hSmall hMReal
  obtain ⟨hWc, hW₀, hWN, hPrefix'⟩ :=
    hPrefix hT hT₁ hB hSol hSplit hh hL hX hR hMfin hPfin hhn
  change W 0 = 0 at hW₀
  let cubic (u z v : ℝ) := (u ^ 2 * z + u * z ^ 2 + z ^ 3) +
    (u ^ 2 + z ^ 2) * v + (u + z) * v ^ 2 + v ^ 3
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hW (t : ℝ) : 0 ≤ W t := ENNReal.toReal_nonneg
  have ha₀ : 0 ≤ a := by dsimp [a]; positivity
  have hScale : ℓ * T ≤ s ^ 2 := by
    dsimp only [s]
    rw [mul_pow, Real.sq_sqrt hT.le]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hℓ (by decide : (2 : ℕ) ≠ 0)) hT.le
  have hScaled (t : ℝ) (ht : t ∈ Icc 0 T) :
      s * W t ≤ k * (a * (s * Z + s * W t) + cubic (s * U) (s * Z) (s * W t)) := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, hW₀, mul_zero]
      dsimp only [cubic]
      positivity
    · calc
        _ ≤ s * (k * ℓ * ((Real.sqrt T * M.toReal + T * M.toReal ^ 2) * (Z + W t) +
            T * cubic U Z (W t))) :=
          mul_le_mul_of_nonneg_left (hPrefix' t ⟨h, ht.2⟩) hs₀.le
        _ = k * (a * (s * Z + s * W t) + (s * (ℓ * T)) * cubic U Z (W t)) := by
          dsimp only [a]
          ring
        _ ≤ k * (a * (s * Z + s * W t) + (s * s ^ 2) * cubic U Z (W t)) := by
          have hCub : 0 ≤ cubic U Z (W t) := by dsimp only [cubic]; positivity
          gcongr
        _ = _ := by dsimp only [cubic]; ring
  have ha' : a ≤ d * c.toReal ^ 2 := ha.trans (mul_le_mul_of_nonneg_right
    (by dsimp [d]; linarith) (sq_nonneg _))
  have hData' : s * U + s * Z ≤ d * c.toReal := hData.trans (mul_le_mul_of_nonneg_right
    (by dsimp [d]; linarith [sq_nonneg Ksys]) ENNReal.toReal_nonneg)
  have hFinal := hScalar (f := fun t => s * W t) hT.le ENNReal.toReal_nonneg hc₁' ha₀
    ha' (mul_nonneg hs₀.le hU) (mul_nonneg hs₀.le hZ) hData'
    (hWc.const_mul s) (by simp [hW₀])
    (fun t _ => mul_nonneg hs₀.le (hW t)) hScaled T ⟨hT.le, le_rfl⟩
  have hW' : W T ≤ K * c.toReal ^ 2 * Z := by
    apply le_of_mul_le_mul_left ?_ hs₀
    exact hFinal.trans_eq (by ring)
  rw [← hWN T ⟨hT, le_rfl⟩]
  refine (ENNReal.ofReal_le_ofReal hW').trans_eq ?_
  simp (disch := positivity) only [Z, ENNReal.ofReal_mul, ENNReal.ofReal_pow,
    ENNReal.ofReal_toReal hCfin.ne, ENNReal.ofReal_toReal hR.ne, neg_div]
  ac_rfl

end YangMillsGlobal.Proofs

end
