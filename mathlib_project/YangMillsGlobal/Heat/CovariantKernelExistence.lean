module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.PositiveTimeHigherTimeSpaceRegularity
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeEvolutionKernelSmooth
import YangMillsGlobal.Heat.PositiveTimeClassical
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # Existence of the positive-time covariant heat kernels -/

public section

open MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal

private abbrev Direction := Fin 2 → ℝ

private abbrev TimeSpace := ℝ × Direction

private theorem positiveSlab_subset {a b T : ℝ} (ha : 0 < a) (hb : b ≤ T) :
    Icc a b ×ˢ (univ : Set Direction) ⊆ Ioc 0 T ×ˢ univ :=
  Set.prod_mono (fun _ h => ⟨ha.trans_le h.1, h.2.trans hb⟩) Subset.rfl

private theorem contDiffOn_positive_of_closedSlabs {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {f : TimeSpace → F}
    (h : ∀ a, 0 < a → a < T → ContDiffOn ℝ ∞ f (Icc a T ×ˢ univ)) :
    ContDiffOn ℝ ∞ f (Ioc 0 T ×ˢ univ) := by
  intro p hp
  obtain ⟨a, ha, hap⟩ := exists_between hp.1.1
  let U : Set TimeSpace := {q | a < q.1}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hSub : (Ioc 0 T ×ˢ (univ : Set Direction)) ∩ U ⊆ Icc a T ×ˢ univ :=
    fun _ hq => ⟨⟨hq.2.le, hq.1.1.2⟩, hq.1.2⟩
  have hp' : p ∈ Icc a T ×ˢ (univ : Set Direction) := ⟨⟨hap.le, hp.1.2⟩, hp.2⟩
  exact (contDiffWithinAt_inter (hU.mem_nhds hap)).mp
    ((h a ha (hap.trans_le hp.1.2) p hp').mono hSub)

section FundamentalSolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def positiveLiftedHeatKernel {T : ℝ}
    (D : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hD : ∀ j, ContDiffOn ℝ ∞ (fun p : TimeSpace => D j p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : TimeSpace => c p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ))
    (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2) : E →L[ℝ] E :=
  if h : 0 < s ∧ s < t ∧ t ≤ T then
    liftedHeatKernel h.2.1 D c
      (fun j => ((hD j).mono (positiveSlab_subset h.1 h.2.2)).of_le (by simp))
      ((hc.mono (positiveSlab_subset h.1 h.2.2)).of_le (by simp)) (y, x)
  else 0

private theorem contDiffOn_positiveLiftedHeatKernel {T : ℝ}
    (D : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hD : ∀ j, ContDiffOn ℝ ∞ (fun p : TimeSpace => D j p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : TimeSpace => c p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × Direction × ℝ × Direction =>
        positiveLiftedHeatKernel D c hD hc q.1 (torusProj q.2.1) q.2.2.1 (torusProj q.2.2.2))
      {q | 0 < q.1 ∧ q.1 < q.2.2.1 ∧ q.2.2.1 ≤ T} := by
  let X := ℝ × Direction × ℝ × Direction
  let Gap : Set X := {q | 0 < q.1 ∧ q.1 < q.2.2.1 ∧ q.2.2.1 ≤ T}
  intro p hp
  obtain ⟨a, ha, hap⟩ := exists_between hp.1
  let U : Set X := {q | a < q.1}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  let R (q : X) : TimeSpace × TimeSpace := ((q.1, q.2.1), q.2.2)
  have hR : ContDiff ℝ ∞ R := (contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd
  let hD₀ (j : Fin 2) := (hD j).mono (positiveSlab_subset ha (le_rfl (a := T)))
  let hc₀ := hc.mono (positiveSlab_subset ha (le_rfl (a := T)))
  have hK := contDiffOn_infty_liftedHeatKernelOnRealTimeSpace D c hD₀ hc₀
  have hMap : MapsTo R (Gap ∩ U) {q | a ≤ q.1.1 ∧ q.1.1 < q.2.1 ∧ q.2.1 ≤ T} :=
    fun _ hq => ⟨hq.2.le, hq.1.2.1, hq.1.2.2⟩
  have hpU : p ∈ Gap ∩ U := ⟨hp, hap⟩
  apply (contDiffWithinAt_inter (hU.mem_nhds hap)).mp
  apply ((hK.comp hR.contDiffOn hMap) p hpU).congr_of_mem _ hpU
  intro q hq
  have hq₀ : 0 < q.1 ∧ q.1 < q.2.2.1 ∧ q.2.2.1 ≤ T := hq.1
  have hq₁ : a ≤ q.1 ∧ q.1 < q.2.2.1 ∧ q.2.2.1 ≤ T := hMap hq
  simp only [Function.comp_apply, positiveLiftedHeatKernel, dite_eq_left hq₀,
    liftedHeatKernelOnRealTimeSpace, R, dite_eq_left hq₁, liftedHeatKernelAtTimeGap]

private theorem liftedHeatPathCLM_initial {a b : ℝ} (hab : a < b)
    (D : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hD : ∀ j, ContDiffOn ℝ 1 (fun p : TimeSpace => D j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 1 (fun p : TimeSpace => c p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
    (f : C(Torus2, E)) :
    liftedHeatPathCLM hab D c hD hc f ⟨a, le_rfl, hab.le⟩ = f := by
  have hu := isLiftedHeatSlabMild_liftedHeatPathCLM hab D c hD hc f ⟨a, le_rfl, hab.le⟩
  simpa only [weightedHeatSlabRhs, sub_self, mul_zero, neg_zero, Real.exp_zero, one_smul,
    Real.toNNReal_zero, flatHeatEvolution_zero, ContinuousLinearMap.id_apply,
    weightedHeatVolterraIntegral_initial, Finset.sum_const_zero, add_zero] using hu

/-- The canonical positive-gap kernel represents the smooth classical
Cauchy solution for the divergence-form coefficients on every positive slab. -/
theorem exists_isFundamentalSolOn_torusDivergenceHeatOperator {T : ℝ}
    (D : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hD : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => D j p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ)) :
    ∃ K, IsFundamentalSolOn (torusDivergenceHeatOperator D c) T K := by
  refine ⟨positiveLiftedHeatKernel D c hD hc, contDiffOn_positiveLiftedHeatKernel D c hD hc, ?_⟩
  intro s hs f hf
  let F : C(Torus2, E) := ⟨f, continuous_of_continuous_comp_torusProj hf.continuous⟩
  let hD₀ (j : Fin 2) := (hD j).mono (positiveSlab_subset hs.1 (le_rfl (a := T)))
  let hc₀ := hc.mono (positiveSlab_subset hs.1 (le_rfl (a := T)))
  let hD₁ (j : Fin 2) := (hD₀ j).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  let hc₁ := hc₀.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  let u := liftedHeatPathCLM hs.2 D c hD₁ hc₁ F
  let U : ℝ → C(Torus2, E) := IccExtend hs.2.le u
  have hu : IsLiftedDivergenceHeatSlabMild hs.2 D c hD₁ hc₁ F u :=
    isLiftedHeatSlabMild_liftedHeatPathCLM hs.2 D c hD₁ hc₁ F
  refine ⟨fun r x => U r x, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact contDiffOn_infty_liftedDivergenceHeatSlabMild hs.2 D c hD₀ hc₀ F u hu hf
  · intro t ht x
    rw [interior_Icc] at ht
    have ht₀ : t ∈ Icc s T := Ioo_subset_Icc_self ht
    obtain ⟨P, hP, hEq⟩ := exists_hasDerivAt_heatSlabMild hs.2 D c
      (fun j => (hD₀ j).of_le (by simp)) (hc₀.of_le (by simp)) F u hu ht
    let ev : C(Torus2, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ x
    have hTime := ev.hasFDerivAt.comp_hasDerivAt t hP
    have hVal : ev P = torusDivergenceHeatOperator D c t (U t) x := by
      change P x = torusDivergenceHeatOperator D c t (IccExtend hs.2.le u t : C(Torus2, E)) x
      rw [IccExtend_of_mem hs.2.le u ht₀]
      exact hEq x
    rw [hVal] at hTime
    exact hTime
  · funext x
    change IccExtend hs.2.le u s x = F x
    rw [IccExtend_of_mem hs.2.le u (left_mem_Icc.mpr hs.2.le)]
    exact congrArg (fun g : C(Torus2, E) => g x) (liftedHeatPathCLM_initial hs.2 D c hD₁ hc₁ F)
  · intro t ht x
    have ht₀ : t ∈ Icc s T := Ioc_subset_Icc_self ht
    have hGap : 0 < s ∧ s < t ∧ t ≤ T := ⟨hs.1, ht.1, ht.2⟩
    let hDₜ (j : Fin 2) := ((hD j).mono (positiveSlab_subset hs.1 ht.2)).of_le
      (show (3 : ℕ∞ω) ≤ ∞ by simp)
    let hcₜ := (hc.mono (positiveSlab_subset hs.1 ht.2)).of_le
      (show (2 : ℕ∞ω) ≤ ∞ by simp)
    change IccExtend hs.2.le u t x = _
    rw [IccExtend_of_mem hs.2.le u ht₀]
    have hEnd := congrArg (fun g : C(Torus2, E) => g x)
      (liftedHeatPathCLM_apply_eq_endpoint ht.1 ht.2 D c hD₁ hc₁ F)
    have hKernel := isTorusIntegralKernel_liftedHeatKernel ht.1 D c hDₜ hcₜ F x
    simpa only [positiveLiftedHeatKernel, dite_eq_left hGap, u, F, ContinuousMap.coe_mk]
      using hEnd.trans hKernel

end FundamentalSolution

section Generator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def ordinaryHeatOperator
    (D : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (d : ℝ → Torus2 → E →L[ℝ] E)
    (t : ℝ) (f : Torus2 → E) (x : Torus2) : E :=
  (∑ j, (torusPartial j (torusPartial j f) x + D j t x (torusPartial j f x))) + d t x (f x)

private noncomputable def divergenceCorrectedPotential
    (D : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (d : ℝ → Torus2 → E →L[ℝ] E)
    (t : ℝ) (x : Torus2) : E →L[ℝ] E :=
  d t x - ∑ j, torusPartial j (D j t) x

private theorem contDiffOn_divergenceCorrectedPotential {a b : ℝ} (hab : a < b)
    (D : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (d : ℝ → Torus2 → E →L[ℝ] E)
    (hD : ∀ j, ContDiffOn ℝ ∞ (fun p : TimeSpace => D j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hd : ContDiffOn ℝ ∞ (fun p : TimeSpace => d p.1 (torusProj p.2)) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : TimeSpace => divergenceCorrectedPotential D d p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) := by
  rw [contDiffOn_infty]
  intro k
  have hTerm (j : Fin 2) := contDiffOn_torusPartial_lift (f := D j) hab
    (m := (k : ℕ∞ω))
    (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp (hD j)) k.succ) j
  simpa only [divergenceCorrectedPotential, Fin.sum_univ_two] using
    ((contDiffOn_infty.mp hd) k).sub ((hTerm 0).add (hTerm 1))

private theorem torusDivergenceHeatOperator_corrected
    (D : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (d : ℝ → Torus2 → E →L[ℝ] E)
    (t : ℝ) (f : Torus2 → E) (x : Torus2) :
    torusDivergenceHeatOperator D (divergenceCorrectedPotential D d) t f x =
      ordinaryHeatOperator D d t f x := by
  simp only [torusDivergenceHeatOperator, divergenceCorrectedPotential, ordinaryHeatOperator,
    sub_add_cancel, Finset.sum_add_distrib, add_assoc]

variable [FiniteDimensional ℝ E]

private theorem isFundamentalSolOn_congr_generator {T : ℝ}
    {L L' : ℝ → (Torus2 → E) → Torus2 → E}
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hK : IsFundamentalSolOn L T K)
    (hL : ∀ t ∈ Ioc 0 T, ∀ f : Torus2 → E, ContDiff ℝ 2 (f ∘ torusProj) →
      ∀ x, L t f x = L' t f x) :
    IsFundamentalSolOn L' T K := by
  refine ⟨hK.1, ?_⟩
  intro s hs f hf
  obtain ⟨u, hu, hInitial, hIntegral⟩ := hK.2 s hs f hf
  refine ⟨u, ⟨hu.1, ?_⟩, hInitial, hIntegral⟩
  intro t ht x
  have ht₀ : t ∈ Icc s T := interior_subset ht
  have htT : t ∈ Ioc 0 T := ⟨hs.1.trans_le ht₀.1, ht₀.2⟩
  have hSlice := contDiff_torusLift_slice (f := u)
    (hu.1.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)) ht₀
  rw [← hL t htT (u t) hSlice x]
  exact hu.2 t ht x

end Generator

private theorem exists_isFundamentalSolOn_ordinaryHeatOperator
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : ℝ}
    (D : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (d : ℝ → Torus2 → E →L[ℝ] E)
    (hD : ∀ j, ContDiffOn ℝ ∞ (fun p : TimeSpace => D j p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ))
    (hd : ContDiffOn ℝ ∞ (fun p : TimeSpace => d p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ)) :
    ∃ K, IsFundamentalSolOn (ordinaryHeatOperator D d) T K := by
  have hc : ContDiffOn ℝ ∞
      (fun p : TimeSpace => divergenceCorrectedPotential D d p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ) := by
    apply contDiffOn_positive_of_closedSlabs
    intro a ha hab
    have hSub := positiveSlab_subset ha (le_rfl (a := T))
    exact contDiffOn_divergenceCorrectedPotential hab D d
      (fun j => (hD j).mono hSub) (hd.mono hSub)
  obtain ⟨K, hK⟩ := exists_isFundamentalSolOn_torusDivergenceHeatOperator
    D (divergenceCorrectedPotential D d) hD hc
  exact ⟨K, isFundamentalSolOn_congr_generator hK
    (fun t _ f _ x => torusDivergenceHeatOperator_corrected D d t f x)⟩

section Covariant

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Existence and uniqueness of the scalar covariant heat kernel, proved by
identifying the generator of the canonical smooth evolution. -/
theorem existsUnique_isCovHeatKernel_of_liftedEvolution (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (_hT : 0 < T) (hB : IsYMFlowOn S (Set.Ioc 0 T) B) :
    (∃ p, IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p) ∧
      ∀ p p', IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p' →
        ∀ (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2), 0 < s → s < t → t ≤ T →
          p s y t x = p' s y t x := by
  let act : 𝔤 →L[ℝ] V →L[ℝ] V := S.ρStar.toContinuousLinearMap
  let D (j : Fin 2) (t : ℝ) := covLapFirstOrder act (B t) j
  let d (t : ℝ) := covLapZerothOrder act (B t)
  have hD (j : Fin 2) : ContDiffOn ℝ ∞ (fun p : TimeSpace => D j p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ) :=
    contDiffOn_covLapFirstOrder_lift act hB.1 j
  have hd : ContDiffOn ℝ ∞ (fun p : TimeSpace => d p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ) := by
    apply contDiffOn_positive_of_closedSlabs
    intro a ha hab
    have hSlab := hB.1.mono (positiveSlab_subset ha (le_rfl (a := T)))
    rw [contDiffOn_infty]
    intro k
    exact contDiffOn_covLapZerothOrder_lift act hab (m := (k : ℕ∞ω))
      (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp hSlab) k.succ)
  obtain ⟨p, hp⟩ := exists_isFundamentalSolOn_ordinaryHeatOperator D d hD hd
  refine ⟨⟨p, ?_⟩, isCovHeatKernel_unique_on S hB⟩
  change IsFundamentalSolOn
    (fun t => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t)) T p
  apply isFundamentalSolOn_congr_generator hp
  intro t ht f hf x
  have hSlice := contDiff_torusLift_slice (f := B) hB.1 ht
  have hAct : act.toLinearMap = S.ρStar := rfl
  simpa only [ordinaryHeatOperator, D, d, hAct] using
    (covLap_eq_sum_torusPartial_add act (hSlice.of_le (by simp)) hf x).symm

/-- Existence and uniqueness of the curvature-coupled heat kernel on the
paper's one-form carrier, with the curvature term in its generator. -/
theorem existsUnique_isCovHeatKernelCurv_of_liftedEvolution (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (_hT : 0 < T) (hB : IsYMFlowOn S (Set.Ioc 0 T) B) :
    (∃ q, IsCovHeatKernelCurv S S.bracket T B q) ∧
      ∀ q q', IsCovHeatKernelCurv S S.bracket T B q → IsCovHeatKernelCurv S S.bracket T B q' →
        ∀ (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2), 0 < s → s < t → t ≤ T →
          q s y t x = q' s y t x := by
  let act : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤 := S.bracket.toContinuousBilinearMap
  let D (j : Fin 2) (t : ℝ) := covLapCurvFirstOrder act (B t) j
  let d (t : ℝ) := covLapCurvZerothOrder S act (B t)
  have hD (j : Fin 2) : ContDiffOn ℝ ∞ (fun p : TimeSpace => D j p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ) :=
    contDiffOn_covLapCurvFirstOrder_lift act hB.1 j
  have hd : ContDiffOn ℝ ∞ (fun p : TimeSpace => d p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ) := by
    apply contDiffOn_positive_of_closedSlabs
    intro a ha hab
    have hSlab := hB.1.mono (positiveSlab_subset ha (le_rfl (a := T)))
    rw [contDiffOn_infty]
    intro k
    exact contDiffOn_covLapCurvZerothOrder_lift S act hab (m := (k : ℕ∞ω))
      (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp hSlab) k.succ)
  obtain ⟨q, hq⟩ := exists_isFundamentalSolOn_ordinaryHeatOperator D d hD hd
  refine ⟨⟨q, ?_⟩, isCovHeatKernelCurv_unique_on S hB⟩
  change IsFundamentalSolOn (fun t => covLapCurv S S.bracket (B t)) T q
  apply isFundamentalSolOn_congr_generator hq
  intro t ht f hf x
  have hSlice := contDiff_torusLift_slice (f := B) hB.1 ht
  have hAct : (ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap = S.bracket := by
    ext X Y
    exact S.bracket.toContinuousBilinearMap_apply X Y
  simpa only [ordinaryHeatOperator, D, d, hAct] using
    (covLapCurv_eq_sum_torusPartial_add S act (hSlice.of_le (by simp)) hf x).symm

end Covariant

end YangMillsGlobal

end
