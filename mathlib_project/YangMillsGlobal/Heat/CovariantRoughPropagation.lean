module

public import YangMillsGlobal.Frozen.Analysis.HeatFlow
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv
public import YangMillsGlobal.Heat.RoughCoefficientBounds
import YangMillsGlobal.Heat.RoughPropagationUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # Rough data propagation for the covariant heat equations -/

public section

open Set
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

section Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiffOn_correctedPotential_positive {T : ℝ}
    (D : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (d : ℝ → Torus2 → E →L[ℝ] E)
    (hD : ∀ j, ContDiffOn ℝ ∞ (fun p : TimeSpace => D j p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ))
    (hd : ∀ a, 0 < a → a < T → ContDiffOn ℝ ∞
      (fun p : TimeSpace => d p.1 (torusProj p.2)) (Icc a T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : TimeSpace =>
      d p.1 (torusProj p.2) - ∑ j, torusPartial j (D j p.1) (torusProj p.2)) (Ioc 0 T ×ˢ univ) := by
  apply contDiffOn_positive_of_closedSlabs
  intro a ha hab
  rw [contDiffOn_infty]
  intro k
  have hTerm (j : Fin 2) := contDiffOn_torusPartial_lift (f := D j) hab (m := (k : ℕ∞ω))
    (by simpa only [Nat.cast_succ] using
      ((contDiffOn_infty.mp (hD j)) k.succ).mono (positiveSlab_subset ha le_rfl)) j
  simpa only [Fin.sum_univ_two] using
    ((contDiffOn_infty.mp (hd a ha hab)) k).sub ((hTerm 0).add (hTerm 1))

private theorem isPropagationFrom_of_eq_generator {κ T : ℝ} {u₀ : TestDual E}
    {u : ℝ → Torus2 → E} {L L' : ℝ → (Torus2 → E) → Torus2 → E}
    (h : IsPropagationFrom L κ T u₀ u)
    (hL : ∀ t ∈ Ioc 0 T, ∀ f : Torus2 → E, ContDiff ℝ 2 (f ∘ torusProj) →
      ∀ x, L t f x = L' t f x) : IsPropagationFrom L' κ T u₀ u := by
  refine ⟨⟨h.1.1, ?_⟩, h.2⟩
  intro t ht x
  have hs := contDiff_torusLift_slice (f := u)
    (h.1.1.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) (interior_subset ht)
  rw [← hL t (interior_subset ht) (u t) hs x]
  exact h.1.2 t ht x

private theorem norm_le_of_rpow_mul_norm_le {t a C : ℝ} (ht : 0 < t) {n : ℝ}
    (h : t ^ a * n ≤ C) : n ≤ C * t ^ (-a) := by
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht _)]
  rwa [mul_comm]

end Operator

section Propagation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_eqOn_propagation_with_estimate_of_correctedCoefficients
    {κ δ T C : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hδ : 0 ≤ δ) (hδκ : δ + κ / 2 < 1)
    (hC : 0 ≤ C) {u₀ : TestDual E} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (D : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hD : ∀ j, ContDiffOn ℝ ∞ (fun p : TimeSpace => D j p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : TimeSpace => c p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ))
    (hNormD : ∀ j t, t ∈ Ioc 0 T → ∀ x, t ^ (κ / 2) * ‖D j t x‖ ≤ C)
    (hNormc : ∀ t, t ∈ Ioc 0 T → ∀ x, t ^ δ * ‖c t x‖ ≤ C)
    (L : ℝ → (Torus2 → E) → Torus2 → E)
    (hL : ∀ t ∈ Ioc 0 T, ∀ f : Torus2 → E, ContDiff ℝ 2 (f ∘ torusProj) →
      ∀ x, torusDivergenceHeatOperator D c t f x = L t f x) :
    (∃ u, IsPropagationFrom L κ T u₀ u) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧
        ∀ u, IsPropagationFrom L κ T u₀ u → ∀ t ∈ Ioc 0 τ, ∀ x,
          ‖u t x - heatFlow t u₀ x‖ ≤ K * (t ^ (1 - δ - κ / 2) + t ^ (1 / 2 - κ))) ∧
      ∀ u u', IsPropagationFrom L κ T u₀ u → IsPropagationFrom L κ T u₀ u' →
        ∀ t ∈ Ioc 0 T, u t = u' t := by
  have hND (j : Fin 2) (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      ‖D j t x‖ ≤ C * t ^ (-(κ / 2)) := norm_le_of_rpow_mul_norm_le ht.1 (hNormD j t ht x)
  have hNc (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      ‖c t x‖ ≤ C * t ^ (-δ) := norm_le_of_rpow_mul_norm_le ht.1 (hNormc t ht x)
  obtain ⟨u, hu, K, hK, τ, hτ, hτT, hKEst⟩ :=
    exists_isPropagationFrom_torusDivergenceHeatOperator_with_estimate hκ hκ' hT
      hδ hδκ hC hu₀ D c hD hc hND hNc
  have hRev (t : ℝ) (ht : t ∈ Ioc 0 T) (f : Torus2 → E) (hf : ContDiff ℝ 2 (f ∘ torusProj))
      (x : Torus2) : L t f x = torusDivergenceHeatOperator D c t f x := (hL t ht f hf x).symm
  have huniq : ∀ w w', IsPropagationFrom L κ T u₀ w → IsPropagationFrom L κ T u₀ w' →
      ∀ t ∈ Ioc 0 T, w t = w' t := fun w w' hw hw' =>
    eqOn_isPropagationFrom_torusDivergenceHeatOperator hκ hκ' hT hδ hδκ hC D c hD hc hND hNc
      (isPropagationFrom_of_eq_generator hw hRev) (isPropagationFrom_of_eq_generator hw' hRev)
  have hu' : IsPropagationFrom L κ T u₀ u := isPropagationFrom_of_eq_generator hu hL
  refine ⟨⟨u, hu'⟩, ⟨K, hK, τ, hτ, hτT, fun w hw t ht x => ?_⟩, huniq⟩
  rw [huniq w u hw hu' t ⟨ht.1, ht.2.trans hτT⟩]
  exact hKEst t ht x

private theorem exists_eqOn_propagation_of_correctedCoefficients {κ δ T C : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hδ : 0 ≤ δ) (hδκ : δ + κ / 2 < 1)
    (hC : 0 ≤ C) {u₀ : TestDual E} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (D : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hD : ∀ j, ContDiffOn ℝ ∞ (fun p : TimeSpace => D j p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : TimeSpace => c p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ))
    (hNormD : ∀ j t, t ∈ Ioc 0 T → ∀ x, t ^ (κ / 2) * ‖D j t x‖ ≤ C)
    (hNormc : ∀ t, t ∈ Ioc 0 T → ∀ x, t ^ δ * ‖c t x‖ ≤ C)
    (L : ℝ → (Torus2 → E) → Torus2 → E)
    (hL : ∀ t ∈ Ioc 0 T, ∀ f : Torus2 → E, ContDiff ℝ 2 (f ∘ torusProj) →
      ∀ x, torusDivergenceHeatOperator D c t f x = L t f x) :
    (∃ u, IsPropagationFrom L κ T u₀ u) ∧
      ∀ u u', IsPropagationFrom L κ T u₀ u → IsPropagationFrom L κ T u₀ u' →
        ∀ t ∈ Ioc 0 T, u t = u' t := by
  obtain ⟨hex, _, huniq⟩ := exists_eqOn_propagation_with_estimate_of_correctedCoefficients
    hκ hκ' hT hδ hδκ hC hu₀ D c hD hc hNormD hNormc L hL
  exact ⟨hex, huniq⟩

end Propagation

section Covariant

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Short-time quantitative form of the scalar rough propagation: any
`IsCovHeatPropagation` solution differs from free heat on a short slab `(0, τ]`
by `K (t ^ (1 - 3κ/2) + t ^ (1/2 - κ))`. Both exponents are positive for
`0 < κ < 1/2`. Existence and uniqueness on `Ioc 0 T` are returned alongside. -/
theorem exists_isCovHeatPropagation_with_estimate_of_roughEvolution (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {v₀ : TestDual V} (hκ : 0 < κ)
    (hκ' : κ < 1 / 2) (hT : 0 < T) (hB : IsYMFlowOn S (Set.Ioc 0 T) B)
    (hDF : ∃ C : ℝ, ∀ t ∈ Set.Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C)
    (hv₀ : v₀ ∈ negHolderSpace (-κ)) :
    (∃ v, IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧
        ∀ v, IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v →
          ∀ t ∈ Set.Ioc 0 τ, ∀ x : Torus2,
            ‖v t x - heatFlow t v₀ x‖ ≤ K * (t ^ (1 - 3 * κ / 2) + t ^ (1 / 2 - κ))) ∧
      ∀ v v', IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v →
        IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v' →
        ∀ t ∈ Set.Ioc 0 T, v t = v' t := by
  let act : 𝔤 →L[ℝ] V →L[ℝ] V := S.ρStar.toContinuousLinearMap
  let D (j : Fin 2) (t : ℝ) := covLapFirstOrder act (B t) j
  let d (t : ℝ) := covLapZerothOrder act (B t)
  let c (t : ℝ) := covLapDivergencePotential act (B t)
  have hD (j : Fin 2) : ContDiffOn ℝ ∞ (fun p : TimeSpace => D j p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ) := contDiffOn_covLapFirstOrder_lift act hB.1 j
  have hd (a : ℝ) (ha : 0 < a) (hab : a < T) :
      ContDiffOn ℝ ∞ (fun p : TimeSpace => d p.1 (torusProj p.2)) (Icc a T ×ˢ univ) := by
    rw [contDiffOn_infty]
    intro k
    exact contDiffOn_covLapZerothOrder_lift act hab (m := (k : ℕ∞ω))
      (by simpa only [Nat.cast_succ] using
        ((contDiffOn_infty.mp hB.1) k.succ).mono (positiveSlab_subset ha le_rfl))
  have hc : ContDiffOn ℝ ∞ (fun p : TimeSpace => c p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ) :=
    contDiffOn_correctedPotential_positive D d hD hd
  obtain ⟨C, hC, hBound⟩ := exists_weighted_covLapDivergenceCoefficients act hκ hT hB hDF
  have hδκ : κ + κ / 2 < 1 := by linarith only [hκ']
  have hexp : (1 : ℝ) - κ - κ / 2 = 1 - 3 * κ / 2 := by ring
  obtain ⟨hex, ⟨K, hK, τ, hτ, hτT, hE⟩, huniq⟩ :=
    exists_eqOn_propagation_with_estimate_of_correctedCoefficients hκ hκ' hT hκ.le hδκ hC hv₀
      D c hD hc (fun j t ht x => (hBound t ht x).1 j) (fun t ht x => (hBound t ht x).2)
      (fun t => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t)) (by
        intro t ht f hf x
        have hs := contDiff_torusLift_slice (f := B) hB.1 ht
        have hAct : act.toLinearMap = S.ρStar := rfl
        simpa only [torusDivergenceHeatOperator, D, c, covLapDivergencePotential, sub_add_cancel,
          Finset.sum_add_distrib, add_assoc, hAct] using
          (covLap_eq_sum_torusPartial_add act (hs.of_le (by simp)) hf x).symm)
  refine ⟨hex, ⟨K, hK, τ, hτ, hτT, fun v hv t ht x => ?_⟩, huniq⟩
  have h := hE v hv t ht x
  rwa [hexp] at h

/-- The scalar covariant heat equation has a unique rough-initialized
solution on the prescribed positive-time domain. -/
theorem existsUnique_isCovHeatPropagation_of_roughEvolution (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {v₀ : TestDual V} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (hT : 0 < T) (hB : IsYMFlowOn S (Set.Ioc 0 T) B)
    (_hBcont : ∃ A : ℝ → TestDual (OneFormVal 𝔤), IsContNegHolderOn (-κ) (Set.Icc 0 T) A ∧
      ∀ t ∈ Set.Ioc 0 T, IsRepresentedBy (A t) (B t))
    (_hF : ∃ C : ℝ, ∀ t ∈ Set.Ioc 0 T, ∀ x : Torus2,
      t ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B t) x) ≤ C)
    (hDF : ∃ C : ℝ, ∀ t ∈ Set.Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C)
    (hv₀ : v₀ ∈ negHolderSpace (-κ)) :
    (∃ v, IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v) ∧
      ∀ v v', IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v →
        IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v' →
        ∀ t ∈ Set.Ioc 0 T, v t = v' t := by
  obtain ⟨hex, -, huniq⟩ := exists_isCovHeatPropagation_with_estimate_of_roughEvolution S hκ hκ'
    hT hB hDF hv₀
  exact ⟨hex, huniq⟩

/-- The curvature-coupled equation has a unique rough-initialized solution
on the same positive-time domain, with the curvature potential in its operator. -/
theorem existsUnique_isCovHeatPropagationCurv_of_roughEvolution (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u₀ : TestDual (OneFormVal 𝔤)} (hκ : 0 < κ)
    (hκ' : κ < 1 / 2) (hT : 0 < T) (hB : IsYMFlowOn S (Set.Ioc 0 T) B)
    (_hBcont : ∃ A : ℝ → TestDual (OneFormVal 𝔤), IsContNegHolderOn (-κ) (Set.Icc 0 T) A ∧
      ∀ t ∈ Set.Ioc 0 T, IsRepresentedBy (A t) (B t))
    (hF : ∃ C : ℝ, ∀ t ∈ Set.Ioc 0 T, ∀ x : Torus2,
      t ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B t) x) ≤ C)
    (hDF : ∃ C : ℝ, ∀ t ∈ Set.Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C)
    (hu₀ : u₀ ∈ negHolderSpace (-κ)) :
    (∃ u, IsCovHeatPropagationCurv S S.bracket κ T B u₀ u) ∧
      ∀ u u', IsCovHeatPropagationCurv S S.bracket κ T B u₀ u →
        IsCovHeatPropagationCurv S S.bracket κ T B u₀ u' →
        ∀ t ∈ Set.Ioc 0 T, u t = u' t := by
  let act : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤 := S.bracket.toContinuousBilinearMap
  let D (j : Fin 2) (t : ℝ) := covLapCurvFirstOrder act (B t) j
  let d (t : ℝ) := covLapCurvZerothOrder S act (B t)
  let c (t : ℝ) := covLapCurvDivergencePotential S act (B t)
  have hD (j : Fin 2) : ContDiffOn ℝ ∞ (fun p : TimeSpace => D j p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ) := contDiffOn_covLapCurvFirstOrder_lift act hB.1 j
  have hd (a : ℝ) (ha : 0 < a) (hab : a < T) :
      ContDiffOn ℝ ∞ (fun p : TimeSpace => d p.1 (torusProj p.2)) (Icc a T ×ˢ univ) := by
    rw [contDiffOn_infty]
    intro k
    exact contDiffOn_covLapCurvZerothOrder_lift S act hab (m := (k : ℕ∞ω))
      (by simpa only [Nat.cast_succ] using
        ((contDiffOn_infty.mp hB.1) k.succ).mono (positiveSlab_subset ha le_rfl))
  have hc : ContDiffOn ℝ ∞ (fun p : TimeSpace => c p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ) :=
    contDiffOn_correctedPotential_positive D d hD hd
  obtain ⟨C, hC, hBound⟩ := exists_weighted_covLapCurvDivergenceCoefficients act hκ hκ' hT hB hF hDF
  have hδ : 0 ≤ (1 + κ) / 2 := by linarith only [hκ]
  have hδκ : (1 + κ) / 2 + κ / 2 < 1 := by linarith only [hκ']
  refine exists_eqOn_propagation_of_correctedCoefficients hκ hκ' hT hδ hδκ hC hu₀
    D c hD hc (fun j t ht x => (hBound t ht x).1 j) (fun t ht x => (hBound t ht x).2)
    (fun t => covLapCurv S S.bracket (B t)) ?_
  intro t ht f hf x
  have hs := contDiff_torusLift_slice (f := B) hB.1 ht
  have hAct : (ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap = S.bracket := by
    ext X Y
    exact S.bracket.toContinuousBilinearMap_apply X Y
  simpa only [torusDivergenceHeatOperator, D, c, covLapCurvDivergencePotential, sub_add_cancel,
    Finset.sum_add_distrib, add_assoc, hAct] using
    (covLapCurv_eq_sum_torusPartial_add S act (hs.of_le (by simp)) hf x).symm

end Covariant

end YangMillsGlobal

end
