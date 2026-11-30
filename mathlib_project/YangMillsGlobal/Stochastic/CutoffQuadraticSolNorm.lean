/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffQuadraticWickJets
public import YangMillsGlobal.Stochastic.CutoffQuadraticWeightedMean

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.LocalTheory.SpaceTimeWordCalculus
import YangMillsGlobal.Stochastic.CutoffEnhancementClassical
import YangMillsGlobal.Frozen.Params.Lambda1Of
import YangMillsGlobal.Frozen.Section7.WeightedCovariantSchauderOne
import YangMillsGlobal.Frozen.Section7.WeightedCovariantSchauderTwo
import YangMillsGlobal.Stochastic.CutoffQuadraticMean
import YangMillsGlobal.Stochastic.CutoffVarianceDefect
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # Parabolic guards and measurability for the cutoff solution norms -/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

section Measurability

variable {𝔤 E Ω : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} {T : ℝ}

private theorem aeMeasurable_derivWithin_cutoff
    {f : Ω → ℝ → E} {t : ℝ} (ht : t ∈ Ioc 0 T)
    (hm : ∀ s ∈ Ioc 0 T, AEMeasurable (fun ω => f ω s) P)
    (hd : ∀ᵐ ω ∂P, DifferentiableWithinAt ℝ (f ω) (Ioc 0 T) t) :
    AEMeasurable (fun ω => derivWithin (f ω) (Ioc 0 T) t) P := by
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let s (k : ℕ) : ℝ := t - (t / 2) * r k
  have hs (k : ℕ) : s k ∈ Ioc 0 T \ {t} := by
    have hden : 0 < (k : ℝ) + 1 := by positivity
    have hr₀ : 0 < r k := one_div_pos.mpr hden
    have hr₁ : r k ≤ 1 := (div_le_one hden).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hpos : 0 < (t / 2) * r k := mul_pos (half_pos ht.1) hr₀
    have hle : (t / 2) * r k ≤ t / 2 := mul_le_of_le_one_right (half_pos ht.1).le hr₁
    have hlt : s k < t := sub_lt_self _ hpos
    have hs₀ : 0 < s k := by dsimp [s]; linarith [ht.1]
    exact ⟨⟨hs₀, hlt.le.trans ht.2⟩, fun h => hlt.ne h⟩
  have hrLim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htLim : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
  have hsLim : Tendsto s atTop (𝓝[Ioc 0 T \ {t}] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hs⟩
    simpa [s] using htLim.sub (hrLim.const_mul (t / 2))
  refine aemeasurable_of_tendsto_metrizable_ae' (f := fun k ω => slope (f ω) t (s k))
    (fun k => ?_) (hd.mono fun ω hω =>
      ((hasDerivWithinAt_iff_tendsto_slope.1 hω.hasDerivWithinAt).comp hsLim))
  rw [show (fun ω => slope (f ω) t (s k)) =
    (fun ω => (s k - t)⁻¹ • (f ω (s k) - f ω t)) from funext (fun _ => rfl)]
  exact aemeasurable_const.smul ((hm _ (hs k).1).sub (hm _ ht))

private theorem aeMeasurable_torusPartial_cutoff
    {f : Ω → Torus2 → E} (i : Fin 2) (x : Torus2)
    (hm : ∀ y, AEMeasurable (fun ω => f ω y) P)
    (hd : ∀ᵐ ω ∂P, DifferentiableAt ℝ
      (fun τ : ℝ => f ω (x + Pi.single i (τ : AddCircle (2 * Real.pi)))) 0) :
    AEMeasurable (fun ω => torusPartial i (f ω) x) P := by
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let a (k : ℕ) : Torus2 := x + Pi.single i (r k : AddCircle (2 * Real.pi))
  have hr : Tendsto r atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun k => by
        change 0 < r k
        dsimp [r]
        positivity⟩
  refine aemeasurable_of_tendsto_metrizable_ae' (f := fun k ω =>
    (r k)⁻¹ • (f ω (a k) - f ω x))
    (fun k => aemeasurable_const.smul ((hm (a k)).sub (hm x))) ?_
  filter_upwards [hd] with ω hω
  simpa [a, torusPartial, slope, Function.comp_def] using
    hω.hasDerivAt.tendsto_slope_zero_right.comp hr

private theorem aeMeasurable_cutoffWord
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤) (F : Ω → ℝ → Torus2 → E)
    (hm : ∀ t ∈ Ioc 0 T, ∀ x, AEMeasurable (fun ω => F ω t x) P)
    (hC : ∀ᵐ ω ∂P, IsParabolicC10On act B T (F ω))
    (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10)
    (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
    AEMeasurable (fun ω => spaceTimeDerivativeWord act B T (F ω) w t x) P := by
  induction w generalizing t x with
  | nil => exact hm t ht x
  | cons a w ih =>
    let f (ω : Ω) := spaceTimeDerivativeWord act B T (F ω) w
    cases a with
    | none =>
      have hw' : parabolicOrder w ≤ 8 := by
        change 2 + parabolicOrder w ≤ 10 at hw
        omega
      exact aeMeasurable_derivWithin_cutoff ht
        (fun s hs => ih (hw'.trans (by decide)) s hs x)
        (hC.mono fun ω hω => (hω w (hw'.trans (by decide))).2.1 hw' t ht x)
    | some i =>
      have hw' : parabolicOrder w ≤ 9 := by
        change 1 + parabolicOrder w ≤ 10 at hw
        omega
      have hm' (y : Torus2) : AEMeasurable (fun ω => f ω t y) P :=
        ih (hw'.trans (by decide)) t ht y
      have hd := aeMeasurable_torusPartial_cutoff i x hm'
        (hC.mono fun ω hω => (hω w (hw'.trans (by decide))).2.2 hw' t ht x i)
      exact hd.add ((act (B t x i)).toContinuousLinearMap.continuous.measurable.comp_aemeasurable
        (hm' x))

private theorem aeMeasurable_weightedCutoffWordSup
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (η : ℝ) (F : Ω → ℝ → Torus2 → E)
    (hm : ∀ t ∈ Ioc 0 T, ∀ x, AEMeasurable (fun ω => F ω t x) P)
    (hC : ∀ᵐ ω ∂P, IsParabolicC10On act B T (F ω))
    (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) :
    AEMeasurable (fun ω => weightedWordSup act B T η (F ω) w) P := by
  let A := (Ioc (0 : ℝ) T) × Torus2
  let f (z : A) (ω : Ω) :=
    ENNReal.ofReal ((z.1 : ℝ) ^ (-η / 2)) *
      ‖spaceTimeDerivativeWord act B T (F ω) w z.1 z.2‖ₑ
  have hEq (ω : Ω) : weightedWordSup act B T η (F ω) w = ⨆ z : A, f z ω := by
    rw [iSup_prod, iSup_subtype]
    rfl
  have hf (z : A) : AEMeasurable (f z) P :=
    aemeasurable_const.mul (aeMeasurable_cutoffWord act B F hm hC w hw z.1 z.1.2 z.2).enorm
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense A
  let : Countable D := hDc.to_subtype
  refine (AEMeasurable.iSup (fun d : D => hf d)).congr ?_
  filter_upwards [hC] with ω hω
  have hCont : Continuous (fun z : A => f z ω) := by
    have hMap : Continuous (fun z : A => ((z.1 : ℝ), z.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have ht : Continuous (fun z : A => (z.1 : ℝ) ^ (-η / 2)) :=
      (continuous_subtype_val.comp continuous_fst).rpow_const
        (fun z => Or.inl (ne_of_gt z.1.2.1))
    exact (ENNReal.continuous_ofReal.comp ht).ennreal_mul
      ((hω w hw).1.comp_continuous hMap (fun z => ⟨z.1.2, mem_univ _⟩)).enorm
      (fun _ => Or.inr enorm_ne_top) (fun _ => Or.inr ENNReal.ofReal_ne_top)
  rw [hEq]
  apply le_antisymm (iSup_le fun d : D => le_iSup (fun z : A => f z ω) (d : A))
  have hc : IsClosed {z : A | f z ω ≤ ⨆ d : D, f d ω} := isClosed_le hCont continuous_const
  have hD : D ⊆ {z : A | f z ω ≤ ⨆ d : D, f d ω} :=
    fun z hz => le_iSup (fun d : D => f d ω) ⟨z, hz⟩
  have hAll := closure_minimal hD hc
  rw [hDd.closure_eq] at hAll
  exact iSup_le fun z => hAll (mem_univ z)

/-- Internal. A.e. parabolic regularity and measurable point evaluations suffice for
a.e. measurability of the exact frozen solution norm, including its order-ten guard. -/
theorem aemeasurable_solNorm_of_ae_parabolicC10 (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (α η : ℝ) (X : Ω → ℕ → ℝ → Torus2 → E)
    (hC : ∀ᵐ ω ∂P, ∀ j, IsParabolicC10On act B T (X ω j))
    (hm : ∀ j t, t ∈ Ioc 0 T → ∀ x, AEMeasurable (fun ω => X ω j t x) P) :
    AEMeasurable (fun ω => solNorm act B T α η (X ω)) P := by
  apply AEMeasurable.iSup
  intro j
  apply AEMeasurable.iSup
  intro _
  let F (ω : Ω) := X ω j
  let W (ω : Ω) (m : ℕ) := weightedSpaceTimeSup act B T η (F ω) m
  have hW (m : Fin 11) : AEMeasurable (fun ω => W ω m) P := by
    unfold W weightedSpaceTimeSup
    have hList (l : List (List (Option (Fin 2))))
        (hl : ∀ w ∈ l, parabolicOrder w ≤ 10) :
        AEMeasurable (fun ω => (l.map (weightedWordSup act B T η (F ω))).sum) P := by
      induction l with
      | nil => exact aemeasurable_const
      | cons w l ih =>
        exact (aeMeasurable_weightedCutoffWordSup act B η F (hm j) (hC.mono fun ω h => h j)
          w (hl w (by simp))).add (ih fun a ha => hl a (List.mem_cons_of_mem _ ha))
    exact hList _ fun w hw => ((mem_spaceTimeWords_iff _ _).1 hw).trans_le (by omega)
  refine (AEMeasurable.iSup (fun m : Fin 11 =>
    aemeasurable_const.mul (hW m) : ∀ m : Fin 11, AEMeasurable
      (fun ω => ENNReal.ofReal (((2 : ℝ) ^ j) ^ (α - (m : ℕ))) * W ω m) P)).congr ?_
  filter_upwards [hC] with ω hω
  exact (ite_eq_left (hω j)).symm

end Measurability

section Guards

universe u

variable {n : ℕ} {𝔤 V : Type*} {Ω : Type u} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

/-- Internal. The common smoothness event in the cutoff interface yields the parabolic
order-ten guards for all three quadratic fields and their two-cutoff differences. -/
theorem ae_cutoffQuadratic_parabolicC10_of_linearFacts (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hI : I.Admissible C₀ ϰ T₀) (hL : ∀ᵐ ω ∂I.P, I.LinearFacts ϰ ω) :
    let A := oneFormAct S.bracket
    let H := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
    ∀ᵐ ω ∂I.P,
      (∀ m j,
        IsParabolicC10On A I.B I.T ((I.D ϰ ω m).ansatz.quadraticConn j) ∧
        IsParabolicC10On A I.B I.T ((I.D ϰ ω m).ansatz.quadraticHiggsCurrent j) ∧
        IsParabolicC10On H I.B I.T ((I.D ϰ ω m).ansatz.quadraticMixed j)) ∧
      ∀ m m' j,
        let f := (I.D ϰ ω m).ansatz
        let g := (I.D ϰ ω m').ansatz
        IsParabolicC10On A I.B I.T (f.quadraticConn j - g.quadraticConn j) ∧
        IsParabolicC10On A I.B I.T (f.quadraticHiggsCurrent j - g.quadraticHiggsCurrent j) ∧
        IsParabolicC10On H I.B I.T (f.quadraticMixed j - g.quadraticMixed j) := by
  intro A H
  obtain ⟨_, _, _, _, hFlow, _⟩ := hI
  have hB := hFlow.1.2.1.1
  filter_upwards [hL] with ω hω
  have h (m j : ℕ) :
      IsParabolicC10On A I.B I.T ((I.D ϰ ω m).ansatz.quadraticConn j) ∧
      IsParabolicC10On A I.B I.T ((I.D ϰ ω m).ansatz.quadraticHiggsCurrent j) ∧
      IsParabolicC10On H I.B I.T ((I.D ϰ ω m).ansatz.quadraticMixed j) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hs, _, _⟩ := hω m
    exact ⟨isParabolicC10On_of_contDiffOn A hB (hs j).2.1,
      isParabolicC10On_of_contDiffOn A hB (hs j).2.2.1,
      isParabolicC10On_of_contDiffOn H hB (hs j).2.2.2⟩
  exact ⟨h, fun m m' j => ⟨(h m j).1.sub (h m' j).1,
    (h m j).2.1.sub (h m' j).2.1, (h m j).2.2.sub (h m' j).2.2⟩⟩

end Guards

section Evaluations

private theorem aestronglyMeasurable_dyadicDuhamel_of_joint
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Measure Ω} {T t N : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2)
    {A : ℝ → (Torus2 → E) → Torus2 → E}
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hK : IsFundamentalSolOn A T K)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {F : Ω → ℝ → Torus2 → E} {X : Ω × ((Ioc (0 : ℝ) T) × Torus2) → E}
    (hM : StronglyMeasurable X)
    (hEq : ∀ᵐ ω ∂P, ∀ z : (Ioc (0 : ℝ) T) × Torus2, X (ω, z) = F ω z.1 z.2) :
    AEStronglyMeasurable (fun ω => dyadicDuhamel K χ N (F ω) t x) P := by
  let D : Set (ℝ × Torus2) := Ioo 0 t ×ˢ univ
  have hD : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
  let μ : Measure D := (volume : Measure (ℝ × Torus2)).comap Subtype.val
  let : IsFiniteMeasure μ := ⟨by
    change (volume : Measure (ℝ × Torus2)).comap Subtype.val (univ : Set D) < ⊤
    rw [Measure.comap_apply _ Subtype.val_injective
      (MeasurableEmbedding.subtype_coe hD).measurableSet_image' _ MeasurableSet.univ,
      image_univ, Subtype.range_coe]
    exact (measure_mono (show D ⊆ Icc 0 t ×ˢ (univ : Set Torus2) from
      fun _ hz => ⟨Ioo_subset_Icc_self hz.1, hz.2⟩)).trans_lt
      (isCompact_Icc.prod isCompact_univ).measure_lt_top⟩
  let i (z : D) : (Ioc (0 : ℝ) T) × Torus2 :=
    (⟨z.1.1, z.2.1.1, z.2.1.2.le.trans ht.2⟩, z.1.2)
  have hi : Measurable i :=
    ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
      (measurable_snd.comp measurable_subtype_coe)
  let J (z : D) := dyadicKernel K χ N t x z.1.1 z.1.2
  have hJ : Continuous J := by
    change Continuous (D.domRestrict (fun z => dyadicKernel K χ N t x z.1 z.2))
    apply continuousOn_iff_continuous_domRestrict.1
    have hKK : ContinuousOn (fun z : ℝ × Torus2 => K z.1 z.2 t x) D := by
      obtain ⟨ξ, rfl⟩ := torusProj_surjective x
      apply continuousOn_torus_slab_of_lift
      let L (z : ℝ × (Fin 2 → ℝ)) := (z.1, z.2, t, ξ)
      have hL : Continuous L := continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
      exact hK.1.continuousOn.comp hL.continuousOn (fun _ hz => ⟨hz.1.1, hz.1.2, ht.2⟩)
    exact (hχ.1.continuous.comp ((continuous_const.sub continuous_fst).const_mul _)).continuousOn
      |>.smul hKK
  let G (p : Ω × D) := J p.2 (X (p.1, i p.2))
  have hG : StronglyMeasurable G :=
    (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
      ((hJ.stronglyMeasurable.comp_measurable measurable_snd).prodMk
        (hM.comp_measurable (measurable_fst.prodMk (hi.comp measurable_snd))))
  refine (hG.integral_prod_right' (ν := μ)).aestronglyMeasurable.congr ?_
  filter_upwards [hEq] with ω hω
  rw [dyadicDuhamel, ← integral_subtype_comap hD]
  exact integral_congr_ae (ae_of_all _ fun z => by
    change J z (X (ω, i z)) = J z (F ω z.1.1 z.1.2)
    rw [hω (i z)])

private theorem stronglyMeasurable_finTwo_sum
    {D E : Type*} [MeasurableSpace D] [NormedAddCommGroup E] (f : Fin 2 → D → E)
    (hf : ∀ i, StronglyMeasurable (f i)) : StronglyMeasurable (fun p => ∑ i, f i p) := by
  convert (Finset.stronglyMeasurable_sum Finset.univ fun i _ => hf i) using 1
  funext p
  rw [Finset.sum_apply]

universe u

variable {n : ℕ} {𝔤 V : Type*} {Ω : Type u} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Conn" => OneFormVal 𝔤
local notation "Y" => NoiseSpace 𝔤 V

private noncomputable def connForcingPoint (S : YMHSetting n 𝔤 V) (v : Y) (d : Fin 2 → Y) :
    Conn := WithLp.toLp 2 fun i : Fin 2 => ∑ k : Fin 2,
  ((2 : ℝ) • S.bracket (v.fst k) ((d k).fst i) - S.bracket (v.fst k) ((d i).fst k))

private noncomputable def currentForcingPoint (S : YMHSetting n 𝔤 V) (v : Y) (d : Fin 2 → Y) :
    Conn := WithLp.toLp 2 fun i : Fin 2 => bil S (v.snd ⊗ₜ[ℝ] (d i).snd)

private noncomputable def mixedForcingPoint (S : YMHSetting n 𝔤 V) (v : Y) (d : Fin 2 → Y) :
    V := (2 : ℝ) • ∑ k : Fin 2, S.ρStar (v.fst k) (d k).snd

private theorem stronglyMeasurable_quadraticForcings (S : YMHSetting n 𝔤 V)
    {D : Type*} [MeasurableSpace D] (X : D → Y) (Z : Fin 2 → D → Y)
    (hX : StronglyMeasurable X) (hZ : ∀ i, StronglyMeasurable (Z i)) :
    StronglyMeasurable (fun p => connForcingPoint S (X p) (fun i => Z i p)) ∧
    StronglyMeasurable (fun p => currentForcingPoint S (X p) (fun i => Z i p)) ∧
    StronglyMeasurable (fun p => mixedForcingPoint S (X p) (fun i => Z i p)) := by
  let : MeasurableSpace 𝔤 := borel 𝔤
  let : BorelSpace 𝔤 := ⟨rfl⟩
  have connMeas {f : D → Y} (hf : StronglyMeasurable f) (i : Fin 2) :
      StronglyMeasurable (fun p => (f p).fst i) :=
    ((PiLp.continuous_apply 2 _ i).comp (WithLp.continuous_fst 2 Conn V)).comp_stronglyMeasurable hf
  have higgsMeas {f : D → Y} (hf : StronglyMeasurable f) :
      StronglyMeasurable (fun p => (f p).snd) :=
    (WithLp.continuous_snd 2 Conn V).comp_stronglyMeasurable hf
  have formMeas (f : D → Fin 2 → 𝔤) (hf : ∀ i, StronglyMeasurable (fun p => f p i)) :
      StronglyMeasurable (fun p => WithLp.toLp 2 (f p)) :=
    (PiLp.continuous_toLp 2 _).comp_stronglyMeasurable
      ((Measurable.of_eval fun i => (hf i).measurable).stronglyMeasurable)
  refine ⟨?_, ?_, ?_⟩
  · apply formMeas
    intro i
    apply stronglyMeasurable_finTwo_sum
    intro k
    have hm (j l : Fin 2) : StronglyMeasurable (fun p => S.bracket ((X p).fst k) ((Z j p).fst l)) :=
      S.bracket.toContinuousBilinearMap.continuous₂.comp_stronglyMeasurable
        ((connMeas hX k).prodMk (connMeas (hZ j) l))
    exact ((hm k i).const_smul (2 : ℝ)).sub (hm i k)
  · apply formMeas
    intro i
    let J : V →L[ℝ] V →L[ℝ] 𝔤 := (TensorProduct.curry (bil S)).toContinuousBilinearMap
    have h := J.continuous₂.comp_stronglyMeasurable ((higgsMeas hX).prodMk (higgsMeas (hZ i)))
    exact h
  · apply StronglyMeasurable.const_smul _ (2 : ℝ)
    apply stronglyMeasurable_finTwo_sum
    intro i
    exact S.ρStar.toContinuousLinearMap.continuous₂.comp_stronglyMeasurable
      ((connMeas hX i).prodMk (higgsMeas (hZ i)))

/-- Internal. Each cutoff solution norm is a.e. measurable once the common smoothness
event in the interface is supplied. This covers the original Bochner Duhamel fields. -/
theorem cutoffQuadraticSolNorms_measurable_of_linearFacts (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (hL : ∀ᵐ ω ∂I.P, I.LinearFacts ϰ ω)
    (α η : ℝ) (m : ℕ) :
    let A := oneFormAct S.bracket
    let H := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
    AEMeasurable (fun ω => solNorm A I.B I.T α η (I.D ϰ ω m).ansatz.quadraticConn) I.P ∧
    AEMeasurable (fun ω => solNorm A I.B I.T α η (I.D ϰ ω m).ansatz.quadraticHiggsCurrent) I.P ∧
    AEMeasurable (fun ω => solNorm H I.B I.T α η (I.D ϰ ω m).ansatz.quadraticMixed) I.P := by
  intro A H
  let : MeasurableSpace Conn := borel Conn
  let : BorelSpace Conn := ⟨rfl⟩
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  obtain ⟨X, Z, hX, hZ, hEq⟩ := exists_joint_cutoffLinearSum_covD I hχ hT₀ hκ hκ₁ hI m
  obtain ⟨hc, hb, ha⟩ := stronglyMeasurable_quadraticForcings S X Z hX hZ
  let P₁ (ω : Ω) (s : ℝ) (y : Torus2) := I.L ω m s y
  let P₂ (ω : Ω) (s : ℝ) (y : Torus2) (i : Fin 2) := covD (yAct S) (I.B s) i (I.L ω m s) y
  have eq₁ := hEq.mono fun ω h z =>
    congrArg₂ (connForcingPoint S) (h z).1 (funext (h z).2)
  have eq₂ := hEq.mono fun ω h z =>
    congrArg₂ (currentForcingPoint S) (h z).1 (funext (h z).2)
  have eq₃ := hEq.mono fun ω h z =>
    congrArg₂ (mixedForcingPoint S) (h z).1 (funext (h z).2)
  have hG := ae_cutoffQuadratic_parabolicC10_of_linearFacts I hI hL
  have hq := hI.2.2.2.2.2.2.1
  have hp := hI.2.2.2.2.2.2.2.2
  refine ⟨aemeasurable_solNorm_of_ae_parabolicC10 A I.B α η _
      (hG.mono fun ω h j => (h.1 m j).1) ?_,
    aemeasurable_solNorm_of_ae_parabolicC10 A I.B α η _
      (hG.mono fun ω h j => (h.1 m j).2.1) ?_,
    aemeasurable_solNorm_of_ae_parabolicC10 H I.B α η _
      (hG.mono fun ω h j => (h.1 m j).2.2) ?_⟩ <;>
    intro j t ht x
  · exact (aestronglyMeasurable_dyadicDuhamel_of_joint (N := (2 : ℝ) ^ j)
      (F := fun ω s y => connForcingPoint S (P₁ ω s y) (P₂ ω s y)) ht x hq hχ hc eq₁).aemeasurable
  · exact (aestronglyMeasurable_dyadicDuhamel_of_joint (N := (2 : ℝ) ^ j)
      (F := fun ω s y => currentForcingPoint S (P₁ ω s y) (P₂ ω s y))
      ht x hq hχ hb eq₂).aemeasurable
  · exact (aestronglyMeasurable_dyadicDuhamel_of_joint (N := (2 : ℝ) ^ j)
      (F := fun ω s y => mixedForcingPoint S (P₁ ω s y) (P₂ ω s y)) ht x hp hχ ha eq₃).aemeasurable

/-- Internal. The actual quadratic solution norms are a.e. measurable for every cutoff
under the admissibility assumptions. -/
theorem cutoffQuadraticSolNorms_measurable (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (α η : ℝ) (m : ℕ) :
    let A := oneFormAct S.bracket
    let H := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
    AEMeasurable (fun ω => solNorm A I.B I.T α η (I.D ϰ ω m).ansatz.quadraticConn) I.P ∧
    AEMeasurable (fun ω => solNorm A I.B I.T α η (I.D ϰ ω m).ansatz.quadraticHiggsCurrent) I.P ∧
    AEMeasurable (fun ω => solNorm H I.B I.T α η (I.D ϰ ω m).ansatz.quadraticMixed) I.P :=
  cutoffQuadraticSolNorms_measurable_of_linearFacts I hχ hT₀ hκ hκ₁ hI
    (ae_cutoffLinearEquationsAndQuadraticIdentity I hχ hT₀ hκ hκ₁ hI) α η m

/-- Internal. The actual quadratic solution norms and their cutoff suprema are a.e.
measurable on the admissible data of the quadratic control theorem. -/
theorem cutoffQuadraticSolNorms_cutoffSup_measurable (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ _ =>
      let α := 1 - 2 * kappaOf ϰ
      let A := oneFormAct S.bracket
      let H := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
      let X := fun ω m => (I.D ϰ ω m).ansatz
      let N₁ := fun ω m => solNorm A I.B I.T α 0 (X ω m).quadraticConn
      let N₂ := fun ω m => solNorm A I.B I.T α 0 (X ω m).quadraticHiggsCurrent
      let N₃ := fun ω m => solNorm H I.B I.T α 0 (X ω m).quadraticMixed
      (∀ m, AEMeasurable (fun ω => N₁ ω m) I.P ∧ AEMeasurable (fun ω => N₂ ω m) I.P ∧
        AEMeasurable (fun ω => N₃ ω m) I.P) ∧
      AEMeasurable (fun ω => ⨆ m, N₁ ω m) I.P ∧ AEMeasurable (fun ω => ⨆ m, N₂ ω m) I.P ∧
      AEMeasurable (fun ω => ⨆ m, N₃ ω m) I.P) := by
  apply Eventually.of_forall
  intro C₀
  have hpos : ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), 0 < ϰ := eventually_mem_nhdsWithin
  have hsmall : ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ϰ < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos, hsmall] with ϰ hϰ hϰ₁
  have hκ : 0 < kappaOf ϰ := by unfold kappaOf; positivity
  have hκ₁ : kappaOf ϰ < 1 := by
    unfold kappaOf
    exact pow_lt_one₀ hϰ.le hϰ₁ (by decide)
  refine ⟨1 / 128, ⟨by norm_num, le_rfl⟩, 1, one_pos, ?_⟩
  intro Ω _ I hI α A H X N₁ N₂ N₃
  have hm := cutoffQuadraticSolNorms_measurable I hχ le_rfl hκ hκ₁ hI α 0
  exact ⟨hm, AEMeasurable.iSup fun m => (hm m).1, AEMeasurable.iSup fun m => (hm m).2.1,
    AEMeasurable.iSup fun m => (hm m).2.2⟩

end Evaluations

/-- Internal. The output-band normalization cancels the differentiated kernel power.
With a loss of at most κ in the supremum estimate, the three-band majorant decays as
the inverse κ power of the largest band, at the scale in `rawScale`. -/
theorem cutoffQuadratic_normalizedBand_majorant {ϰ T M N₁ N₂ : ℝ}
    (hϰ : 0 < ϰ) (hϰ₁ : ϰ ≤ 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1) (hM : 0 < M)
    (r : ℕ) :
    let κ := kappaOf ϰ
    let K := max M (max N₁ N₂)
    T ^ (-3 * deltaLossOf ϰ) * M ^ (1 - 2 * κ - (r : ℝ)) * (M ^ ((r : ℝ) + κ) / K) ≤
      T ^ (-lambda1Of ϰ) * K ^ (-κ) := by
  intro κ K
  have hK : 0 < K := hM.trans_le (le_max_left _ _)
  have hκ : κ ≤ 1 := pow_le_one₀ hϰ.le (hϰ₁.trans (by norm_num))
  have hδ : 3 * deltaLossOf ϰ ≤ lambda1Of ϰ := by
    unfold deltaLossOf lambda1Of
    rw [show (256 : ℕ) = 2 + 254 by decide, pow_add]
    have he : ϰ ^ (254 : ℕ) ≤ ϰ ^ (2 : ℕ) :=
      pow_le_pow_of_le_one hϰ.le (hϰ₁.trans (by norm_num)) (by decide)
    have hf : ϰ ^ (2 : ℕ) ≤ (1 / 2 : ℝ) ^ (2 : ℕ) :=
      pow_le_pow_left₀ hϰ.le hϰ₁ 2
    have hg : 3 * ϰ ^ (254 : ℕ) ≤ 1 := by linarith only [he, hf]
    simpa only [mul_assoc, mul_comm, mul_left_comm, mul_one] using
      (mul_le_mul_of_nonneg_left hg (sq_nonneg ϰ))
  have ht := Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith only [hδ] :
    -lambda1Of ϰ ≤ -3 * deltaLossOf ϰ)
  rw [div_eq_mul_inv, ← mul_assoc, mul_assoc (T ^ (-3 * deltaLossOf ϰ)), ← Real.rpow_add hM]
  rw [show 1 - 2 * κ - (r : ℝ) + ((r : ℝ) + κ) = 1 - κ by ring, mul_assoc]
  refine mul_le_mul ht ?_ (mul_nonneg (Real.rpow_nonneg hM.le _) (inv_nonneg.mpr hK.le))
    (Real.rpow_nonneg hT.le _)
  calc
    _ ≤ K ^ (1 - κ) * K⁻¹ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hM.le (le_max_left _ _) (sub_nonneg.mpr hκ)) (inv_nonneg.mpr hK.le)
    _ = _ := by rw [← Real.rpow_neg_one K, ← Real.rpow_add hK]; congr 1; ring

/-- Internal. The decay in the largest dyadic band is summable for every positive exponent. -/
theorem cutoffQuadratic_normalizedBand_tsum_lt_top {κ : ℝ} (hκ : 0 < κ) :
    (∑' v : ℕ × ℕ × ℕ,
      ENNReal.ofReal (((2 : ℝ) ^ max v.1 (max v.2.1 v.2.2)) ^ (-κ))) < ⊤ := by
  let q := ENNReal.ofReal ((2 : ℝ) ^ (-κ / 3))
  have hq : q < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have he (j : ℕ) : (q ^ 3) ^ j = ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-κ)) := by
    dsimp [q]
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    congr 1
    rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ)),
      ← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ)), ← Real.rpow_natCast_mul (by norm_num)]
    congr 1
    ring
  obtain ⟨hs, hs'⟩ := tsum_pow_cube_max_le hq
  simpa only [he] using hs.trans_lt hs'.lt_top

section MeanAssembly

universe u

variable {n : ℕ} {𝔤 V : Type*} {Ω : Type u} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V

private theorem quadraticMean_aestronglyMeasurable (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ)
    (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) (m : ℕ) (β : ℝ) :
    AEStronglyMeasurable
      (fun z : ℝ × Torus2 => z.1 ^ β • cutoffQuadraticForcingMean I Q k m z.1 z.2)
      ((volume.restrict (Ioc 0 I.T)).prod volume) := by
  let e := Prod.map (Subtype.val : Ioc (0 : ℝ) I.T → ℝ) (id : Torus2 → Torus2)
  have he : MeasurableEmbedding e := (MeasurableEmbedding.subtype_coe
    (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) I.T))).prodMap
    (MeasurableEmbedding.id : MeasurableEmbedding (id : Torus2 → Torus2))
  have hG := stronglyMeasurable_weightedCutoffQuadraticForcingMean I hχ hT₀ hκ hκ₁ hI Q k m β
  have heG := he.stronglyMeasurable_extend hG (stronglyMeasurable_const (b := (0 : Y)))
  refine heG.aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
    with z hz
  exact he.injective.extend_apply _ _ (⟨z.1, hz⟩, z.2)

/-- Internal. This is the weighted mean and mixed-norm convergence supplied by Job 12. -/
@[expose] def RemainingWeightedMean (S : YMHSetting n 𝔤 V) (χ : ℝ → ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) : Prop :=
  UniformBound.{u} S χ (fun I ϰ C =>
    ∀ k : Fin 2,
      let κ := kappaOf ϰ
      let μ := volume.restrict (Ioc (0 : ℝ) I.T)
      let F (m : ℕ) (t : ℝ) (x : Torus2) := t ^ κ • cutoffQuadraticForcingMean I Q k m t x
      let G (t : ℝ) (x : Torus2) :=
        t ^ κ • ∫ z in (Prod.fst ⁻¹' Ioo (0 : ℝ) t : Set (ℝ × Torus2)),
          cutoffQuadraticRawTrace I Q k (t, x) z
      (∀ (m : ℕ) (t : ℝ), t ∈ Ioc 0 I.T → ∀ x : Torus2,
        ‖F m t x‖ ≤ C * (I.T ^ (-deltaLossOf ϰ)) ^ 3 *
          I.T ^ (-(1 - 2 * κ) / 2) * |Real.log t|) ∧
      AEStronglyMeasurable (Function.uncurry G) (μ.prod volume) ∧
      ∀ q : ℝ, 1 ≤ q →
        Tendsto (fun m => eLpNorm (fun t => eLpNorm (F m t - G t) ⊤ volume)
          (ENNReal.ofReal q) μ) atTop (𝓝 0))

/-- Internal. The weighted mean gives the normalized estimate in each admissible block. -/
theorem cutoffQuadratic_mean_nlBlockNorm_le (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hMean : RemainingWeightedMean.{u} S χ Q) :
    UniformBound.{u} S χ (fun I ϰ C =>
      ∀ (k : Fin 2) (m j : ℕ), lowDyadicScale I.T ≤ (2 : ℝ) ^ j →
        let K := (2 : ℝ) ^ j
        let κ := kappaOf ϰ
        nlBlockNorm (yAct S) I.B (yKernel I.q I.p) χ I.T (-1 - 2 * κ) 0 K
          (cutoffQuadraticForcingMean I Q k m) ≤
          ENNReal.ofReal (C * (I.T ^ (-deltaLossOf ϰ)) ^ 4 *
            I.T ^ (-(1 - 2 * κ) / 2) * K ^ (-(1 - 2 * κ)))) := by
  unfold RemainingWeightedMean UniformBound at hMean
  unfold UniformBound
  filter_upwards [hMean, Section7Draft.weighted_covariant_schauder_one S] with C₀ hMean hSch
  filter_upwards [hMean, hSch, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with ϰ hMean hSch hϰ hϰ₂
  obtain ⟨T₀, hT₀, C, hC, hMean⟩ := hMean
  let κ := kappaOf ϰ
  have hκ : 0 < κ := pow_pos (show 0 < ϰ from hϰ) _
  have hκ₂ : κ < 1 / 2 := by
    have hp : 0 < ϰ := hϰ
    have hs : ϰ < 1 / 2 := hϰ₂
    have h₁ : ϰ ≤ 1 := by linarith
    exact ((pow_le_pow_of_le_one hp.le h₁ (by decide : 1 ≤ (64 : ℕ))).trans_eq
      (pow_one _)).trans_lt hs
  obtain ⟨D, hSch⟩ := hSch (-1 - 2 * κ) (-4 * κ) 0 (by linarith) (by linarith)
    (by norm_num) le_rfl χ hχ
  let R := (max D 0 + 1) * C / κ
  have hR : 0 < R := by
    dsimp only [R]
    have := le_max_right D (0 : ℝ)
    positivity
  refine ⟨T₀, hT₀, R, hR, ?_⟩
  intro Ω _ I hI k m j hj K _
  let F := cutoffQuadraticForcingMean I Q k m
  let Γ := I.T ^ (-deltaLossOf ϰ)
  let A := C * Γ ^ 3 * I.T ^ (-(1 - 2 * κ) / 2)
  have hT := hI.2.2.1.1
  have hT₁ := hI.2.2.1.2.trans hT₀.2
  have hΓ : 0 < Γ := Real.rpow_pos_of_pos hT _
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hK : 0 < K := pow_pos (by norm_num) _
  let μ := (volume.restrict (Ioc (0 : ℝ) I.T)).prod (volume : Measure Torus2)
  have hMass : ∀ᵐ z ∂μ, z.1 ∈ Ioc 0 I.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hForce :
      eLpNorm (fun z : ℝ × Torus2 => z.1 ^ (-(-4 * κ) / 2) • F z.1 z.2) ⊤ μ ≤
        ENNReal.ofReal (A / κ) := by
    have hm := quadraticMean_aestronglyMeasurable I hχ hT₀.2 hκ
      (hκ₂.trans (by norm_num)) hI Q k m (-(-4 * κ) / 2)
    rw [eLpNorm_exponent_top hm]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards [hMass] with z hz
    have hs := (hMean I hI k).1 m z.1 hz z.2
    change ‖z.1 ^ κ • F z.1 z.2‖ ≤ A * |Real.log z.1| at hs
    have hlog : |Real.log z.1| ≤ z.1 ^ (-κ) / κ := by
      rw [abs_of_neg (Real.log_neg hz.1 (hz.2.trans_lt (hT₁.trans_lt (by norm_num))))]
      exact neg_le.mp (by simpa only [neg_div] using Real.neg_rpow_div_le_log hz.1.le hκ)
    rw [← ofReal_norm, show -(-4 * κ) / 2 = κ + κ by ring,
      Real.rpow_add hz.1, mul_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hz.1.le _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ z.1 ^ κ * (A * |Real.log z.1|) :=
        mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hz.1.le _)
      _ ≤ z.1 ^ κ * (A * (z.1 ^ (-κ) / κ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hA) (Real.rpow_nonneg hz.1.le _)
      _ = _ := by
        rw [show z.1 ^ κ * (A * (z.1 ^ (-κ) / κ)) =
              A / κ * (z.1 ^ κ * z.1 ^ (-κ)) by ring,
          ← Real.rpow_add hz.1, add_neg_cancel, Real.rpow_zero, mul_one]
  have hLow : 0 ≤ lowDyadicScale I.T := by
    obtain ⟨j₀, hj₀⟩ := exists_lowDyadicScale_eq_two_pow hT hT₁
    rw [hj₀]
    positivity
  have hPow : lowDyadicScale I.T ^ (0 - (-4 * κ)) ≤ K ^ (0 - (-4 * κ)) :=
    Real.rpow_le_rpow hLow hj (by linarith)
  have hBlock := ((hSch (φ := F) hT hT₁ hI.2.2.2.2.1.1 hI.2.2.2.2.2.2.2.2 hj).1
    I.q hI.2.2.2.2.2.2.1).1 (by linarith : 0 < 2 + -4 * κ)
  rw [max_eq_left hPow] at hBlock
  have hγ := hI.2.2.2.2.2.1
  have hD : ENNReal.ofReal D ≤ ENNReal.ofReal (max D 0 + 1) :=
    ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  have hPow₀ : ENNReal.ofReal (K ^ (-(-1 - 2 * κ))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hK _)).ne'
  have hBd : ENNReal.ofReal (K ^ (-(-1 - 2 * κ))) *
      nlBlockNorm (yAct S) I.B (yKernel I.q I.p) χ I.T (-1 - 2 * κ) 0 K F ≤
      ENNReal.ofReal (max D 0 + 1) * ENNReal.ofReal Γ *
        ENNReal.ofReal (K ^ (4 * κ)) * ENNReal.ofReal (A / κ) :=
    hBlock.trans (by
      simpa only [zero_sub, neg_mul, neg_neg] using
        mul_le_mul' (mul_le_mul' (mul_le_mul' hD hγ) le_rfl) hForce)
  have he : ENNReal.ofReal (K ^ (-(-1 - 2 * κ))) *
      ENNReal.ofReal (R * Γ ^ 4 * I.T ^ (-(1 - 2 * κ) / 2) * K ^ (-(1 - 2 * κ))) =
      ENNReal.ofReal (max D 0 + 1) * ENNReal.ofReal Γ *
        ENNReal.ofReal (K ^ (4 * κ)) * ENNReal.ofReal (A / κ) := by
    have hD₀ : 0 ≤ max D 0 + 1 := add_nonneg (le_max_right _ _) zero_le_one
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _), ← ENNReal.ofReal_mul hD₀,
      ← ENNReal.ofReal_mul (mul_nonneg hD₀ hΓ.le), ← ENNReal.ofReal_mul
        (mul_nonneg (mul_nonneg hD₀ hΓ.le) (Real.rpow_nonneg hK.le _))]
    congr 1
    rw [show K ^ (-(-1 - 2 * κ)) *
        (R * Γ ^ 4 * I.T ^ (-(1 - 2 * κ) / 2) * K ^ (-(1 - 2 * κ))) =
        (K ^ (-(-1 - 2 * κ)) * K ^ (-(1 - 2 * κ))) *
          (R * Γ ^ 4 * I.T ^ (-(1 - 2 * κ) / 2)) by ring,
      ← Real.rpow_add hK, show -(-1 - 2 * κ) + -(1 - 2 * κ) = 4 * κ by ring]
    dsimp [R, A]
    ring
  exact (ENNReal.mul_le_mul_iff_right hPow₀ ENNReal.ofReal_ne_top).mp (hBd.trans_eq he.symm)

private theorem quadratic_admissible_mono (I : Inputs S χ Ω) {C₀ ϰ T₀ T₁ : ℝ}
    (h : I.Admissible C₀ ϰ T₀) (hT : T₀ ≤ T₁) : I.Admissible C₀ ϰ T₁ := by
  obtain ⟨a, b, ⟨c, d⟩, e⟩ := h
  exact ⟨a, b, ⟨c, d.trans hT⟩, e⟩

/-- Internal. The weighted mean converges in the unweighted solution norm. -/
theorem cutoffQuadratic_mean_solNorm_cauchy (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hMean : RemainingWeightedMean.{u} S χ Q) :
    UniformBound.{u} S χ (fun I ϰ _ =>
      ∀ k : Fin 2,
        let D (m j : ℕ) := dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ j)
          (cutoffQuadraticForcingMean I Q k m)
        let α := 1 - 2 * kappaOf ϰ
        Tendsto (fun mm : ℕ × ℕ => solNorm (yAct S) I.B I.T α 0 (D mm.1 - D mm.2))
          atTop (𝓝 0)) := by
  have hBound := cutoffQuadratic_mean_nlBlockNorm_le S hχ Q hMean
  unfold RemainingWeightedMean at hMean
  unfold UniformBound at hMean hBound ⊢
  filter_upwards [hMean, hBound, Section7Draft.weighted_covariant_schauder_two S]
    with C₀ hMean hBound hSch
  filter_upwards [hMean, hBound, hSch, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with ϰ hMean hBound hSch hϰ hϰ₂
  obtain ⟨T₁, hT₁, C, hC, hMean⟩ := hMean
  obtain ⟨T₂, hT₂, _, _, hBound⟩ := hBound
  let κ := kappaOf ϰ
  have hϰ : 0 < ϰ := hϰ
  have hϰ₂ : ϰ < 1 / 2 := hϰ₂
  have hκ : 0 < κ := pow_pos hϰ _
  have hκ₂ : κ < 1 / 2 := ((pow_le_pow_of_le_one hϰ.le (by linarith)
    (by decide : 1 ≤ (64 : ℕ))).trans_eq (pow_one _)).trans_lt hϰ₂
  obtain ⟨A, hSch⟩ := hSch (-1 - 2 * κ) (-κ) (-2 * κ) 0 (by linarith) (by linarith)
    (by linarith) (by linarith) (by norm_num) le_rfl 4 (by norm_num) χ hχ
  let T₀ := min T₁ T₂
  refine ⟨T₀, ⟨lt_min hT₁.1 hT₂.1, (min_le_left _ _).trans hT₁.2⟩, C, hC, ?_⟩
  intro Ω _ I hI k D _α
  have hI₁ := quadratic_admissible_mono I hI (min_le_left T₁ T₂)
  have hI₂ := quadratic_admissible_mono I hI (min_le_right T₁ T₂)
  have hT := hI.2.2.1.1
  have hT' := hI₁.2.2.1.2.trans hT₁.2
  let F := cutoffQuadraticForcingMean I Q k
  let W (m : ℕ) (t : ℝ) (x : Torus2) := t ^ κ • F m t x
  let G (t : ℝ) (x : Torus2) := t ^ κ •
    ∫ u in (Prod.fst ⁻¹' Ioo (0 : ℝ) t : Set (ℝ × Torus2)), cutoffQuadraticRawTrace I Q k (t, x) u
  let μ := (volume : Measure ℝ).restrict (Ioc 0 I.T)
  let μ' := (volume : Measure ℝ).restrict (Icc 0 I.T)
  let ν : Measure Torus2 := volume
  have hμ : μ = μ' := restrict_Ioc_eq_restrict_Icc
  let q := 2 / κ
  have hq : 1 ≤ q := (le_div_iff₀ hκ).2 (by linarith)
  let M (w : ℝ → Torus2 → Y) := eLpNorm (fun t => eLpNorm (w t) ⊤ ν) (ENNReal.ofReal q) μ'
  have hW (m : ℕ) : AEStronglyMeasurable (Function.uncurry (W m)) (μ'.prod ν) := by
    rw [← hμ]
    exact quadraticMean_aestronglyMeasurable I hχ hT₁.2 hκ (by linarith) hI₁ Q k m κ
  have hG : AEStronglyMeasurable (Function.uncurry G) (μ'.prod ν) := by
    rw [← hμ]
    exact (hMean I hI₁ k).2.1
  have hConv : Tendsto (fun m => M (W m - G)) atTop (𝓝 0) := by
    simpa only [M, ← hμ, Pi.sub_apply] using (hMean I hI₁ k).2.2 q hq
  have hPair : Tendsto (fun mm : ℕ × ℕ => M (W mm.1 - W mm.2)) atTop (𝓝 0) := by
    have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := tendsto_atTop.2 fun a =>
      (eventually_ge_atTop (a, a)).mono fun _ h => h.1
    have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := tendsto_atTop.2 fun a =>
      (eventually_ge_atTop (a, a)).mono fun _ h => h.2
    have hc := (hConv.comp hfst).add (hConv.comp hsnd)
    rw [add_zero] at hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
      (.of_forall fun _ => zero_le) (.of_forall fun mm => ?_)
    have he : W mm.1 - W mm.2 = (W mm.1 - G) + -(W mm.2 - G) := by abel
    rw [he]
    have hh := cutoffVariance_mixedNorm_add_le (T := I.T)
      (f := W mm.1 - G) (g := -(W mm.2 - G)) hq ((hW mm.1).sub hG) ((hW mm.2).sub hG).neg
    simpa only [M, Function.comp_apply, Pi.neg_apply, eLpNorm_neg] using hh
  have hF (m : ℕ) : Integrable (Function.uncurry (F m)) (μ.prod ν) := by
    let L := C * (I.T ^ (-deltaLossOf ϰ)) ^ 3 * I.T ^ (-(1 - 2 * κ) / 2)
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have ha : Integrable (fun t : ℝ => (L / κ) * t ^ (-2 * κ)) μ := by
      exact ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := I.T)
        (by linarith : -1 < -2 * κ)).1).const_mul _
    have hb : Integrable (fun z : ℝ × Torus2 => (L / κ) * z.1 ^ (-2 * κ)) (μ.prod ν) :=
      ha.mul_prod (integrable_const (1 : ℝ)) |>.congr (ae_of_all _ fun _ => mul_one _)
    refine hb.mono' ?_ ?_
    · change AEStronglyMeasurable (fun z : ℝ × Torus2 => F m z.1 z.2) _
      simpa only [Real.rpow_zero, one_smul] using
        quadraticMean_aestronglyMeasurable I hχ hT₁.2 hκ (by linarith) hI₁ Q k m 0
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
        with z hz
      have hM := (hMean I hI₁ k).1 m z.1 hz z.2
      change ‖z.1 ^ κ • F m z.1 z.2‖ ≤ L * |Real.log z.1| at hM
      have hlog : |Real.log z.1| ≤ z.1 ^ (-κ) / κ := by
        rw [abs_of_neg (Real.log_neg hz.1 (hz.2.trans_lt (hT'.trans_lt (by norm_num))))]
        exact neg_le.mp (by simpa only [neg_div] using Real.neg_rpow_div_le_log hz.1.le hκ)
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hz.1.le _)] at hM
      have hM' : ‖F m z.1 z.2‖ ≤ L * |Real.log z.1| / z.1 ^ κ :=
        (le_div_iff₀ (Real.rpow_pos_of_pos hz.1 κ)).2 ((mul_comm _ _).le.trans hM)
      have he : L * (z.1 ^ (-κ) / κ) / z.1 ^ κ = L / κ * z.1 ^ (-2 * κ) := by
        rw [div_eq_mul_inv (L * _), ← Real.rpow_neg hz.1.le,
          show L * (z.1 ^ (-κ) / κ) * z.1 ^ (-κ) =
            L / κ * (z.1 ^ (-κ) * z.1 ^ (-κ)) by ring,
          ← Real.rpow_add hz.1, show -κ + -κ = -2 * κ by ring]
      rw [← he]
      exact hM'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hL)
        (Real.rpow_nonneg hz.1.le _))
  let Λ := lossFactor S C₀ ϰ I.T I.B
  let C' := ENNReal.ofReal A * Λ * (2 * ν univ ^ (4 : ℝ)⁻¹)
  have hC' : C' ≠ ⊤ := by
    have hΛ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hI.2.2.2.2.2.1
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΛ)
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (measure_ne_top _ _)))
  have hDom : ∀ᶠ mm : ℕ × ℕ in atTop,
      solNorm (yAct S) I.B I.T _α 0 (D mm.1 - D mm.2) ≤ C' * M (W mm.1 - W mm.2) := by
    filter_upwards [hPair.eventually (Iio_mem_nhds (by simp : (0 : ℝ≥0∞) < ⊤))] with mm hFin
    apply (solNorm_le_iff _ _ _).2
    intro j hj
    let K := (2 : ℝ) ^ j
    have hK : 1 ≤ K := one_le_pow₀ (by norm_num)
    have hK₀ : 0 < K := zero_lt_one.trans_le hK
    let f := F mm.1 - F mm.2
    have hM : M (W mm.1 - W mm.2) < ⊤ := hFin
    have hTime := timeRegLrENorm_le_cutoffVariance_mixedNorm (f := W mm.1 - W mm.2)
      (hT'.trans (by norm_num)) hq (show -κ / 2 < 0 by linarith)
      (by dsimp only [q]; rw [one_div_div, neg_div, neg_neg]) (4 : ℝ≥0∞)
      ((hW mm.1).sub (hW mm.2)) hM
    have hSch' := ((hSch (φ := f) hT hT' hI.2.2.2.2.1.1 hI.2.2.2.2.2.2.2.2 hj).1
      I.q hI.2.2.2.2.2.2.1).1 (by linarith : 0 < 2 + -κ + -2 * κ)
      ((hF mm.1).sub (hF mm.2))
    have htW : (fun t x => t ^ (-(-2 * κ) / 2) • f t x) = W mm.1 - W mm.2 := by
      funext t x
      simp only [f, W, Pi.sub_apply, smul_sub, show -(-2 * κ) / 2 = κ by ring]
    have hLow : 0 ≤ lowDyadicScale I.T := by
      obtain ⟨j₀, hj₀⟩ := exists_lowDyadicScale_eq_two_pow hT hT'
      rw [hj₀]
      positivity
    have hreal : lowDyadicScale I.T ^ (0 - -2 * κ) ≤ K ^ (0 - -2 * κ) :=
      Real.rpow_le_rpow hLow hj (by linarith)
    rw [htW, max_eq_left hreal] at hSch'
    have hfac₀ : ENNReal.ofReal (K ^ (-(-1 - 2 * κ))) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hK₀ _)).ne'
    have hEnd : ENNReal.ofReal (K ^ (0 - -2 * κ)) *
        ENNReal.ofReal (K ^ (-(-κ) + 2 / (4 : ℝ≥0∞).toReal)) ≤
        ENNReal.ofReal (K ^ (-(-1 - 2 * κ))) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hK₀.le _), ← Real.rpow_add hK₀]
      apply ENNReal.ofReal_le_ofReal
      apply Real.rpow_le_rpow_of_exponent_le hK
      norm_num
      linarith
    have hNorm : nlBlockNorm (yAct S) I.B (yKernel I.q I.p) χ I.T (-1 - 2 * κ) 0 K f ≤
        C' * M (W mm.1 - W mm.2) := by
      apply (ENNReal.mul_le_mul_iff_right hfac₀ ENNReal.ofReal_ne_top).mp
      refine hSch'.trans ?_
      calc
        _ ≤ ENNReal.ofReal A * Λ *
            (ENNReal.ofReal (K ^ (0 - -2 * κ)) *
              ENNReal.ofReal (K ^ (-(-κ) + 2 / (4 : ℝ≥0∞).toReal))) *
            (2 * (M (W mm.1 - W mm.2) * ν univ ^ (4 : ℝ)⁻¹)) := by
          rw [mul_assoc (ENNReal.ofReal A * Λ)]
          refine mul_le_mul_right ?_ _
          simpa only [ENNReal.toReal_ofNat] using hTime
        _ ≤ _ := by
          refine (mul_le_mul' (mul_le_mul_right hEnd _) le_rfl).trans_eq ?_
          dsimp only [C', Λ]
          ac_rfl
    have hfRows := integrableOn_of_nlBlockNorm_ne_top
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top hC' hFin.ne) hNorm)
    have hRows (m : ℕ) := integrableOn_of_nlBlockNorm_ne_top
      ((hBound I hI₂ k m j hj).trans_lt ENNReal.ofReal_lt_top).ne
    rw [nlBlockNorm_eq_of_integrableOn _ _ _ _ _ hfRows] at hNorm
    rw [show -1 - 2 * κ + 2 = _α by dsimp [_α, κ]; ring] at hNorm
    refine (solBlockNorm_congr_Ioc _ _ _ (φ := (D mm.1 - D mm.2) j)
      (ψ := dyadicDuhamel (yKernel I.q I.p) χ K f) (fun t ht => funext fun x => ?_)).trans_le hNorm
    simpa only [f, D, dyadicDuhamel, Pi.sub_apply, map_sub] using
      (integral_sub (hRows mm.1 t ht x) (hRows mm.2 t ht x)).symm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using ENNReal.Tendsto.const_mul hPair (Or.inr hC'))
    (.of_forall fun _ => zero_le) hDom

/-- Internal. The low-dyadic threshold absorbs the time power of the weighted expectation. -/
theorem cutoffQuadratic_mean_solNorm_le (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hMean : RemainingWeightedMean.{u} S χ Q) :
    UniformBound.{u} S χ (fun I ϰ C =>
      ∀ (k : Fin 2) (m : ℕ),
        let D j := dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ j)
          (cutoffQuadraticForcingMean I Q k m)
        solNorm (yAct S) I.B I.T (1 - 2 * kappaOf ϰ) 0 D ≤
          ENNReal.ofReal (rawScale I.T ϰ C 2)) := by
  have h := cutoffQuadratic_mean_nlBlockNorm_le S hχ Q hMean
  unfold UniformBound at h ⊢
  filter_upwards [h] with C₀ h
  filter_upwards [h, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with ϰ h hϰ hϰ'
  obtain ⟨T₀, hT₀, C, hC, h⟩ := h
  have hϰ₀ : 0 < ϰ := hϰ
  have hϰ₁ : ϰ < 1 / 2 := hϰ'
  let κ := kappaOf ϰ
  have hκ : 0 < κ := pow_pos hϰ₀ _
  have hκ' : κ < 1 / 2 :=
    ((pow_le_pow_of_le_one hϰ₀.le (by linarith)
      (by decide : 1 ≤ (64 : ℕ))).trans_eq (pow_one _)).trans_lt hϰ₁
  refine ⟨T₀, hT₀, 128 * C, mul_pos (by norm_num) hC, ?_⟩
  intro Ω _ I hI k m D
  apply (solNorm_le_iff _ _ _).2
  intro j hj
  let N := (2 : ℝ) ^ j
  let a := 1 - 2 * κ
  have ha : 0 < a := by dsimp [a]; linarith
  have ha' : a ≤ 1 := by dsimp [a]; linarith
  have hT := hI.2.2.1.1
  have hT' := hI.2.2.1.2.trans hT₀.2
  have hT₁ := hT'.trans (by norm_num : (1 / 128 : ℝ) ≤ 1)
  have hBand := h I hI k m j hj
  dsimp only at hBand
  have hguard := integrableOn_of_nlBlockNorm_ne_top (hBand.trans_lt ENNReal.ofReal_lt_top).ne
  rw [nlBlockNorm_eq_of_integrableOn _ _ _ _ _ hguard] at hBand
  rw [show -1 - 2 * kappaOf ϰ + 2 = 1 - 2 * kappaOf ϰ by ring] at hBand
  refine hBand.trans (ENNReal.ofReal_le_ofReal ?_)
  have hscale := rpow_neg_le_of_isGreatest_lowScale_le hT
    (isGreatest_lowDyadicScale hT hT') ha.le hj
  have hpow : I.T ^ (-a / 2) * N ^ (-a) ≤ 128 := by
    calc
      _ ≤ I.T ^ (-a / 2) * (128 * I.T) ^ (a / 2) :=
        mul_le_mul_of_nonneg_left hscale (Real.rpow_nonneg hT.le _)
      _ = (128 : ℝ) ^ (a / 2) := by
        rw [Real.mul_rpow (by norm_num) hT.le, mul_comm ((128 : ℝ) ^ (a / 2)),
          ← mul_assoc, ← Real.rpow_add hT, show -a / 2 + a / 2 = 0 by ring,
          Real.rpow_zero, one_mul]
      _ ≤ (128 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := Real.rpow_one _
  have hδ : 4 * deltaLossOf ϰ ≤ lambda1Of ϰ := by
    unfold deltaLossOf lambda1Of
    rw [show (256 : ℕ) = 2 + 254 by decide, pow_add]
    have h₁ : ϰ ^ (254 : ℕ) ≤ ϰ ^ (2 : ℕ) :=
      pow_le_pow_of_le_one hϰ₀.le (by linarith) (by decide)
    have h₂ : ϰ ^ (2 : ℕ) ≤ (1 / 2 : ℝ) ^ (2 : ℕ) :=
      pow_le_pow_left₀ hϰ₀.le hϰ₁.le 2
    nlinarith [mul_nonneg (sq_nonneg ϰ) (show 0 ≤ 1 - 4 * ϰ ^ (254 : ℕ) by linarith)]
  have ht : (I.T ^ (-deltaLossOf ϰ)) ^ (4 : ℕ) ≤ I.T ^ (-lambda1Of ϰ) := by
    rw [← Real.rpow_mul_natCast hT.le]
    exact Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by push_cast; linarith)
  change C * (I.T ^ (-deltaLossOf ϰ)) ^ 4 * I.T ^ (-a / 2) * N ^ (-a) ≤ _
  rw [mul_assoc (C * _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ht hC.le) hpow
      (mul_nonneg (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg (by positivity : 0 ≤ N) _))
      (mul_nonneg hC.le (Real.rpow_nonneg hT.le _))).trans_eq ?_
  simp only [rawScale, Nat.cast_ofNat, mul_comm (2 : ℝ), mul_div_cancel_right₀
    _ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

end MeanAssembly

end YangMillsGlobal.Proofs.CutoffEnhancement

end
