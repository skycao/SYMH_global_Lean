/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.PositiveTimeDifferentiated
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The classical time equation for the positive-time mild evolution -/

public section

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace YangMillsGlobal

private abbrev Direction := Fin 2 → ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable local instance classicalGraphNormedSpace :
    NormedSpace ℝ (torusC1Submodule E) :=
  instNormedSpaceTorusC1Submodule (E := E)

private noncomputable def graphPartialCLM (j : Fin 2) :
    torusC1Submodule E →L[ℝ] C(Torus2, E) :=
  (ContinuousLinearMap.compLeftContinuous ℝ Torus2
    (ContinuousLinearMap.apply ℝ E (Pi.single j 1))).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (torusC1Submodule E).subtypeL)

private theorem graphPartialCLM_apply (j : Fin 2) (v : torusC1Submodule E) (x : Torus2) :
    graphPartialCLM j v x = v.1.2 x (Pi.single j 1) := rfl

private theorem graphPartialCLM_eq_torusPartial (j : Fin 2) (v : torusC1Submodule E)
    (x : Torus2) :
    graphPartialCLM j v x = torusPartial j v.1.1 x := by
  rw [graphPartialCLM_apply, torusPartial_eq_torusC1Submodule_snd]

/-- Pointwise multiplication along a path in the spatial graph. -/
noncomputable def torusC1CoefficientSlabProduct {a b : ℝ}
    (B : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (v : C(Icc a b, torusC1Submodule E)) : C(Icc a b, torusC1Submodule E) :=
  ⟨fun t => torusC1CoefficientCLM (B t) (v t),
    ((torusC1CoefficientCLM (E := E)).continuous.comp B.continuous).clm_apply v.continuous⟩

private theorem coefficientGraphProduct_apply {a b : ℝ}
    (B : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (v : C(Icc a b, torusC1Submodule E)) (t : Icc a b) :
    torusC1CoefficientSlabProduct B v t = torusC1CoefficientCLM (B t) (v t) := rfl

/-- A spatial partial derivative of a product of coefficient and solution paths. -/
noncomputable def torusC1CoefficientSlabPartial {a b : ℝ} (j : Fin 2)
    (B : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (v : C(Icc a b, torusC1Submodule E)) : C(Icc a b, C(Torus2, E)) :=
  ⟨fun t => graphPartialCLM j (torusC1CoefficientSlabProduct B v t),
    (graphPartialCLM (E := E) j).continuous.comp (torusC1CoefficientSlabProduct B v).continuous⟩

private theorem coefficientPartialPath_apply {a b : ℝ} (j : Fin 2)
    (B : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (v : C(Icc a b, torusC1Submodule E)) (t : Icc a b) :
    torusC1CoefficientSlabPartial j B v t =
      graphPartialCLM j (torusC1CoefficientSlabProduct B v t) := rfl

/-- The ordinary flat heat forcing of the divergence-form mild path. -/
@[expose] noncomputable def heatSlabForcing {a b : ℝ}
    (B : Fin 2 → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (c : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (v : C(Icc a b, torusC1Submodule E)) : C(Icc a b, C(Torus2, E)) :=
  torusC1SlabValue (torusC1CoefficientSlabProduct c v) +
    ∑ j, torusC1CoefficientSlabPartial j (B j) v

theorem heatSlabForcing_apply {a b : ℝ}
    (B : Fin 2 → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (c : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (v : C(Icc a b, torusC1Submodule E)) (t : Icc a b) (x : Torus2) :
    heatSlabForcing B c v t x =
      (∑ j, (B j t).1.1 x (torusPartial j (v t).1.1 x)) +
        ((c t).1.1 x + ∑ j, torusPartial j (B j t).1.1 x) ((v t).1.1 x) := by
  simp only [heatSlabForcing, ContinuousMap.add_apply, ContinuousMap.sum_apply,
    torusC1SlabValue_apply, coefficientPartialPath_apply, coefficientGraphProduct_apply,
    torusC1CoefficientCLM_apply, graphPartialCLM_apply, torusC1CoefficientCLM_gradient_apply,
    add_apply, sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ← torusPartial_eq_torusC1Submodule_snd, Finset.sum_add_distrib]
  abel

section Forcing

variable [CompleteSpace E]

private theorem flatHeatEvolutionPartial_graph_value (j : Fin 2) {r : ℝ} (hr : 0 < r)
    (v : torusC1Submodule E) :
    flatHeatEvolutionPartial j r v.1.1 =
      flatHeatEvolution (Real.toNNReal r) (graphPartialCLM j v) := by
  let τ := Real.toNNReal r
  have hτ : (τ : ℝ) = r := by rw [Real.coe_toNNReal', max_eq_left hr.le]
  have hp : (0 : ℝ) < τ := hτ.symm ▸ hr
  have hC := contDiff_torusC1Value v
  have he : graphPartialCLM j v = ⟨torusPartial j v.1.1, continuous_torusPartial hC j⟩ := by
    apply ContinuousMap.ext
    intro x
    exact graphPartialCLM_eq_torusPartial j v x
  rw [he, flatHeatEvolution_torusPartial_eq j hp v.1.1 hC, hτ]

omit [CompleteSpace E] in
private theorem value_graphProduct {a b : ℝ}
    (B : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (v : C(Icc a b, torusC1Submodule E)) :
    torusC1SlabValue (torusC1CoefficientSlabProduct B v) =
      heatSlabCoefficientCLM (torusC1SlabCoefficientValue B) (torusC1SlabValue v) := by
  apply ContinuousMap.ext
  intro t
  apply ContinuousMap.ext
  intro x
  simp only [torusC1SlabValue_apply, coefficientGraphProduct_apply, torusC1CoefficientCLM_apply,
    heatSlabCoefficientCLM_apply, torusC1SlabCoefficientValue_apply]

omit [CompleteSpace E] in
private theorem restrict_value_product_on_subinterval {a m b : ℝ}
    (hab : a ≤ b) (ham : a ≤ m) (hmb : m ≤ b)
    (B : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (u : C(Icc a b, C(Torus2, E))) (v : C(Icc m b, torusC1Submodule E))
    (hv : ∀ t, torusC1SlabValue v t = restrictHeatSlabTail ham u t)
    (s : ℝ) (hs : s ∈ Icc m b) :
    IccExtend hab (heatSlabCoefficientCLM (torusC1SlabCoefficientValue B) u) s =
      IccExtend hmb (torusC1SlabValue
        (torusC1CoefficientSlabProduct (restrictHeatSlabTail ham B) v)) s := by
  have hs₀ : s ∈ Icc a b := ⟨ham.trans hs.1, hs.2⟩
  rw [IccExtend_of_mem hab _ hs₀, IccExtend_of_mem hmb _ hs, value_graphProduct]
  apply ContinuousMap.ext
  intro x
  simp only [heatSlabCoefficientCLM_apply, torusC1SlabCoefficientValue_apply,
    hv, restrictHeatSlabTail_apply]

/-- A restarted mild path on a tail where it is continuous in the spatial graph norm
satisfies the inhomogeneous flat heat formula with the ordinary first-order forcing. -/
private theorem flatHeatEvolution_forcing_on_tail {a m b : ℝ}
    (hab : a ≤ b) (ham : a ≤ m) (hmb : m ≤ b)
    (B : Fin 2 → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (c : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : ∀ t, u t = weightedHeatSlabRhs hab
      (fun j => torusC1SlabCoefficientValue (B j)) (torusC1SlabCoefficientValue c) 0 f u t)
    (v : C(Icc m b, torusC1Submodule E))
    (hv : ∀ t, torusC1SlabValue v t = restrictHeatSlabTail ham u t)
    (s t : Icc m b) (hst : s ≤ t) :
    torusC1SlabValue v t = flatHeatEvolution (Real.toNNReal ((t : ℝ) - s)) (torusC1SlabValue v s) +
      ∫ r in (s : ℝ)..(t : ℝ), flatHeatEvolution (Real.toNNReal ((t : ℝ) - r))
        (IccExtend hmb (heatSlabForcing (fun j => restrictHeatSlabTail ham (B j))
          (restrictHeatSlabTail ham c) v) r) := by
  let s₀ : Icc a b := ⟨s, ham.trans s.property.1, s.property.2⟩
  let t₀ : Icc a b := ⟨t, ham.trans t.property.1, t.property.2⟩
  let P := torusC1SlabValue (torusC1CoefficientSlabProduct (restrictHeatSlabTail ham c) v)
  let Q (j : Fin 2) := torusC1CoefficientSlabPartial j (restrictHeatSlabTail ham (B j)) v
  have hst' : (s : ℝ) ≤ (t : ℝ) := hst
  have hEq₀ := heatSlabMild_restart hab (fun j => torusC1SlabCoefficientValue (B j))
    (torusC1SlabCoefficientValue c) f u hu s₀ t₀ hst
  have hC :
      (∫ r in (s : ℝ)..(t : ℝ), flatHeatEvolution (Real.toNNReal ((t : ℝ) - r))
        (IccExtend hab (heatSlabCoefficientCLM (torusC1SlabCoefficientValue c) u) r)) =
      ∫ r in (s : ℝ)..(t : ℝ), flatHeatEvolution (Real.toNNReal ((t : ℝ) - r))
        (IccExtend hmb P r) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hst'] at hr
    apply congrArg (flatHeatEvolution (Real.toNNReal ((t : ℝ) - r)))
    exact restrict_value_product_on_subinterval hab ham hmb c u v hv r
      ⟨s.property.1.trans hr.1, hr.2.trans t.property.2⟩
  have hB (j : Fin 2) :
      (∫ r in (s : ℝ)..(t : ℝ), flatHeatEvolutionPartial j ((t : ℝ) - r)
        (IccExtend hab (heatSlabCoefficientCLM (torusC1SlabCoefficientValue (B j)) u) r)) =
      ∫ r in (s : ℝ)..(t : ℝ), flatHeatEvolution (Real.toNNReal ((t : ℝ) - r))
        (IccExtend hmb (Q j) r) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hst'
    intro r hr
    have hr' : r ∈ Icc m b := ⟨s.property.1.trans hr.1.le, hr.2.le.trans t.property.2⟩
    dsimp only
    rw [restrict_value_product_on_subinterval hab ham hmb (B j) u v hv r hr',
      IccExtend_of_mem hmb _ hr', IccExtend_of_mem hmb _ hr',
      torusC1SlabValue_apply, coefficientPartialPath_apply]
    exact flatHeatEvolutionPartial_graph_value j (sub_pos.mpr hr.2) _
  have hIntegrable (g : C(Icc m b, C(Torus2, E))) :
      IntervalIntegrable
        (fun r => flatHeatEvolution (Real.toNNReal ((t : ℝ) - r)) (IccExtend hmb g r))
        volume s t :=
    intervalIntegrable_flatHeatEvolution_delay g.continuous.Icc_extend'.continuousOn
  have hSum :
      (∫ r in (s : ℝ)..(t : ℝ), flatHeatEvolution (Real.toNNReal ((t : ℝ) - r))
        (IccExtend hmb (heatSlabForcing (fun j => restrictHeatSlabTail ham (B j))
          (restrictHeatSlabTail ham c) v) r)) =
      (∫ r in (s : ℝ)..(t : ℝ), flatHeatEvolution (Real.toNNReal ((t : ℝ) - r))
        (IccExtend hmb P r)) +
      ∑ j, ∫ r in (s : ℝ)..(t : ℝ), flatHeatEvolution (Real.toNNReal ((t : ℝ) - r))
        (IccExtend hmb (Q j) r) := by
    change (∫ r in (s : ℝ)..(t : ℝ), flatHeatEvolution (Real.toNNReal ((t : ℝ) - r))
      (IccExtend hmb (P + ∑ j, Q j) r)) = _
    have hExt (r : ℝ) : IccExtend hmb (P + ∑ j, Q j) r =
        IccExtend hmb P r + ∑ j : Fin 2, IccExtend hmb (Q j) r := by
      simp only [IccExtend, Function.comp_apply, ContinuousMap.add_apply, ContinuousMap.sum_apply]
    simp only [hExt, map_add, map_sum]
    simp only [Fin.sum_univ_two]
    rw [intervalIntegral.integral_add (hIntegrable P) ((hIntegrable (Q 0)).add (hIntegrable (Q 1))),
      intervalIntegral.integral_add (hIntegrable (Q 0)) (hIntegrable (Q 1))]
  rw [hv, hv, restrictHeatSlabTail_apply, restrictHeatSlabTail_apply, hSum]
  simpa only [weightedHeatVolterraIntegral, zero_mul, neg_zero, Real.exp_zero, one_smul,
    hC, hB, s₀, t₀, add_assoc] using hEq₀

/-- The divergence-form mild path satisfies the inhomogeneous flat heat formula on
each positive-time tail with a continuous forcing given by the spatial product rule. -/
theorem exists_flatHeatEvolution_forcing_on_positive_tail {a m b : ℝ}
    (hab : a ≤ b) (ham : a < m) (hmb : m ≤ b)
    (B : Fin 2 → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (c : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : ∀ t, u t = weightedHeatSlabRhs hab
      (fun j => torusC1SlabCoefficientValue (B j)) (torusC1SlabCoefficientValue c) 0 f u t) :
    ∃ F : C(Icc m b, C(Torus2, E)),
      (∀ (t : Icc m b) (x : Torus2),
        let t₀ : Icc a b := ⟨t, ham.le.trans t.property.1, t.property.2⟩
        F t x = (∑ j, (B j t₀).1.1 x (torusPartial j (u t₀) x)) +
          ((c t₀).1.1 x + ∑ j, torusPartial j (B j t₀).1.1 x) (u t₀ x)) ∧
      ∀ (s t : Icc m b), s ≤ t →
        restrictHeatSlabTail ham.le u t =
          flatHeatEvolution (Real.toNNReal ((t : ℝ) - s)) (restrictHeatSlabTail ham.le u s) +
            ∫ r in (s : ℝ)..(t : ℝ), flatHeatEvolution (Real.toNNReal ((t : ℝ) - r))
              (IccExtend hmb F r) := by
  obtain ⟨v, hv, _⟩ := exists_torusC1Jet_mild_on_tail hab ham hmb B c f u hu
  let F := heatSlabForcing (fun j => restrictHeatSlabTail ham.le (B j))
    (restrictHeatSlabTail ham.le c) v
  refine ⟨F, fun t x => ?_, fun s t hst => ?_⟩
  · have hValue : (v t).1.1 = restrictHeatSlabTail ham.le u t :=
      (torusC1SlabValue_apply v t).symm.trans (hv t)
    simp only [F, heatSlabForcing_apply, hValue, restrictHeatSlabTail_apply]
  · simpa only [hv] using
      flatHeatEvolution_forcing_on_tail hab ham.le hmb B c f u hu v hv s t hst

end Forcing

section Time

variable [CompleteSpace E]

private theorem continuous_flatHeatReal_fixed (f : C(Torus2, E)) :
    Continuous (fun r : ℝ => flatHeatEvolution (Real.toNNReal r) f) :=
  continuous_flatHeatEvolution_apply.comp
    (continuous_real_toNNReal.prodMk (continuous_const (y := f)))

/-- The generator identity integrated through zero delay, in the continuous-function norm. -/
theorem flatHeatEvolution_sub_eq_integral_laplacian
    (f g : C(Torus2, E)) (hf : ContDiff ℝ 2 (f ∘ torusProj))
    (hg : ∀ x, g x = ∑ j : Fin 2, torusPartial j (torusPartial j f) x)
    {d : ℝ} (hd : 0 ≤ d) :
    flatHeatEvolution (Real.toNNReal d) f - f =
      ∫ r in 0..d, flatHeatEvolution (Real.toNNReal r) g := by
  have hI : IntervalIntegrable (fun r : ℝ => flatHeatEvolution (Real.toNNReal r) g) volume 0 d :=
    (continuous_flatHeatReal_fixed g).intervalIntegrable _ _
  apply ContinuousMap.ext
  intro x
  have hDx (r : ℝ) (hr : r ∈ Ioo 0 d) :
      HasDerivAt (fun s => flatHeatEvolution (Real.toNNReal s) f x)
        (flatHeatEvolution (Real.toNNReal r) g x) r := by
    have hp : (0 : ℝ) < (Real.toNNReal r : ℝ) := by
      rw [Real.coe_toNNReal', max_eq_left hr.1.le]
      exact hr.1
    rw [flatHeatEvolution_apply_pos_kernel_sub hp, Real.coe_toNNReal', max_eq_left hr.1.le]
    simpa only [hg] using hasDerivAt_flatHeatEvolution_time_eq_integral_laplacian hr.1 f x hf
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd
    (((ContinuousMap.evalCLM (R := ℝ) (M := E) x).continuous.comp
      (continuous_flatHeatReal_fixed f)).continuousOn) hDx
    (((ContinuousMap.evalCLM (R := ℝ) (M := E) x).continuous.comp
      (continuous_flatHeatReal_fixed g)).intervalIntegrable _ _)
  have hEv := (ContinuousMap.evalCLM (R := ℝ) (M := E) x).intervalIntegral_comp_comm hI
  simp only [ContinuousMap.evalCLM_apply] at hEv
  simp only [Function.comp_apply, ContinuousMap.evalCLM_apply, Real.toNNReal_zero,
    flatHeatEvolution_zero, ContinuousLinearMap.id_apply] at hF
  rw [ContinuousMap.sub_apply, ← hEv, hF]

private theorem integral_laplacian_add_forcing {m b : ℝ} (hmb : m ≤ b)
    (D : C(Torus2, E)) (F : C(Icc m b, C(Torus2, E))) {s t : ℝ} :
    (∫ r in 0..(t - s), flatHeatEvolution (Real.toNNReal r) D) +
      (∫ r in s..t, flatHeatEvolution (Real.toNNReal (t - r)) (IccExtend hmb F r)) =
    ∫ r in s..t, flatHeatEvolution (Real.toNNReal (t - r)) (D + IccExtend hmb F r) := by
  have hD : IntervalIntegrable (fun r => flatHeatEvolution (Real.toNNReal (t - r)) D)
      volume s t := intervalIntegrable_flatHeatEvolution_delay continuousOn_const
  have hF : IntervalIntegrable
      (fun r => flatHeatEvolution (Real.toNNReal (t - r)) (IccExtend hmb F r)) volume s t :=
    intervalIntegrable_flatHeatEvolution_delay F.continuous.Icc_extend'.continuousOn
  calc
    _ = (∫ r in s..t, flatHeatEvolution (Real.toNNReal (t - r)) D) +
        (∫ r in s..t, flatHeatEvolution (Real.toNNReal (t - r)) (IccExtend hmb F r)) := by
      rw [intervalIntegral.integral_comp_sub_left
        (fun r => flatHeatEvolution (Real.toNNReal r) D), sub_self]
    _ = _ := by simp only [map_add, intervalIntegral.integral_add hD hF]

private theorem hasDerivAt_of_heatSlab_increments {m b : ℝ} (hmb : m ≤ b)
    (U D F : C(Icc m b, C(Torus2, E)))
    (hU : ∀ (s t : Icc m b), s ≤ t → U t - U s =
      ∫ r in (s : ℝ)..(t : ℝ), flatHeatEvolution (Real.toNNReal ((t : ℝ) - r))
        (D s + IccExtend hmb F r))
    {t : ℝ} (ht : t ∈ Ioo m b) :
    HasDerivAt (IccExtend hmb U)
      (D ⟨t, ht.1.le, ht.2.le⟩ + F ⟨t, ht.1.le, ht.2.le⟩) t := by
  let t₀ : Icc m b := ⟨t, ht.1.le, ht.2.le⟩
  let A := D t₀ + F t₀
  let G (p : ℝ × ℝ × ℝ) :=
    flatHeatEvolution (Real.toNNReal (p.2.1 - p.2.2))
      (IccExtend hmb D p.1 + IccExtend hmb F p.2.2)
  have hG : Continuous G :=
    continuous_flatHeatEvolution_apply.comp
      ((continuous_real_toNNReal.comp
        ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd))).prodMk
        ((D.continuous.Icc_extend'.comp continuous_fst).add
          (F.continuous.Icc_extend'.comp (continuous_snd.comp continuous_snd))))
  have hA : G (t, t, t) = A := by
    dsimp only [G]
    rw [sub_self, Real.toNNReal_zero, flatHeatEvolution_zero, ContinuousLinearMap.id_apply,
      IccExtend_of_mem hmb _ t₀.property, IccExtend_of_mem hmb _ t₀.property]
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hGC : ContinuousAt G (t, t, t) := hG.continuousAt
  obtain ⟨δ, hδ, hNear⟩ := Metric.continuousAt_iff.mp hGC ε hε
  have hSmall (s q : Icc m b) (hsq : s ≤ q)
      (hs : dist (s : ℝ) t < δ) (hq : dist (q : ℝ) t < δ) :
      ‖U q - U s - ((q : ℝ) - (s : ℝ)) • A‖ ≤ ε * ((q : ℝ) - (s : ℝ)) := by
    have hsq' : (s : ℝ) ≤ (q : ℝ) := hsq
    let K (r : ℝ) := flatHeatEvolution (Real.toNNReal ((q : ℝ) - r))
      (D s + IccExtend hmb F r)
    have hK : IntervalIntegrable K volume s q :=
      intervalIntegrable_flatHeatEvolution_delay
        (continuous_const.add F.continuous.Icc_extend').continuousOn
    have hDom (r : ℝ) (hr : r ∈ uIoc (s : ℝ) (q : ℝ)) : ‖K r - A‖ ≤ ε := by
      rw [uIoc_of_le hsq'] at hr
      have hlo := (abs_lt.mp (by simpa only [Real.dist_eq] using hs)).1
      have hhi := (abs_lt.mp (by simpa only [Real.dist_eq] using hq)).2
      have hrδ : dist r t < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨hlo.trans_le (sub_le_sub_right hr.1.le t),
          (sub_le_sub_right hr.2 t).trans_lt hhi⟩
      have hp : dist ((s : ℝ), (q : ℝ), r) (t, t, t) < δ := by
        simp only [Prod.dist_eq, max_lt_iff]
        exact ⟨hs, hq, hrδ⟩
      have hLocal := (hNear hp).le
      rw [dist_eq_norm, hA] at hLocal
      change ‖G ((s : ℝ), (q : ℝ), r) - A‖ ≤ ε at hLocal
      dsimp only [G] at hLocal
      rwa [IccExtend_of_mem hmb _ s.property] at hLocal
    calc
      ‖U q - U s - ((q : ℝ) - (s : ℝ)) • A‖ =
          ‖∫ r in (s : ℝ)..(q : ℝ), K r - A‖ := by
        rw [hU s q hsq, intervalIntegral.integral_sub hK intervalIntegrable_const,
          intervalIntegral.integral_const]
      _ ≤ _ := by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hsq')] using
          intervalIntegral.norm_integral_le_of_norm_le_const hDom
  filter_upwards [Ioo_mem_nhds ht.1 ht.2, Metric.ball_mem_nhds t hδ] with r hr hdist
  let r₀ : Icc m b := ⟨r, hr.1.le, hr.2.le⟩
  have hrδ : dist r t < δ := hdist
  have htδ : dist t t < δ := by simpa only [dist_self] using hδ
  rw [IccExtend_of_mem hmb _ r₀.property, IccExtend_of_mem hmb _ t₀.property,
    Real.norm_eq_abs]
  change ‖U r₀ - U t₀ - (r - t) • A‖ ≤ ε * |r - t|
  rcases le_total t r with htr | hrt
  · rw [abs_of_nonneg (sub_nonneg.mpr htr)]
    exact hSmall t₀ r₀ htr htδ hrδ
  · have hNeg : U r₀ - U t₀ - (r - t) • A =
        -(U t₀ - U r₀ - (t - r) • A) := by
      rw [show r - t = -(t - r) by ring, neg_smul]
      abel
    rw [hNeg, norm_neg, abs_sub_comm r t, abs_of_nonneg (sub_nonneg.mpr hrt)]
    exact hSmall r₀ t₀ hrt hrδ htδ

/-- The inhomogeneous flat heat formula has a norm derivative where the solution
has a continuous spatial Laplacian and the forcing is continuous. -/
private theorem hasDerivAt_of_heatSlab_forcing {m b : ℝ} (hmb : m ≤ b)
    (U D F : C(Icc m b, C(Torus2, E)))
    (hC : ∀ s, ContDiff ℝ 2 (U s ∘ torusProj))
    (hD : ∀ s x, D s x = ∑ j : Fin 2, torusPartial j (torusPartial j (U s)) x)
    (hU : ∀ (s t : Icc m b), s ≤ t →
      U t = flatHeatEvolution (Real.toNNReal ((t : ℝ) - s)) (U s) +
        ∫ r in (s : ℝ)..(t : ℝ), flatHeatEvolution (Real.toNNReal ((t : ℝ) - r))
          (IccExtend hmb F r))
    {t : ℝ} (ht : t ∈ Ioo m b) :
    HasDerivAt (IccExtend hmb U)
      (D ⟨t, ht.1.le, ht.2.le⟩ + F ⟨t, ht.1.le, ht.2.le⟩) t := by
  apply hasDerivAt_of_heatSlab_increments hmb U D F _ ht
  intro s q hsq
  have hsq' : (s : ℝ) ≤ (q : ℝ) := hsq
  rw [hU s q hsq, add_sub_right_comm,
    flatHeatEvolution_sub_eq_integral_laplacian (U s) (D s) (hC s) (hD s)
      (sub_nonneg.mpr hsq'), integral_laplacian_add_forcing hmb (D s) F]

end Time

section Laplacian

private noncomputable def classicalPostcompose {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) : C(Torus2, V) →L[ℝ] C(Torus2, W) :=
  ContinuousLinearMap.compLeftContinuous ℝ Torus2 L

private noncomputable def jetGradientComponent (j : Fin 2) : TorusFirstJet E →L[ℝ] E :=
  (ContinuousLinearMap.apply ℝ E (Pi.single j 1)).comp
    (ContinuousLinearMap.snd ℝ E (Direction →L[ℝ] E))

private noncomputable def jetLaplacianTrace : (Direction →L[ℝ] TorusFirstJet E) →L[ℝ] E :=
  ∑ j : Fin 2, (jetGradientComponent j).comp
    (ContinuousLinearMap.apply ℝ (TorusFirstJet E) (Pi.single j 1))

private noncomputable def jetLaplacianCLM :
    torusC1Submodule (TorusFirstJet E) →L[ℝ] C(Torus2, E) :=
  (classicalPostcompose (V := Direction →L[ℝ] TorusFirstJet E) jetLaplacianTrace).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (torusC1Submodule (TorusFirstJet E)).subtypeL)

private theorem jetLaplacianCLM_apply (w : torusC1Submodule (TorusFirstJet E)) (x : Torus2) :
    jetLaplacianCLM w x =
      ∑ j : Fin 2, jetGradientComponent j (w.1.2 x (Pi.single j 1)) := by
  change jetLaplacianTrace (w.1.2 x) = _
  simp only [jetLaplacianTrace, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]

private theorem jetLaplacianCLM_eq (v : torusC1Submodule E)
    (w : torusC1Submodule (TorusFirstJet E)) (h : torusC1ValueCLM w = torusC1JetCLM v)
    (x : Torus2) :
    jetLaplacianCLM w x = ∑ j : Fin 2, torusPartial j (torusPartial j v.1.1) x := by
  have hw : w.1.1 = torusC1JetCLM v := (torusC1ValueCLM_apply w).symm.trans h
  obtain ⟨z, rfl⟩ := torusProj_surjective x
  rw [jetLaplacianCLM_apply]
  apply Finset.sum_congr rfl
  intro j _
  let P := jetGradientComponent (E := E) j
  have hF (y : Direction) : P (w.1.1 (torusProj y)) = torusPartial j v.1.1 (torusProj y) := by
    rw [hw, torusC1JetCLM_apply, torusPartial_eq_torusC1Submodule_snd]
    rfl
  have hD : HasFDerivAt (torusPartial j v.1.1 ∘ torusProj)
      (P.comp (w.1.2 (torusProj z))) z :=
    (P.hasFDerivAt.comp z (w.2 z)).congr_of_eventuallyEq
      (.of_forall fun y => (hF y).symm)
  rw [torusPartial_torusProj hD.differentiableAt, hD.fderiv, ContinuousLinearMap.comp_apply]

private theorem contDiff_two_of_jet_value (v : torusC1Submodule E)
    (w : torusC1Submodule (TorusFirstJet E)) (h : torusC1ValueCLM w = torusC1JetCLM v) :
    ContDiff ℝ 2 (v.1.1 ∘ torusProj) := by
  apply contDiff_two_of_torusC1JetCLM
  rw [← h, torusC1ValueCLM_apply]
  exact contDiff_torusC1Value w

end Laplacian

section Classical

variable [CompleteSpace E]

/-- The classical time derivative in the supremum norm on a positive-time tail.
Its expression has a continuous extension to the right endpoint. The ambient
time derivative is asserted at interior times of the tail. -/
theorem exists_heatSlab_timeDerivative_on_tail {a m b : ℝ}
    (hab : a < b) (ham : a < m) (hmb : m ≤ b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : ∀ t, u t = weightedHeatSlabRhs hab.le
      (fun j => torusC1SlabCoefficientValue
        (torusC1SlabOfContDiffOn hab ((hB j).of_le (by norm_num))))
      (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab (hc.of_le (by norm_num))))
      0 f u t) :
    ∃ P : C(Icc m b, C(Torus2, E)),
      (∀ (t : Icc m b) (x : Torus2),
        let U := restrictHeatSlabTail ham.le u t
        P t x = (∑ j, torusPartial j (torusPartial j U) x) +
          ((∑ j, B j t x (torusPartial j U x)) +
            (c t x + ∑ j, torusPartial j (B j t) x) (U x))) ∧
      ∀ (t : ℝ) (ht : t ∈ Ioo m b),
        HasDerivAt (IccExtend hab.le u) (P ⟨t, ht.1.le, ht.2.le⟩) t := by
  let n : ℝ := (a + m) / 2
  have han : a < n := by dsimp only [n]; linarith only [ham]
  have hnm : n < m := by dsimp only [n]; linarith only [ham]
  obtain ⟨v, hv, w, hw⟩ := exists_torusC1Jet_positive_on_tail
    hab han (hnm.trans_le hmb) B c hB hc f u hu
  let V := restrictHeatSlabTail hnm.le v
  let U := restrictHeatSlabTail ham.le u
  let i (t : Icc m b) : Ioc n b := ⟨t, hnm.trans_le t.property.1, t.property.2⟩
  let W : C(Icc m b, torusC1Submodule (TorusFirstJet E)) :=
    ⟨fun t => w (i t), w.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  let D : C(Icc m b, C(Torus2, E)) :=
    ⟨fun t => jetLaplacianCLM (W t), (jetLaplacianCLM (E := E)).continuous.comp W.continuous⟩
  let B₀ (j : Fin 2) := torusC1SlabOfContDiffOn hab ((hB j).of_le (by norm_num))
  let c₀ := torusC1SlabOfContDiffOn hab (hc.of_le (by norm_num))
  let F := heatSlabForcing (fun j => restrictHeatSlabTail ham.le (B₀ j))
    (restrictHeatSlabTail ham.le c₀) V
  have hV (t : Icc m b) : torusC1SlabValue V t = U t := by
    have h := hv (⟨t, hnm.le.trans t.property.1, t.property.2⟩ : Icc n b)
    simpa only [torusC1SlabValue_apply, restrictHeatSlabTail_apply, V, U] using h
  have hValue (t : Icc m b) : (V t).1.1 = U t := by
    rw [← torusC1SlabValue_apply]
    exact hV t
  have hW (t : Icc m b) : torusC1ValueCLM (W t) = torusC1JetCLM (V t) := by
    have h := hw (i t)
    rw [torusC1JetSlab_apply] at h
    exact h
  have hCD (t : Icc m b) : ContDiff ℝ 2 (U t ∘ torusProj) := by
    rw [← hValue]
    exact contDiff_two_of_jet_value (V t) (W t) (hW t)
  have hD (t : Icc m b) (x : Torus2) :
      D t x = ∑ j, torusPartial j (torusPartial j (U t)) x := by
    rw [← hValue]
    exact jetLaplacianCLM_eq (V t) (W t) (hW t) x
  have hU (s t : Icc m b) (hst : s ≤ t) :
      U t = flatHeatEvolution (Real.toNNReal ((t : ℝ) - s)) (U s) +
        ∫ r in (s : ℝ)..(t : ℝ), flatHeatEvolution (Real.toNNReal ((t : ℝ) - r))
          (IccExtend hmb F r) := by
    simpa only [hV] using flatHeatEvolution_forcing_on_tail hab.le ham.le hmb
      B₀ c₀ f u hu V hV s t hst
  have hBc (j : Fin 2) (t : Icc m b) :
      (((restrictHeatSlabTail ham.le (B₀ j)) t).1.1 : Torus2 → E →L[ℝ] E) = B j t := by
    funext x
    simp only [restrictHeatSlabTail_apply, B₀, torusC1SlabOfContDiffOn_apply]
  have hcc (t : Icc m b) :
      (((restrictHeatSlabTail ham.le c₀) t).1.1 : Torus2 → E →L[ℝ] E) = c t := by
    funext x
    simp only [restrictHeatSlabTail_apply, c₀, torusC1SlabOfContDiffOn_apply]
  refine ⟨D + F, fun t x => ?_, fun t ht => ?_⟩
  · change D t x + F t x = _
    dsimp only [F]
    simp only [hD, heatSlabForcing_apply, hBc, hcc, hValue, U]
  · have hT := hasDerivAt_of_heatSlab_forcing hmb U D F hCD hD hU ht
    apply hT.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    have hr₀ : r ∈ Icc a b := ⟨ham.le.trans hr.1.le, hr.2.le⟩
    have hr₁ : r ∈ Icc m b := ⟨hr.1.le, hr.2.le⟩
    rw [IccExtend_of_mem hab.le _ hr₀, IccExtend_of_mem hmb _ hr₁]
    exact (restrictHeatSlabTail_apply ham.le u ⟨r, hr₁⟩).symm

/-- The classical norm time derivative at any interior time of the original slab. -/
theorem exists_hasDerivAt_heatSlabMild {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : ∀ t, u t = weightedHeatSlabRhs hab.le
      (fun j => torusC1SlabCoefficientValue
        (torusC1SlabOfContDiffOn hab ((hB j).of_le (by norm_num))))
      (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab (hc.of_le (by norm_num))))
      0 f u t)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    ∃ P : C(Torus2, E), HasDerivAt (IccExtend hab.le u) P t ∧
      ∀ x : Torus2,
        let U := u ⟨t, ht.1.le, ht.2.le⟩
        P x = (∑ j, torusPartial j (torusPartial j U) x) +
          ((∑ j, B j t x (torusPartial j U x)) +
            (c t x + ∑ j, torusPartial j (B j t) x) (U x)) := by
  let m : ℝ := (a + t) / 2
  have ham : a < m := by dsimp only [m]; linarith only [ht.1]
  have hmt : m < t := by dsimp only [m]; linarith only [ht.1]
  obtain ⟨P, hP, hPD⟩ := exists_heatSlab_timeDerivative_on_tail
    hab ham (hmt.le.trans ht.2.le) B c hB hc f u hu
  let t₀ : Icc m b := ⟨t, hmt.le, ht.2.le⟩
  refine ⟨P t₀, hPD t ⟨hmt, ht.2⟩, fun x => ?_⟩
  simpa only [restrictHeatSlabTail_apply, t₀] using hP t₀ x

end Classical

end YangMillsGlobal

end
