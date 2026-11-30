/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelContinuousModification
public import YangMillsGlobal.Stochastic.CylindricalKernelMovingTerminalTorus

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Continuous scalar versions on the lollipop parameter rectangle and torus -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

/-- A continuous scalar version of a pullback process is constant on every
fibre on one event of full measure, and descends to the quotient there. -/
theorem exists_continuous_scalar_descend_of_unitBox_quotient
    {d : ℕ} {B Ω : Type*} [TopologicalSpace B] [TopologicalSpace.MetrizableSpace B]
    [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace Ω] {P : Measure Ω}
    {π : (Fin d → unitInterval) → B} (hπ : Topology.IsQuotientMap π)
    {X : B → Ω → ℝ} {V : (Fin d → unitInterval) × Ω → ℝ} (hV : Measurable V)
    (hcont : ∀ ω, Continuous fun θ => V (θ, ω))
    (hversion : ∀ θ, (fun ω => V (θ, ω)) =ᵐ[P] X (π θ)) :
    ∃ U : B × Ω → ℝ, Measurable U ∧
      (∀ ω, Continuous fun p => U (p, ω)) ∧
      (∀ p, (fun ω => U (p, ω)) =ᵐ[P] X p) ∧
      (∀ᵐ ω ∂P, ∀ θ, U (π θ, ω) = V (θ, ω)) := by
  classical
  let R : Set ((Fin d → unitInterval) × (Fin d → unitInterval)) :=
    {z | π z.1 = π z.2}
  have hRel : ∀ᵐ ω ∂P, ∀ (_ : Unit) (z : R), V (z.1.1, ω) = V (z.1.2, ω) :=
    ae_forall_eq_of_continuous_of_forall_ae_eq (P := P)
      (fun _ (z : R) ω => V (z.1.1, ω)) (fun _ (z : R) ω => V (z.1.2, ω))
      (fun _ ω => (hcont ω).comp (continuous_fst.comp continuous_subtype_val))
      (fun _ ω => (hcont ω).comp (continuous_snd.comp continuous_subtype_val))
      (fun _ z => by
        have hz : π z.1.1 = π z.1.2 := z.2
        have h := hversion z.1.2
        rw [← hz] at h
        exact (hversion z.1.1).trans h.symm)
  have hFibre : ∀ᵐ ω ∂P, ∀ θ θ', π θ = π θ' → V (θ, ω) = V (θ', ω) :=
    hRel.mono fun ω hω θ θ' hθ => hω () ⟨(θ, θ'), hθ⟩
  obtain ⟨N, hSN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hFibre)
  have hgood (ω : Ω) (hω : ω ∉ N) :
      ∀ θ θ', π θ = π θ' → V (θ, ω) = V (θ', ω) := by
    by_contra h
    exact hω (hSN h)
  let s := Function.surjInv hπ.surjective
  have hs : ∀ p, π (s p) = p := Function.surjInv_eq hπ.surjective
  let U : B → Ω → ℝ := fun p ω => if ω ∈ N then 0 else V (s p, ω)
  have hUcont : ∀ ω, Continuous fun p => U p ω := by
    intro ω
    by_cases hω : ω ∈ N
    · simp only [U, ite_eq_left hω]
      exact continuous_const
    · simp only [U, ite_eq_right hω]
      rw [hπ.continuous_iff]
      have h : ((fun p => V (s p, ω)) ∘ π) = fun θ => V (θ, ω) :=
        funext fun θ => hgood ω hω _ _ (hs _)
      rw [h]
      exact hcont ω
  have hUmeas (p : B) : Measurable (U p) :=
    Measurable.ite hNm measurable_const (hV.comp (measurable_const.prodMk measurable_id))
  have hNae : ∀ᵐ ω ∂P, ω ∉ N := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hN0
  refine ⟨Function.uncurry U, measurable_uncurry_of_continuous_of_measurable hUcont hUmeas,
    hUcont, fun p => ?_, ?_⟩
  · filter_upwards [hversion (s p), hNae] with ω hω hωN
    simpa only [Function.uncurry_apply_pair, U, ite_eq_right hωN, hs] using hω
  · filter_upwards [hNae] with ω hω θ
    simp only [Function.uncurry_apply_pair, U, ite_eq_right hω]
    exact hgood ω hω _ _ (hs _)

/-- The first coordinate parametrizes the lag. The other three coordinates
use the time and closed spatial period cell of the moving-terminal slab. -/
@[expose] noncomputable def boxHeatRectanglePoint {R T : ℝ}
    (hR : 0 ≤ R) (hT : 0 ≤ T) (θ : Fin 4 → unitInterval) :
    ↥(Icc R (2 * R) ×ˢ Icc (0 : ℝ) T) × Torus2 :=
  let p := boxSlabPoint hT (Fin.tail θ)
  (⟨(R + (θ 0 : ℝ) * R, p.1), ⟨⟨
    by linarith [mul_nonneg (θ 0).2.1 hR],
    by linarith [mul_le_of_le_one_left hR (θ 0).2.2]⟩, p.1.2⟩⟩, p.2)

theorem continuous_boxHeatRectanglePoint {R T : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T) :
    Continuous (boxHeatRectanglePoint hR hT) := by
  let p := boxSlabPoint hT ∘ (fun θ : Fin 4 → unitInterval => Fin.tail θ)
  have hp : Continuous p :=
    (continuous_boxSlabPoint hT).comp (continuous_pi fun j => continuous_apply j.succ)
  have hlag : Continuous (fun θ : Fin 4 → unitInterval => R + (θ 0 : ℝ) * R) :=
    continuous_const.add ((continuous_subtype_val.comp (continuous_apply 0)).mul continuous_const)
  exact (Continuous.subtype_mk (hlag.prodMk (continuous_subtype_val.comp hp.fst)) _).prodMk hp.snd

theorem surjective_boxHeatRectanglePoint {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T) :
    Function.Surjective (boxHeatRectanglePoint hR.le hT) := by
  intro p
  let q : Icc (0 : ℝ) T × Torus2 := (⟨p.1.1.2, p.1.2.2⟩, p.2)
  obtain ⟨θ, hθ⟩ := surjective_boxSlabPoint hT q
  let u : unitInterval := ⟨(p.1.1.1 - R) / R,
    div_nonneg (sub_nonneg.2 p.1.2.1.1) hR.le,
    (div_le_one₀ hR).2 (by linarith [p.1.2.1.2])⟩
  let v : Fin 4 → unitInterval := Fin.cons u θ
  have hv0 : v 0 = u := Fin.cons_zero (α := fun _ : Fin 4 => unitInterval) u θ
  have hv : Fin.tail v = θ := Fin.tail_cons (α := fun _ : Fin 4 => unitInterval) u θ
  refine ⟨v, Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_⟩
  · change R + (v 0 : ℝ) * R = p.1.1.1
    rw [hv0]
    change R + (p.1.1.1 - R) / R * R = p.1.1.1
    rw [div_mul_cancel₀ _ hR.ne']
    ring
  · change ((boxSlabPoint hT (Fin.tail v)).1 : ℝ) = p.1.1.2
    exact congrArg (fun a : Icc (0 : ℝ) T × Torus2 => (a.1 : ℝ))
      ((congrArg (boxSlabPoint hT) hv).trans hθ)
  · change (boxSlabPoint hT (Fin.tail v)).2 = p.2
    exact congrArg Prod.snd ((congrArg (boxSlabPoint hT) hv).trans hθ)

theorem isQuotientMap_boxHeatRectanglePoint {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T) :
    Topology.IsQuotientMap (boxHeatRectanglePoint hR.le hT) :=
  (continuous_boxHeatRectanglePoint hR.le hT).isClosedMap.isQuotientMap
    (continuous_boxHeatRectanglePoint hR.le hT) (surjective_boxHeatRectanglePoint hR hT)

/-- Box moment bounds on the actual scalar evaluations give a jointly
measurable continuous version on the lag/time rectangle and the torus. -/
theorem exists_continuous_scalar_modification_heatRectangle_torus
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    {X : (↥(Icc R (2 * R) ×ˢ Icc (0 : ℝ) T) × Torus2) → Ω → ℝ}
    {p q : ℝ} {M : NNReal}
    (hX : IsKolmogorovProcess (fun θ => X (boxHeatRectanglePoint hR.le hT θ)) P p q M)
    (hq : 8 < q) :
    ∃ U : (↥(Icc R (2 * R) ×ˢ Icc (0 : ℝ) T) × Torus2) × Ω → ℝ,
      Measurable U ∧ (∀ ω, Continuous fun z => U (z, ω)) ∧
      ∀ z, (fun ω => U (z, ω)) =ᵐ[P] X z := by
  have hq' : 2 * (4 : ℝ) < q := by simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using hq
  obtain ⟨V, hV, hc, hEq⟩ := exists_continuous_modification_unitBox hX hq'
  obtain ⟨U, hU, hUc, hUeq, _⟩ := exists_continuous_scalar_descend_of_unitBox_quotient
    (isQuotientMap_boxHeatRectanglePoint hR hT) hV hc hEq
  exact ⟨U, hU, hUc, hUeq⟩

/-- Scalar Hölder bounds in `Lᵖ(P)` give a continuous version on the actual
lag/time rectangle and torus. The Kolmogorov exponent `γ * p` must exceed
eight for the four-dimensional box used in the modification proof. -/
theorem exists_continuous_scalar_modification_heatRectangle_torus_of_eLpNorm_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    {X : (↥(Icc R (2 * R) ×ˢ Icc (0 : ℝ) T) × Torus2) → Ω → ℝ}
    (hMeas : ∀ z, Measurable (X z)) {p γ C : ℝ} (hp : 0 < p) (hγ : 0 < γ)
    (hC : 0 ≤ C) (hMoment : 8 < γ * p)
    (hInc : ∀ x y : Fin 4 → unitInterval,
      eLpNorm (X (boxHeatRectanglePoint hR.le hT x) -
        X (boxHeatRectanglePoint hR.le hT y)) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (C * dist x y ^ γ)) :
    ∃ U : (↥(Icc R (2 * R) ×ˢ Icc (0 : ℝ) T) × Torus2) × Ω → ℝ,
      Measurable U ∧ (∀ ω, Continuous fun z => U (z, ω)) ∧
      ∀ z, (fun ω => U (z, ω)) =ᵐ[P] X z := by
  let π := boxHeatRectanglePoint hR.le hT
  let K : ℝ≥0 := (ENNReal.ofReal C ^ p).toNNReal
  have hK : ENNReal.ofReal C ^ p ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top).ne
  have hX : IsKolmogorovProcess (fun θ => X (π θ)) P p (γ * p) K := by
    refine IsKolmogorovProcess.mk_of_secondCountableTopology
      (fun x => hMeas (π x)) (fun x y => ?_) hp (mul_pos hγ hp)
    let D := X (π x) - X (π y)
    have hD : AEStronglyMeasurable D P :=
      ((hMeas (π x)).sub (hMeas (π y))).stronglyMeasurable.aestronglyMeasurable
    have h := hInc x y
    change eLpNorm D (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * dist x y ^ γ) at h
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.2 hp)
      ENNReal.ofReal_ne_top hD, ENNReal.toReal_ofReal hp.le, one_div] at h
    have hInt : (∫⁻ ω, ‖D ω‖ₑ ^ p ∂P) ≤ ENNReal.ofReal (C * dist x y ^ γ) ^ p := by
      simpa only [ENNReal.rpow_inv_rpow hp.ne'] using ENNReal.rpow_le_rpow h hp.le
    simp only [edist_eq_enorm_sub]
    change (∫⁻ ω, ‖D ω‖ₑ ^ p ∂P) ≤ (K : ℝ≥0∞) * edist x y ^ (γ * p)
    refine hInt.trans_eq ?_
    rw [ENNReal.ofReal_mul hC, ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hγ.le, ← edist_dist,
      ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul]
    change ENNReal.ofReal C ^ p * edist x y ^ (γ * p) = (K : ℝ≥0∞) * _
    dsimp only [K]
    rw [ENNReal.coe_toNNReal hK]
  exact exists_continuous_scalar_modification_heatRectangle_torus hR hT hX hMoment

end YangMillsGlobal

end
