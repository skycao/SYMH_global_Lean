/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.PositiveTimeClassical
public import YangMillsGlobal.Heat.FormalAdjoint
import YangMillsGlobal.Heat.PositiveTimeEvolution
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Forward and backward duality for the positive-time mild evolution

The forward divergence-form coefficient `c` gives ordinary potential
`c + ∑ j, ∂ⱼ Bⱼ`. After time reflection, the adjoint's ordinary potential
is `c^*`, so its divergence-form potential is `(c + ∑ j, ∂ⱼ Bⱼ)^*`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff BigOperators Topology

namespace YangMillsGlobal

private abbrev Direction := Fin 2 → ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The spatial pairing with respect to the same torus volume as the heat kernel. -/
@[expose] noncomputable def torusInnerPairing (u v : C(Torus2, E)) : ℝ :=
  ∫ x : Torus2, inner ℝ (u x) (v x)

private theorem integrable_torusInner (u v : C(Torus2, E)) :
    Integrable (fun x : Torus2 => inner ℝ (u x) (v x)) volume :=
  (u.continuous.inner v.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private noncomputable def torusInnerPairingCLM : C(Torus2, E) →L[ℝ] C(Torus2, E) →L[ℝ] ℝ := by
  let L : C(Torus2, E) →ₗ[ℝ] C(Torus2, E) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ torusInnerPairing
      (by
        intro u v w
        simp only [torusInnerPairing, ContinuousMap.add_apply, inner_add_left]
        exact integral_add (integrable_torusInner u w) (integrable_torusInner v w))
      (by
        intro r u v
        simp only [torusInnerPairing, ContinuousMap.smul_apply, real_inner_smul_left,
          integral_const_mul, smul_eq_mul])
      (by
        intro u v w
        simp only [torusInnerPairing, ContinuousMap.add_apply, inner_add_right]
        exact integral_add (integrable_torusInner u v) (integrable_torusInner u w))
      (by
        intro r u v
        simp only [torusInnerPairing, ContinuousMap.smul_apply, real_inner_smul_right,
          integral_const_mul, smul_eq_mul])
  refine LinearMap.mkContinuous₂ L (volume.real (univ : Set Torus2)) (fun u v => ?_)
  have h (x : Torus2) : ‖inner ℝ (u x) (v x)‖ ≤ ‖u‖ * ‖v‖ := by
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (u x) (v x)).trans
      (mul_le_mul (u.norm_coe_le_norm x) (v.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall h)).trans_eq (by ring)

private theorem torusInnerPairingCLM_apply (u v : C(Torus2, E)) :
    torusInnerPairingCLM u v = torusInnerPairing u v := rfl

private theorem hasDerivAt_apply_bilinear {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W →L[ℝ] ℝ) {u : ℝ → V} {v : ℝ → W}
    {u' : V} {v' : W} {t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun r => L (u r) (v r)) (L u' (v t) + L (u t) v') t := by
  have hL : HasFDerivAt L L (u t) := L.hasFDerivAt
  exact (hL.comp_hasDerivAt t hu).clm_apply hv

private theorem hasDerivAt_torusInnerPairing {u v : ℝ → C(Torus2, E)}
    {u' v' : C(Torus2, E)} {t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun r => torusInnerPairing (u r) (v r))
      (torusInnerPairing u' (v t) + torusInnerPairing (u t) v') t := by
  simpa only [torusInnerPairingCLM_apply] using
    hasDerivAt_apply_bilinear (torusInnerPairingCLM (E := E)) hu hv

private theorem continuous_torusInnerPairing {u v : ℝ → C(Torus2, E)}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t => torusInnerPairing (u t) (v t)) := by
  simpa only [torusInnerPairingCLM_apply, Function.comp_def] using
    ((torusInnerPairingCLM (E := E)).continuous.comp hu).clm_apply hv

/-- The reversed time in the reflected closed slab. -/
@[expose] def reflectedHeatSlabTime {a b : ℝ} (t : Icc a b) : Icc (-b) (-a) :=
  ⟨-(t : ℝ), neg_le_neg t.property.2, neg_le_neg t.property.1⟩

section Coefficients

variable [FiniteDimensional ℝ E]

private noncomputable def realAdjointCLM : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
  ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap

private theorem realAdjointCLM_apply (A : E →L[ℝ] E) :
    realAdjointCLM A = ContinuousLinearMap.adjoint A := rfl

/-- The drift in the divergence form of the time-reversed adjoint equation. -/
@[expose] noncomputable def reversedAdjointDrift
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (j : Fin 2) (t : ℝ) (x : Torus2) :
    E →L[ℝ] E :=
  -ContinuousLinearMap.adjoint (B j (-t) x)

/-- The divergence-corrected zeroth-order coefficient of the time-reversed adjoint. -/
@[expose] noncomputable def reversedAdjointPotential
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (t : ℝ) (x : Torus2) : E →L[ℝ] E :=
  ContinuousLinearMap.adjoint (c (-t) x + ∑ j, torusPartial j (B j (-t)) x)

theorem contDiffOn_reversedAdjointDrift {a b : ℝ} {k : ℕ∞ω}
    {B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E}
    (hB : ∀ j, ContDiffOn ℝ k (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ k (fun p : ℝ × (Fin 2 → ℝ) => reversedAdjointDrift B j p.1 (torusProj p.2))
      (Icc (-b) (-a) ×ˢ univ) := by
  simpa only [reversedAdjointDrift] using (contDiffOn_adjoint_reverse (hB j)).neg

omit [FiniteDimensional ℝ E] in
private theorem contDiffOn_divergence_potential {a b : ℝ} (hab : a < b)
    {B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E} {c : ℝ → Torus2 → E →L[ℝ] E} {k : ℕ∞ω}
    (hB : ∀ j, ContDiffOn ℝ (k + 1) (fun p : ℝ × Direction => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ k (fun p : ℝ × Direction => c p.1 (torusProj p.2)) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ k (fun p : ℝ × Direction => c p.1 (torusProj p.2) +
      ∑ j, torusPartial j (B j p.1) (torusProj p.2)) (Icc a b ×ˢ univ) := by
  have hD (j : Fin 2) := contDiffOn_torusPartial_lift hab (hB j) j
  simpa only [Fin.sum_univ_two] using hc.add ((hD 0).add (hD 1))

theorem contDiffOn_reversedAdjointPotential {a b : ℝ} (hab : a < b)
    {B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E} {c : ℝ → Torus2 → E →L[ℝ] E} {k : ℕ∞ω}
    (hB : ∀ j, ContDiffOn ℝ (k + 1) (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ k (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ k (fun p : ℝ × (Fin 2 → ℝ) => reversedAdjointPotential B c p.1 (torusProj p.2))
      (Icc (-b) (-a) ×ˢ univ) :=
  contDiffOn_adjoint_reverse (B := fun t x => c t x + ∑ j, torusPartial j (B j t) x)
    (contDiffOn_divergence_potential hab hB hc)

private theorem torusPartial_reversedAdjointDrift {B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E}
    {t : ℝ} (j : Fin 2) (h : ContDiff ℝ 1 (B j t ∘ torusProj)) (x : Torus2) :
    torusPartial j (reversedAdjointDrift B j (-t)) x =
      -ContinuousLinearMap.adjoint (torusPartial j (B j t) x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hB := h.differentiable (by simp) y
  let A := -(realAdjointCLM (E := E))
  have hA : HasFDerivAt (reversedAdjointDrift B j (-t) ∘ torusProj)
      (A.comp (fderiv ℝ (B j t ∘ torusProj) y)) y := by
    have h' := A.hasFDerivAt.comp y hB.hasFDerivAt
    simpa only [reversedAdjointDrift, neg_neg, Function.comp_def, A,
      neg_apply, realAdjointCLM_apply]
      using h'
  rw [torusPartial_torusProj hA.differentiableAt, hA.fderiv, torusPartial_torusProj hB,
    ContinuousLinearMap.comp_apply, show A = -realAdjointCLM from rfl,
    neg_apply, realAdjointCLM_apply]

/-- Undoing the divergence correction leaves the ordinary adjoint potential \(c^*\). -/
theorem reversedAdjointPotential_add_divergence {B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E}
    (c : ℝ → Torus2 → E →L[ℝ] E) {t : ℝ}
    (hB : ∀ j, ContDiff ℝ 1 (B j t ∘ torusProj)) (x : Torus2) :
    reversedAdjointPotential B c (-t) x + ∑ j, torusPartial j (reversedAdjointDrift B j (-t)) x =
      ContinuousLinearMap.adjoint (c t x) := by
  simp only [reversedAdjointPotential, neg_neg, torusPartial_reversedAdjointDrift _ (hB _) _]
  rw [map_add, map_sum, Finset.sum_neg_distrib]
  abel

end Coefficients

section Duality

variable [FiniteDimensional ℝ E]

/-- The rate-zero mild equation for coefficients given through their torus lifts. -/
@[expose] def IsLiftedHeatSlabMild {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E))) : Prop :=
  ∀ t, u t = weightedHeatSlabRhs hab.le
    (fun j => torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab (hB j)))
    (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab hc)) 0 f u t

private theorem innerPairing_adjoint_at {t : ℝ}
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiff ℝ 1 (B j t ∘ torusProj)) (hc : Continuous (c t))
    (u v P Q : C(Torus2, E))
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (hv : ContDiff ℝ 2 (v ∘ torusProj))
    (hP : ∀ x, P x = (∑ j, torusPartial j (torusPartial j u) x) +
      ((∑ j, B j t x (torusPartial j u x)) + (c t x + ∑ j, torusPartial j (B j t) x) (u x)))
    (hQ : ∀ x, Q x = (∑ j, torusPartial j (torusPartial j v) x) +
      ((∑ j, reversedAdjointDrift B j (-t) x (torusPartial j v x)) +
        (reversedAdjointPotential B c (-t) x +
          ∑ j, torusPartial j (reversedAdjointDrift B j (-t)) x) (v x))) :
    torusInnerPairing P v = torusInnerPairing u Q := by
  let C (x : Torus2) := c t x + ∑ j, torusPartial j (B j t) x
  have hC : Continuous C :=
    hc.add (continuous_finsetSum _ (fun j _ => continuous_torusPartial (hB j) j))
  unfold torusInnerPairing
  calc
    _ = ∫ x, inner ℝ ((∑ j, (torusPartial j (torusPartial j u) x +
          B j t x (torusPartial j u x))) + C x (u x)) (v x) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hP, Finset.sum_add_distrib, add_assoc]
    _ = ∫ x, inner ℝ (u x) ((∑ j, (torusPartial j (torusPartial j v) x -
        (ContinuousLinearMap.adjoint (torusPartial j (B j t) x) (v x) +
          ContinuousLinearMap.adjoint (B j t x) (torusPartial j v x)))) +
        ContinuousLinearMap.adjoint (C x) (v x)) :=
      integral_inner_parabolicOperator_eq hB hC hu hv
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hQ, reversedAdjointPotential_add_divergence c hB]
      simp only [C, reversedAdjointDrift, neg_neg, neg_apply, map_add,
        map_sum, add_apply, sum_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_neg_distrib]
      congr 1
      abel

/-- The spatial pairing of forward and reversed-adjoint mild paths is constant
on the closed slab, with the adjoint path evaluated at the reflected time. -/
theorem liftedHeatSlabMild_adjoint_pairing {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (f g : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (v : C(Icc (-b) (-a), C(Torus2, E)))
    (hu : IsLiftedHeatSlabMild hab B c (fun j => (hB j).of_le (by norm_num))
      (hc.of_le (by norm_num)) f u)
    (hv : IsLiftedHeatSlabMild (neg_lt_neg hab) (reversedAdjointDrift B)
      (reversedAdjointPotential B c)
      (fun j => (contDiffOn_reversedAdjointDrift hB j).of_le (by norm_num))
      ((contDiffOn_reversedAdjointPotential (k := 2) hab
        (fun j => by simpa only [show (2 : ℕ∞ω) + 1 = 3 by norm_num] using hB j) hc).of_le
          (by norm_num)) g v)
    (t : Icc a b) :
    torusInnerPairing (u t) (v (reflectedHeatSlabTime t)) =
      torusInnerPairing (u ⟨a, le_rfl, hab.le⟩) (v ⟨-a, neg_le_neg hab.le, le_rfl⟩) := by
  let U := IccExtend hab.le u
  let W := IccExtend (neg_le_neg hab.le) v
  let V (r : ℝ) := W (-r)
  let P (r : ℝ) := torusInnerPairing (U r) (V r)
  have hCont : Continuous P :=
    continuous_torusInnerPairing u.continuous.Icc_extend'
      (v.continuous.Icc_extend'.comp continuous_neg)
  have hB₂ (j : Fin 2) : ContDiffOn ℝ 2
      (fun p : ℝ × Direction => B j p.1 (torusProj p.2)) (Icc a b ×ˢ univ) :=
    (hB j).of_le (by norm_num)
  have hBr (j : Fin 2) := contDiffOn_reversedAdjointDrift hB₂ j
  have hCr := contDiffOn_reversedAdjointPotential (k := 2) hab
    (fun j => by simpa only [show (2 : ℕ∞ω) + 1 = 3 by norm_num] using hB j) hc
  have hP (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt P 0 r := by
    have hr' : -r ∈ Ioo (-b) (-a) := ⟨neg_lt_neg hr.2, neg_lt_neg hr.1⟩
    obtain ⟨D, hD, hDval⟩ := exists_hasDerivAt_heatSlabMild hab B c hB₂ hc f u hu hr
    obtain ⟨A, hA, hAval⟩ := exists_hasDerivAt_heatSlabMild (neg_lt_neg hab)
      (reversedAdjointDrift B) (reversedAdjointPotential B c) hBr hCr g v hv hr'
    have hV : HasDerivAt V (-A) r := by
      have h := hA.scomp r ((hasDerivAt_id r).neg)
      simpa only [neg_one_smul, Function.comp_def, id_eq] using h
    have hUval : U r = u ⟨r, hr.1.le, hr.2.le⟩ :=
      IccExtend_of_mem hab.le u ⟨hr.1.le, hr.2.le⟩
    have hVval : V r = v ⟨-r, hr'.1.le, hr'.2.le⟩ :=
      IccExtend_of_mem (neg_le_neg hab.le) v ⟨hr'.1.le, hr'.2.le⟩
    have hu₂ := contDiff_two_of_heatSlabMild hab B c hB₂ hc f u hu ⟨r, hr.1, hr.2.le⟩
    have hv₂ := contDiff_two_of_heatSlabMild (neg_lt_neg hab)
      (reversedAdjointDrift B) (reversedAdjointPotential B c) hBr hCr g v hv
        ⟨-r, hr'.1, hr'.2.le⟩
    have hPair := innerPairing_adjoint_at B c
      (fun j => (contDiff_torusLift_slice (hB j) ⟨hr.1.le, hr.2.le⟩).of_le (by simp))
      (continuous_of_continuous_comp_torusProj
        (contDiff_torusLift_slice hc ⟨hr.1.le, hr.2.le⟩).continuous)
      _ _ D A hu₂ hv₂ hDval hAval
    apply (hasDerivAt_torusInnerPairing hD hV).congr_deriv
    change torusInnerPairing D (V r) + torusInnerPairing (U r) (-A) = 0
    rw [hUval, hVval, hPair]
    simp only [← torusInnerPairingCLM_apply, map_neg, add_neg_cancel]
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
    hCont.continuousOn (fun r hr => hP r ⟨hr.1, hr.2.trans_le t.property.2⟩)
    (intervalIntegrable_const (c := (0 : ℝ)))
  have hEq : P t = P a := sub_eq_zero.mp (by
    simpa only [intervalIntegral.integral_zero] using hI.symm)
  have ht' : -(t : ℝ) ∈ Icc (-b) (-a) := (reflectedHeatSlabTime t).property
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have ha' : -a ∈ Icc (-b) (-a) := ⟨neg_le_neg hab.le, le_rfl⟩
  dsimp only [P, U, V, W] at hEq
  rw [IccExtend_of_mem hab.le u t.property, IccExtend_of_mem (neg_le_neg hab.le) v ht',
    IccExtend_of_mem hab.le u ha, IccExtend_of_mem (neg_le_neg hab.le) v ha'] at hEq
  exact hEq

theorem IsLiftedHeatSlabMild.initial {a b : ℝ} {hab : a < b}
    {B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E} {c : ℝ → Torus2 → E →L[ℝ] E}
    {hB : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)}
    {hc : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)}
    {f : C(Torus2, E)} {u : C(Icc a b, C(Torus2, E))}
    (hu : IsLiftedHeatSlabMild hab B c hB hc f u) :
    u ⟨a, le_rfl, hab.le⟩ = f := by
  have h := hu ⟨a, le_rfl, hab.le⟩
  simpa [weightedHeatSlabRhs] using h

/-- Continuous terminal data give a backward solution, bounded in the spatial
supremum norm and dual to every forward mild solution through the slab faces. -/
theorem exists_reversedAdjointHeatSlabMild_duality {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C(Torus2, E)), ∃ v : C(Icc (-b) (-a), C(Torus2, E)),
      IsLiftedHeatSlabMild (neg_lt_neg hab) (reversedAdjointDrift B) (reversedAdjointPotential B c)
        (fun j => (contDiffOn_reversedAdjointDrift hB j).of_le (by norm_num))
        ((contDiffOn_reversedAdjointPotential (k := 2) hab
          (fun j => by simpa only [show (2 : ℕ∞ω) + 1 = 3 by norm_num] using hB j) hc).of_le
            (by norm_num)) g v ∧
      v ⟨-b, le_rfl, neg_le_neg hab.le⟩ = g ∧ ‖v‖ ≤ C * ‖g‖ ∧
      ∀ (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E))),
        IsLiftedHeatSlabMild hab B c (fun j => (hB j).of_le (by norm_num))
          (hc.of_le (by norm_num)) f u →
        torusInnerPairing (u ⟨b, hab.le, le_rfl⟩) g =
          torusInnerPairing f (v ⟨-a, neg_le_neg hab.le, le_rfl⟩) := by
  have hBr (j : Fin 2) := (contDiffOn_reversedAdjointDrift hB j).of_le
    (show (1 : ℕ∞ω) ≤ 3 by norm_num)
  have hCr := (contDiffOn_reversedAdjointPotential (k := 2) hab
    (fun j => by simpa only [show (2 : ℕ∞ω) + 1 = 3 by norm_num] using hB j) hc).of_le
    (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  let hb := neg_lt_neg hab
  obtain ⟨rate, hRate, h⟩ := exists_heatSlabMild (E := E) hb.le
    (fun j => torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hb (hBr j)))
    (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hb hCr))
  let C := Real.exp (rate * (b - a)) * 2
  have hC : 0 ≤ C := mul_nonneg (Real.exp_pos _).le zero_le_two
  refine ⟨C, hC, fun g => ?_⟩
  obtain ⟨v, hInit, hv⟩ := h g
  have hEq : IsLiftedHeatSlabMild hb (reversedAdjointDrift B)
      (reversedAdjointPotential B c) hBr hCr g v := fun t => (hv t).2
  refine ⟨v, hEq, hInit, ?_, fun f u hu => ?_⟩
  · refine (ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg g))).mpr fun t => ?_
    have ht : (t : ℝ) - (-b) ≤ b - a := by linarith only [t.property.2]
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hRate.le)
    exact (hv t).1.trans ((mul_le_mul_of_nonneg_right he
      (mul_nonneg zero_le_two (norm_nonneg _))).trans_eq (mul_assoc _ _ _).symm)
  · have he := liftedHeatSlabMild_adjoint_pairing hab B c hB hc f g u v hu hEq
      ⟨b, hab.le, le_rfl⟩
    rw [hu.initial] at he
    change torusInnerPairing (u ⟨b, hab.le, le_rfl⟩) (v ⟨-b, le_rfl, neg_le_neg hab.le⟩) =
      torusInnerPairing f (v ⟨-a, neg_le_neg hab.le, le_rfl⟩) at he
    rwa [hInit] at he

end Duality

section L1Bound

private noncomputable def regularizedUnitField (w : C(Torus2, E)) {ε : ℝ} (hε : 0 < ε) :
    C(Torus2, E) :=
  ⟨fun x => (max ‖w x‖ ε)⁻¹ • w x,
    ((w.continuous.norm.max continuous_const).inv₀
      (fun _ => (hε.trans_le (le_max_right ..)).ne')).smul w.continuous⟩

private theorem norm_regularizedUnitField_le_one (w : C(Torus2, E)) {ε : ℝ} (hε : 0 < ε) :
    ‖regularizedUnitField w hε‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x => ?_
  let M := max ‖w x‖ ε
  have hM : 0 < M := hε.trans_le (le_max_right ..)
  change ‖M⁻¹ • w x‖ ≤ 1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le)]
  exact (mul_le_mul_of_nonneg_left (le_max_left ‖w x‖ ε) (inv_nonneg.mpr hM.le)).trans_eq
    (inv_mul_cancel₀ hM.ne')

private theorem norm_sub_le_inner_regularizedUnitField (w : C(Torus2, E))
    {ε : ℝ} (hε : 0 < ε) (x : Torus2) :
    ‖w x‖ - ε ≤ inner ℝ (w x) (regularizedUnitField w hε x) := by
  change ‖w x‖ - ε ≤ inner ℝ (w x) ((max ‖w x‖ ε)⁻¹ • w x)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  rcases le_or_gt ε ‖w x‖ with h | h
  · rw [max_eq_left h, pow_two, ← mul_assoc, inv_mul_cancel₀ (hε.trans_le h).ne', one_mul]
    exact sub_le_self _ hε.le
  · rw [max_eq_right h.le]
    exact (sub_nonpos.mpr h.le).trans (mul_nonneg (inv_nonneg.mpr hε.le) (sq_nonneg _))

omit [InnerProductSpace ℝ E] in
private theorem integrable_torus_norm (w : C(Torus2, E)) :
    Integrable (fun x : Torus2 => ‖w x‖) volume :=
  w.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem torusInnerPairing_le_integral_norm (f v : C(Torus2, E))
    {C : ℝ} (hV : ‖v‖ ≤ C) :
    torusInnerPairing f v ≤ C * ∫ x : Torus2, ‖f x‖ := by
  rw [torusInnerPairing, ← integral_const_mul]
  apply integral_mono (integrable_torusInner f v) ((integrable_torus_norm f).const_mul C)
  intro x
  calc
    inner ℝ (f x) (v x) ≤ |inner ℝ (f x) (v x)| := le_abs_self _
    _ ≤ ‖f x‖ * ‖v x‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖f x‖ * C :=
      mul_le_mul_of_nonneg_left ((v.norm_coe_le_norm x).trans hV) (norm_nonneg _)
    _ = C * ‖f x‖ := mul_comm _ _

variable [FiniteDimensional ℝ E]

/-- Duality and the backward supremum bound give forward \(L^1\) stability
from the initial to the final face of the slab for continuous initial data. -/
theorem exists_integral_norm_liftedHeatSlabMild_le {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E))),
      IsLiftedHeatSlabMild hab B c (fun j => (hB j).of_le (by norm_num))
        (hc.of_le (by norm_num)) f u →
      (∫ x : Torus2, ‖u ⟨b, hab.le, le_rfl⟩ x‖) ≤ C * ∫ x : Torus2, ‖f x‖ := by
  obtain ⟨C, hC, hDual⟩ := exists_reversedAdjointHeatSlabMild_duality hab B c hB hc
  refine ⟨C, hC, fun f u hu => ?_⟩
  let w := u ⟨b, hab.le, le_rfl⟩
  let M := volume.real (univ : Set Torus2)
  let K := C * ∫ x : Torus2, ‖f x‖
  change (∫ x : Torus2, ‖w x‖) ≤ K
  have hApprox (ε : ℝ) (hε : 0 < ε) : (∫ x : Torus2, ‖w x‖) ≤ K + M * ε := by
    let g := regularizedUnitField w hε
    obtain ⟨v, _, _, hV, hPair⟩ := hDual g
    let v₀ := v ⟨-a, neg_le_neg hab.le, le_rfl⟩
    have hNorm : ‖v₀‖ ≤ C :=
      (v.norm_coe_le_norm _).trans (hV.trans
        (mul_le_of_le_one_right hC (norm_regularizedUnitField_le_one w hε)))
    have hUpper : torusInnerPairing w g ≤ K := by
      rw [hPair f u hu]
      exact torusInnerPairing_le_integral_norm f v₀ hNorm
    have hLower :
        (∫ x : Torus2, ‖w x‖ - ε) ≤ torusInnerPairing w g :=
      integral_mono ((integrable_torus_norm w).sub (integrable_const ε))
        (integrable_torusInner w g) (norm_sub_le_inner_regularizedUnitField w hε)
    have hLower' : (∫ x : Torus2, ‖w x‖) - M * ε ≤ torusInnerPairing w g := by
      simpa only [integral_sub (integrable_torus_norm w) (integrable_const ε),
        integral_const, smul_eq_mul, M] using hLower
    exact sub_le_iff_le_add.mp (hLower'.trans hUpper)
  have hCont : Continuous (fun ε : ℝ => K + M * ε) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hWithin : ContinuousWithinAt (fun ε : ℝ => K + M * ε) (Ioi 0) 0 :=
    hCont.continuousAt.continuousWithinAt
  have hLim : Tendsto (fun ε : ℝ => K + M * ε) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 K) := by
    simpa only [ContinuousWithinAt, mul_zero, add_zero] using hWithin
  apply ge_of_tendsto hLim
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
  exact hApprox ε hε

end L1Bound

end YangMillsGlobal

end
