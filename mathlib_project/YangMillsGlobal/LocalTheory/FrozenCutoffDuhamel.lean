/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.IsParabolicC10On
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import YangMillsGlobal.Analysis.TorusC1
import YangMillsGlobal.Heat.CovariantSchauder
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.DuhamelCommutator
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.Prelim.GeometricIdentities

/-!
# A priori estimate for the frozen-cutoff Duhamel commutator

The weighted heat residual and covariant gradient control the field on positive time slabs.
This supplies the bound near the initial time for `Yang-Mills_Global.tex`, L8736–8772.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V E₁ : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]

private theorem hasDerivAt_torus_coordinate {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Torus2 → E} (j : Fin 2)
    (hu : ∀ x, DifferentiableAt ℝ
      (fun t : ℝ => u (x + (Pi.single j (t : AddCircle (2 * Real.pi)) : Torus2))) 0)
    (x : Torus2) (a : ℝ) :
    HasDerivAt (fun t : ℝ => u (x + Pi.single j (t : AddCircle (2 * Real.pi))))
      (torusPartial j u (x + Pi.single j (a : AddCircle (2 * Real.pi)))) a := by
  have hd := (hu (x + Pi.single j (a : AddCircle (2 * Real.pi)))).hasDerivAt
  have ha := (hasDerivAt_id a).sub_const a
  have h := hd.scomp_of_eq a ha (sub_self a).symm
  have heq (t : ℝ) : x + Pi.single j (a : AddCircle (2 * Real.pi)) +
        Pi.single j ((t - a : ℝ) : AddCircle (2 * Real.pi)) =
      x + Pi.single j (t : AddCircle (2 * Real.pi)) := by
    rw [add_assoc, ← Pi.single_add, ← AddCircle.coe_add, show a + (t - a) = t by ring]
  change HasDerivAt (fun t : ℝ => u (x + Pi.single j (a : AddCircle (2 * Real.pi)) +
    Pi.single j ((t - a : ℝ) : AddCircle (2 * Real.pi)))) _ a at h
  simpa only [one_smul, heq, torusPartial] using h

/-- Internal. A parabolic derivative word of order at most nine has a spatial `C¹` lift. -/
theorem parabolic_word_slice_contDiff_one
    (act : 𝔤 →ₗ[ℝ] E₁ →ₗ[ℝ] E₁)
    {T r : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {G : ℝ → Torus2 → E₁}
    (hr : r ∈ Ioc 0 T) (hB : Continuous (B r)) (hG : IsParabolicC10On act B T G)
    {w : List (Option (Fin 2))} (hw : parabolicOrder w ≤ 9) :
    ContDiff ℝ 1 (spaceTimeDerivativeWord act B T G w r ∘ torusProj) := by
  let u := spaceTimeDerivativeWord act B T G w r
  have hslice {f : ℝ → Torus2 → E₁}
      (hf : ContinuousOn (Function.uncurry f) (Ioc 0 T ×ˢ univ)) :
      Continuous (f r) :=
    hf.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨hr, mem_univ x⟩)
  have hu : Continuous u := hslice (hG w (hw.trans (by decide))).1
  have hp (j : Fin 2) : Continuous (torusPartial j u) := by
    have hj : parabolicOrder (some j :: w) ≤ 10 := by
      change 1 + parabolicOrder w ≤ 10
      omega
    have hc : Continuous (covD act (B r) j u) := hslice (hG (some j :: w) hj).1
    have hBj := (PiLp.continuous_apply 2 (fun _ : Fin 2 => 𝔤) j).comp hB
    have hact := (act.toContinuousBilinearMap.continuous.comp hBj).clm_apply hu
    exact (hc.sub hact).congr fun x => by simp [covD]
  let e := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let z (p : ℝ × ℝ) : Torus2 := torusProj (e.symm p)
  let F (a b : ℝ) : E₁ := u (z (a, b))
  let D (j : Fin 2) (p : ℝ × ℝ) : ℝ →L[ℝ] E₁ :=
    ContinuousLinearMap.toSpanSingleton ℝ (torusPartial j u (z p))
  have hD (j : Fin 2) : Continuous (D j) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ E₁) 1).continuous.comp
      ((hp j).comp (torusProj_isOpenQuotientMap.continuous.comp e.symm.continuous))
  have hcoord (j : Fin 2) (x : Torus2) (a : ℝ) :
      HasDerivAt (fun t : ℝ => u (x + Pi.single j (t : AddCircle (2 * Real.pi))))
        (torusPartial j u (x + Pi.single j (a : AddCircle (2 * Real.pi)))) a :=
    hasDerivAt_torus_coordinate j
      (fun y => (hG w (hw.trans (by decide))).2.2 hw r hr y j) x a
  have hfirst (p : ℝ × ℝ) : HasFDerivAt (fun a => F a p.2) (D 0 p) p.1 := by
    have heq (a : ℝ) : z (a, p.2) = z (0, p.2) + Pi.single 0 (a : AddCircle (2 * Real.pi)) := by
      ext j
      fin_cases j <;> simp [z, e, torusProj]
    have h := hcoord 0 (z (0, p.2)) p.1
    simp only [← heq] at h
    exact h.hasFDerivAt
  have hsecond (p : ℝ × ℝ) : HasFDerivAt (F p.1) (D 1 p) p.2 := by
    have heq (b : ℝ) : z (p.1, b) = z (p.1, 0) + Pi.single 1 (b : AddCircle (2 * Real.pi)) := by
      ext j
      fin_cases j <;> simp [z, e, torusProj]
    have h := hcoord 1 (z (p.1, 0)) p.2
    simp only [← heq] at h
    exact h.hasFDerivAt
  have hF : ContDiff ℝ 1 (Function.uncurry F) := by
    refine contDiff_one_iff_hasFDerivAt.mpr ⟨fun p => (D 0 p).coprod (D 1 p), ?_, ?_⟩
    · simp only [← ContinuousLinearMap.comp_fst_add_comp_snd]
      exact ((hD 0).clm_comp continuous_const).add ((hD 1).clm_comp continuous_const)
    · intro p
      exact (hasStrictFDerivAt_uncurry_coprod (f₁ := Function.curry (D 0))
        (f₂ := Function.curry (D 1)) (Eventually.of_forall hfirst) (Eventually.of_forall hsecond)
        (hD 0).continuousAt (hD 1).continuousAt).hasFDerivAt
  simpa only [Function.comp_def, Function.uncurry, F, z, Prod.mk.eta, e.symm_apply_apply]
    using hF.comp e.contDiff

private theorem hasDerivAt_torus_integral {a b : ℝ} {f df : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun q : Icc a b × Torus2 => f q.1 q.2))
    (hdf : Continuous (fun q : Icc a b × Torus2 => df q.1 q.2))
    (hd : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => f s x) (df r x) r)
    {r : ℝ} (hr : r ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ x, f s x) (∫ x, df r x) r := by
  let I := Icc a b
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hslice (g : ℝ → Torus2 → ℝ) (hg : Continuous (fun q : I × Torus2 => g q.1 q.2))
      (s : ℝ) (hs : s ∈ I) : Continuous (g s) :=
    hg.comp ((continuous_const (y := (⟨s, hs⟩ : I))).prodMk continuous_id)
  obtain ⟨L, hL⟩ := isCompact_univ.bddAbove_image hdf.norm.continuousOn
  have hn : ∀ᶠ s in 𝓝 r, s ∈ Ioo a b := isOpen_Ioo.mem_nhds hr
  have hrI := Ioo_subset_Icc_self hr
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn
    (hn.mono fun s hs => (hslice f hf s (Ioo_subset_Icc_self hs)).aestronglyMeasurable)
    ((hslice f hf r hrI).integrable_of_hasCompactSupport (.of_compactSpace _))
    (hslice df hdf r hrI).aestronglyMeasurable
    (Eventually.of_forall fun x s hs =>
      hL ⟨(⟨s, Ioo_subset_Icc_self hs⟩, x), mem_univ _, rfl⟩)
    (integrable_const L) (Eventually.of_forall fun x s hs => hd s hs x)).2

private theorem torus_energy_derivative_lower_bound
    (act : 𝔤 →ₗ[ℝ] E₁ →ₗ[ℝ] E₁)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T r D A : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {G : ℝ → Torus2 → E₁}
    (hr : r ∈ Ioc 0 T) (hB : ContDiff ℝ 1 (B r ∘ torusProj))
    (hG : IsParabolicC10On act B T G)
    (hD : ∀ x i, ‖covD act (B r) i (G r) x‖ ≤ D)
    (hA : ∀ x, ‖derivWithin (fun t => G t x) (Ioc 0 T) r - covLap act (B r) (G r) x‖ ≤ A) :
    -(∫ x : Torus2, ‖G r x‖ ^ 2) - (2 * (2 * D ^ 2) + A ^ 2) *
        volume.real (univ : Set Torus2) ≤
      ∫ x : Torus2, 2 * inner ℝ (derivWithin (fun t => G t x) (Ioc 0 T) r) (G r x) := by
  let u := G r
  let d (x : Torus2) := derivWithin (fun t => G t x) (Ioc 0 T) r
  let g (j : Fin 2) := covD act (B r) j u
  have hBc := continuous_of_continuous_comp_torusProj hB.continuous
  have hu : ContDiff ℝ 1 (u ∘ torusProj) :=
    parabolic_word_slice_contDiff_one act hr hBc hG (w := []) (by decide)
  have hg (j : Fin 2) : ContDiff ℝ 1 (g j ∘ torusProj) :=
    parabolic_word_slice_contDiff_one act hr hBc hG (w := [some j])
      (by simp [parabolicOrder])
  have hc {f : ℝ → Torus2 → E₁} (hf : ContinuousOn (Function.uncurry f) (Ioc 0 T ×ˢ univ)) :
      Continuous (f r) :=
    hf.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨hr, mem_univ x⟩)
  have huc : Continuous u := hc (hG [] (by decide)).1
  have hdc : Continuous d := hc (hG [none] (by decide)).1
  have hgc (j : Fin 2) : Continuous (g j) := hc (hG [some j] (by simp [parabolicOrder])).1
  have hggc (j : Fin 2) : Continuous (covD act (B r) j (g j)) :=
    hc (hG [some j, some j] (by simp [parabolicOrder])).1
  let R (x : Torus2) := d x - covLap act (B r) u x
  have hRc : Continuous R := by
    simp only [R, covLap, Fin.sum_univ_two]
    exact hdc.sub ((hggc 0).add (hggc 1))
  have hInt {f : Torus2 → ℝ} (hf : Continuous f) : Integrable f volume :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hrate (x : Torus2) : inner ℝ (d x) (u x) =
      (inner ℝ (covD act (B r) 0 (g 0) x) (u x) +
        inner ℝ (covD act (B r) 1 (g 1) x) (u x)) + inner ℝ (R x) (u x) := by
    simp only [R, inner_sub_left, covLap, Fin.sum_univ_two, inner_add_left, g]
    ring
  change _ ≤ ∫ x, 2 * inner ℝ (d x) (u x)
  simp_rw [hrate]
  rw [integral_const_mul]
  let f (j : Fin 2) (x : Torus2) := inner ℝ (covD act (B r) j (g j) x) (u x)
  change _ ≤ 2 * ∫ x, ((f 0 + f 1) x + inner ℝ (R x) (u x))
  rw [integral_add
    (hInt (((hggc 0).inner huc).add ((hggc 1).inner huc))) (hInt (hRc.inner huc)),
    integral_add' (hInt ((hggc 0).inner huc)) (hInt ((hggc 1).inner huc)),
    integral_inner_covD_eq_neg_of_skew act hSkew hB (hg 0) hu 0,
    integral_inner_covD_eq_neg_of_skew act hSkew hB (hg 1) hu 1]
  have hgrad (j : Fin 2) :
      (∫ x, inner ℝ (g j x) (g j x)) ≤ D ^ 2 * volume.real (univ : Set Torus2) := by
    have hb (x : Torus2) : inner ℝ (g j x) (g j x) ≤ D ^ 2 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hD x j) 2
    simpa only [integral_const, smul_eq_mul, mul_comm] using
      integral_mono (hInt ((hgc j).inner (hgc j))) (integrable_const (μ := volume) (D ^ 2)) hb
  have hneg : Integrable (fun x => -(‖u x‖ ^ 2)) volume := hInt (huc.norm.pow 2).neg
  have hres :
      (∫ x, -(‖u x‖ ^ 2) - A ^ 2) ≤ ∫ x, 2 * inner ℝ (R x) (u x) := by
    apply integral_mono (hneg.sub (integrable_const _))
      (hInt (continuous_const.mul (hRc.inner huc)))
    intro x
    change -(‖u x‖ ^ 2) - A ^ 2 ≤ 2 * inner ℝ (R x) (u x)
    have hh := neg_abs_le (inner ℝ (R x) (u x))
    have hi := abs_real_inner_le_norm (R x) (u x)
    have hb : ‖R x‖ * ‖u x‖ ≤ A * ‖u x‖ :=
      mul_le_mul_of_nonneg_right (hA x) (norm_nonneg (u x))
    nlinarith only [hh, hi, hb, sq_nonneg (‖u x‖ - A)]
  rw [integral_sub hneg (integrable_const _), integral_neg, integral_const,
    smul_eq_mul, integral_const_mul] at hres
  change -(∫ x, ‖u x‖ ^ 2) - (2 * (2 * D ^ 2) + A ^ 2) * volume.real univ ≤
    2 * (-(∫ x, inner ℝ (g 0 x) (g 0 x)) + -(∫ x, inner ℝ (g 1 x) (g 1 x)) +
      ∫ x, inner ℝ (R x) (u x))
  linarith only [hres, hgrad 0, hgrad 1]

private theorem torus_oscillation_le_of_partial_bound {f : Torus2 → ℝ}
    (hf : ContDiff ℝ 1 (f ∘ torusProj)) {L : ℝ} (hL₀ : 0 ≤ L)
    (hL : ∀ j x, ‖torusPartial j f x‖ ≤ L) (x y : Torus2) :
    ‖f y - f x‖ ≤ (4 * Real.pi) * L := by
  let d (j : Fin 2) : ℝ := AddCircle.equivIco (2 * Real.pi) 0 ((y - x) j)
  have hd (j : Fin 2) : d j ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    have h := (AddCircle.equivIco (2 * Real.pi) 0 ((y - x) j)).property
    exact ⟨h.1, by simpa only [zero_add] using h.2.le⟩
  let step (z : Torus2) (j : Fin 2) (t : ℝ) :=
    z + Pi.single j (t : AddCircle (2 * Real.pi))
  have hstep (z : Torus2) (j : Fin 2) :
      ‖f (step z j (d j)) - f z‖ ≤ L * (2 * Real.pi) := by
    have hder (t : ℝ) : HasDerivAt (fun r => f (step z j r))
        (torusPartial j f (step z j t)) t := by
      apply hasDerivAt_torus_coordinate j _ z t
      intro q
      obtain ⟨ξ, rfl⟩ := torusProj_surjective q
      have hline (s : ℝ) : torusProj (ξ + s • Pi.single j 1) = step (torusProj ξ) j s := by
        ext k
        by_cases hk : k = j
        · subst k
          simp [step, torusProj]
        · simp [step, torusProj, hk]
      change DifferentiableAt ℝ (fun s : ℝ => f (step (torusProj ξ) j s)) 0
      simp_rw [← hline]
      have hRay : Differentiable ℝ (fun s : ℝ => ξ + s • Pi.single j 1) := fun s =>
        (((hasDerivAt_id s).smul_const _).const_add ξ).differentiableAt
      exact (hf.differentiable (by simp)).comp hRay 0
    have hh := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t _ => (hder t).hasDerivWithinAt) (fun t _ => hL j (step z j t)) (d j) (hd j)
    have hz : step z j 0 = z := by simp [step]
    rw [hz, sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hd j).2 hL₀)
  let x' := step x 0 (d 0)
  have hy : step x' 1 (d 1) = y := by
    have hcoe (j : Fin 2) : (d j : AddCircle (2 * Real.pi)) = (y - x) j :=
      AddCircle.coe_equivIco
    ext j
    fin_cases j <;> simp [step, x', hcoe]
  rw [← hy]
  calc
    ‖f (step x' 1 (d 1)) - f x‖ ≤
        ‖f (step x' 1 (d 1)) - f x'‖ + ‖f x' - f x‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ L * (2 * Real.pi) + L * (2 * Real.pi) := add_le_add (hstep x' 1) (hstep x 0)
    _ = (4 * Real.pi) * L := by ring

/-- new internal step (C2b). A priori bound of a parabolic field from its weighted heat
residual and weighted covariant gradient, for a skew action. Route: d/ds ‖G(s)‖²_{L²} =
−2‖∇G‖² + 2⟨G, (∂ₛ − Δ_B)G⟩ (`integral_inner_covD_eq_neg_of_skew`), integrate backwards from T,
Grönwall in the forcing; then |G(s, x)| ≤ ‖G(s)‖_{L²}/(2π) + 4π sup|∇G(s)| from
|∂ᵢ|G|| ≤ |∇ᵢG| (skew). With −2 < η ≤ 0 and s ≤ T ≤ 1 every term is ≲ s^{η/2}. -/
theorem exists_norm_le_rpow_of_weighted_heat_residual (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E₁ →ₗ[ℝ] E₁)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T η U W : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1) (hη : -2 < η) (hη₀ : η ≤ 0)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {G : ℝ → Torus2 → E₁} (hG : IsParabolicC10On act B T G)
    (hU : ∀ s ∈ Ioc 0 T, ∀ y,
      ‖derivWithin (fun r => G r y) (Ioc 0 T) s - covLap act (B s) (G s) y‖ ≤
        U * s ^ (η / 2))
    (hW : ∀ s ∈ Ioc 0 T, ∀ y i, ‖covD act (B s) i (G s) y‖ ≤ W * s ^ (η / 2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Ioc 0 T, ∀ y, ‖G s y‖ ≤ K * s ^ (η / 2) := by
  have hExponent : η / 2 ∈ Ioc (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
  let w (s : ℝ) := s ^ (η / 2)
  let m : ℝ := volume.real (univ : Set Torus2)
  have hm : 0 < m := by
    have hv : volume (univ : Set Torus2) = ENNReal.ofReal ((2 * Real.pi) ^ 2) := by
      rw [show (volume : Measure Torus2) = Measure.pi (fun _ : Fin 2 =>
        (volume : Measure (AddCircle (2 * Real.pi)))) from volume_pi, Measure.pi_univ]
      simp only [Fin.prod_univ_two, AddCircle.measure_univ, pow_two,
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
    dsimp only [m]
    rw [measureReal_def, hv, ENNReal.toReal_ofReal (by positivity)]
    positivity
  let energy (r : ℝ) := ∫ x : Torus2, ‖G r x‖ ^ 2
  have hE₀ (r : ℝ) : 0 ≤ energy r := integral_nonneg fun _ => sq_nonneg _
  have hTmem : T ∈ Ioc 0 T := ⟨hT, le_rfl⟩
  have hwPos {s : ℝ} (hs : 0 < s) : 0 < w s := Real.rpow_pos_of_pos hs _
  have hW₀ : 0 ≤ W :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hW T hTmem 0 0)) (hwPos hT)
  have hU₀ : 0 ≤ U :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hU T hTmem 0)) (hwPos hT)
  have hw₁ {s : ℝ} (hs : s ∈ Ioc 0 T) : 1 ≤ w s :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs.1 (hs.2.trans hT₁) hExponent.2
  have hBs (r : ℝ) (hr : r ∈ Ioc 0 T) : ContDiff ℝ 1 (B r ∘ torusProj) := by
    have hc := (hB.1.of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp))
    exact contDiffOn_univ.mp
      (hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨hr, mem_univ y⟩))
  let c := (2 * (2 * W ^ 2) + U ^ 2) * m
  have hc₀ : 0 ≤ c := by dsimp [c]; positivity
  let K₂ := Real.exp 1 * (energy T + c)
  have hK₂ : 0 ≤ K₂ := mul_nonneg (Real.exp_pos _).le (add_nonneg (hE₀ T) hc₀)
  -- Use the weight at the left endpoint for both majorants throughout the slab.
  have hEnergy (s : ℝ) (hs : s ∈ Ioc 0 T) : energy s ≤ K₂ * w s ^ 2 := by
    let I := Icc s T
    let δ := c * w s ^ 2
    let d (r : ℝ) (x : Torus2) := derivWithin (fun t => G t x) (Ioc 0 T) r
    let density (r : ℝ) (x : Torus2) := ‖G r x‖ ^ 2
    let rate (r : ℝ) (x : Torus2) := 2 * inner ℝ (d r x) (G r x)
    have hsub : I ⊆ Ioc 0 T := fun r hr => ⟨hs.1.trans_le hr.1, hr.2⟩
    have hg {f : ℝ → Torus2 → E₁} (hf : ContinuousOn (Function.uncurry f) (Ioc 0 T ×ˢ univ)) :
        Continuous (fun q : I × Torus2 => f q.1 q.2) :=
      hf.comp_continuous (continuous_subtype_val.prodMap continuous_id)
        (fun q => ⟨hsub q.1.property, mem_univ q.2⟩)
    have hG₀ : Continuous (fun q : I × Torus2 => G q.1 q.2) := hg (hG [] (by decide)).1
    have hd : Continuous (fun q : I × Torus2 => d q.1 q.2) := hg (hG [none] (by decide)).1
    have hDensity : Continuous (fun q : I × Torus2 => density q.1 q.2) := hG₀.norm.pow 2
    have hRate : Continuous (fun q : I × Torus2 => rate q.1 q.2) :=
      continuous_const.mul (hd.inner hG₀)
    have hEc : ContinuousOn energy I := by
      rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun r : I => ∫ x, density r x)
      simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
        (μ := (volume : Measure Torus2)) (s := univ)
        (f := fun (r : I) x => density r x) hDensity isCompact_univ
    have hPointwise (r : ℝ) (hr : r ∈ Ioo s T) (x : Torus2) :
        HasDerivAt (fun t => density t x) (rate r x) r := by
      have hr₀ := hs.1.trans hr.1
      have hn : Ioc (0 : ℝ) T ∈ 𝓝 r :=
        mem_of_superset (Ioo_mem_nhds hr₀ hr.2) Ioo_subset_Ioc_self
      have hdiff := (hG [] (by decide)).2.1 (by decide) r ⟨hr₀, hr.2.le⟩ x
      have hder : HasDerivAt (fun t => G t x) (d r x) r := by
        rw [show d r x = deriv (fun t => G t x) r from derivWithin_of_mem_nhds hn]
        exact (hdiff.differentiableAt hn).hasDerivAt
      simpa only [density, rate, real_inner_comm] using hder.norm_sq
    have hEd (r : ℝ) (hr : r ∈ Ioo s T) :
        HasDerivAt energy (∫ x, rate r x) r :=
      hasDerivAt_torus_integral hDensity hRate hPointwise hr
    have hLower (r : ℝ) (hr : r ∈ Ioo s T) : -energy r - δ ≤ ∫ x, rate r x := by
      have hr' := hsub (Ioo_subset_Icc_self hr)
      have hwle : w r ≤ w s :=
        Real.rpow_le_rpow_of_nonpos hs.1 hr.1.le hExponent.2
      have h := torus_energy_derivative_lower_bound act hSkew hr' (hBs r hr') hG
        (fun x i => (hW r hr' x i).trans (mul_le_mul_of_nonneg_left hwle hW₀))
        (fun x => (hU r hr' x).trans (mul_le_mul_of_nonneg_left hwle hU₀))
      convert h using 1
      dsimp [energy, δ, c]
      ring
    let F (r : ℝ) := Real.exp r * (energy r + δ)
    have hFd (r : ℝ) (hr : r ∈ interior I) :
        HasDerivAt F (Real.exp r * (energy r + δ) + Real.exp r * (∫ x, rate r x)) r := by
      have hr' : r ∈ Ioo s T := by simpa only [I, interior_Icc] using hr
      exact (Real.hasDerivAt_exp r).mul ((hEd r hr').add_const δ)
    have hMono : MonotoneOn F I := by
      apply monotoneOn_of_deriv_nonneg (f := F) (convex_Icc s T)
        (Real.continuous_exp.continuousOn.mul (hEc.add continuousOn_const))
      · exact fun r hr => (hFd r hr).differentiableAt.differentiableWithinAt
      · intro r hr
        rw [(hFd r hr).deriv, ← mul_add]
        have hr' : r ∈ Ioo s T := by simpa only [I, interior_Icc] using hr
        exact mul_nonneg (Real.exp_pos _).le (by linarith [hLower r hr'])
    have hw₂ : 1 ≤ w s ^ 2 := by nlinarith [hw₁ hs]
    have hδ₀ : 0 ≤ δ := mul_nonneg hc₀ (sq_nonneg _)
    calc
      energy s ≤ F s := by
        simpa only [F, one_mul] using
          mul_le_mul (Real.one_le_exp_iff.mpr hs.1.le) (le_add_of_nonneg_right hδ₀)
            (hE₀ s) (Real.exp_pos _).le
      _ ≤ F T := hMono ⟨le_rfl, hs.2⟩ ⟨hs.2, le_rfl⟩ hs.2
      _ ≤ Real.exp 1 * ((energy T + c) * w s ^ 2) := by
        apply mul_le_mul (Real.exp_le_exp.mpr hT₁) _ (add_nonneg (hE₀ T) hδ₀)
          (Real.exp_pos _).le
        rw [add_mul]
        exact add_le_add (le_mul_of_one_le_right (hE₀ T) hw₂) le_rfl
      _ = K₂ * w s ^ 2 := by dsimp [K₂]; ring
  let P := (8 * Real.pi) * W
  let Q := 2 * (K₂ / m) + P ^ 2
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨Real.sqrt Q, Real.sqrt_nonneg _, ?_⟩
  intro s hs y
  -- Bound the squared norm at a spatial maximum by averaging its oscillation.
  let u := G s
  have hBc := continuous_of_continuous_comp_torusProj (hBs s hs).continuous
  have hu : ContDiff ℝ 1 (u ∘ torusProj) :=
    parabolic_word_slice_contDiff_one act hs hBc hG (w := []) (by decide)
  have huc := continuous_of_continuous_comp_torusProj hu.continuous
  obtain ⟨xₘ, _, hxₘ⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty (α := Torus2)) huc.norm.continuousOn
  let M := ‖u xₘ‖
  have hM (x : Torus2) : ‖u x‖ ≤ M := hxₘ (mem_univ x)
  let f (x : Torus2) := ‖u x‖ ^ 2
  have hf : ContDiff ℝ 1 (f ∘ torusProj) := (contDiff_norm_sq ℝ).comp hu
  let L := 2 * (M * (W * w s))
  have hL₀ : 0 ≤ L :=
    mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (mul_nonneg hW₀ (hwPos hs.1).le))
  have hL (j : Fin 2) (x : Torus2) : ‖torusPartial j f x‖ ≤ L := by
    simp only [f, ← real_inner_self_eq_norm_sq]
    rw [torusPartial_inner_eq_covD_of_skew act hSkew (B s) hu hu j x,
      real_inner_comm (u x) (covD act (B s) j u x), ← two_mul, norm_mul]
    simp only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    exact mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hM x) (hW s hs x j) (norm_nonneg _) (norm_nonneg _))) (by norm_num)
  have hOsc (x : Torus2) : M ^ 2 - M * (P * w s) ≤ f x := by
    have h := torus_oscillation_le_of_partial_bound hf hL₀ hL x xₘ
    rw [Real.norm_eq_abs] at h
    have hh := (le_abs_self (f xₘ - f x)).trans h
    change M ^ 2 - f x ≤ (4 * Real.pi) * L at hh
    dsimp only [L] at hh
    dsimp only [P]
    linarith only [hh]
  have hInt := integral_mono (integrable_const (μ := volume) (M ^ 2 - M * (P * w s)))
    ((huc.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)) hOsc
  rw [integral_const, smul_eq_mul] at hInt
  have hM₂ : M ^ 2 - M * (P * w s) ≤ (K₂ / m) * w s ^ 2 := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hm).2
    simpa only [mul_comm] using hInt.trans (hEnergy s hs)
  have hM₂' : M ^ 2 ≤ Q * w s ^ 2 := by
    dsimp only [Q]
    nlinarith [sq_nonneg (M - P * w s)]
  apply (hM y).trans
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (hwPos hs.1).le)
  rw [mul_pow, Real.sq_sqrt hQ]
  exact hM₂'

section FrozenCutoff

open scoped ENNReal

variable {E₂ : Type*}
  [NormedAddCommGroup E₂]
  [InnerProductSpace ℝ E₂]
  [FiniteDimensional ℝ E₂]

private theorem differentiable_frozenCutoff_heat_row
    {K : Torus2 → Torus2 → E₂ →L[ℝ] E₂}
    (hK : ContDiff ℝ 1 (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      K (torusProj q.1) (torusProj q.2))) (g : C(Torus2, E₂)) :
    Differentiable ℝ ((fun x => ∫ y, K y x (g y)) ∘ torusProj) := by
  let L (q : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := K (torusProj q.1) (torusProj q.2)
  let F (y : Torus2) (ξ : Fin 2 → ℝ) := K y (torusProj ξ) (g y)
  let D (y : Torus2) (ξ : Fin 2 → ℝ) := fderiv ℝ (F y) ξ
  have hQ := torusProj_isOpenQuotientMap.prodMap (IsOpenQuotientMap.id (X := Fin 2 → ℝ))
  have hG : Continuous (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => g (torusProj q.1)) :=
    g.continuous.comp (torusProj_isOpenQuotientMap.continuous.comp continuous_fst)
  have hF : Continuous (fun q : Torus2 × (Fin 2 → ℝ) => F q.1 q.2) :=
    hQ.continuous_comp_iff.mp (hK.continuous.clm_apply hG)
  have hDer (y : Torus2) (ξ : Fin 2 → ℝ) : HasFDerivAt (F y) (D y ξ) ξ := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    have h := (ContinuousLinearMap.apply ℝ E₂ (g (torusProj η))).contDiff.comp
      (hK.comp ((contDiff_const (c := η)).prodMk contDiff_id))
    exact (h.differentiable (by simp) ξ).hasFDerivAt
  have hD : Continuous (fun q : Torus2 × (Fin 2 → ℝ) => D q.1 q.2) := by
    apply hQ.continuous_comp_iff.mp
    let P := ContinuousLinearMap.inr ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)
    have h : Continuous (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        (ContinuousLinearMap.apply ℝ E₂ (g (torusProj q.1))).comp ((fderiv ℝ L q).comp P)) :=
      ((ContinuousLinearMap.apply ℝ E₂).continuous.comp hG).clm_comp
        ((contDiff_one_iff_fderiv.mp hK).2.clm_comp continuous_const)
    refine h.congr fun q => ?_
    exact (((ContinuousLinearMap.apply ℝ E₂ (g (torusProj q.1))).hasFDerivAt.comp q.2
      ((hK.differentiable (by simp) q).hasFDerivAt.comp q.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2))).fderiv).symm
  intro ξ
  obtain ⟨b, hb⟩ := (isCompact_univ.prod (isCompact_closedBall ξ 1)).exists_bound_of_continuousOn
    hD.continuousOn
  have hInt (v : Fin 2 → ℝ) : Integrable (fun y => F y v) :=
    (hF.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun v y => F y v) (F' := fun v y => D y v) (Metric.ball_mem_nhds ξ zero_lt_one)
    (Eventually.of_forall fun v => (hInt v).aestronglyMeasurable) (hInt ξ)
    (hD.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun y v hv => hb (y, v) ⟨mem_univ _, Metric.ball_subset_closedBall hv⟩)
    (integrable_const b) (Eventually.of_forall fun y v _ => hDer y v)).differentiableAt

private theorem differentiable_frozenCutoff_time_integral {μ : Measure ℝ}
    (act : 𝔤 →ₗ[ℝ] E₂ →ₗ[ℝ] E₂) {B : Torus2 → OneFormVal 𝔤} (hB : Continuous B)
    (F : ℝ → Torus2 → E₂) {m d : ℝ → ℝ} (hm : Integrable m μ) (hd : Integrable d μ)
    (hF : ∀ x, Integrable (fun s => F s x) μ)
    (hD : ∀ i x, Integrable (fun s => covD act B i (F s) x) μ)
    (hBounds : ∀ᵐ s ∂μ, ∀ i x, ‖F s x‖ ≤ m s ∧ ‖covD act B i (F s) x‖ ≤ d s)
    (hDiff : ∀ᵐ s ∂μ, Differentiable ℝ (F s ∘ torusProj)) :
    Differentiable ℝ ((fun x => ∫ s, F s x ∂μ) ∘ torusProj) := by
  let A (i : Fin 2) : C(Torus2, E₂ →L[ℝ] E₂) :=
    ⟨fun x => act.toContinuousBilinearMap (B x i), act.toContinuousBilinearMap.continuous.comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous.comp hB)⟩
  have hPartial (i : Fin 2) (s : ℝ) (x : Torus2) :
      torusPartial i (F s) x = covD act B i (F s) x - A i x (F s x) := by
    rw [covD, show A i x (F s x) = act (B x i) (F s x) from
      act.toContinuousBilinearMap_apply _ _, add_sub_cancel_right]
  let P (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let b (s : ℝ) := ∑ i : Fin 2, ‖P i‖ * (d s + ‖A i‖ * m s)
  let D (ξ : Fin 2 → ℝ) (s : ℝ) := torusSpatialDerivative (F s) (torusProj ξ)
  have hb : Integrable b μ :=
    integrable_finsetSum Finset.univ fun i _ => (hd.add (hm.const_mul ‖A i‖)).const_mul ‖P i‖
  have hDi (ξ : Fin 2 → ℝ) : Integrable (D ξ) μ := by
    simp only [D, torusSpatialDerivative, hPartial]
    exact integrable_finsetSum Finset.univ fun i _ =>
      (ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) E₂ (P i)).integrable_comp
        ((hD i _).sub ((A i (torusProj ξ)).integrable_comp (hF _)))
  have hBd : ∀ᵐ s ∂μ, ∀ ξ ∈ (univ : Set (Fin 2 → ℝ)), ‖D ξ s‖ ≤ b s := by
    filter_upwards [hBounds] with s hs ξ _
    simp only [D, torusSpatialDerivative, hPartial]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply]
    have hAct : ‖A i (torusProj ξ) (F s (torusProj ξ))‖ ≤ ‖A i‖ * m s :=
      ((A i (torusProj ξ)).le_opNorm _).trans
        (mul_le_mul ((A i).norm_coe_le_norm _) (hs i _).1 (norm_nonneg _) (norm_nonneg (A i)))
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (hs i _).2 hAct)) (norm_nonneg (P i))
  intro ξ
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ)
    (F := fun v s => F s (torusProj v)) (F' := D) univ_mem
    (Eventually.of_forall fun v => (hF (torusProj v)).aestronglyMeasurable)
    (hF (torusProj ξ)) (hDi ξ).aestronglyMeasurable hBd hb ?_).differentiableAt
  filter_upwards [hDiff] with s hs v _
  rw [show D v s = _ from torusSpatialDerivative_torusProj (hs v)]
  exact (hs v).hasFDerivAt

/-- Internal (L8752, L8758–8761). Integrate the scalar kernel and gradient row bounds
against `integral_chi_lag_le_min` and `integral_rpow_neg_half_mul_chi_lag_le`.
Differentiate on positive source truncations, then take the limit in the spatial first jet. -/
theorem exists_frozenCutoffDuhamel_value_covD_bounds (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E₂ →ₗ[ℝ] E₂)
    (hLie : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {χ : ℝ → ℝ}, χ ∈ dyadicCutoffClass →
      ∀ {M t₀ T : ℝ}, 0 < M → t₀ ∈ Ioc 0 T → T ≤ 1 / 128 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E₂ →L[ℝ] E₂},
        IsCovHeatKernel act T B p →
      (curvNorm S B (fun s => curvature S (B s)) 0 T 0) < ⊤ →
      ∀ {H : ℝ → Torus2 → E₂} {A : ℝ}, 0 ≤ A →
        ContinuousOn (Function.uncurry H) (Ioc 0 T ×ˢ univ) →
        (∀ s ∈ Ioc 0 T, ∀ y, ‖H s y‖ ≤ A) →
        let ψ : ℝ → Torus2 → E₂ := fun r x =>
          ∫ s in (0 : ℝ)..r, ∫ y, p s y r x (χ (M ^ 2 * (t₀ - s)) • H s y)
        ∀ r ∈ Ioc 0 t₀,
          Differentiable ℝ (ψ r ∘ torusProj) ∧
          (∀ x, ‖ψ r x‖ ≤ A * min r (16 / M ^ 2)) ∧
          (∀ i x, ‖covD act (B r) i (ψ r) x‖ₑ ≤
            ENNReal.ofReal (C * A * min (Real.sqrt r) M⁻¹) *
              (1 + curvNorm S B (fun s => curvature S (B s)) 0 T 0)) ∧
          (r ≤ t₀ - 16 / M ^ 2 → ψ r = 0) := by
  obtain ⟨C₀, hC₀, hgrad⟩ := exists_norm_covariantGradient_integral_covHeatKernel_le
    (n := n) (𝔤 := 𝔤) (V := V) (E := E₂)
  let L := 2 * ‖act.toContinuousBilinearMap‖
  let C := 8 * C₀ * (1 + L)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro χ hχ M t₀ T hM ht₀ hT B hB p hp hcurv H A hA hH hHA ψ r hr
  let N := curvNorm S B (fun s => curvature S (B s)) 0 T 0
  let K := C₀ * (1 + L) * (1 + N.toReal)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hrT := hr.2.trans ht₀.2
  have hsub : Ioo 0 r ⊆ Ioc 0 T := fun _ hs => ⟨hs.1, hs.2.le.trans hrT⟩
  have hH' : ContinuousOn (fun z : ℝ × Torus2 => H z.1 z.2) (Ioo 0 r ×ˢ univ) :=
    hH.mono (prod_mono_left hsub)
  let c (s : ℝ) := χ (M ^ 2 * (t₀ - s))
  let f (s : ℝ) (y : Torus2) := c s • H s y
  let F (s : ℝ) (x : Torus2) := ∫ y, p s y r x (f s y)
  have hψ : ψ r = fun x => ∫ s in Ioo 0 r, F s x := by
    funext x
    change (∫ s in (0 : ℝ)..r, F s x) = _
    rw [intervalIntegral.integral_of_le hr.1.le, ← restrict_Ioo_eq_restrict_Ioc]
  rw [hψ]
  have hc : Continuous c := hχ.1.continuous.comp (by fun_prop)
  have hfc : ContinuousOn (fun z : ℝ × Torus2 => f z.1 z.2) (Ioo 0 r ×ˢ univ) :=
    (hc.comp continuous_fst).continuousOn.smul hH'
  have hSource (s : ℝ) (hs : s ∈ Ioo 0 r) (x : Torus2) : ‖f s x‖ ≤ A * c s := by
    rw [show f s x = c s • H s x from rfl, norm_smul,
      Real.norm_of_nonneg (cutoff_norm_mem_Icc hχ _).1, mul_comm A]
    exact mul_le_mul_of_nonneg_left (hHA s (hsub hs) x) (cutoff_norm_mem_Icc hχ _).1
  obtain ⟨hci, hcBound, _, _⟩ := integral_chi_lag_le_min hχ.1.continuous.measurable
    hχ.2.1 hχ.2.2.1 M t₀ hr.1.le
  rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc] at hci
  rw [← restrict_Ioo_eq_restrict_Icc] at hcBound
  have hValue (x : Torus2) := integrableOn_heat_action S act hSkew le_rfl hrT hB hp hfc
    (hci.const_mul A) hSource x
  have hGradient (s : ℝ) (hs : s ∈ Ioo 0 r) (g : C(Torus2, E₂)) (x : Torus2) :
      ‖covariantGradient act (B r) (fun z => ∫ y, p s y r z (g y)) x‖ ≤
        K * ‖g‖ / Real.sqrt (r - s) := by
    have hW := (ENNReal.ofReal_le_iff_le_toReal hcurv.ne).mp
      (ofReal_sqrt_weightedCurvature01L2Sq_le_curvNorm S B hs.1.le hs.2.le hrT)
    apply (hgrad S act hLie hSkew hB hp hs.1 hs.2 hrT (by linarith [hs.1]) g x).trans
    gcongr
    change C₀ * (1 + L * Real.sqrt (weightedCurvature01L2Sq S B s r)) ≤ K
    calc
      _ ≤ C₀ * (1 + L * N.toReal) := by gcongr
      _ ≤ K := by
        dsimp only [K]
        rw [mul_assoc C₀ (1 + L)]
        refine mul_le_mul_of_nonneg_left ?_ hC₀.le
        linarith [show 0 ≤ N.toReal from ENNReal.toReal_nonneg]
  have hCut (w : ℝ) (hw : 0 ≤ w) (hw₁ : w ≤ 1) (i : Fin 2) (x : Torus2) :=
    cutoff_heat_integral_gradient S act hSkew (t := t₀) le_rfl hr.1 hrT hM hw hw₁
      hK hA hB hp hχ hH' (fun s hs => hHA s (hsub hs)) hGradient i x
  refine ⟨?_, ?_, ?_, ?_⟩
  · let d (s : ℝ) := K * A * ((r - s) ^ (-(1 / 2 : ℝ)) * c s)
    let g (s : ℝ) (hs : s ∈ Ioo 0 r) : C(Torus2, E₂) :=
      ⟨f s, hfc.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨hs, mem_univ _⟩)⟩
    have hd : IntegrableOn d (Ioo 0 r) :=
      ((weighted_cutoff_gradient_integral hχ hM hr.1 le_rfl zero_le_one t₀).1).const_mul _
    have hBr := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice (f := B) hB.1 ⟨hr.1, hrT⟩).continuous
    refine differentiable_frozenCutoff_time_integral act hBr F (hci.const_mul A) hd
      (fun x => (hValue x).1) (fun i x => (hCut 0 le_rfl zero_le_one i x).1) ?_ ?_
    · apply ae_restrict_of_forall_mem measurableSet_Ioo
      intro s hs i x
      have hg : ‖g s hs‖ ≤ A * c s :=
        (ContinuousMap.norm_le _ (mul_nonneg hA (cutoff_norm_mem_Icc hχ _).1)).mpr (hSource s hs)
      refine ⟨(integrable_and_norm_integral_covHeatKernel_apply_le S act hSkew hB hp
        hs.1 hs.2 hrT (g s hs) x).2.trans hg, ?_⟩
      refine (PiLp.norm_apply_le (covariantGradient act (B r) (F s) x) i).trans
        ((hGradient s hs (g s hs) x).trans ?_)
      dsimp only [d]
      rw [Real.rpow_neg (sub_nonneg.mpr hs.2.le), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hK)
        (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq (by ring)
    · apply ae_restrict_of_forall_mem measurableSet_Ioo
      intro s hs
      refine differentiable_frozenCutoff_heat_row (g := g s hs) ?_
      exact (hp.1.comp_contDiff
        (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
        (fun _ => ⟨hs.1, hs.2, hrT⟩)).of_le (by simp)
  · intro x
    apply (hValue x).2.trans
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hcBound hA
  · intro i x
    have h₀ := (hCut 0 le_rfl zero_le_one i x).2.2
    have h₁ := (hCut 1 zero_le_one le_rfl i x).2.2
    have hmin : ‖covD act (B r) i (fun x => ∫ s in Ioo 0 r, F s x) x‖ ≤
        8 * K * A * min (Real.sqrt r) M⁻¹ := by
      rw [mul_min_of_nonneg _ _ (by positivity)]
      refine le_min ?_ ?_
      · simpa only [sub_self, neg_zero, Real.rpow_zero, mul_one, ← Real.sqrt_eq_rpow] using h₁
      · simpa only [zero_div, sub_zero, Real.rpow_zero, Real.rpow_neg_one, one_mul] using h₀
    rw [← ofReal_norm]
    apply (ENNReal.ofReal_le_ofReal hmin).trans
    have hN : ENNReal.ofReal (1 + N.toReal) = 1 + N := by
      rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal hcurv.ne]
    rw [← hN, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by dsimp only [K, C]; ring))
  · intro hz
    funext x
    change (∫ s in Ioo 0 r, F s x) = 0
    rw [← integral_zero (α := ℝ) (μ := volume.restrict (Ioo 0 r)) (G := E₂)]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    have hc : c s = 0 := by
      by_contra hne
      have hupper := (hχ.2.2.1 hne).2
      have hlag : 16 / M ^ 2 < t₀ - s := by linarith [hs.2]
      exact ((div_lt_iff₀ (sq_pos_of_pos hM)).mp hlag).not_ge (by simpa [mul_comm] using hupper)
    simp [F, f, hc]

end FrozenCutoff

end YangMillsGlobal.Proofs

end
