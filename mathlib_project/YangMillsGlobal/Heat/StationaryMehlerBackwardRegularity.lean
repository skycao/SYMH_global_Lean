/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerPhased
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Positivity

/-! # Regularity of the actual backward phased Mehler test

The adjoint column of the phased kernel with fixed terminal data is smooth at positive lag.
Its source-time derivative is jointly continuous on the same domain. These facts supply the
test regularity for the plane Duhamel pairing (L5946, L5969–5975). -/

public section

open Set
open scoped ContDiff InnerProductSpace Topology

namespace YangMillsGlobal

private theorem sinh_mul_mehler_ne_zero {ν t : ℝ} (hν : ν ≠ 0) (ht : 0 < t) :
    Real.sinh (ν * t) ≠ 0 := fun h =>
  mul_ne_zero hν ht.ne' (Real.sinh_injective (h.trans Real.sinh_zero.symm))

private theorem contDiffOn_mehlerAmp_positive (ν : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (mehlerAmp ν) (Ioi 0) := by
  by_cases hν : ν = 0
  · subst ν
    rw [funext mehlerAmp_zero]
    have h : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => 4 * Real.pi * t) :=
      contDiff_const.mul contDiff_id
    exact contDiffOn_const.div h.contDiffOn (fun t ht =>
      mul_ne_zero (by positivity) (ne_of_gt ht))
  · rw [funext (mehlerAmp_of_ne hν)]
    have hc : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => ν * t) := contDiff_const.mul contDiff_id
    have h : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => 4 * Real.pi * Real.sinh (ν * t)) :=
      contDiff_const.mul (Real.contDiff_sinh.comp hc)
    exact contDiffOn_const.div h.contDiffOn (fun t ht =>
      mul_ne_zero (by positivity) (sinh_mul_mehler_ne_zero hν ht))

private theorem contDiffOn_mehlerRate_positive (ν : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (mehlerRate ν) (Ioi 0) := by
  by_cases hν : ν = 0
  · subst ν
    rw [funext mehlerRate_zero]
    have h : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => 4 * t) :=
      contDiff_const.mul contDiff_id
    exact contDiffOn_const.div h.contDiffOn (fun t ht => mul_ne_zero four_ne_zero (ne_of_gt ht))
  · rw [funext (mehlerRate_of_ne hν)]
    have hc : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => ν * t) := contDiff_const.mul contDiff_id
    have hn : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => ν * Real.cosh (ν * t)) :=
      contDiff_const.mul (Real.contDiff_cosh.comp hc)
    have hd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => 4 * Real.sinh (ν * t)) :=
      contDiff_const.mul (Real.contDiff_sinh.comp hc)
    exact hn.contDiffOn.div hd.contDiffOn (fun t ht =>
      mul_ne_zero four_ne_zero (sinh_mul_mehler_ne_zero hν ht))

private theorem contDiff_plane_coord (j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 2 → ℝ => z j) :=
  contDiff_apply ℝ (fun _ : Fin 2 => ℝ) j

private theorem contDiffOn_mehlerKernel_positive (ν : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => mehlerKernel ν p.1 p.2)
      (Ioi 0 ×ˢ univ) := by
  have htime : MapsTo (Prod.fst : ℝ × (Fin 2 → ℝ) → ℝ) (Ioi 0 ×ˢ univ) (Ioi 0) :=
    fun _ hp => hp.1
  have ha := (contDiffOn_mehlerAmp_positive ν).comp contDiff_fst.contDiffOn htime
  have hb := (contDiffOn_mehlerRate_positive ν).comp contDiff_fst.contDiffOn htime
  have hsq : ContDiff ℝ (⊤ : ℕ∞) planeSq :=
    ((contDiff_plane_coord 0).pow 2).add ((contDiff_plane_coord 1).pow 2)
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => planeSq p.2) :=
    hsq.comp contDiff_snd
  exact ha.mul (Real.contDiff_exp.comp_contDiffOn (hb.mul hs.contDiffOn).neg)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X : E →ₗ[ℝ] E} (hX : ∀ u v : E, inner ℝ (X u) v = -inner ℝ u (X v))

private theorem contDiffOn_stationaryMehlerFTheta_backward_test
    (b : ℝ) (x : Fin 2 → ℝ) (w : OneFormVal E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => stationaryMehlerFTheta X hX p.1 x b p.2 w)
      (Iio b ×ˢ univ) := by
  simp only [stationaryMehlerFTheta_apply]
  refine ContDiffOn.sum fun i _ => ?_
  let ν := rotEigVal X hX i
  let e := rotEigBasis X hX i
  have hLag : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => b - p.1) :=
    contDiff_const.sub contDiff_fst
  have hArg : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => (b - p.1, p.2 - x)) :=
    hLag.prodMk (contDiff_snd.sub contDiff_const)
  have hmaps : MapsTo (fun p : ℝ × (Fin 2 → ℝ) => (b - p.1, p.2 - x))
      (Iio b ×ˢ univ) (Ioi 0 ×ˢ univ) := fun _ h => ⟨sub_pos.mpr h.1, mem_univ _⟩
  have hK := (contDiffOn_mehlerKernel_positive ν).comp hArg.contDiffOn hmaps
  have hExp : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => Real.exp (2 * ν * (b - p.1))) :=
    Real.contDiff_exp.comp (contDiff_const.mul hLag)
  let ang (p : ℝ × (Fin 2 → ℝ)) := ν / 2 * (p.2 0 * x 1 - p.2 1 * x 0)
  have hAng : ContDiff ℝ (⊤ : ℕ∞) ang := contDiff_const.mul
    ((((contDiff_plane_coord 0).comp contDiff_snd).mul contDiff_const).sub
      (((contDiff_plane_coord 1).comp contDiff_snd).mul contDiff_const))
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun p => Real.cos (ang p) • e) :=
    (Real.contDiff_cos.comp hAng).smul (contDiff_const (c := e))
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun p => Real.sin (ang p) • blockJ e) :=
    (Real.contDiff_sin.comp hAng).smul (contDiff_const (c := blockJ e))
  have hPhase : ContDiff ℝ (⊤ : ℕ∞) (fun p => inner ℝ e w •
      (Real.cos (ang p) • e - Real.sin (ang p) • blockJ e)) :=
    (contDiff_const (c := inner ℝ e w)).smul (hc.sub hs)
  exact (hExp.contDiffOn.mul hK).smul hPhase.contDiffOn

/-- The adjoint phased Mehler column at fixed terminal data is jointly smooth in source
time and source position at every positive lag. -/
theorem contDiffOn_adjoint_stationaryMehlerFTheta_column
    (b : ℝ) (x : Fin 2 → ℝ) (w : OneFormVal E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      (stationaryMehlerFTheta X hX p.1 p.2 b x).adjoint w) (Iio b ×ˢ univ) := by
  simpa only [adjoint_stationaryMehlerFTheta] using
    contDiffOn_stationaryMehlerFTheta_backward_test hX b x w

/-- Spatial smoothness of the adjoint column at a fixed positive lag. -/
theorem contDiff_adjoint_stationaryMehlerFTheta_column
    {s b : ℝ} (hs : s < b) (x : Fin 2 → ℝ) (w : OneFormVal E) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => (stationaryMehlerFTheta X hX s z b x).adjoint w) := by
  let g (z : Fin 2 → ℝ) := (s, z)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_const.prodMk contDiff_id
  have hm (z : Fin 2 → ℝ) : g z ∈ Iio b ×ˢ (univ : Set (Fin 2 → ℝ)) := ⟨hs, mem_univ z⟩
  have h := (contDiffOn_adjoint_stationaryMehlerFTheta_column hX b x w).comp_contDiff hg hm
  simpa only [Function.comp_def, g] using h

/-- The source-time derivative of the adjoint phased Mehler test is jointly continuous
up to the ends of every closed slab contained in the positive-lag domain. -/
theorem continuousOn_deriv_adjoint_stationaryMehlerFTheta_column
    (b : ℝ) (x : Fin 2 → ℝ) (w : OneFormVal E) :
    ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      deriv (fun s => (stationaryMehlerFTheta X hX s p.2 b x).adjoint w) p.1)
      (Iio b ×ˢ univ) := by
  let f (p : ℝ × (Fin 2 → ℝ)) := (stationaryMehlerFTheta X hX p.1 p.2 b x).adjoint w
  have h := contDiffOn_adjoint_stationaryMehlerFTheta_column hX b x w
  have hopen : IsOpen (Iio b ×ˢ (univ : Set (Fin 2 → ℝ))) := isOpen_Iio.prod isOpen_univ
  have hF : ContinuousOn (fun p => fderiv ℝ f p (1, 0)) (Iio b ×ˢ univ) :=
    (h.continuousOn_fderiv_of_isOpen hopen (by simp)).clm_apply continuousOn_const
  apply hF.congr
  intro p hp
  have hLine : HasDerivAt (fun s : ℝ => (s, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hd : DifferentiableAt ℝ f p :=
    (h.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp)
  exact (hd.hasFDerivAt.comp_hasDerivAt p.1 hLine).deriv

end YangMillsGlobal
