/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerRemainder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Joint regularity of the actual localized Mehler remainder

The regularity and support hypotheses for the interior and terminal Duhamel
pairings of the actual remainder in TeX L5946 and L5969–5975.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace YangMillsGlobal

private theorem contDiffOn_mehlerAmp_rate_positive (lam : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (mehlerAmp lam) (Ioi 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (mehlerRate lam) (Ioi 0) := by
  by_cases hlam : lam = 0
  · subst lam
    rw [show mehlerAmp 0 = (fun t => 1 / (4 * Real.pi * t)) from funext mehlerAmp_zero,
      show mehlerRate 0 = (fun t => 1 / (4 * t)) from funext mehlerRate_zero]
    exact ⟨contDiffOn_const.div (contDiffOn_const.mul contDiffOn_id)
      (fun t ht => mul_ne_zero (mul_ne_zero four_ne_zero Real.pi_ne_zero) (ne_of_gt ht)),
      contDiffOn_const.div (contDiffOn_const.mul contDiffOn_id)
        (fun t ht => mul_ne_zero four_ne_zero (ne_of_gt ht))⟩
  · have hmul : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => lam * t) :=
      contDiff_const.mul contDiff_id
    have hsinh : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.sinh (lam * t)) :=
      Real.contDiff_sinh.comp hmul
    have hcosh : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.cosh (lam * t)) :=
      Real.contDiff_cosh.comp hmul
    have hsinhn (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : Real.sinh (lam * t) ≠ 0 := fun h =>
      mul_ne_zero hlam (ne_of_gt ht) (Real.sinh_injective (h.trans Real.sinh_zero.symm))
    rw [show mehlerAmp lam = (fun t => lam / (4 * Real.pi * Real.sinh (lam * t))) from
      funext (mehlerAmp_of_ne hlam),
      show mehlerRate lam = (fun t => lam * Real.cosh (lam * t) / (4 * Real.sinh (lam * t))) from
        funext (mehlerRate_of_ne hlam)]
    exact ⟨contDiffOn_const.div (contDiffOn_const.mul hsinh.contDiffOn)
      (fun t ht => mul_ne_zero (mul_ne_zero four_ne_zero Real.pi_ne_zero) (hsinhn t ht)),
      (contDiffOn_const.mul hcosh.contDiffOn).div (contDiffOn_const.mul hsinh.contDiffOn)
        (fun t ht => mul_ne_zero four_ne_zero (hsinhn t ht))⟩

private theorem contDiffOn_mehlerKernel_positive (lam : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => mehlerKernel lam p.1 p.2)
      (Ioi 0 ×ˢ univ) := by
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (planeSq : (Fin 2 → ℝ) → ℝ) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 2 → ℝ => x 0 ^ 2 + x 1 ^ 2)
    exact ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).pow 2).add
      ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).pow 2)
  obtain ⟨hAmp, hRate⟩ := contDiffOn_mehlerAmp_rate_positive lam
  have hf : MapsTo (Prod.fst : ℝ × (Fin 2 → ℝ) → ℝ)
      (Ioi 0 ×ˢ univ) (Ioi 0) := fun _ hp => hp.1
  have ha := hAmp.comp contDiffOn_fst hf
  have hb := hRate.comp contDiffOn_fst hf
  exact ha.mul ((hb.mul (hsq.comp contDiff_snd).contDiffOn).neg.exp)

/-- The stationary model column is jointly smooth at positive time. -/
theorem contDiffOn_stationaryMehlerF_column_positive
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : E →ₗ[ℝ] E} (hX : ∀ u v : E, inner ℝ (X u) v = -inner ℝ u (X v))
    (e : OneFormVal E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => stationaryMehlerF X hX p.1 p.2 e)
      (Ioi 0 ×ˢ univ) := by
  simp only [stationaryMehlerF_apply]
  exact ContDiffOn.sum fun i _ =>
    (((contDiffOn_const.mul contDiffOn_fst).exp).mul
      (contDiffOn_mehlerKernel_positive (rotEigVal X hX i))).smul contDiffOn_const

section ActualRemainder

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V) {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
  (hB : IsYMFlowOn S (Icc 0 T) B)

/-- The actual localized time-zero remainder in the Cartesian cover used by its
forced stationary Mehler equation. -/
@[expose] noncomputable def localizedMehlerTimeZeroRemainder
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (y : Fin 2 → ℝ) (e : OneFormVal 𝔤) (ψ χ : (Fin 2 → ℝ) → ℝ)
    (t : ℝ) (z : Fin 2 → ℝ) : OneFormVal 𝔤 :=
  let _ : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
  let x := torusProj (y + z)
  let P := localizedRayTransportOperator (oneFormDiagonalAction S.bracket)
    (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left)
      hB.1.continuousOn ψ y t x
  let X := curvature S (B 0) (torusProj y) 0 1
  χ z • (P.adjoint (Proofs.curvatureKernelTimeZeroTrace q t (torusProj y) x e) -
    stationaryMehlerF (S.bracket X) (S.inner_bracket_left X) t z e)

variable {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
  (hq : IsCovHeatKernelCurv S S.bracket T B q) (y : Fin 2 → ℝ) (e : OneFormVal 𝔤)
  {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
  {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
  (hχ : ContDiff ℝ 2 χ)

include hq hψ hρ hψρ hχ in
/-- The actual cutoff remainder is jointly `C²` on the open positive-time
slab, and hence on every positive closed interior slab. -/
theorem contDiffOn_localizedMehlerTimeZeroRemainder :
    ContDiffOn ℝ 2
      (fun p : ℝ × (Fin 2 → ℝ) => localizedMehlerTimeZeroRemainder S hB q y e ψ χ p.1 p.2)
      (Ioo 0 T ×ˢ univ) := by
  let _ : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
  let adj : (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) →L[ℝ] OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  let D := oneFormDiagonalAction S.bracket
  let P (t : ℝ) (z : Fin 2 → ℝ) := localizedRayTransportOperator D
    (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left)
      hB.1.continuousOn ψ y t (torusProj (y + z))
  let Q (t : ℝ) (z : Fin 2 → ℝ) :=
    Proofs.curvatureKernelTimeZeroTrace q t (torusProj y) (torusProj (y + z)) e
  let X := curvature S (B 0) (torusProj y) 0 1
  have hshift : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => (p.1, y + p.2)) :=
    contDiff_fst.prodMk (contDiff_const.add contDiff_snd)
  have hmap : MapsTo (fun p : ℝ × (Fin 2 → ℝ) => (p.1, y + p.2))
      (Ioo 0 T ×ˢ univ) (Ioo 0 (T - 0) ×ˢ univ) :=
    fun _ hp => ⟨by simpa only [sub_zero] using hp.1, mem_univ _⟩
  have hP : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => P p.1 p.2)
      (Ioo 0 T ×ˢ univ) := by
    simpa only [P, sub_zero, Function.comp_def] using
      (contDiffOn_localizedRayTransportOperator D
        (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left)
        hB.1 y hψ hρ hψρ).comp hshift.contDiffOn hmap
  have hQ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => Q p.1 p.2)
      (Ioo 0 T ×ˢ univ) := by
    intro p hp
    have ha : 0 < p.1 / 2 := half_pos hp.1.1
    have hp2 : p.1 / 2 < p.1 := half_lt_self hp.1.1
    have hc := (Proofs.isClassicalSolOn_curvatureKernelTimeZeroTrace_column S hB hq
      ha (hp2.trans hp.1.2) le_rfl (torusProj y) e).1
    have hc' : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => Q p.1 p.2)
        (Ioo (p.1 / 2) T ×ˢ univ) :=
      hc.comp hshift.contDiffOn (fun _ hr => ⟨Ioo_subset_Icc_self hr.1, mem_univ _⟩)
    exact (hc'.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨⟨hp2, hp.1.2⟩, mem_univ _⟩)).contDiffWithinAt
  have hM := (contDiffOn_stationaryMehlerF_column_positive (S.inner_bracket_left X) e).mono
    (prod_mono_left (fun _ ht => ht.1) : Ioo 0 T ×ˢ univ ⊆ Ioi 0 ×ˢ univ)
  have hSub : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) =>
        adj (P p.1 p.2) (Q p.1 p.2) - stationaryMehlerF (S.bracket X)
          (S.inner_bracket_left X) p.1 p.2 e) (Ioo 0 T ×ˢ univ) :=
    ((adj.contDiff.comp_contDiffOn hP).clm_apply hQ).sub hM
  exact ((hχ.comp contDiff_snd).contDiffOn).smul (hSub.of_le (by simp))

/-- The same cutoff supports every time slice of the actual remainder. -/
theorem tsupport_localizedMehlerTimeZeroRemainder_subset (t : ℝ) :
    tsupport (localizedMehlerTimeZeroRemainder S hB q y e ψ χ t) ⊆ tsupport χ := by
  unfold localizedMehlerTimeZeroRemainder
  exact tsupport_smul_subset_left χ _

include hq hψ hρ hψρ hχ in
/-- The time derivative of the actual cutoff remainder is jointly continuous
on the open positive-time slab. -/
theorem continuousOn_deriv_localizedMehlerTimeZeroRemainder :
    ContinuousOn
      (fun p : ℝ × (Fin 2 → ℝ) =>
        deriv (fun r => localizedMehlerTimeZeroRemainder S hB q y e ψ χ r p.2) p.1)
      (Ioo 0 T ×ˢ univ) := by
  let u (p : ℝ × (Fin 2 → ℝ)) := localizedMehlerTimeZeroRemainder S hB q y e ψ χ p.1 p.2
  have ho : IsOpen (Ioo (0 : ℝ) T ×ˢ (univ : Set (Fin 2 → ℝ))) := isOpen_Ioo.prod isOpen_univ
  have hu : ContDiffOn ℝ 2 u (Ioo 0 T ×ˢ univ) :=
    contDiffOn_localizedMehlerTimeZeroRemainder S hB hq y e hψ hρ hψρ hχ
  refine ((hu.continuousOn_fderiv_of_isOpen ho (by norm_num)).clm_apply
    (continuousOn_const (c := ((1 : ℝ), (0 : Fin 2 → ℝ))))).congr ?_
  intro p hp
  have hline : HasDerivAt (fun r : ℝ => (r, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hd := (hu.contDiffAt (ho.mem_nhds hp)).differentiableAt (by norm_num)
  exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq p.1 hline rfl).deriv

/-- The time derivative shares the common support of the time slices. -/
theorem tsupport_deriv_localizedMehlerTimeZeroRemainder_subset (t : ℝ) :
    tsupport (fun z => deriv (fun r => localizedMehlerTimeZeroRemainder S hB q y e ψ χ r z) t) ⊆
      tsupport χ := by
  refine closure_minimal (fun z hz => ?_) isClosed_closure
  by_contra hzχ
  have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hzχ
  apply hz
  simp only [localizedMehlerTimeZeroRemainder, hχ0, zero_smul, deriv_const]

end ActualRemainder

section GenericActualRemainder

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
  (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
  {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
  (hB : IsYMFlowOn S (Icc 0 T) B)

@[expose] noncomputable def localizedMehlerTimeZeroRemainderSkew
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E)
    (y : Fin 2 → ℝ) (e : OneFormVal E) (ψ χ : (Fin 2 → ℝ) → ℝ)
    (t : ℝ) (z : Fin 2 → ℝ) : OneFormVal E :=
  let _ : CompleteSpace (OneFormVal E) := FiniteDimensional.complete ℝ (OneFormVal E)
  let x := torusProj (y + z)
  let P := localizedRayTransportOperator (oneFormDiagonalAction act)
    (oneFormDiagonalAction_inner_skew act hskew) hB.1.continuousOn ψ y t x
  let X₀ := curvature S (B 0) (torusProj y) 0 1
  χ z • (P.adjoint (Proofs.curvatureKernelTimeZeroTrace q t (torusProj y) x e) -
    stationaryMehlerF (act X₀) (hskew X₀) t z e)

variable {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
  (hq : IsCovHeatKernelCurv S act T B q) (y : Fin 2 → ℝ) (e : OneFormVal E)
  {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
  {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
  (hχ : ContDiff ℝ 2 χ)

include hq hψ hρ hψρ hχ in
theorem contDiffOn_localizedMehlerTimeZeroRemainderSkew :
    ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) =>
      localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ p.1 p.2)
      (Ioo 0 T ×ˢ univ) := by
  let _ : CompleteSpace (OneFormVal E) := FiniteDimensional.complete ℝ (OneFormVal E)
  let adj : (OneFormVal E →L[ℝ] OneFormVal E) →L[ℝ] OneFormVal E →L[ℝ] OneFormVal E :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  let D := oneFormDiagonalAction act
  let P (t : ℝ) (z : Fin 2 → ℝ) := localizedRayTransportOperator D
    (oneFormDiagonalAction_inner_skew act hskew) hB.1.continuousOn ψ y t (torusProj (y + z))
  let Q (t : ℝ) (z : Fin 2 → ℝ) :=
    Proofs.curvatureKernelTimeZeroTrace q t (torusProj y) (torusProj (y + z)) e
  let X₀ := curvature S (B 0) (torusProj y) 0 1
  let X := act X₀
  let hX := hskew X₀
  have hshift : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => (p.1, y + p.2)) :=
    contDiff_fst.prodMk (contDiff_const.add contDiff_snd)
  have hmap : MapsTo (fun p : ℝ × (Fin 2 → ℝ) => (p.1, y + p.2))
      (Ioo 0 T ×ˢ univ) (Ioo 0 (T - 0) ×ˢ univ) :=
    fun _ hp => ⟨by simpa only [sub_zero] using hp.1, mem_univ _⟩
  have hP : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => P p.1 p.2)
      (Ioo 0 T ×ˢ univ) := by
    simpa only [P, sub_zero, Function.comp_def] using
      (contDiffOn_localizedRayTransportOperator D
        (oneFormDiagonalAction_inner_skew act hskew) hB.1 y hψ hρ hψρ).comp
          hshift.contDiffOn hmap
  have hQ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => Q p.1 p.2)
      (Ioo 0 T ×ˢ univ) := by
    intro p hp
    have ha : 0 < p.1 / 2 := half_pos hp.1.1
    have hp2 : p.1 / 2 < p.1 := half_lt_self hp.1.1
    have hc := (Proofs.isClassicalSolOn_curvatureKernelTimeZeroTrace_column_of_skewAction
      S act hskew hB hq ha (hp2.trans hp.1.2) le_rfl (torusProj y) e).1
    have hc' : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => Q p.1 p.2)
        (Ioo (p.1 / 2) T ×ˢ univ) :=
      hc.comp hshift.contDiffOn (fun _ hr => ⟨Ioo_subset_Icc_self hr.1, mem_univ _⟩)
    exact (hc'.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨⟨hp2, hp.1.2⟩, mem_univ _⟩)).contDiffWithinAt
  have hM := (contDiffOn_stationaryMehlerF_column_positive (hskew X₀) e).mono
    (prod_mono_left (fun _ ht => ht.1) : Ioo 0 T ×ˢ univ ⊆ Ioi 0 ×ˢ univ)
  have hSub : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) =>
        adj (P p.1 p.2) (Q p.1 p.2) - stationaryMehlerF X hX p.1 p.2 e)
      (Ioo 0 T ×ˢ univ) :=
    ((adj.contDiff.comp_contDiffOn hP).clm_apply hQ).sub hM
  exact ((hχ.comp contDiff_snd).contDiffOn).smul (hSub.of_le (by simp))

theorem tsupport_localizedMehlerTimeZeroRemainderSkew_subset
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (y : Fin 2 → ℝ) (e : OneFormVal E) (ψ χ : (Fin 2 → ℝ) → ℝ) (t : ℝ) :
    tsupport (localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ t) ⊆
      tsupport χ := by
  unfold localizedMehlerTimeZeroRemainderSkew
  exact tsupport_smul_subset_left χ _

include hq hψ hρ hψρ hχ in
theorem continuousOn_deriv_localizedMehlerTimeZeroRemainderSkew :
    ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      deriv (fun r => localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ r p.2) p.1)
      (Ioo 0 T ×ˢ univ) := by
  let u (p : ℝ × (Fin 2 → ℝ)) :=
    localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ p.1 p.2
  have ho : IsOpen (Ioo (0 : ℝ) T ×ˢ (univ : Set (Fin 2 → ℝ))) :=
    isOpen_Ioo.prod isOpen_univ
  have hu : ContDiffOn ℝ 2 u (Ioo 0 T ×ˢ univ) :=
    contDiffOn_localizedMehlerTimeZeroRemainderSkew S act hskew hB hq y e hψ hρ hψρ hχ
  refine ((hu.continuousOn_fderiv_of_isOpen ho (by norm_num)).clm_apply
    (continuousOn_const (c := ((1 : ℝ), (0 : Fin 2 → ℝ))))).congr ?_
  intro p hp
  have hline : HasDerivAt (fun r : ℝ => (r, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hd := (hu.contDiffAt (ho.mem_nhds hp)).differentiableAt (by norm_num)
  exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq p.1 hline rfl).deriv

/-- The time derivative shares the cutoff support of every positive-time slice. -/
theorem tsupport_deriv_localizedMehlerTimeZeroRemainderSkew_subset (t : ℝ) :
    tsupport (fun z => deriv
      (fun r => localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ r z) t) ⊆
      tsupport χ := by
  refine closure_minimal (fun z hz => ?_) isClosed_closure
  by_contra hzχ
  have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hzχ
  apply hz
  simp only [localizedMehlerTimeZeroRemainderSkew, hχ0, zero_smul, deriv_const]

end GenericActualRemainder

end YangMillsGlobal

end
