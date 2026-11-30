/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.YMFlow.Defs
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.YMFlow.Gauge.TemporalGauge
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module

/-! # The spatial product identity for the transported flat heat parametrix -/

public section

open scoped ContDiff Topology

namespace YangMillsGlobal

open Set

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem parametrix_torusPartial_smul {f : Torus2 → ℝ} {u : Torus2 → E}
    (hf : ContDiff ℝ 1 (f ∘ torusProj)) (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => f y • u y) x =
      torusPartial j f x • u x + f x • torusPartial j u x := by
  obtain ⟨p, rfl⟩ := torusProj_surjective x
  have hfd := hf.differentiable (by simp) p
  have hud := hu.differentiable (by simp) p
  have hDeriv := hfd.hasFDerivAt.smul hud.hasFDerivAt
  change HasFDerivAt ((fun y => f y • u y) ∘ torusProj) _ p at hDeriv
  have hd : DifferentiableAt ℝ ((fun y => f y • u y) ∘ torusProj) p :=
    hDeriv.differentiableAt
  rw [torusPartial_torusProj hd, hDeriv.fderiv,
    torusPartial_torusProj hfd, torusPartial_torusProj hud]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, Function.comp_apply]
  abel

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem parametrix_covD_add (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔤) {u v : Torus2 → E}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    covD act A j (fun y => u y + v y) x = covD act A j u x + covD act A j v x := by
  obtain ⟨p, rfl⟩ := torusProj_surjective x
  have hud := hu.differentiable (by simp) p
  have hvd := hv.differentiable (by simp) p
  have hDeriv := hud.hasFDerivAt.add hvd.hasFDerivAt
  change HasFDerivAt ((fun y => u y + v y) ∘ torusProj) _ p at hDeriv
  have hd : DifferentiableAt ℝ ((fun y => u y + v y) ∘ torusProj) p :=
    hDeriv.differentiableAt
  simp only [covD, map_add]
  rw [torusPartial_torusProj hd, hDeriv.fderiv,
    torusPartial_torusProj hud, torusPartial_torusProj hvd]
  simp only [add_apply]
  abel

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
/-- The covariant derivative obeys the scalar product rule on the torus. -/
theorem covD_smul_of_contDiff (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤)
    {f : Torus2 → ℝ} {u : Torus2 → E}
    (hf : ContDiff ℝ 1 (f ∘ torusProj)) (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    covD act A j (fun y => f y • u y) x =
      torusPartial j f x • u x + f x • covD act A j u x := by
  simp only [covD, parametrix_torusPartial_smul hf hu, map_smul, smul_add,
    add_assoc]

private theorem parametrix_contDiff_torusPartial {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Torus2 → F} (hf : ContDiff ℝ 2 (f ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ 1 (torusPartial j f ∘ torusProj) := by
  have hd := (hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiable (by simp)
  rw [show torusPartial j f ∘ torusProj = fun p =>
      fderiv ℝ (f ∘ torusProj) p (Pi.single j 1) from
    funext fun p => torusPartial_torusProj (hd p) j]
  exact (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

/-- Covariant Laplacian of a scalar amplitude times the transported field. -/
theorem covLap_smul_of_contDiff (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} {f : Torus2 → ℝ} {u : Torus2 → E}
    (hA : ContDiff ℝ 1 (A ∘ torusProj))
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (x : Torus2) :
    covLap act A (fun y => f y • u y) x =
      flatLap f x • u x + f x • covLap act A u x +
        ∑ j : Fin 2, (2 * torusPartial j f x) • covD act A j u x := by
  have hf₁ : ContDiff ℝ 1 (f ∘ torusProj) := hf.of_le (by norm_num)
  have hu₁ : ContDiff ℝ 1 (u ∘ torusProj) := hu.of_le (by norm_num)
  have hTerm (j : Fin 2) :
      covD act A j (covD act A j (fun y => f y • u y)) x =
        torusPartial j (torusPartial j f) x • u x +
          f x • covD act A j (covD act A j u) x +
            (2 * torusPartial j f x) • covD act A j u x := by
    have hDf := parametrix_contDiff_torusPartial hf j
    have hDu : ContDiff ℝ 1 (covD act A j u ∘ torusProj) :=
      contDiff_covD_comp_torusProj act hA (by simpa only [one_add_one_eq_two] using hu) j
    have hProd : covD act A j (fun y => f y • u y) =
        fun y => torusPartial j f y • u y + f y • covD act A j u y :=
      funext (covD_smul_of_contDiff act A hf₁ hu₁ j)
    have hLeft : ContDiff ℝ 1 ((fun y => torusPartial j f y • u y) ∘ torusProj) :=
      hDf.smul hu₁
    have hRight : ContDiff ℝ 1 ((fun y => f y • covD act A j u y) ∘ torusProj) :=
      hf₁.smul hDu
    rw [hProd, parametrix_covD_add act A hLeft hRight,
      covD_smul_of_contDiff act A hDf hu₁, covD_smul_of_contDiff act A hf₁ hDu,
      mul_smul, two_smul]
    abel
  simp only [flatLap, covLap, Fin.sum_univ_two, hTerm, add_smul, smul_add]
  abel

private theorem parametrix_flatLap_mul {f g : Torus2 → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (hg : ContDiff ℝ 2 (g ∘ torusProj))
    (x : Torus2) :
    flatLap (fun y => f y * g y) x =
      flatLap f x * g x + f x * flatLap g x +
        ∑ j : Fin 2, 2 * torusPartial j f x * torusPartial j g x := by
  have hA : ContDiff ℝ 1 ((fun _ : Torus2 => (0 : OneFormVal ℝ)) ∘ torusProj) :=
    contDiff_const
  have hzero (j : Fin 2) (u : Torus2 → ℝ) :
      covD (𝔤 := ℝ) (E := ℝ) 0 (fun _ => 0) j u = torusPartial j u := by
    funext y
    simp [covD]
  have hp := covLap_smul_of_contDiff (𝔤 := ℝ) (E := ℝ) 0 hA hf hg x
  simpa only [covLap, flatLap, hzero, smul_eq_mul] using hp

/-- Pointwise residual of a transported flat heat amplitude with a spatial cutoff.
The radial transport equation is used only where the cutoff is nonzero. -/
theorem exists_hasDerivAt_cutoffTransport_residual
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔤}
    {H : ℝ → Torus2 → ℝ} {χ : Torus2 → ℝ} {U : ℝ → Torus2 → E}
    {t : ℝ} {x : Torus2} {dU : E} (v : Fin 2 → ℝ)
    (hA : ContDiff ℝ 1 (A ∘ torusProj))
    (hH : ContDiff ℝ 2 (H t ∘ torusProj)) (hχ : ContDiff ℝ 2 (χ ∘ torusProj))
    (hU : ContDiff ℝ 2 (U t ∘ torusProj))
    (hHeat : HasDerivAt (fun r => H r x) (flatLap (H t) x) t)
    (hTime : HasDerivAt (fun r => U r x) dU t)
    (hRadial : χ x ≠ 0 → dU = -∑ j : Fin 2, v j • covD act A j (U t) x) :
    ∃ d, HasDerivAt (fun r => (H r x * χ x) • U r x) d t ∧
      d - covLap act A (fun y => (H t y * χ y) • U t y) x =
        -(∑ j : Fin 2, (2 * torusPartial j (H t) x * torusPartial j χ x) • U t x) -
          (H t x * flatLap χ x) • U t x -
          (H t x * χ x) • covLap act A (U t) x -
          ∑ j : Fin 2,
            (2 * H t x * torusPartial j χ x +
              χ x * (2 * torusPartial j (H t) x + H t x * v j)) •
              covD act A j (U t) x := by
  let q : Torus2 → ℝ := fun y => H t y * χ y
  have hq : ContDiff ℝ 2 (q ∘ torusProj) := hH.mul hχ
  have hGrad (j : Fin 2) :
      torusPartial j q x =
        torusPartial j (H t) x * χ x + H t x * torusPartial j χ x := by
    simpa only [q, smul_eq_mul] using parametrix_torusPartial_smul
      (hH.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) (hχ.of_le (by norm_num)) j x
  have hdU : (H t x * χ x) • dU =
      -(H t x * χ x) • ∑ j : Fin 2, v j • covD act A j (U t) x := by
    by_cases h : χ x = 0
    · simp [h]
    · rw [hRadial h, smul_neg, neg_smul]
  refine ⟨(H t x * χ x) • dU + (flatLap (H t) x * χ x) • U t x,
    (hHeat.mul_const (χ x)).smul hTime, ?_⟩
  rw [covLap_smul_of_contDiff act hA hq hU, hdU]
  have hLap : flatLap q x = flatLap (H t) x * χ x + H t x * flatLap χ x +
      ∑ j : Fin 2, 2 * torusPartial j (H t) x * torusPartial j χ x :=
    parametrix_flatLap_mul hH hχ x
  simp only [hLap, hGrad, Fin.sum_univ_two, q]
  module

/-- The actual torus heat amplitude satisfies the pointwise flat equation at positive time. -/
theorem hasDerivAt_torusHeatKernel_eq_flatLap {t : ℝ} (ht : 0 < t) (x : Torus2) :
    HasDerivAt (fun r => torusHeatKernel r x) (flatLap (torusHeatKernel t) x) t := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hs : ContDiffOn ℝ 1 (fun r => torusHeatKernel r (torusProj y)) (Ioi 0) :=
    (contDiffOn_torusHeatKernel_lift.of_le (by simp)).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun r hr => ⟨hr, mem_univ _⟩)
  have hd := (hs.contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by simp) |>.hasDerivAt
  rw [deriv_torusHeatKernel_eq_sum_torusPartial ht] at hd
  exact hd

section RayTransport

/-- Spatial contraction along the based spacetime ray with the temporal component zero.
The parameter runs from zero to one and the spacetime displacement is `(lag, δ)`. -/
@[expose] noncomputable def connectionAlongRay (B : ℝ → Torus2 → OneFormVal 𝔤)
    (s : ℝ) (y : Fin 2 → ℝ) (lag : ℝ) (δ : Fin 2 → ℝ) (r : ℝ) : 𝔤 :=
  ∑ j : Fin 2, δ j • B (s + r * lag) (torusProj (y + r • δ)) j

omit [FiniteDimensional ℝ 𝔤] in
private theorem continuousOn_connectionAlongRay
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s lag : ℝ} (hLag : 0 ≤ lag)
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s (s + lag) ×ˢ univ)) (y δ : Fin 2 → ℝ) :
    ContinuousOn (connectionAlongRay B s y lag δ) (Icc 0 1) := by
  let ray (r : ℝ) := (s + r * lag, y + r • δ)
  have hc : Continuous ray :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.smul continuous_const))
  have hMaps : MapsTo ray (Icc 0 1) (Icc s (s + lag) ×ˢ univ) := fun r hr =>
    ⟨⟨le_add_of_nonneg_right (mul_nonneg hr.1 hLag),
      add_le_add le_rfl (by simpa using mul_le_mul_of_nonneg_right hr.2 hLag)⟩, mem_univ _⟩
  have hAlong : ContinuousOn (fun r => B (s + r * lag) (torusProj (y + r • δ))) (Icc 0 1) :=
    hB.comp hc.continuousOn hMaps
  have hCoord (j : Fin 2) :
      ContinuousOn (fun r => B (s + r * lag) (torusProj (y + r • δ)) j) (Icc 0 1) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp_continuousOn hAlong
  apply (((hCoord 0).const_smul (δ 0)).add ((hCoord 1).const_smul (δ 1))).congr
  intro r _
  simp only [connectionAlongRay, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply]

/-- Given a continuous connection on a slab, the actual left transport ODE has
an isometric solution from the identity on the based ray. The solution is
unique on the parameter interval. -/
theorem exists_isometric_transport_alongRay
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s lag : ℝ} (hLag : 0 ≤ lag)
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s (s + lag) ×ˢ univ)) (y δ : Fin 2 → ℝ) :
    ∃ P : ℝ → E →L[ℝ] E, P 0 = ContinuousLinearMap.id ℝ E ∧
      (∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt P
        ((-act.toContinuousBilinearMap (connectionAlongRay B s y lag δ r)).comp (P r))
        (Icc 0 1) r) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ u v : E, inner ℝ (P r u) (P r v) = inner ℝ u v) ∧
      (∀ Q : ℝ → E →L[ℝ] E, Q 0 = ContinuousLinearMap.id ℝ E →
        (∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Q
          ((-act.toContinuousBilinearMap (connectionAlongRay B s y lag δ r)).comp (Q r))
          (Icc 0 1) r) → EqOn P Q (Icc 0 1)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let K (r : ℝ) : E →L[ℝ] E :=
    -act.toContinuousBilinearMap (connectionAlongRay B s y lag δ r)
  let L (r : ℝ) := ContinuousLinearMap.compL ℝ E E E (K r)
  have hK : ContinuousOn K (Icc 0 1) :=
    (act.toContinuousBilinearMap.continuous.comp_continuousOn
      (continuousOn_connectionAlongRay hLag hB y δ)).neg
  have hL : ContinuousOn L (Icc 0 1) :=
    (ContinuousLinearMap.compL ℝ E E E).continuous.comp_continuousOn hK
  obtain ⟨P, hInit, hP⟩ := TemporalGauge.exists_linearODE_Icc_of_continuousOn
    zero_le_one L hL (ContinuousLinearMap.id ℝ E)
  refine ⟨P, hInit, hP, ?_, fun Q hQ0 hQ => ?_⟩
  · intro r hr u v
    have hEval (w : E) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt (fun a => P a w)
          (-(act (connectionAlongRay B s y lag δ τ)) (P τ w)) (Icc 0 1) τ := by
      simpa [L, K] using (hP τ hτ).clm_apply (hasDerivWithinAt_const τ (Icc 0 1) w)
    have hInner (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt (fun a => inner ℝ (P a u) (P a v)) 0 (Icc 0 1) τ := by
      simpa only [inner_neg_left, inner_neg_right, hSkew, neg_neg, add_neg_cancel, neg_add_cancel]
        using (hEval u τ hτ).inner ℝ (hEval v τ hτ)
    exact TemporalGauge.linearODE_Icc_unique (fun _ => (0 : ℝ →L[ℝ] ℝ))
      continuousOn_const (fun a => inner ℝ (P a u) (P a v)) (fun _ => inner ℝ u v)
      (by simpa using hInner)
      (by simpa using fun a (_ : a ∈ Icc (0 : ℝ) 1) =>
        hasDerivWithinAt_const a (Icc 0 1) (inner ℝ u v))
      (by simp [hInit]) hr
  · exact TemporalGauge.linearODE_Icc_unique L hL P Q hP hQ (hInit.trans hQ0.symm)

end RayTransport

end YangMillsGlobal

end
