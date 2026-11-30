/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.LocalizedRayTransport
public import YangMillsGlobal.YMFlow.Curvature2d

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughCoefficientBounds
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Curvature variation of partial ray transport

Includes first-variation and curvature commutator identities from TeX L4954–5012.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace YangMillsGlobal

section PartialRay

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Spatial differentiation of transport to a partial ray endpoint. -/
theorem fderiv_transportAlongRay_partialRay
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (bracket X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) (hsT : s < T)
    {lag : ℝ} (hlag : lag ∈ Icc 0 (T - s)) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (δ : Fin 2 → ℝ) (k : Fin 2) :
    let P := transportAlongRay act hSkew hB.continuousOn y lag δ
    DifferentiableAt ℝ (fun w => transportAlongRay act hSkew hB.continuousOn y lag w σ) δ ∧
    fderiv ℝ (fun w => transportAlongRay act hSkew hB.continuousOn y lag w σ) δ
        (Pi.single k 1) =
      σ • ((P σ).comp (actualRayCurvatureIntegral act bracket hSkew hB.continuousOn y
            (σ * lag) k (σ • δ)) -
        (act.toContinuousBilinearMap (B (s + σ * lag) (torusProj (y + σ • δ)) k)).comp (P σ)) := by
  intro P
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hsingle (w : OneFormVal 𝔤) :
      (∑ i : Fin 2, (Pi.single k (1 : ℝ) : Fin 2 → ℝ) i • w i) = w k := by
    fin_cases k <;> simp [Pi.single_apply]
  let S : Set (ℝ × (Fin 2 → ℝ)) := Icc 0 (T - s) ×ˢ univ
  let Q (q : ℝ × (Fin 2 → ℝ)) := transportAlongRay act hSkew hB.continuousOn y q.1 q.2
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hσlag : σ * lag ∈ Icc (0 : ℝ) (T - s) :=
    ⟨mul_nonneg hσ.1 hlag.1, (mul_le_of_le_one_left hlag.1 hσ.2).trans hlag.2⟩
  let p : ℝ × (Fin 2 → ℝ) := (σ * lag, σ • δ)
  let v : ℝ × (Fin 2 → ℝ) := (0, Pi.single k 1)
  have hResc (w : Fin 2 → ℝ) :
      transportAlongRay act hSkew hB.continuousOn y lag w σ = Q (σ * lag, σ • w) 1 := by
    have h := transportAlongRay_rescale act hSkew hB.continuousOn y w hlag hσ h1
    rw [mul_one] at h
    exact h.symm
  have hFun : (fun w => transportAlongRay act hSkew hB.continuousOn y lag w σ) =
      fun w => Q (σ * lag, σ • w) 1 := funext hResc
  have hd := differentiableWithinAt_transportAlongRay_lagWalls act hSkew hB y hsT
    (p := p) hσlag h1
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ × (Fin 2 → ℝ) :=
    (0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod (σ • ContinuousLinearMap.id ℝ (Fin 2 → ℝ))
  have hg : HasFDerivAt (fun w : Fin 2 → ℝ => ((σ * lag, σ • w) : ℝ × (Fin 2 → ℝ))) L δ :=
    (hasFDerivAt_const (𝕜 := ℝ) (σ * lag) δ).prodMk ((hasFDerivAt_id (𝕜 := ℝ) δ).const_smul σ)
  have hd' : HasFDerivWithinAt (fun q => Q q 1)
      (fderivWithin ℝ (fun q => Q q 1) S p) S p := hd.hasFDerivWithinAt
  have hChain : HasFDerivAt (fun w => Q (σ * lag, σ • w) 1)
      ((fderivWithin ℝ (fun q => Q q 1) S p).comp L) δ := by
    simpa only [Function.comp_def] using hd'.comp_hasFDerivAt δ hg
      (Filter.Eventually.of_forall fun w => (show ((σ * lag, σ • w) : ℝ × (Fin 2 → ℝ)) ∈ S
        from ⟨hσlag, mem_univ _⟩))
  refine ⟨by rw [hFun]; exact hChain.differentiableAt, ?_⟩
  have hLv : L (Pi.single k 1) = σ • v := by simp [L, v]
  rw [hFun, hChain.fderiv, ContinuousLinearMap.comp_apply, hLv, map_smul]
  congr 1
  have hmain := adjoint_comp_covariantVariation_transportAlongRay_lagWalls
    act bracket hSkew hBracket hB y hsT (p := p) hσlag v
  change (Q p 1).adjoint.comp (fderivWithin ℝ (fun q => Q q 1) S p v +
      (act.toContinuousBilinearMap (∑ i : Fin 2, (Pi.single k (1 : ℝ) : Fin 2 → ℝ) i •
        B (s + 1 * (σ * lag)) (torusProj (y + (1 : ℝ) • (σ • δ))) i)).comp (Q p 1)) =
    actualRayCurvatureIntegral act bracket hSkew hB.continuousOn y (σ * lag) k (σ • δ) at hmain
  rw [hsingle, one_mul, one_smul] at hmain
  have hinv : (Q p 1).comp (Q p 1).adjoint = ContinuousLinearMap.id ℝ E :=
    (transportAlongRay_adjoint_inverse act hSkew hB.continuousOn y p.2 (r := 1) hσlag h1).2
  have h := congrArg (ContinuousLinearMap.comp (Q p 1)) hmain
  rw [← ContinuousLinearMap.comp_assoc, hinv, ContinuousLinearMap.id_comp] at h
  rw [show P σ = Q p 1 from hResc δ, ← h, add_sub_cancel_right]

end PartialRay

section CurvatureCoordinates

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ 𝔤] in
private theorem fderivWithin_raySlab_apply
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioo s T) (z : Fin 2 → ℝ) (a : ℝ) (w : Fin 2 → ℝ) :
    fderivWithin ℝ (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
        (Icc s T ×ˢ univ) (t, z) (a, w) =
      a • deriv (fun r => B r (torusProj z)) t + fderiv ℝ (B t ∘ torusProj) z w := by
  let f : ℝ × (Fin 2 → ℝ) → OneFormVal 𝔤 := fun q => B q.1 (torusProj q.2)
  have ht' : t ∈ interior (Icc s T) := by rwa [interior_Icc]
  have hn : Icc s T ×ˢ (univ : Set (Fin 2 → ℝ)) ∈ 𝓝 (t, z) :=
    Filter.mem_of_superset
      ((isOpen_interior.prod isOpen_univ).mem_nhds ⟨ht', mem_univ _⟩)
      (prod_mono interior_subset Subset.rfl)
  have hdiff : DifferentiableAt ℝ f (t, z) :=
    (hB.contDiffAt hn).differentiableAt (by simp)
  have hdTime : HasDerivAt (fun r => B r (torusProj z))
      (fderiv ℝ f (t, z) (1, 0)) t := by
    have htLine : HasDerivAt (fun r : ℝ => (r, z)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    simpa only [f, Function.comp_def] using hdiff.hasFDerivAt.comp_hasDerivAt t htLine
  have hdSpace := hdiff.hasFDerivAt.comp z
    ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
  change HasFDerivAt (B t ∘ torusProj) _ z at hdSpace
  have hspace : fderiv ℝ (B t ∘ torusProj) z w = fderiv ℝ f (t, z) (0, w) := by
    rw [hdSpace.fderiv]
    rfl
  have hsplit : ((a, w) : ℝ × (Fin 2 → ℝ)) = a • ((1, 0) : ℝ × (Fin 2 → ℝ)) + (0, w) := by
    ext <;> simp
  change fderivWithin ℝ f (Icc s T ×ˢ univ) (t, z) (a, w) = _
  rw [fderivWithin_of_mem_nhds hn, hsplit, map_add, map_smul, hdTime.deriv, hspace]

omit [FiniteDimensional ℝ 𝔤] in
/-- Differentiating the ray connection in terminal time at fixed displacement
produces only the time derivative of the connection along the ray. -/
theorem fderiv_connectionAlongRay_lag_apply [FiniteDimensional ℝ 𝔤]
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y δ : Fin 2 → ℝ)
    {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) => connectionAlongRay B s y q.1 q.2 r)
        (lag, δ) (1, 0) =
      r • ∑ j : Fin 2, δ j •
        deriv (fun t => B t (torusProj (y + r • δ))) (s + r * lag) j := by
  have ht : s + r * lag ∈ Ioo s T := by
    exact ⟨by linarith [mul_pos hr.1 hlag.1],
      by linarith [mul_le_of_le_one_left hlag.1.le hr.2, hlag.2]⟩
  rw [fderiv_connectionAlongRay_param_apply hB y (p := (lag, δ)) hlag (1, 0)
    (Ioc_subset_Icc_self hr)]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
    fderivWithin_raySlab_apply hB ht (y + r • δ) 1 0, one_smul, map_zero, add_zero]

/-- The actual ray-curvature coefficient separates into the time derivative
and the contraction of the spatial curvature with the ray displacement. -/
private theorem actualRayCoefficient_eq_time_add_curvature_of_mem_Ioo
    (S : YMHSetting n 𝔤 V) {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y : Fin 2 → ℝ) {lag : ℝ} (δ : Fin 2 → ℝ) (j : Fin 2) {r : ℝ}
    (ht : s + r * lag ∈ Ioo s T) :
    let t := s + r * lag
    let x := torusProj (y + r • δ)
    let J := fderivWithin ℝ (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ) (t, y + r • δ)
    (∑ i : Fin 2, (Pi.single j (1 : ℝ) : Fin 2 → ℝ) i • J (lag, δ) i)
      - (∑ i : Fin 2, δ i • J (0, Pi.single j 1) i)
      - S.bracket (∑ i : Fin 2, (Pi.single j (1:ℝ) : Fin 2 → ℝ) i • B t x i)
          (∑ i : Fin 2, δ i • B t x i)
      = lag • deriv (fun r' => B r' x) t j
        + ∑ i, δ i • curvature S (B t) x i j := by
  intro t x J
  let z := y + r • δ
  let L := fderiv ℝ (B t ∘ torusProj) z
  have hJ (a : ℝ) (w : Fin 2 → ℝ) :
      J (a, w) = a • deriv (fun r' => B r' x) t + L w :=
    fderivWithin_raySlab_apply hB ht z a w
  have hslice : ContDiff ℝ (⊤ : ℕ∞) (B t ∘ torusProj) :=
    contDiff_torusLift_slice hB ⟨ht.1.le, ht.2.le⟩
  have hpart (i k : Fin 2) :
      L (Pi.single i 1) k = torusPartial i (fun x => B t x k) x := by
    let Q := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k
    have hQ := Q.hasFDerivAt.comp z (hslice.differentiable (by simp) z).hasFDerivAt
    change HasFDerivAt ((fun y => B t y k) ∘ torusProj) _ z at hQ
    change L (Pi.single i 1) k = torusPartial i (fun x => B t x k) (torusProj z)
    rw [torusPartial_torusProj hQ.differentiableAt i, hQ.fderiv]
    rfl
  have hlin (k : Fin 2) :
      L δ k = ∑ i : Fin 2, δ i • torusPartial i (fun x => B t x k) x := by
    have hd : δ = ∑ i : Fin 2, δ i • (Pi.single i (1 : ℝ) : Fin 2 → ℝ) := by
      funext i
      fin_cases i <;> simp [Pi.single_apply]
    calc
      _ = L (∑ i : Fin 2, δ i • (Pi.single i (1 : ℝ) : Fin 2 → ℝ)) k := congrArg (fun w => L w k) hd
      _ = _ := by
        simp only [Fin.sum_univ_two, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, hpart]
  have hs (q : Fin 2 → 𝔤) : (∑ i : Fin 2, (Pi.single j (1 : ℝ) : Fin 2 → ℝ) i • q i) = q j := by
    fin_cases j <;> simp [Pi.single_apply]
  rw [hs, hs, hJ]
  simp only [PiLp.add_apply, PiLp.smul_apply, hlin, hJ, zero_smul, zero_add, hpart]
  simp only [curvature, Fin.sum_univ_two, map_add, map_smul, smul_add, smul_sub,
    S.bracket_swap (B t x 0) (B t x j), S.bracket_swap (B t x 1) (B t x j)]
  simp only [smul_neg]
  abel

/-- The actual ray-curvature coefficient separates into the time derivative
and the contraction of the spatial curvature with the ray displacement. -/
theorem actualRayCoefficient_eq_time_add_curvature
    (S : YMHSetting n 𝔤 V) {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s))
    (δ : Fin 2 → ℝ) (j : Fin 2) {r : ℝ} (hr : r ∈ Ioc 0 1) :
    let t := s + r * lag
    let x := torusProj (y + r • δ)
    let J := fderivWithin ℝ (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ) (t, y + r • δ)
    (∑ i : Fin 2, (Pi.single j (1 : ℝ) : Fin 2 → ℝ) i • J (lag, δ) i)
      - (∑ i : Fin 2, δ i • J (0, Pi.single j 1) i)
      - S.bracket (∑ i : Fin 2, (Pi.single j (1:ℝ) : Fin 2 → ℝ) i • B t x i)
          (∑ i : Fin 2, δ i • B t x i)
      = lag • deriv (fun r' => B r' x) t j
        + ∑ i, δ i • curvature S (B t) x i j := by
  apply actualRayCoefficient_eq_time_add_curvature_of_mem_Ioo S hB y δ j
  have hlower := mul_pos hr.1 hlag.1
  have hupper : r * lag ≤ lag := mul_le_of_le_one_left hlag.1.le hr.2
  exact ⟨by linarith, by linarith [hlag.2]⟩

/-- The conjugated ray-curvature integral in terms of spatial curvature and
the ordinary time derivative on the open ray, including a terminal lag. -/
theorem actualRayCurvatureIntegral_eq_integral_time_add_curvature_lagWalls
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioc 0 (T - s)) (j : Fin 2) (δ : Fin 2 → ℝ) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let P := transportAlongRay act hSkew hB.continuousOn y lag δ
    actualRayCurvatureIntegral act S.bracket.toContinuousBilinearMap hSkew
        hB.continuousOn y lag j δ =
      ∫ r in (0 : ℝ)..1,
        let t := s + r * lag
        let x := torusProj (y + r • δ)
        r • (P r).adjoint.comp ((act.toContinuousBilinearMap
          (lag • deriv (fun r' => B r' x) t j + ∑ i, δ i • curvature S (B t) x i j)).comp
            (P r)) := by
  dsimp only
  unfold actualRayCurvatureIntegral actualRayCurvatureIntegrand
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  simp only [connectionAlongRay, LinearMap.toContinuousBilinearMap_apply]
  have hlow := mul_pos hr.1 hlag.1
  have hhigh : r * lag < lag := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hr.2 hlag.1
  have ht : s + r * lag ∈ Ioo s T := ⟨by linarith, by linarith [hlag.2]⟩
  rw [actualRayCoefficient_eq_time_add_curvature_of_mem_Ioo S hB y δ j ht]

/-- The conjugated ray-curvature integral in terms of spatial curvature and
the ordinary time derivative along the lifted ray. -/
theorem actualRayCurvatureIntegral_eq_integral_time_add_curvature
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) (j : Fin 2) (δ : Fin 2 → ℝ) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let P := transportAlongRay act hSkew hB.continuousOn y lag δ
    actualRayCurvatureIntegral act S.bracket.toContinuousBilinearMap hSkew
        hB.continuousOn y lag j δ =
      ∫ r in (0 : ℝ)..1,
        let t := s + r * lag
        let x := torusProj (y + r • δ)
        r • (P r).adjoint.comp ((act.toContinuousBilinearMap
          (lag • deriv (fun r' => B r' x) t j + ∑ i, δ i • curvature S (B t) x i j)).comp (P r)) :=
  actualRayCurvatureIntegral_eq_integral_time_add_curvature_lagWalls
    S act hSkew hB y (Ioo_subset_Ioc_self hlag) j δ

end CurvatureCoordinates

section CurvatureTrace

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- On a Yang–Mills flow, the covariant trace of the mixed ray curvature
coefficient is the negative contraction of the time derivative with the
unscaled ray displacement. -/
theorem sum_covD_rayCurvatureCoefficient_of_isYMFlowOn
    {S : YMHSetting n 𝔤 V} {I : Set ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S I B) {t : ℝ} (ht : t ∈ interior I)
    (lag : ℝ) (δ : Fin 2 → ℝ) (x : Torus2) :
    (∑ k : Fin 2, covD S.bracket (B t) k
        (fun z => lag • (deriv (fun r => B r z) t) k +
          ∑ i : Fin 2, δ i • curvature S (B t) z i k) x) =
      -∑ i : Fin 2, δ i • (deriv (fun r => B r x) t) i := by
  let A := B t
  let C := covDivCurvature S A
  let F (i k : Fin 2) (y : Torus2) := curvature S A y i k
  have hd (y : Torus2) : deriv (fun r => B r y) t = -C y := (hB.2 t ht y).deriv
  have hA : ContDiff ℝ 3 (A ∘ torusProj) :=
    contDiff_torusLift_slice (hB.1.of_le (by simp)) (interior_subset ht)
  have hA1 : ContDiff ℝ 1 (A ∘ torusProj) := hA.of_le (by norm_num)
  have hF2 (i j : Fin 2) : ContDiff ℝ 2 (F i j ∘ torusProj) :=
    contDiff_curvature S (m := 2) (by simpa only [show (2 : ℕ∞ω) + 1 = 3 by norm_num]
      using hA) i j
  have hF1 (i j : Fin 2) : ContDiff ℝ 1 (F i j ∘ torusProj) := (hF2 i j).of_le (by norm_num)
  have hC (j : Fin 2) : ContDiff ℝ 1 ((fun y => C y j) ∘ torusProj) := by
    fin_cases j
    · change ContDiff ℝ 1 ((fun y => C y 0) ∘ torusProj)
      rw [show (fun y => C y 0) = covD S.bracket A 1 (F 0 1) from
        funext (covDivCurvature_apply_zero S A)]
      exact contDiff_covD_comp_torusProj S.bracket hA1 (hF2 0 1) 1
    · change ContDiff ℝ 1 ((fun y => C y 1) ∘ torusProj)
      rw [show (fun y => C y 1) = fun y => -covD S.bracket A 0 (F 0 1) y from
        funext (covDivCurvature_apply_one S A)]
      exact (contDiff_covD_comp_torusProj S.bracket hA1 (hF2 0 1) 0).neg
  have hcm (c : ℝ) {u : Torus2 → 𝔤} (hu : ContDiff ℝ 1 (u ∘ torusProj)) (j : Fin 2) :
      covD S.bracket A j (fun y => c • u y) x = c • covD S.bracket A j u x := by
    simpa only [torusPartial, deriv_const, zero_smul, zero_add] using
      covD_smul_of_contDiff S.bracket A (f := fun _ => c) contDiff_const hu j x
  have hD (k : Fin 2) :
      covD S.bracket A k
          (fun z => lag • (deriv (fun r => B r z) t) k +
            ∑ i : Fin 2, δ i • F i k z) x =
      (-lag) • covD S.bracket A k (fun y => C y k) x +
        (δ 0 • covD S.bracket A k (F 0 k) x + δ 1 • covD S.bracket A k (F 1 k) x) := by
    have heq : (fun z => lag • (deriv (fun r => B r z) t) k + ∑ i : Fin 2, δ i • F i k z) =
        fun z => (-lag) • C z k + (δ 0 • F 0 k z + δ 1 • F 1 k z) := by
      funext z
      simp only [hd z, PiLp.neg_apply, Fin.sum_univ_two, neg_smul, smul_neg]
    rw [heq]
    have hl : ContDiff ℝ 1 ((fun y => (-lag) • C y k) ∘ torusProj) := (hC k).const_smul _
    have h0 : ContDiff ℝ 1 ((fun y => δ 0 • F 0 k y) ∘ torusProj) := (hF1 0 k).const_smul _
    have h1 : ContDiff ℝ 1 ((fun y => δ 1 • F 1 k y) ∘ torusProj) := (hF1 1 k).const_smul _
    have hr : ContDiff ℝ 1 ((fun y => δ 0 • F 0 k y + δ 1 • F 1 k y) ∘ torusProj) := h0.add h1
    rw [Proofs.covD_add_of_differentiable S.bracket A (hl.differentiable (by simp))
        (hr.differentiable (by simp)),
      Proofs.covD_add_of_differentiable S.bracket A (h0.differentiable (by simp))
        (h1.differentiable (by simp)),
      hcm (-lag) (hC k) k, hcm (δ 0) (hF1 0 k) k, hcm (δ 1) (hF1 1 k) k]
  have hself (k : Fin 2) : F k k = fun _ => 0 := funext fun y => curvature_self S A y k
  have hswap : F 1 0 = fun y => -F 0 1 y := funext fun y => curvature_swap S A y 0 1
  have hzero (j : Fin 2) : covD S.bracket A j (fun _ => 0) x = 0 := by
    simp [covD, torusPartial]
  have hneg (j : Fin 2) : covD S.bracket A j (fun y => -F 0 1 y) x =
      -covD S.bracket A j (F 0 1) x := by
    simp [covD, torusPartial, deriv.fun_neg, add_comm]
  have hdiv (i : Fin 2) : (∑ k : Fin 2, covD S.bracket A k (F i k) x) = C x i := by
    rw [Fin.sum_univ_two]
    fin_cases i
    · change covD S.bracket A 0 (F 0 0) x + covD S.bracket A 1 (F 0 1) x = C x 0
      rw [hself 0, hzero 0, zero_add]
      exact (covDivCurvature_apply_zero S A x).symm
    · change covD S.bracket A 0 (F 1 0) x + covD S.bracket A 1 (F 1 1) x = C x 1
      rw [hswap, hself 1, hzero 1, add_zero, hneg 0]
      exact (covDivCurvature_apply_one S A x).symm
  have hCsum : (∑ k : Fin 2, covD S.bracket A k (fun y => C y k) x) = 0 :=
    sum_covD_covDivCurvature_eq_zero_of_contDiff S hA x
  change (∑ k : Fin 2, covD S.bracket A k (fun z =>
    lag • (deriv (fun r => B r z) t) k + ∑ i : Fin 2, δ i • F i k z) x) = _
  simp_rw [hD]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp_rw [← Finset.smul_sum]
  rw [hCsum, hdiv 0, hdiv 1, smul_zero, zero_add, Fin.sum_univ_two]
  simp only [hd x, PiLp.neg_apply, smul_neg, ← neg_add, neg_neg]

end CurvatureTrace

section CurvatureCommutators

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def rayCurvatureContractCLM (a : Fin 2 → ℝ) : OneFormVal 𝔤 →L[ℝ] 𝔤 :=
  ∑ j : Fin 2, a j • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j

omit [FiniteDimensional ℝ 𝔤] in
private theorem rayCurvatureContractCLM_apply (a : Fin 2 → ℝ) (b : OneFormVal 𝔤) :
    rayCurvatureContractCLM a b = ∑ j : Fin 2, a j • b j := by
  simp [rayCurvatureContractCLM]

private theorem rayCurvature_point_mem_slab {s T : ℝ} (y : Fin 2 → ℝ)
    {p : ℝ × (Fin 2 → ℝ)} (hp : p.1 ∈ Icc 0 (T - s)) {r : ℝ} (hr : r ∈ Icc 0 1) :
    (s + r * p.1, y + r • p.2) ∈ Icc s T ×ˢ (univ : Set (Fin 2 → ℝ)) := by
  have hlow := mul_nonneg hr.1 hp.1
  have hhigh := (mul_le_of_le_one_left hp.1 hr.2).trans hp.2
  exact ⟨⟨le_add_of_nonneg_right hlow, by linarith⟩, mem_univ _⟩

/-- Internal first-variation form of TeX L4958–4959 in curvature notation (T, first part). -/
theorem adjoint_comp_covariantVariation_transportAlongRay_eq_integral_curvature
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hLie : ∀ X Y, act.toContinuousBilinearMap (S.bracket X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ} (hsT : s < T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ)
    {p : ℝ × (Fin 2 → ℝ)} (hp : p.1 ∈ Icc 0 (T - s)) (v : ℝ × (Fin 2 → ℝ)) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let X (r : ℝ) := (s + r * p.1, y + r • p.2)
    let slab := Icc s T ×ˢ (univ : Set (Fin 2 → ℝ))
    let lags := Icc 0 (T - s) ×ˢ (univ : Set (Fin 2 → ℝ))
    let A (a z : ℝ × (Fin 2 → ℝ)) := ∑ j : Fin 2, a.2 j • B z.1 (torusProj z.2) j
    let F (a b z : ℝ × (Fin 2 → ℝ)) :=
      fderivWithin ℝ (A b) slab z a - fderivWithin ℝ (A a) slab z b +
        S.bracket (A a z) (A b z)
    let ρ := act.toContinuousBilinearMap
    let P (q : ℝ × (Fin 2 → ℝ)) := transportAlongRay act hskew hB.continuousOn y q.1 q.2
    (P p 1).adjoint.comp
        (fderivWithin ℝ (fun q => P q 1) lags p v + (ρ (A v (X 1))).comp (P p 1)) =
      ∫ r in (0 : ℝ)..1, r • (P p r).adjoint.comp ((ρ (F p v (X r))).comp (P p r)) := by
  intro _ X slab lags A F ρ P
  have hSlab : UniqueDiffOn ℝ slab := (uniqueDiffOn_Icc hsT).prod uniqueDiffOn_univ
  have hContract (a b : ℝ × (Fin 2 → ℝ)) {z : ℝ × (Fin 2 → ℝ)} (hz : z ∈ slab) :
      fderivWithin ℝ (A b) slab z a =
        ∑ j : Fin 2, b.2 j • (fderivWithin ℝ
          (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) slab z a) j := by
    let L := rayCurvatureContractCLM (𝔤 := 𝔤) b.2
    have hd := (hB.differentiableOn (by simp) z hz).hasFDerivWithinAt
    have h := L.hasFDerivAt.comp_hasFDerivWithinAt z hd
    have hA : A b = L ∘ (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) := by
      funext z
      exact (rayCurvatureContractCLM_apply b.2 _).symm
    rw [hA, h.fderivWithin (hSlab z hz), ContinuousLinearMap.comp_apply]
    exact rayCurvatureContractCLM_apply b.2 _
  have hmain := adjoint_comp_covariantVariation_transportAlongRay_lagWalls
    act S.bracket.toContinuousBilinearMap hskew hLie hB y hsT hp v
  refine hmain.trans ?_
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le zero_le_one] at hr
  have hz : X r ∈ slab := rayCurvature_point_mem_slab y hp hr
  have hF : F p v (X r) =
      (∑ j : Fin 2, v.2 j • (fderivWithin ℝ
        (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) slab (X r) p) j) -
      (∑ j : Fin 2, p.2 j • (fderivWithin ℝ
        (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) slab (X r) v) j) -
      S.bracket (A v (X r)) (A p (X r)) := by
    change fderivWithin ℝ (A v) slab (X r) p - fderivWithin ℝ (A p) slab (X r) v + _ = _
    rw [hContract p v hz, hContract v p hz, S.bracket_swap (A p (X r)) (A v (X r))]
    rw [sub_neg_eq_add]
  exact congrArg (fun k => r • (P p r).adjoint.comp ((ρ k).comp (P p r))) hF.symm

/-- Candidate for TeX L4992–5006, with the chain rule at L5008–5012.
Use `transportAlongRay_spec` and `adjoint_comp_rayConjugate_sub_eq_integral`,
then integrate first variation once more. In the stationary case use both
`covDivCurvature_apply_zero` and `covDivCurvature_apply_one`. -/
theorem adjoint_comp_transportAlongRay_curvature_identities
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hLie : ∀ X Y, act.toContinuousBilinearMap (S.bracket X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ} (hsT : s < T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ)
    {p : ℝ × (Fin 2 → ℝ)} (hp : p.1 ∈ Icc 0 (T - s))
    (hshort : Real.sqrt (∑ j : Fin 2, (p.2 j) ^ 2) ≤ 1 / 10) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let X (r : ℝ) := (s + r * p.1, y + r • p.2)
    let slab := Icc s T ×ˢ (univ : Set (Fin 2 → ℝ))
    let lags := Icc 0 (T - s) ×ˢ (univ : Set (Fin 2 → ℝ))
    let A (a z : ℝ × (Fin 2 → ℝ)) := ∑ j : Fin 2, a.2 j • B z.1 (torusProj z.2) j
    let F (a b z : ℝ × (Fin 2 → ℝ)) :=
      fderivWithin ℝ (A b) slab z a - fderivWithin ℝ (A a) slab z b +
        S.bracket (A a z) (A b z)
    let DF (d a b z : ℝ × (Fin 2 → ℝ)) :=
      fderivWithin ℝ (F a b) slab z d + S.bracket (A d z) (F a b z)
    let ρ := act.toContinuousBilinearMap
    let P (q : ℝ × (Fin 2 → ℝ)) := transportAlongRay act hskew hB.continuousOn y q.1 q.2
    let J (a b : ℝ × (Fin 2 → ℝ)) (r : ℝ) :=
      (P p r).adjoint.comp ((ρ (DF p a b (X r))).comp (P p r))
    (∀ r ∈ Icc (0 : ℝ) 1, ∀ w v,
      (P p r).adjoint.comp ((ρ (F w v (X r))).comp (P p r)) - ρ (F w v (X 0)) =
        ∫ τ in (0 : ℝ)..r, J w v τ) ∧
    (∀ v : ℝ × (Fin 2 → ℝ),
      (P p 1).adjoint.comp
          (fderivWithin ℝ (fun q => P q 1) lags p v + (ρ (A v (X 1))).comp (P p 1)) -
          (1 / 2 : ℝ) • ρ (F p v (X 0)) =
        ∫ r in (0 : ℝ)..1, r • (∫ τ in (0 : ℝ)..r, J p v τ)) ∧
    ((∀ t ∈ Icc s T, B t = B s) → (∀ x, covDivCurvature S (B s) x = 0) →
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ w v,
        (P p r).adjoint.comp ((ρ (F w v (X r))).comp (P p r)) = ρ (F w v (X 0))) := by
  have _ := hshort
  intro _ X slab lags A F DF ρ P J
  let bracket := S.bracket.toContinuousBilinearMap
  let G (w v : ℝ × (Fin 2 → ℝ)) (r : ℝ) :=
    (P p r).adjoint.comp ((ρ (F w v (X r))).comp (P p r))
  have hSlab : UniqueDiffOn ℝ slab := (uniqueDiffOn_Icc hsT).prod uniqueDiffOn_univ
  have hMaps : MapsTo X (Icc 0 1) slab := fun _ hr => rayCurvature_point_mem_slab y hp hr
  have hXt (r : ℝ) : HasDerivAt X p r := by
    have ht := ((hasDerivAt_id r).mul_const p.1).const_add s
    have hx := ((hasDerivAt_id r).smul_const p.2).const_add y
    simpa only [id, one_mul, one_smul, Prod.mk.eta] using ht.prodMk hx
  have hX : Continuous X := continuous_iff_continuousAt.mpr fun r => (hXt r).continuousAt
  have hA (a : ℝ × (Fin 2 → ℝ)) : ContDiffOn ℝ (⊤ : ℕ∞) (A a) slab := by
    have h := (rayCurvatureContractCLM a.2).contDiff.comp_contDiffOn hB
    simpa only [Function.comp_def, rayCurvatureContractCLM_apply] using h
  have hF (w v : ℝ × (Fin 2 → ℝ)) : ContDiffOn ℝ 2 (F w v) slab := by
    have hD (a b : ℝ × (Fin 2 → ℝ)) :
        ContDiffOn ℝ 2 (fun z => fderivWithin ℝ (A a) slab z b) slab :=
      ((hA a).fderivWithin hSlab (m := 2) (by simp)).clm_apply contDiffOn_const
    have hBr : ContDiffOn ℝ 2 (fun z => bracket (A w z) (A v z)) slab :=
      (bracket.contDiff.comp_contDiffOn ((hA w).of_le (by simp))).clm_apply
        ((hA v).of_le (by simp))
    exact ((hD v w).sub (hD w v)).add hBr
  have hDF (w v : ℝ × (Fin 2 → ℝ)) : ContinuousOn (DF p w v) slab := by
    have hD := ((hF w v).fderivWithin hSlab (m := 0) (by norm_num)).continuousOn
    have hBr : ContinuousOn (fun z => bracket (A p z) (F w v z)) slab :=
      (bracket.continuous.comp_continuousOn (hA p).continuousOn).clm_apply (hF w v).continuousOn
    exact (hD.clm_apply continuousOn_const).add hBr
  have hPspec := transportAlongRay_spec act hskew hB.continuousOn y p.2 hp
  have hP0 : P p 0 = ContinuousLinearMap.id ℝ E := hPspec.1
  have hP : ContinuousOn (P p) (Icc 0 1) :=
    fun r hr => (hPspec.2.1 r hr).continuousWithinAt
  let adj : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hAdj : ContinuousOn (fun r => (P p r).adjoint) (Icc 0 1) :=
    adj.continuous.comp_continuousOn hP
  have hG (w v : ℝ × (Fin 2 → ℝ)) : ContinuousOn (G w v) (Icc 0 1) :=
    hAdj.clm_comp ((ρ.continuous.comp_continuousOn
      ((hF w v).continuousOn.comp hX.continuousOn hMaps)).clm_comp hP)
  have hJ (w v : ℝ × (Fin 2 → ℝ)) : ContinuousOn (J w v) (Icc 0 1) :=
    hAdj.clm_comp ((ρ.continuous.comp_continuousOn
      ((hDF w v).comp hX.continuousOn hMaps)).clm_comp hP)
  have hGt (w v : ℝ × (Fin 2 → ℝ)) (r : ℝ) (hr : r ∈ Ioo 0 1) :
      HasDerivAt (G w v) (J w v r) r := by
    have hd := (hF w v).differentiableOn (by norm_num) _ (hMaps (Ioo_subset_Icc_self hr))
    -- The chain rule stays within the slab even if the whole ray lies on its initial face.
    have hKt : HasDerivAt (F w v ∘ X) (fderivWithin ℝ (F w v) slab (X r) p) r :=
      (hd.hasFDerivWithinAt.comp_hasDerivWithinAt r (hXt r).hasDerivWithinAt hMaps).hasDerivAt
        (Icc_mem_nhds hr.1 hr.2)
    have hPt : HasDerivAt (P p) (-((ρ (A p (X r))).comp (P p r))) r := by
      have h := (hPspec.2.1 r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
      rw [ContinuousLinearMap.neg_comp] at h
      exact h
    have hSkew : (ρ (A p (X r))).adjoint = -(ρ (A p (X r))) := by
      ext u
      apply ext_inner_right ℝ
      intro v
      have hu : inner ℝ (ρ (A p (X r)) u) v = -inner ℝ u (ρ (A p (X r)) v) :=
        hskew (A p (X r)) u v
      rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left, hu, neg_neg]
    refine (hasDerivAt_adjoint_comp_mul_of_skew
      (A := fun t => ρ (A p (X t))) (P := P p) (F := fun t => ρ (F w v (X t)))
      hSkew hPt (ρ.hasFDerivAt.comp_hasDerivAt r hKt)).congr_deriv ?_
    have hLie' (a b : 𝔤) : ρ (S.bracket a b) = (ρ a).comp (ρ b) - (ρ b).comp (ρ a) :=
      hLie a b
    simp only [J, DF, map_add, hLie', add_sub_assoc]
  -- Apply the conjugation FTC on each prefix, using the derivative on the open unit ray.
  have hPrefix (r : ℝ) (hr : r ∈ Icc 0 1) (w v : ℝ × (Fin 2 → ℝ)) :
      G w v r - ρ (F w v (X 0)) = ∫ τ in (0 : ℝ)..r, J w v τ := by
    have hSub : Icc 0 r ⊆ Icc 0 1 := Icc_subset_Icc_right hr.2
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 ((hG w v).mono hSub)
      (fun t ht => hGt w v t ⟨ht.1, ht.2.trans_le hr.2⟩)
      (((hJ w v).mono hSub).intervalIntegrable_of_Icc hr.1)
    simpa only [G, hP0, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_id] using hFTC.symm
  refine ⟨hPrefix, ?_, ?_⟩
  · intro v
    let c := ρ (F p v (X 0))
    let H (r : ℝ) := ∫ τ in (0 : ℝ)..r, J p v τ
    have hH : ContinuousOn H (Icc 0 1) := by
      simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval'
        ((hJ p v).intervalIntegrable_of_Icc zero_le_one) (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 1)
    have hI₀ : IntervalIntegrable (fun r : ℝ => r • c) volume 0 1 :=
      (continuousOn_id.smul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
    have hI₁ : IntervalIntegrable (fun r => r • H r) volume 0 1 :=
      (continuousOn_id.smul hH).intervalIntegrable_of_Icc zero_le_one
    have hSum : (∫ r in (0 : ℝ)..1, r • G p v r) =
        ∫ r in (0 : ℝ)..1, (r • c + r • H r) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le zero_le_one] at hr
      change r • G p v r = r • c + r • H r
      rw [← smul_add, add_comm]
      exact congrArg (r • ·) (sub_eq_iff_eq_add.mp (hPrefix r hr p v))
    have hVar : (P p 1).adjoint.comp
        (fderivWithin ℝ (fun q => P q 1) lags p v + (ρ (A v (X 1))).comp (P p 1)) =
          ∫ r in (0 : ℝ)..1, r • G p v r :=
      adjoint_comp_covariantVariation_transportAlongRay_eq_integral_curvature
        S act hskew hLie hsT hB y hp v
    have hHalf : (∫ r in (0 : ℝ)..1, r • c) = (1 / 2 : ℝ) • c := by
      rw [intervalIntegral.integral_smul_const, integral_id]
      norm_num
    change (P p 1).adjoint.comp
        (fderivWithin ℝ (fun q => P q 1) lags p v + (ρ (A v (X 1))).comp (P p 1)) -
        (1 / 2 : ℝ) • c = ∫ r in (0 : ℝ)..1, r • H r
    rw [hVar, hSum, intervalIntegral.integral_add hI₀ hI₁, hHalf, add_sub_cancel_left]
  · intro hStationary hYM r hr w v
    let B₀ := B s
    let K (x : Torus2) := curvature S B₀ x 0 1
    let π := ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)
    let det (a b : ℝ × (Fin 2 → ℝ)) := a.2 0 * b.2 1 - a.2 1 * b.2 0
    have hB₀ : ContDiff ℝ (⊤ : ℕ∞) (B₀ ∘ torusProj) :=
      contDiff_torusLift_slice hB ⟨le_rfl, hsT.le⟩
    have hK : ContDiff ℝ 1 (K ∘ torusProj) :=
      contDiff_curvature S (m := 1) (hB₀.of_le (by simp)) 0 1
    have hSpatial {f : Torus2 → 𝔤} (hf : Differentiable ℝ (f ∘ torusProj))
        {z : ℝ × (Fin 2 → ℝ)} (hz : z ∈ slab) (a : ℝ × (Fin 2 → ℝ)) :
        fderivWithin ℝ ((f ∘ torusProj) ∘ π) slab z a =
          ∑ j : Fin 2, a.2 j • torusPartial j f (torusProj z.2) := by
      have h := ((hf z.2).hasFDerivAt.comp z π.hasFDerivAt).hasFDerivWithinAt (s := slab)
      change fderivWithin ℝ ((f ∘ torusProj) ∘ Prod.snd) slab z a = _
      rw [h.fderivWithin (hSlab z hz), ContinuousLinearMap.comp_apply]
      change fderiv ℝ (f ∘ torusProj) z.2 a.2 = _
      have hBasis : a.2 = ∑ j : Fin 2, a.2 j • (Pi.single j (1 : ℝ) : Fin 2 → ℝ) := by
        funext j
        fin_cases j <;> simp [Pi.single_apply]
      conv_lhs => rw [hBasis]
      simp only [map_sum, map_smul, ← torusPartial_torusProj (hf z.2)]
    have hPartial {W : Type _} [NormedAddCommGroup W] [NormedSpace ℝ W]
        (L : W →L[ℝ] 𝔤) {f : Torus2 → W} {z : Fin 2 → ℝ}
        (hf : DifferentiableAt ℝ (f ∘ torusProj) z) (j : Fin 2) :
        torusPartial j (fun x => L (f x)) (torusProj z) =
          L (torusPartial j f (torusProj z)) := by
      have hd := L.hasFDerivAt.comp z hf.hasFDerivAt
      change HasFDerivAt ((fun x => L (f x)) ∘ torusProj) _ z at hd
      rw [torusPartial_torusProj hd.differentiableAt, torusPartial_torusProj hf, hd.fderiv]
      rfl
    have hA₀ (a : ℝ × (Fin 2 → ℝ)) {z : ℝ × (Fin 2 → ℝ)} (hz : z ∈ slab) :
        A a z = ∑ j : Fin 2, a.2 j • B₀ (torusProj z.2) j := by
      change (∑ j : Fin 2, a.2 j • B z.1 (torusProj z.2) j) = _
      rw [hStationary z.1 hz.1]
    have hAderiv (a b : ℝ × (Fin 2 → ℝ)) {z : ℝ × (Fin 2 → ℝ)} (hz : z ∈ slab) :
        fderivWithin ℝ (A b) slab z a =
          ∑ i : Fin 2, a.2 i • ∑ j : Fin 2,
            b.2 j • torusPartial i (fun x => B₀ x j) (torusProj z.2) := by
      let L := rayCurvatureContractCLM (𝔤 := 𝔤) b.2
      have hEq : EqOn (A b) (((fun x => L (B₀ x)) ∘ torusProj) ∘ π) slab :=
        fun z hz => (hA₀ b hz).trans (rayCurvatureContractCLM_apply b.2 _).symm
      have hBL : ContDiff ℝ 1 ((fun x => L (B₀ x)) ∘ torusProj) :=
        L.contDiff.comp (hB₀.of_le (by simp))
      rw [fderivWithin_congr' hEq hz, hSpatial (hBL.differentiable (by simp)) hz]
      refine Finset.sum_congr rfl fun i _ => congrArg (a.2 i • ·) ?_
      have hd := hB₀.differentiable (by simp) z.2
      rw [hPartial L hd i, rayCurvatureContractCLM_apply]
      refine Finset.sum_congr rfl fun j _ => congrArg (b.2 j • ·) ?_
      exact (hPartial (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j) hd i).symm
    have hF₀ : EqOn (F w v) (((fun x => det w v • K x) ∘ torusProj) ∘ π) slab := by
      intro z hz
      change fderivWithin ℝ (A v) slab z w - fderivWithin ℝ (A w) slab z v +
        S.bracket (A w z) (A v z) = det w v • K (torusProj z.2)
      rw [hAderiv w v hz, hAderiv v w hz, hA₀ w hz, hA₀ v hz]
      simp only [det, K, curvature, Fin.sum_univ_two, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, S.bracket_self, S.bracket_swap (B₀ (torusProj z.2) 0)
          (B₀ (torusProj z.2) 1)]
      module
    have hCov (j : Fin 2) (x : Torus2) : covD S.bracket B₀ j K x = 0 := by
      have h0 := congrArg (fun b : OneFormVal 𝔤 => b 0) (hYM x)
      have h1 := congrArg (fun b : OneFormVal 𝔤 => b 1) (hYM x)
      fin_cases j
      · exact neg_eq_zero.mp ((covDivCurvature_apply_one S B₀ x).symm.trans h1)
      · exact (covDivCurvature_apply_zero S B₀ x).symm.trans h0
    have hZero {z : ℝ × (Fin 2 → ℝ)} (hz : z ∈ slab) : DF p w v z = 0 := by
      have hKscaled : ContDiff ℝ 1 ((fun x => det w v • K x) ∘ torusProj) :=
        hK.const_smul _
      change fderivWithin ℝ (F w v) slab z p + S.bracket (A p z) (F w v z) = 0
      rw [fderivWithin_congr' hF₀ hz, hSpatial (hKscaled.differentiable (by simp)) hz,
        hF₀ hz, hA₀ p hz]
      change (∑ j : Fin 2, p.2 j • torusPartial j (fun x => det w v • K x) (torusProj z.2)) +
        S.bracket (∑ j : Fin 2, p.2 j • B₀ (torusProj z.2) j)
          (det w v • K (torusProj z.2)) = 0
      have hScale (j : Fin 2) :
          torusPartial j (fun x => det w v • K x) (torusProj z.2) =
            det w v • torusPartial j K (torusProj z.2) :=
        hPartial (det w v • ContinuousLinearMap.id ℝ 𝔤) (hK.differentiable (by simp) z.2) j
      calc
        _ = det w v • ∑ j : Fin 2, p.2 j • covD S.bracket B₀ j K (torusProj z.2) := by
          simp only [hScale, Fin.sum_univ_two, covD, map_add, map_smul, LinearMap.add_apply,
            LinearMap.smul_apply]
          module
        _ = 0 := by simp only [hCov, smul_zero, Finset.sum_const_zero]
    have hInt : (∫ τ in (0 : ℝ)..r, J w v τ) = 0 := by
      calc
        _ = ∫ _ in (0 : ℝ)..r, (0 : E →L[ℝ] E) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hr.1] at ht
          have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hr.2⟩
          simp only [J, hZero (hMaps ht'), map_zero, ContinuousLinearMap.zero_comp,
            ContinuousLinearMap.comp_zero]
        _ = 0 := intervalIntegral.integral_zero
    exact sub_eq_zero.mp ((hPrefix r hr w v).trans hInt)

end CurvatureCommutators

end YangMillsGlobal
