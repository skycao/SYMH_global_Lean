module

public import YangMillsGlobal.Heat.LocalizedRayTransport
public import YangMillsGlobal.YMFlow.Curvature2d

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughCoefficientBounds
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Curvature variation of partial ray transport -/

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

/-- Differentiating the ray connection in terminal time at fixed displacement
produces only the time derivative of the connection along the ray. -/
theorem fderiv_connectionAlongRay_lag_apply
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
  simp only [Prod.fst, Prod.snd, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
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
      fin_cases i <;> simp [Fin.sum_univ_two, Pi.single_apply]
    calc
      _ = L (∑ i : Fin 2, δ i • (Pi.single i (1 : ℝ) : Fin 2 → ℝ)) k := congrArg (fun w => L w k) hd
      _ = _ := by simp only [Fin.sum_univ_two, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, hpart]
  have hs (q : Fin 2 → 𝔤) : (∑ i : Fin 2, (Pi.single j (1 : ℝ) : Fin 2 → ℝ) i • q i) = q j := by
    fin_cases j <;> simp [Fin.sum_univ_two, Pi.single_apply]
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
    actualRayCurvatureIntegral act S.bracket.toContinuousBilinearMap hSkew hB.continuousOn y lag j δ =
      ∫ r in (0 : ℝ)..1,
        let t := s + r * lag
        let x := torusProj (y + r • δ)
        r • (P r).adjoint.comp ((act.toContinuousBilinearMap
          (lag • deriv (fun r' => B r' x) t j + ∑ i, δ i • curvature S (B t) x i j)).comp (P r)) := by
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
    actualRayCurvatureIntegral act S.bracket.toContinuousBilinearMap hSkew hB.continuousOn y lag j δ =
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

end YangMillsGlobal
