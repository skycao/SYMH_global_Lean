/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.ActualRayCurvatureVariation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # First transport coefficients in the Mehler comparison

The radial contraction of the actual curvature integral depends only on the
time derivative of the connection. The Cartesian components compare to the
stationary half-curvature model used in TeX L5799–5801.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def rayFrameAction [CompleteSpace E] (P : E →L[ℝ] E)
    (ρ : 𝔤 →L[ℝ] E →L[ℝ] E) : 𝔤 →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E E E P.adjoint).comp
    (((ContinuousLinearMap.compL ℝ E E E).flip P).comp ρ)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem rayFrameAction_apply [CompleteSpace E] (P : E →L[ℝ] E)
    (ρ : 𝔤 →L[ℝ] E →L[ℝ] E) (X : 𝔤) :
    rayFrameAction P ρ X = P.adjoint.comp ((ρ X).comp P) := rfl

private theorem norm_rayFrameAction_le [CompleteSpace E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T lag r : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y δ : Fin 2 → ℝ) (hlag : lag ∈ Icc 0 (T - s))
    (hr : r ∈ Icc 0 1) (X : 𝔤) :
    ‖rayFrameAction (transportAlongRay act hSkew hB y lag δ r)
      act.toContinuousBilinearMap X‖ ≤ ‖act.toContinuousBilinearMap‖ * ‖X‖ := by
  let P := transportAlongRay act hSkew hB y lag δ r
  let ρ := act.toContinuousBilinearMap
  have hP : ‖P‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
      rw [one_mul, norm_transportAlongRay_apply act hSkew hB y δ hlag hr u]
  have hAdj : ‖P.adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact hP
  change ‖rayFrameAction P ρ X‖ ≤ ‖ρ‖ * ‖X‖
  rw [rayFrameAction_apply]
  calc
    ‖P.adjoint.comp ((ρ X).comp P)‖ ≤ ‖P.adjoint‖ * (‖ρ X‖ * ‖P‖) :=
      (P.adjoint.opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left ((ρ X).opNorm_comp_le P) (norm_nonneg _))
    _ ≤ 1 * (‖ρ X‖ * 1) :=
      mul_le_mul hAdj (mul_le_mul_of_nonneg_left hP (norm_nonneg _)) (by positivity) zero_le_one
    _ ≤ ‖ρ‖ * ‖X‖ := by simpa only [one_mul, mul_one] using ρ.le_opNorm X

private theorem rayPoint_mapsTo {s T lag : ℝ} (hlag : lag ∈ Icc 0 (T - s))
    (y δ : Fin 2 → ℝ) :
    MapsTo (fun r : ℝ => (s + r * lag, y + r • δ)) (Icc 0 1) (Icc s T ×ˢ univ) := by
  intro r hr
  have hupper := (mul_le_of_le_one_left hlag.1 hr.2).trans hlag.2
  exact ⟨⟨le_add_of_nonneg_right (mul_nonneg hr.1 hlag.1), by linarith only [hupper]⟩,
    mem_univ _⟩

private theorem continuousOn_actualRayCurvatureIntegrand_stationary
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T lag : ℝ} (hsT : s < T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y δ : Fin 2 → ℝ) (hlag : lag ∈ Icc 0 (T - s)) (j : Fin 2) :
    ContinuousOn (actualRayCurvatureIntegrand act bracket hSkew hB.continuousOn
      y lag j δ) (Icc 0 1) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let f (z : ℝ × (Fin 2 → ℝ)) := B z.1 (torusProj z.2)
  let γ (r : ℝ) : ℝ × (Fin 2 → ℝ) := (s + r * lag, y + r • δ)
  let S₀ := Icc s T ×ˢ (univ : Set (Fin 2 → ℝ))
  let A := f ∘ γ
  let J (r : ℝ) := fderivWithin ℝ f S₀ (γ r)
  let v : ℝ × (Fin 2 → ℝ) := (0, Pi.single j 1)
  let P := transportAlongRay act hSkew hB.continuousOn y lag δ
  have hγ : Continuous γ :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.smul continuous_const))
  have hA : ContinuousOn A (Icc 0 1) :=
    hB.continuousOn.comp hγ.continuousOn (rayPoint_mapsTo hlag y δ)
  have hJ : ContinuousOn J (Icc 0 1) :=
    ((hB.fderivWithin ((uniqueDiffOn_Icc hsT).prod uniqueDiffOn_univ)
      (m := 0) (by simp)).continuousOn).comp hγ.continuousOn (rayPoint_mapsTo hlag y δ)
  have hcoord {U : ℝ → OneFormVal 𝔤} (hU : ContinuousOn U (Icc 0 1)) (i : Fin 2) :
      ContinuousOn (fun r => U r i) (Icc 0 1) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous.comp_continuousOn hU
  have hContract {U : ℝ → OneFormVal 𝔤} (hU : ContinuousOn U (Icc 0 1)) (d : Fin 2 → ℝ) :
      ContinuousOn (fun r => ∑ i : Fin 2, d i • U r i) (Icc 0 1) := by
    refine (((hcoord hU 0).const_smul (d 0)).add ((hcoord hU 1).const_smul (d 1))).congr ?_
    intro r _
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply]
  have hD := hContract (hJ.clm_apply continuousOn_const :
    ContinuousOn (fun r => J r (lag, δ)) (Icc 0 1)) v.2
  have hM := hContract (hJ.clm_apply continuousOn_const :
    ContinuousOn (fun r => J r v) (Icc 0 1)) δ
  have hC := hContract hA δ
  have hN := hContract hA v.2
  have hK := (hD.sub hM).sub ((bracket.continuous.comp_continuousOn hN).clm_apply hC)
  have hP : ContinuousOn P (Icc 0 1) := fun r hr =>
    ((transportAlongRay_spec act hSkew hB.continuousOn y δ hlag).2.1 r hr).continuousWithinAt
  let Adj : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hAdj : ContinuousOn (fun r => (P r).adjoint) (Icc 0 1) :=
    (Adj.continuous.comp_continuousOn hP).congr fun _ _ => rfl
  refine (continuousOn_id.smul (hAdj.clm_comp
    ((act.toContinuousBilinearMap.continuous.comp_continuousOn hK).clm_comp hP))).congr ?_
  intro r _
  simp only [actualRayCurvatureIntegrand, connectionAlongRay, A, J, γ, f,
    S₀, v, P, Function.comp_def, Pi.sub_apply]
  rfl

/-- The unnormalized radial coefficient of the actual ray is bounded by the
time derivative of the connection alone. The spatial curvature cancels by
antisymmetry. The majorant `a` bounds the components of the actual `∂ₜB`. -/
theorem norm_sum_smul_actualRayCurvatureIntegral_radial_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s))
    (δ : Fin 2 → ℝ) {a : ℝ}
    (hTime : ∀ t ∈ Ioc s (s + lag), ∀ x k, ‖deriv (fun r => B r x) t k‖ ≤ a) :
    ‖∑ k : Fin 2, δ k • actualRayCurvatureIntegral act S.bracket.toContinuousBilinearMap
      hSkew hB.continuousOn y lag k δ‖ ≤
      ‖act.toContinuousBilinearMap‖ * lag * (∑ i : Fin 2, |δ i|) * a / 2 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let ρ := act.toContinuousBilinearMap
  let J (k : Fin 2) := actualRayCurvatureIntegrand act S.bracket.toContinuousBilinearMap
    hSkew hB.continuousOn y lag k δ
  have hsT := sub_pos.mp (hlag.1.trans hlag.2)
  have hlagC := Ioo_subset_Icc_self hlag
  have hJ (k : Fin 2) : IntervalIntegrable (fun r => δ k • J k r) volume 0 1 := by
    have h := (continuousOn_actualRayCurvatureIntegrand_stationary act
      S.bracket.toContinuousBilinearMap hSkew hsT hB y δ hlagC k).const_smul (δ k)
    exact (h.congr (fun _ _ => rfl)).intervalIntegrable_of_Icc zero_le_one
  have hIntegral : (∑ k : Fin 2, δ k • actualRayCurvatureIntegral act
      S.bracket.toContinuousBilinearMap hSkew hB.continuousOn y lag k δ) =
      ∫ r in (0 : ℝ)..1, ∑ k : Fin 2, δ k • J k r := by
    rw [intervalIntegral.integral_finsetSum (fun k _ => hJ k)]
    simp only [actualRayCurvatureIntegral, intervalIntegral.integral_smul, J]
  rw [hIntegral]
  let M := ‖ρ‖ * lag * (∑ i : Fin 2, |δ i|) * a
  have hInt : IntervalIntegrable (fun r : ℝ => M * r) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  calc
    _ ≤ ∫ r in (0 : ℝ)..1, M * r := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall ?_) hInt
      intro r hr
      let t := s + r * lag
      let x := torusProj (y + r • δ)
      let W (k : Fin 2) := deriv (fun r' => B r' x) t k
      let F (i k : Fin 2) := curvature S (B t) x i k
      let P := transportAlongRay act hSkew hB.continuousOn y lag δ r
      let L := rayFrameAction P ρ
      have ht : t ∈ Ioc s (s + lag) :=
        ⟨lt_add_of_pos_right _ (mul_pos hr.1 hlag.1),
          add_le_add_right (mul_le_of_le_one_left hlag.1.le hr.2) _⟩
      have hValue (k : Fin 2) : J k r = r • L (lag • W k + ∑ i, δ i • F i k) := by
        simp only [J, actualRayCurvatureIntegrand, connectionAlongRay, rayFrameAction_apply,
          P, L, ρ, t, x, W, F, LinearMap.toContinuousBilinearMap_apply]
        rw [actualRayCoefficient_eq_time_add_curvature S hB y hlag δ k hr]
      have hCancel : (∑ k : Fin 2, δ k • ∑ i, δ i • F i k) = 0 := by
        simp only [Fin.sum_univ_two, F, curvature_self, smul_zero, zero_add, add_zero,
          curvature_swap S (B t) x 0 1, smul_neg, smul_smul, mul_comm (δ 1) (δ 0), neg_add_cancel]
      have hSum : (∑ k : Fin 2, δ k • J k r) = r • L (lag • ∑ k : Fin 2, δ k • W k) := by
        simp_rw [hValue, smul_comm (δ _) r, ← map_smul]
        rw [← map_sum, ← Finset.smul_sum]
        simp only [smul_add, smul_comm (δ _) lag, Finset.sum_add_distrib, ← Finset.smul_sum,
          hCancel, add_zero]
      have hW : ‖∑ k : Fin 2, δ k • W k‖ ≤ (∑ i : Fin 2, |δ i|) * a := by
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hTime t ht x k) (abs_nonneg _)
      rw [hSum, norm_smul, Real.norm_of_nonneg hr.1.le]
      calc
        r * ‖L (lag • ∑ k : Fin 2, δ k • W k)‖ ≤
            r * (‖ρ‖ * ‖lag • ∑ k : Fin 2, δ k • W k‖) :=
          mul_le_mul_of_nonneg_left (norm_rayFrameAction_le act hSkew hB.continuousOn
            y δ hlagC (Ioc_subset_Icc_self hr) _) hr.1.le
        _ ≤ M * r := by
          rw [norm_smul, Real.norm_of_nonneg hlag.1.le]
          have hBound := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hlag.1.le)
            (norm_nonneg ρ)
          simpa only [M, mul_assoc, mul_left_comm, mul_comm] using
            mul_le_mul_of_nonneg_left hBound hr.1.le
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      dsimp only [M, ρ]
      ring

omit [FiniteDimensional ℝ 𝔤] in
private theorem fderivWithin_stationarySlab_apply
    {K : ℝ → Torus2 → 𝔤} {s T : ℝ}
    (hK : ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ioo s T) (z : Fin 2 → ℝ)
    (lag : ℝ) (δ : Fin 2 → ℝ) :
    fderivWithin ℝ (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2))
      (Icc s T ×ˢ univ) (t, z) (lag, δ) =
      lag • deriv (fun r => K r (torusProj z)) t +
        ∑ i : Fin 2, δ i • torusPartial i (K t) (torusProj z) := by
  let f (p : ℝ × (Fin 2 → ℝ)) := K p.1 (torusProj p.2)
  have hn : Icc s T ×ˢ (univ : Set (Fin 2 → ℝ)) ∈ 𝓝 (t, z) :=
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hd : DifferentiableAt ℝ f (t, z) :=
    (hK.contDiffAt hn).differentiableAt (by simp)
  have hTime : HasDerivAt (fun r => K r (torusProj z)) (fderiv ℝ f (t, z) (1, 0)) t := by
    have hLine : HasDerivAt (fun r : ℝ => (r, z)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    exact hd.hasFDerivAt.comp_hasDerivAt t hLine
  have hSpace := hd.hasFDerivAt.comp z
    ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
  change HasFDerivAt (K t ∘ torusProj) _ z at hSpace
  have hCoord (i : Fin 2) : fderiv ℝ f (t, z) (0, Pi.single i 1) =
      torusPartial i (K t) (torusProj z) := by
    rw [torusPartial_torusProj hSpace.differentiableAt i, hSpace.fderiv]
    rfl
  have hSplit : ((lag, δ) : ℝ × (Fin 2 → ℝ)) =
      lag • ((1, 0) : ℝ × (Fin 2 → ℝ)) +
        ∑ i : Fin 2, δ i • ((0, Pi.single i 1) : ℝ × (Fin 2 → ℝ)) := by
    apply Prod.ext
    · simp [Fin.sum_univ_two]
    · funext i
      fin_cases i <;> simp [Fin.sum_univ_two]
  change fderivWithin ℝ f (Icc s T ×ˢ univ) (t, z) (lag, δ) = _
  rw [fderivWithin_of_mem_nhds hn, hSplit, map_add, map_smul, ← hTime.deriv, map_sum]
  simp_rw [map_smul, hCoord]

private theorem norm_conj_curvature01_ray_endpoint_sub_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s))
    (δ : Fin 2 → ℝ) {b c : ℝ}
    (hTime : ∀ t ∈ Ioc s (s + lag), ∀ x,
      ‖deriv (fun r => curvature S (B r) x 0 1) t‖ ≤ b)
    (hSpace : ∀ t ∈ Ioc s (s + lag), ∀ x j,
      ‖covD S.bracket (B t) j (fun z => curvature S (B t) z 0 1) x‖ ≤ c) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let P := transportAlongRay act hSkew hB.continuousOn y lag δ 1
    ‖P.adjoint.comp
        ((act.toContinuousBilinearMap (curvature S (B (s + lag)) (torusProj (y + δ)) 0 1)).comp P) -
      act.toContinuousBilinearMap (curvature S (B s) (torusProj y) 0 1)‖ ≤
      ‖act.toContinuousBilinearMap‖ * (lag * b + (∑ i : Fin 2, |δ i|) * c) := by
  intro _
  let F (t : ℝ) (x : Torus2) := curvature S (B t) x 0 1
  let f (p : ℝ × (Fin 2 → ℝ)) := F p.1 (torusProj p.2)
  let γ (r : ℝ) : ℝ × (Fin 2 → ℝ) := (s + r * lag, y + r • δ)
  let S₀ := Icc s T ×ˢ (univ : Set (Fin 2 → ℝ))
  let K := f ∘ γ
  let D (r : ℝ) := fderivWithin ℝ f S₀ (γ r) (lag, δ)
  let C := connectionAlongRay B s y lag δ
  let G (r : ℝ) := D r + S.bracket (C r) (K r)
  have hsT := sub_pos.mp (hlag.1.trans hlag.2)
  have hMaps := rayPoint_mapsTo (Ioo_subset_Icc_self hlag) y δ
  have hFd : ContDiffOn ℝ 1 f S₀ :=
    Proofs.contDiffOn_curvature_torusLift S hsT (hB.of_le (by simp)) 0 1
  have hγ (r : ℝ) : HasDerivAt γ (lag, δ) r := by
    have ht := ((hasDerivAt_id r).mul_const lag).const_add s
    have hx := ((hasDerivAt_id r).smul_const δ).const_add y
    simpa only [id, one_mul, one_smul, Prod.mk.eta] using ht.prodMk hx
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun r => (hγ r).continuousAt
  have hK : ContinuousOn K (Icc 0 1) := hFd.continuousOn.comp hγc.continuousOn hMaps
  have hD : ContinuousOn D (Icc 0 1) :=
    (((hFd.fderivWithin ((uniqueDiffOn_Icc hsT).prod uniqueDiffOn_univ)
      (m := 0) (by simp)).continuousOn).comp hγc.continuousOn hMaps).clm_apply continuousOn_const
  have hKD (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : HasDerivAt K (D r) r := by
    have h := (hFd.differentiableOn (by simp) _ (hMaps (Ioo_subset_Icc_self hr))).hasFDerivWithinAt
    exact (h.comp_hasDerivWithinAt r (hγ r).hasDerivWithinAt hMaps).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)
  have hC : ContinuousOn C (Icc 0 1) := by
    have hBγ := hB.continuousOn.comp hγc.continuousOn hMaps
    have hBj (j : Fin 2) : ContinuousOn (fun r => B (s + r * lag) (torusProj (y + r • δ)) j)
        (Icc 0 1) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp_continuousOn hBγ
    refine (((hBj 0).const_smul (δ 0)).add ((hBj 1).const_smul (δ 1))).congr ?_
    intro r _
    simp only [C, connectionAlongRay, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply]
  have hG : ContinuousOn G (Icc 0 1) :=
    hD.add ((S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn hC).clm_apply hK)
  let M := lag * b + (∑ i : Fin 2, |δ i|) * c
  have hBoundInterior (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) : ‖G r‖ ≤ M := by
    let t := s + r * lag
    let x := torusProj (y + r • δ)
    have ht : t ∈ Ioc s (s + lag) := ⟨lt_add_of_pos_right _ (mul_pos hr.1 hlag.1),
      add_le_add_right (mul_le_of_le_one_left hlag.1.le hr.2) _⟩
    have htT : t ∈ Ioo s T := ⟨ht.1, ht.2.trans_lt (by linarith only [hlag.2])⟩
    have hGval : G r = lag • deriv (fun r' => F r' x) t +
        ∑ i : Fin 2, δ i • covD S.bracket (B t) i (F t) x := by
      change fderivWithin ℝ f S₀ (t, y + r • δ) (lag, δ) +
        S.bracket (∑ i : Fin 2, δ i • B t x i) (F t x) = _
      rw [fderivWithin_stationarySlab_apply hFd htT (y + r • δ) lag δ]
      simp only [Fin.sum_univ_two, covD, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_add]
      abel
    rw [hGval]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg hlag.1.le]
      exact mul_le_mul_of_nonneg_left (hTime t ht x) hlag.1.le
    · rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hSpace t ht x i) (abs_nonneg _)
  have hBound (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : ‖G r‖ ≤ M := by
    have : NeBot (𝓝[Ioc (0 : ℝ) 1] r) := mem_closure_iff_nhdsWithin_neBot.mp (by
      rwa [closure_Ioc zero_ne_one])
    refine le_of_tendsto ((hG.norm r hr).mono Ioc_subset_Icc_self).tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hBoundInterior t ht
  have h := norm_transportAlongRay_conj_sub_le_of_rayDeriv act S.bracket.toContinuousBilinearMap
    hSkew hBracket hB.continuousOn y δ (Ioo_subset_Icc_self hlag)
    hKD hK hD hBound
  simpa only [K, f, γ, F, Function.comp_def, one_mul, one_smul, zero_mul, zero_smul,
    add_zero, M] using h

/-- The actual conjugated curvature along a partial ray, with separate
majorants for the time and spatial covariant derivatives of `F₀₁`. -/
theorem norm_conj_curvature01_alongRay_sub_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s))
    (δ : Fin 2 → ℝ) {b c σ : ℝ} (hσ : σ ∈ Icc 0 1)
    (hTime : ∀ t ∈ Ioc s (s + lag), ∀ x,
      ‖deriv (fun r => curvature S (B r) x 0 1) t‖ ≤ b)
    (hSpace : ∀ t ∈ Ioc s (s + lag), ∀ x j,
      ‖covD S.bracket (B t) j (fun z => curvature S (B t) z 0 1) x‖ ≤ c) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let P := transportAlongRay act hSkew hB.continuousOn y lag δ σ
    ‖P.adjoint.comp ((act.toContinuousBilinearMap
        (curvature S (B (s + σ * lag)) (torusProj (y + σ • δ)) 0 1)).comp P) -
      act.toContinuousBilinearMap (curvature S (B s) (torusProj y) 0 1)‖ ≤
      ‖act.toContinuousBilinearMap‖ * (σ * (lag * b + (∑ i : Fin 2, |δ i|) * c)) := by
  intro _
  let P := transportAlongRay act hSkew hB.continuousOn y lag δ
  let ρ := act.toContinuousBilinearMap
  change ‖(P σ).adjoint.comp
      ((ρ (curvature S (B (s + σ * lag)) (torusProj (y + σ • δ)) 0 1)).comp (P σ)) -
        ρ (curvature S (B s) (torusProj y) 0 1)‖ ≤ _
  by_cases hZero : σ = 0
  · subst σ
    have hP := (transportAlongRay_spec act hSkew hB.continuousOn y δ
      (Ioo_subset_Icc_self hlag)).1
    change P 0 = _ at hP
    simp only [hP, zero_mul, mul_zero, zero_smul, add_zero, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, sub_self, norm_zero, le_refl]
  have hPos : 0 < σ := lt_of_le_of_ne hσ.1 (Ne.symm hZero)
  have hSmall := mul_le_of_le_one_left hlag.1.le hσ.2
  have hLag : σ * lag ∈ Ioo 0 (T - s) := ⟨mul_pos hPos hlag.1, hSmall.trans_lt hlag.2⟩
  have hSub : Ioc s (s + σ * lag) ⊆ Ioc s (s + lag) :=
    Ioc_subset_Ioc_right (add_le_add_right hSmall s)
  have hRescale := transportAlongRay_rescale act hSkew hB.continuousOn y δ
    (Ioo_subset_Icc_self hlag) hσ (r := 1) ⟨zero_le_one, le_rfl⟩
  rw [mul_one] at hRescale
  have h := norm_conj_curvature01_ray_endpoint_sub_le S act hSkew hBracket hB y hLag (σ • δ)
    (fun t ht => hTime t (hSub ht)) (fun t ht => hSpace t (hSub ht))
  dsimp only at h
  rw [hRescale] at h
  have hDist : (∑ i : Fin 2, |(σ • δ) i|) = σ * ∑ i : Fin 2, |δ i| := by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hσ.1, Finset.mul_sum]
  rw [hDist] at h
  convert h using 1
  ring

private theorem stationaryCurvatureContraction
    (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤) (x : Torus2)
    (δ : Fin 2 → ℝ) (k : Fin 2) :
    (∑ i : Fin 2, δ i • curvature S A x i k) =
      (if k = 0 then -δ 1 else δ 0) • curvature S A x 0 1 := by
  fin_cases k <;>
    simp [Fin.sum_univ_two, curvature_self, curvature_swap S A x 0 1, smul_neg, neg_smul]

/-- The actual Cartesian ray coefficient before integrating the ray parameter.
This is the estimate used to compare the squared and mixed curvature terms
in TeX L5885–5899. -/
theorem norm_actualRayConjCoefficient_sub_curvature_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s))
    (δ : Fin 2 → ℝ) (k : Fin 2) {a b c r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (hBt : ∀ t ∈ Ioc s (s + lag), ∀ x, ‖deriv (fun u => B u x) t k‖ ≤ a)
    (hFt : ∀ t ∈ Ioc s (s + lag), ∀ x,
      ‖deriv (fun u => curvature S (B u) x 0 1) t‖ ≤ b)
    (hFx : ∀ t ∈ Ioc s (s + lag), ∀ x j,
      ‖covD S.bracket (B t) j (fun z => curvature S (B t) z 0 1) x‖ ≤ c) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let ρ := act.toContinuousBilinearMap
    let P := transportAlongRay act hSkew hB.continuousOn y lag δ r
    let t := s + r * lag
    let x := torusProj (y + r • δ)
    let d := ∑ i : Fin 2, |δ i|
    ‖P.adjoint.comp ((ρ (lag • deriv (fun u => B u x) t k +
          ∑ i, δ i • curvature S (B t) x i k)).comp P) -
        ρ (∑ i, δ i • curvature S (B s) (torusProj y) i k)‖ ≤
      ‖ρ‖ * (lag * a + r * (lag * d * b + d ^ 2 * c)) := by
  intro _ ρ P t x d
  let L := rayFrameAction P ρ
  let w := if k = 0 then -δ 1 else δ 0
  let F := curvature S (B t) x 0 1
  let F₀ := curvature S (B s) (torusProj y) 0 1
  let Bt := deriv (fun u => B u x) t k
  have hd : 0 ≤ d := Finset.sum_nonneg fun i _ => abs_nonneg (δ i)
  have hw : |w| ≤ d := by
    by_cases h : k = 0
    · simp only [w, ite_eq_left h, abs_neg, d, Fin.sum_univ_two]
      exact le_add_of_nonneg_left (abs_nonneg _)
    · simp only [w, ite_eq_right h, d, Fin.sum_univ_two]
      exact le_add_of_nonneg_right (abs_nonneg _)
  have ht : t ∈ Ioc s (s + lag) := ⟨lt_add_of_pos_right _ (mul_pos hr.1 hlag.1),
    add_le_add_right (mul_le_of_le_one_left hlag.1.le hr.2) _⟩
  have hT : ‖L (lag • Bt)‖ ≤ ‖ρ‖ * (lag * a) := by
    refine (norm_rayFrameAction_le act hSkew hB.continuousOn y δ
      (Ioo_subset_Icc_self hlag) (Ioc_subset_Icc_self hr) _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hlag.1.le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hBt t ht x) hlag.1.le)
      (norm_nonneg ρ)
  have hC : ‖L F - ρ F₀‖ ≤ ‖ρ‖ * (r * (lag * b + d * c)) := by
    rw [show L F = P.adjoint.comp ((ρ F).comp P) from rayFrameAction_apply P ρ F]
    exact norm_conj_curvature01_alongRay_sub_le S act hSkew hBracket hB y hlag δ
      (Ioc_subset_Icc_self hr) hFt hFx
  change ‖L (lag • Bt + ∑ i : Fin 2, δ i • curvature S (B t) x i k) -
    ρ (∑ i : Fin 2, δ i • curvature S (B s) (torusProj y) i k)‖ ≤ _
  rw [stationaryCurvatureContraction, stationaryCurvatureContraction, map_add,
    show L (w • F) = w • L F from map_smul L w F,
    show ρ (w • F₀) = w • ρ F₀ from map_smul ρ w F₀, add_sub_assoc, ← smul_sub, mul_add]
  refine (norm_add_le _ _).trans (add_le_add hT ?_)
  rw [norm_smul, Real.norm_eq_abs]
  calc
    |w| * ‖L F - ρ F₀‖ ≤ d * (‖ρ‖ * (r * (lag * b + d * c))) :=
      mul_le_mul hw hC (norm_nonneg _) hd
    _ = ‖ρ‖ * (r * (lag * d * b + d ^ 2 * c)) := by ring

/-- The actual spatial transport coefficient differs from its stationary
half-curvature model by the time and covariant spatial variation of the
connection. The two Cartesian estimates give the angular bound of L5799. -/
theorem norm_actualRayCurvatureIntegral_sub_halfCurvature_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s))
    (δ : Fin 2 → ℝ) (k : Fin 2) {a b c : ℝ}
    (hBt : ∀ t ∈ Ioc s (s + lag), ∀ x, ‖deriv (fun u => B u x) t k‖ ≤ a)
    (hFt : ∀ t ∈ Ioc s (s + lag), ∀ x,
      ‖deriv (fun u => curvature S (B u) x 0 1) t‖ ≤ b)
    (hFx : ∀ t ∈ Ioc s (s + lag), ∀ x j,
      ‖covD S.bracket (B t) j (fun z => curvature S (B t) z 0 1) x‖ ≤ c) :
    let ρ := act.toContinuousBilinearMap
    let d := ∑ i : Fin 2, |δ i|
    ‖actualRayCurvatureIntegral act S.bracket.toContinuousBilinearMap hSkew hB.continuousOn
        y lag k δ -
      (1 / 2 : ℝ) • ρ (∑ i : Fin 2, δ i • curvature S (B s) (torusProj y) i k)‖ ≤
      ‖ρ‖ * (lag * a / 2 + (lag * d * b + d ^ 2 * c) / 3) := by
  intro ρ d
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let J := actualRayCurvatureIntegrand act S.bracket.toContinuousBilinearMap
    hSkew hB.continuousOn y lag k δ
  let M := ρ (∑ i : Fin 2, δ i • curvature S (B s) (torusProj y) i k)
  let A := lag * a
  let Z := lag * d * b + d ^ 2 * c
  have hsT := sub_pos.mp (hlag.1.trans hlag.2)
  have hJ : IntervalIntegrable J volume 0 1 :=
    (continuousOn_actualRayCurvatureIntegrand_stationary act S.bracket.toContinuousBilinearMap
      hSkew hsT hB y δ (Ioo_subset_Icc_self hlag) k).intervalIntegrable_of_Icc zero_le_one
  have hM : IntervalIntegrable (fun r : ℝ => r • M) volume 0 1 :=
    (continuous_id.smul continuous_const).intervalIntegrable 0 1
  have hI : IntervalIntegrable (fun r : ℝ => ‖ρ‖ * (A * r + Z * r ^ 2)) volume 0 1 :=
    (continuous_const.mul ((continuous_const.mul continuous_id).add
      (continuous_const.mul (continuous_id.pow 2)))).intervalIntegrable 0 1
  change ‖(∫ r in (0 : ℝ)..1, J r) - (1 / 2 : ℝ) • M‖ ≤ ‖ρ‖ * (A / 2 + Z / 3)
  calc
    _ = ‖∫ r in (0 : ℝ)..1, J r - r • M‖ := by
      rw [intervalIntegral.integral_sub hJ hM, intervalIntegral.integral_smul_const, integral_id]
      norm_num
    _ ≤ ∫ r in (0 : ℝ)..1, ‖ρ‖ * (A * r + Z * r ^ 2) := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall ?_) hI
      intro r hr
      let P := transportAlongRay act hSkew hB.continuousOn y lag δ r
      let t := s + r * lag
      let x := torusProj (y + r • δ)
      let N := P.adjoint.comp ((ρ (lag • deriv (fun u => B u x) t k +
        ∑ i, δ i • curvature S (B t) x i k)).comp P)
      have hVal : J r = r • N := by
        simp only [J, actualRayCurvatureIntegrand, connectionAlongRay,
          N, P, ρ, t, x, LinearMap.toContinuousBilinearMap_apply]
        rw [actualRayCoefficient_eq_time_add_curvature S hB y hlag δ k hr]
      have hBound : ‖N - M‖ ≤ ‖ρ‖ * (A + r * Z) :=
        norm_actualRayConjCoefficient_sub_curvature_le S act hSkew hBracket hB y hlag δ k hr
          hBt hFt hFx
      rw [hVal, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.1.le]
      calc
        _ ≤ r * (‖ρ‖ * (A + r * Z)) := mul_le_mul_of_nonneg_left hBound hr.1.le
        _ = _ := by ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
      · have hLin : (∫ r in (0 : ℝ)..1, r) = 1 / 2 := by
          rw [integral_id]
          norm_num
        have hSq : (∫ r in (0 : ℝ)..1, r ^ (2 : ℕ)) = 1 / 3 := by
          rw [integral_pow]
          norm_num
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hLin, hSq]
        ring
      · exact (continuous_const.mul continuous_id).intervalIntegrable 0 1
      · exact (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1

end YangMillsGlobal
