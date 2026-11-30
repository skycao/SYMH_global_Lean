/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.RayTransport
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Prod
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Variation of constants for skew transport frames along rays -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval InnerProductSpace Topology

namespace YangMillsGlobal

section SkewVariation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Variation of constants in a skew transport frame on the unit ray.
The conjugated inhomogeneity is integrated from the same initial endpoint. -/
theorem adjoint_comp_rayVariation_eq_integral
    {A P Z F : ℝ → E →L[ℝ] E}
    (hSkew : ∀ r ∈ Ioo (0 : ℝ) 1, (A r).adjoint = -(A r))
    (hP : ContinuousOn P (Icc 0 1)) (hZ : ContinuousOn Z (Icc 0 1))
    (hF : ContinuousOn F (Icc 0 1)) (hZ₀ : Z 0 = 0)
    (hPt : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P (-((A r).comp (P r))) r)
    (hZt : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt Z (-((A r).comp (Z r)) + F r) r) :
    (P 1).adjoint.comp (Z 1) = ∫ r in (0 : ℝ)..1, (P r).adjoint.comp (F r) := by
  let adj : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hAdj : ContinuousOn (fun r => (P r).adjoint) (Icc 0 1) :=
    adj.continuous.comp_continuousOn hP
  have hDerivative (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun s => (P s).adjoint.comp (Z s)) ((P r).adjoint.comp (F r)) r := by
    have hAdjAt : HasDerivAt (fun s => (P s).adjoint) ((P r).adjoint.comp (A r)) r := by
      have h := adj.hasFDerivAt.comp_hasDerivAt r (hPt r hr)
      refine h.congr_deriv ?_
      change (-((A r).comp (P r))).adjoint = (P r).adjoint.comp (A r)
      rw [map_neg, ContinuousLinearMap.adjoint_comp, hSkew r hr,
        ContinuousLinearMap.comp_neg, neg_neg]
    apply (hAdjAt.clm_comp (hZt r hr)).congr_deriv
    rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_assoc]
    abel
  have hInt : IntervalIntegrable (fun r => (P r).adjoint.comp (F r)) volume 0 1 :=
    (hAdj.clm_comp hF).intervalIntegrable_of_Icc (show (0 : ℝ) ≤ 1 by norm_num)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (0 : ℝ) ≤ 1 by norm_num) (hAdj.clm_comp hZ) hDerivative hInt
  rw [hZ₀, ContinuousLinearMap.comp_zero, sub_zero] at hFTC
  exact hFTC.symm

end SkewVariation

section RayCoefficientIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

noncomputable local instance transportInverseEndomorphismNorm : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance transportInverseEndomorphismNormedSpace : NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

/-- Differentiate the conjugation of an operator by the same skew transport
frame. The commutator is ordered as the transport coefficient followed by the
operator being conjugated. -/
theorem hasDerivAt_adjoint_comp_mul_of_skew
    {A P F : ℝ → E →L[ℝ] E} {r : ℝ} {F' : E →L[ℝ] E}
    (hA : (A r).adjoint = -(A r)) (hPt : HasDerivAt P (-((A r).comp (P r))) r)
    (hFt : HasDerivAt F F' r) :
    HasDerivAt (fun s => (P s).adjoint.comp ((F s).comp (P s)))
      ((P r).adjoint.comp ((F' + (A r).comp (F r) - (F r).comp (A r)).comp (P r))) r := by
  let adj : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hAdjAt : HasDerivAt (fun s => (P s).adjoint) ((P r).adjoint.comp (A r)) r := by
    have h := adj.hasFDerivAt.comp_hasDerivAt r hPt
    refine h.congr_deriv ?_
    change (-((A r).comp (P r))).adjoint = (P r).adjoint.comp (A r)
    rw [map_neg, ContinuousLinearMap.adjoint_comp, hA,
      ContinuousLinearMap.comp_neg, neg_neg]
  apply (hAdjAt.clm_comp (hFt.clm_comp hPt)).congr_deriv
  simp only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.sub_comp, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_assoc]
  abel

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]

/-- Integration by parts separates the derivative of the ray coefficient into
the endpoint term and the transported curvature contraction. -/
theorem integral_adjoint_rayCoefficientVariation_eq_endpoint_add
    (ρ : 𝔤 →L[ℝ] E →L[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    {C N D M : ℝ → 𝔤} {P : ℝ → E →L[ℝ] E}
    (hBracket : ∀ x y, ρ (bracket x y) = (ρ x).comp (ρ y) - (ρ y).comp (ρ x))
    (hSkew : ∀ r ∈ Ioo 0 1, (ρ (C r)).adjoint = -ρ (C r))
    (hPt : ∀ r ∈ Ioo 0 1, HasDerivAt P (-((ρ (C r)).comp (P r))) r)
    (hNt : ∀ r ∈ Ioo 0 1, HasDerivAt N (D r) r)
    (hP : ContinuousOn P (Icc 0 1)) (hC : ContinuousOn C (Icc 0 1))
    (hN : ContinuousOn N (Icc 0 1)) (hD : ContinuousOn D (Icc 0 1))
    (hM : ContinuousOn M (Icc 0 1)) :
    (∫ r in (0 : ℝ)..1, (P r).adjoint.comp ((ρ (N r + r • M r)).comp (P r))) =
      (P 1).adjoint.comp ((ρ (N 1)).comp (P 1)) +
        ∫ r in (0 : ℝ)..1,
          r • (P r).adjoint.comp ((ρ (M r - D r + bracket (N r) (C r))).comp (P r)) := by
  let B (r : ℝ) := ρ (r • N r)
  let G (r : ℝ) := (P r).adjoint.comp ((B r).comp (P r))
  let R (r : ℝ) := (P r).adjoint.comp ((ρ (N r + r • M r)).comp (P r))
  let S (r : ℝ) := r • (P r).adjoint.comp ((ρ (M r - D r + bracket (N r) (C r))).comp (P r))
  let adj : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hAdj : ContinuousOn (fun r => (P r).adjoint) (Icc 0 1) :=
    adj.continuous.comp_continuousOn hP
  have hGc : ContinuousOn G (Icc 0 1) :=
    hAdj.clm_comp ((ρ.continuous.comp_continuousOn (continuousOn_id.smul hN)).clm_comp hP)
  have hRc : ContinuousOn R (Icc 0 1) :=
    hAdj.clm_comp ((ρ.continuous.comp_continuousOn (hN.add (continuousOn_id.smul hM))).clm_comp hP)
  have hSc : ContinuousOn S (Icc 0 1) :=
    continuousOn_id.smul (hAdj.clm_comp ((ρ.continuous.comp_continuousOn
      ((hM.sub hD).add ((bracket.continuous.comp_continuousOn hN).clm_apply hC))).clm_comp hP))
  have hRG (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : HasDerivAt G (R r - S r) r := by
    have hB : HasDerivAt B (ρ (N r + r • D r)) r := by
      have hNscale : HasDerivAt (fun s => s • N s) (N r + r • D r) r := by
        simpa only [one_smul, add_comm] using (hasDerivAt_id' r).fun_smul (hNt r hr)
      exact ρ.hasFDerivAt.comp_hasDerivAt r hNscale
    have h := hasDerivAt_adjoint_comp_mul_of_skew (E := E) (A := fun s => ρ (C s))
      (P := P) (r := r) (F := B) (F' := ρ (N r + r • D r))
      (hSkew r hr) (hPt r hr) hB
    apply h.congr_deriv
    have hBval : B r = r • ρ (N r) := map_smul ρ r (N r)
    rw [hBval]
    simp only [R, S, map_add, map_sub, map_smul, hBracket, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc,
      smul_add, smul_sub]
    abel
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hRI : IntervalIntegrable R volume 0 1 := hRc.intervalIntegrable_of_Icc h01
  have hSI : IntervalIntegrable S volume 0 1 := hSc.intervalIntegrable_of_Icc h01
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h01 hGc hRG (hRI.sub hSI)
  rw [intervalIntegral.integral_sub hRI hSI] at hInt
  have hz : G 0 = 0 := by simp [G, B]
  have hone : G 1 = (P 1).adjoint.comp ((ρ (N 1)).comp (P 1)) := by simp [G, B]
  rw [hz, sub_zero, hone] at hInt
  exact sub_eq_iff_eq_add.mp hInt

/-- Along a skew transport frame, the endpoint change of a conjugated
coefficient is the integral of the conjugated coefficient derivative and
commutator (L5742). -/
theorem adjoint_comp_rayConjugate_sub_eq_integral
    (ρ : 𝔤 →L[ℝ] E →L[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    {C K K' : ℝ → 𝔤} {P : ℝ → E →L[ℝ] E}
    (hBracket : ∀ x y, ρ (bracket x y) = (ρ x).comp (ρ y) - (ρ y).comp (ρ x))
    (hSkew : ∀ r ∈ Ioo (0 : ℝ) 1, (ρ (C r)).adjoint = -ρ (C r))
    (hPt : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P (-((ρ (C r)).comp (P r))) r)
    (hKt : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt K (K' r) r)
    (hP : ContinuousOn P (Icc 0 1)) (hC : ContinuousOn C (Icc 0 1))
    (hK : ContinuousOn K (Icc 0 1)) (hK' : ContinuousOn K' (Icc 0 1))
    (hP0 : P 0 = ContinuousLinearMap.id ℝ E) :
    (P 1).adjoint.comp ((ρ (K 1)).comp (P 1)) - ρ (K 0) =
      ∫ r in (0 : ℝ)..1, (P r).adjoint.comp ((ρ (K' r + bracket (C r) (K r))).comp (P r)) := by
  let adj : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hAdj : ContinuousOn (fun r => (P r).adjoint) (Icc 0 1) :=
    adj.continuous.comp_continuousOn hP
  have hG : ContinuousOn (fun r => (P r).adjoint.comp ((ρ (K r)).comp (P r))) (Icc 0 1) :=
    hAdj.clm_comp ((ρ.continuous.comp_continuousOn hK).clm_comp hP)
  have hI : ContinuousOn (fun r => (P r).adjoint.comp
      ((ρ (K' r + bracket (C r) (K r))).comp (P r))) (Icc 0 1) :=
    hAdj.clm_comp ((ρ.continuous.comp_continuousOn (hK'.add
      ((bracket.continuous.comp_continuousOn hC).clm_apply hK))).clm_comp hP)
  have hD (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun r => (P r).adjoint.comp ((ρ (K r)).comp (P r)))
        ((P r).adjoint.comp ((ρ (K' r + bracket (C r) (K r))).comp (P r))) r := by
    have h := hasDerivAt_adjoint_comp_mul_of_skew (A := fun s => ρ (C s))
      (F := fun s => ρ (K s)) (F' := ρ (K' r)) (hSkew r hr) (hPt r hr)
      (ρ.hasFDerivAt.comp_hasDerivAt r (hKt r hr))
    refine h.congr_deriv ?_
    simp only [map_add, hBracket, add_sub_assoc]
  have hAdjId : (ContinuousLinearMap.id ℝ E).adjoint = ContinuousLinearMap.id ℝ E := by
    ext u
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hG hD
    (hI.intervalIntegrable_of_Icc zero_le_one)
  rw [hFTC]
  simp only [hP0, hAdjId, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

end RayCoefficientIntegral

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Parallel transport preserves norms on the closed ray. -/
theorem norm_transportAlongRay_apply
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T lag r : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y δ : Fin 2 → ℝ) (hlag : lag ∈ Icc 0 (T - s)) (hr : r ∈ Icc (0 : ℝ) 1) (u : E) :
    ‖transportAlongRay act hSkew hB y lag δ r u‖ = ‖u‖ := by
  have hi := (transportAlongRay_spec act hSkew hB y δ hlag).2.2.1 r hr u u
  simp only [real_inner_self_eq_norm_sq] at hi
  nlinarith [norm_nonneg (transportAlongRay act hSkew hB y lag δ r u), norm_nonneg u]

/-- The adjoint of the actual transport is its inverse on both sides. -/
theorem transportAlongRay_adjoint_inverse
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T lag r : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y δ : Fin 2 → ℝ) (hlag : lag ∈ Icc 0 (T - s)) (hr : r ∈ Icc (0 : ℝ) 1) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let P := transportAlongRay act hSkew hB y lag δ r
    P.adjoint.comp P = ContinuousLinearMap.id ℝ E ∧
      P.comp P.adjoint = ContinuousLinearMap.id ℝ E := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let P := transportAlongRay act hSkew hB y lag δ r
  change P.adjoint.comp P = ContinuousLinearMap.id ℝ E ∧
    P.comp P.adjoint = ContinuousLinearMap.id ℝ E
  have hleft (u : E) : P.adjoint (P u) = u := by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (transportAlongRay_spec act hSkew hB y δ hlag).2.2.1 r hr u v
  have hinj : Function.Injective P := Function.LeftInverse.injective hleft
  have hsurj : Function.Surjective P :=
    LinearMap.surjective_of_injective (f := P.toLinearMap) hinj
  constructor
  · ext u
    exact hleft u
  · ext v
    obtain ⟨u, rfl⟩ := hsurj v
    change P (P.adjoint (P u)) = P u
    rw [hleft]

/-- The actual terminal transport variation in the original moving frame.
The integral is of the differentiated connection coefficient conjugated by
the same transport along the ray. -/
theorem adjoint_comp_fderiv_transportAlongRay_eq_integral
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ)
    {p : ℝ × (Fin 2 → ℝ)} (hp : p.1 ∈ Ioo 0 (T - s)) (v : ℝ × (Fin 2 → ℝ)) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let P (q : ℝ × (Fin 2 → ℝ)) := transportAlongRay act hSkew hB.continuousOn y q.1 q.2
    let Z (r : ℝ) := fderiv ℝ (fun q => P q r) p v
    (P p 1).adjoint.comp (Z 1) = -∫ r in (0 : ℝ)..1,
      (P p r).adjoint.comp ((act.toContinuousBilinearMap (fderiv ℝ
        (fun q : ℝ × (Fin 2 → ℝ) => connectionAlongRay B s y q.1 q.2 r) p v)).comp (P p r)) := by
  intro _ P Z
  let A (r : ℝ) := act.toContinuousBilinearMap (connectionAlongRay B s y p.1 p.2 r)
  let D (r : ℝ) := act.toContinuousBilinearMap (fderiv ℝ
    (fun q : ℝ × (Fin 2 → ℝ) => connectionAlongRay B s y q.1 q.2 r) p v)
  let F (r : ℝ) := -((D r).comp (P p r))
  have hA (r : ℝ) (_ : r ∈ Ioo (0 : ℝ) 1) : (A r).adjoint = -(A r) := by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
    calc
      inner ℝ u (A r w) = inner ℝ (A r w) u := real_inner_comm _ _
      _ = -inner ℝ w (A r u) := hSkew (connectionAlongRay B s y p.1 p.2 r) w u
      _ = -inner ℝ (A r u) w := congrArg Neg.neg (real_inner_comm _ _)
  have hP (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (P p) (-((A r).comp (P p r))) (Icc 0 1) r := by
    simpa only [A, ContinuousLinearMap.neg_comp] using
      (transportAlongRay_spec act hSkew hB.continuousOn y p.2 (Ioo_subset_Icc_self hp)).2.1 r hr
  have hZ (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt Z (-((A r).comp (Z r)) + F r) (Icc 0 1) r := by
    have h := hasDerivWithinAt_fderiv_transportAlongRay act hSkew hB y hp v hr
    refine h.congr_deriv ?_
    simp only [D, Z, A, F, P, ContinuousLinearMap.neg_comp, sub_eq_add_neg]
    abel
  have hPc : ContinuousOn (P p) (Icc 0 1) := fun r hr => (hP r hr).continuousWithinAt
  have hZc : ContinuousOn Z (Icc 0 1) := fun r hr => (hZ r hr).continuousWithinAt
  have hDc : ContinuousOn D (Icc 0 1) :=
    act.toContinuousBilinearMap.continuous.comp_continuousOn
      ((continuousOn_fderiv_connectionAlongRay hB y hp).clm_apply continuousOn_const)
  have hFc : ContinuousOn F (Icc 0 1) := (hDc.clm_comp hPc).neg
  have hZ₀ : Z 0 = 0 := by
    dsimp only [Z, P]
    rw [fderiv_transportAlongRay_zero act hSkew hB.continuousOn y hp, zero_apply]
  have h := adjoint_comp_rayVariation_eq_integral hA hPc hZc hFc hZ₀
    (fun r hr => (hP r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
    (fun r hr => (hZ r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
  simpa only [F, D, ContinuousLinearMap.comp_neg, intervalIntegral.integral_neg] using h

section CurvatureVariation

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤]

omit [FiniteDimensional ℝ 𝔤] in
theorem fderiv_connectionAlongRay_param_apply
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ)
    {p : ℝ × (Fin 2 → ℝ)} (hp : p.1 ∈ Ioo 0 (T - s)) (v : ℝ × (Fin 2 → ℝ))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) => connectionAlongRay B s y q.1 q.2 r) p v =
      (∑ j : Fin 2, v.2 j • B (s + r * p.1) (torusProj (y + r • p.2)) j) +
        r • ∑ j : Fin 2, p.2 j • fderivWithin ℝ
          (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc s T ×ˢ univ)
          (s + r * p.1, y + r • p.2) v j := by
  let Bb : ℝ × (Fin 2 → ℝ) → OneFormVal 𝔤 := fun z => B z.1 (torusProj z.2)
  let slab : Set (ℝ × (Fin 2 → ℝ)) := Icc s T ×ˢ univ
  let ray : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ) := fun q => (s + r * q.1, y + r • q.2)
  let D := fderivWithin ℝ Bb slab (ray p)
  have hray : HasFDerivAt ray (r • ContinuousLinearMap.id ℝ (ℝ × (Fin 2 → ℝ))) p := by
    have h := ((hasFDerivAt_id (𝕜 := ℝ) p).const_smul r).const_add ((s, y) : ℝ × (Fin 2 → ℝ))
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    simp only [ray, Pi.smul_apply, id_eq, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, and_self]
  have hMem : ∀ᶠ q in 𝓝 p, ray q ∈ slab := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (Icc_mem_nhds hp.1 hp.2)] with q hq
    have hq' : q.1 ∈ Icc 0 (T - s) := hq
    have hle : r * q.1 ≤ q.1 := mul_le_of_le_one_left hq'.1 hr.2
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · change s ≤ s + r * q.1
      exact le_add_of_nonneg_right (mul_nonneg hr.1 hq'.1)
    · change s + r * q.1 ≤ T
      linarith [hq'.2]
  have hBd : HasFDerivWithinAt Bb D slab (ray p) :=
    (hB.differentiableOn (by simp) (ray p) hMem.self_of_nhds).hasFDerivWithinAt
  have hAlong : HasFDerivAt (fun q => Bb (ray q))
      (D.comp (r • ContinuousLinearMap.id ℝ (ℝ × (Fin 2 → ℝ)))) p :=
    hBd.comp_hasFDerivAt p hray hMem
  have hCoord (j : Fin 2) :=
    ((ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))).hasFDerivAt (x := p) |>.smul
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).hasFDerivAt.comp p hAlong)
  have hConn : HasFDerivAt
      (fun q : ℝ × (Fin 2 → ℝ) => connectionAlongRay B s y q.1 q.2 r) _ p :=
    ((hCoord 0).add (hCoord 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by
        simp only [connectionAlongRay, Fin.sum_univ_two, ray, Bb, Pi.add_apply, Pi.smul_apply',
          Function.comp_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.proj_apply, PiLp.proj_apply])
  rw [hConn.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply, PiLp.proj_apply, ContinuousLinearMap.id_apply,
    map_smul, Fin.sum_univ_two, Function.comp_apply, ray, Bb, D, slab]
  rw [smul_comm (p.2 0) r, smul_comm (p.2 1) r, smul_add]
  abel

omit [FiniteDimensional ℝ 𝔤] in
theorem hasDerivWithinAt_rayVariationCoefficient
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ)
    {p : ℝ × (Fin 2 → ℝ)} (hp : p.1 ∈ Icc 0 (T - s)) (η : Fin 2 → ℝ)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun t => ∑ j : Fin 2, η j • B (s + t * p.1) (torusProj (y + t • p.2)) j)
      (∑ j : Fin 2, η j • fderivWithin ℝ
        (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc s T ×ˢ univ)
        (s + r * p.1, y + r • p.2) p j) (Icc 0 1) r := by
  let Bb : ℝ × (Fin 2 → ℝ) → OneFormVal 𝔤 := fun z => B z.1 (torusProj z.2)
  let slab : Set (ℝ × (Fin 2 → ℝ)) := Icc s T ×ˢ univ
  let γ : ℝ → ℝ × (Fin 2 → ℝ) := fun t => (s + t * p.1, y + t • p.2)
  have hγ : HasDerivAt γ p r := by
    have h : HasDerivAt (fun t : ℝ => ((s, y) : ℝ × (Fin 2 → ℝ)) + t • p) p r := by
      simpa only [id, one_smul] using
        ((hasDerivAt_id r).smul_const p).const_add ((s, y) : ℝ × (Fin 2 → ℝ))
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [γ, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, and_self]
  have hMaps : MapsTo γ (Icc 0 1) slab := by
    intro t ht
    have hle : t * p.1 ≤ p.1 := mul_le_of_le_one_left hp.1 ht.2
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · change s ≤ s + t * p.1
      exact le_add_of_nonneg_right (mul_nonneg ht.1 hp.1)
    · change s + t * p.1 ≤ T
      linarith [hp.2]
  have hBd : HasFDerivWithinAt Bb (fderivWithin ℝ Bb slab (γ r)) slab (γ r) :=
    (hB.differentiableOn (by simp) (γ r) (hMaps hr)).hasFDerivWithinAt
  have hAlong := hBd.comp_hasDerivWithinAt r hγ.hasDerivWithinAt hMaps
  have hCoord (j : Fin 2) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).hasFDerivAt.comp_hasDerivWithinAt r
      hAlong).const_smul (η j)
  convert (hCoord 0).add (hCoord 1) using 1
  · funext t
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
      PiLp.proj_apply, γ, Bb]
  · simp only [Fin.sum_univ_two, PiLp.proj_apply, γ, Bb, slab]

omit [FiniteDimensional ℝ 𝔤] in
theorem torusPartial_eq_fderivWithin_slab
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc s T) (w : Fin 2 → ℝ) (j k : Fin 2) :
    torusPartial j (fun x => B t x k) (torusProj w) =
      fderivWithin ℝ (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc s T ×ˢ univ)
        (t, w) ((0 : ℝ), Pi.single j (1 : ℝ)) k := by
  let Bb : ℝ × (Fin 2 → ℝ) → OneFormVal 𝔤 := fun z => B z.1 (torusProj z.2)
  let slab : Set (ℝ × (Fin 2 → ℝ)) := Icc s T ×ˢ univ
  let g (u : Fin 2 → ℝ) : ℝ × (Fin 2 → ℝ) := (t, u)
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ × (Fin 2 → ℝ) :=
    (0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin 2 → ℝ))
  have hg : HasFDerivAt g L w := (hasFDerivAt_const t w).prodMk (hasFDerivAt_id w)
  have hBd : HasFDerivWithinAt Bb (fderivWithin ℝ Bb slab (t, w)) slab (t, w) :=
    (hB.differentiableOn (by simp) (t, w) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  have hSlice := hBd.comp_hasFDerivAt w hg
    (Filter.Eventually.of_forall fun u => (show g u ∈ slab from ⟨ht, mem_univ _⟩))
  have hk := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).hasFDerivAt.comp w hSlice
  change HasFDerivAt ((fun x => B t x k) ∘ torusProj) _ w at hk
  rw [torusPartial_torusProj hk.differentiableAt, hk.fderiv]
  rfl

/-- At an interior positive lag, the covariant variation of the actual terminal
transport is the integral of its lifted curvature contraction in the same frame.
The integrand is the contraction with the ray direction in the first slot. -/
theorem adjoint_comp_covariantVariation_transportAlongRay
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (bracket X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ)
    {p : ℝ × (Fin 2 → ℝ)} (hp : p.1 ∈ Ioo 0 (T - s)) (v : ℝ × (Fin 2 → ℝ)) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let P (q : ℝ × (Fin 2 → ℝ)) := transportAlongRay act hSkew hB.continuousOn y q.1 q.2
    let C := connectionAlongRay B s y p.1 p.2
    let A (r : ℝ) := B (s + r * p.1) (torusProj (y + r • p.2))
    let N (r : ℝ) := ∑ j : Fin 2, v.2 j • A r j
    let J (r : ℝ) := fderivWithin ℝ
      (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc s T ×ˢ univ)
      (s + r * p.1, y + r • p.2)
    let D (r : ℝ) := ∑ j : Fin 2, v.2 j • J r p j
    let M (r : ℝ) := ∑ j : Fin 2, p.2 j • J r v j
    (P p 1).adjoint.comp
      (fderiv ℝ (fun q => P q 1) p v + (act.toContinuousBilinearMap (N 1)).comp (P p 1)) =
      ∫ r in (0 : ℝ)..1,
        r • (P p r).adjoint.comp
          ((act.toContinuousBilinearMap (D r - M r - bracket (N r) (C r))).comp (P p r)) := by
  intro _ P C A N J D M
  let ρ := act.toContinuousBilinearMap
  let ray (r : ℝ) := (s + r * p.1, y + r • p.2)
  have hRay : Continuous ray :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.smul continuous_const))
  have hMaps : MapsTo ray (Icc 0 1) (Icc s T ×ˢ (univ : Set (Fin 2 → ℝ))) := by
    intro r hr
    have hle : r * p.1 ≤ p.1 := mul_le_of_le_one_left hp.1.le hr.2
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · exact le_add_of_nonneg_right (mul_nonneg hr.1 hp.1.le)
    · change s + r * p.1 ≤ T
      linarith [hp.2]
  have hA : ContinuousOn A (Icc 0 1) := hB.continuousOn.comp hRay.continuousOn hMaps
  have hsT : s < T := by linarith [hp.1, hp.2]
  have hSlab : UniqueDiffOn ℝ (Icc s T ×ˢ (univ : Set (Fin 2 → ℝ))) :=
    (uniqueDiffOn_Icc hsT).prod uniqueDiffOn_univ
  have hJ : ContinuousOn J (Icc 0 1) :=
    (hB.fderivWithin hSlab (m := 0) (by simp)).continuousOn.comp hRay.continuousOn hMaps
  have hSum (f : ℝ → OneFormVal 𝔤) (hf : ContinuousOn f (Icc (0 : ℝ) 1))
      (δ : Fin 2 → ℝ) : ContinuousOn (fun r => ∑ j : Fin 2, δ j • f r j) (Icc 0 1) := by
    simp only [Fin.sum_univ_two]
    exact (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) 0).continuous.comp_continuousOn
      hf).const_smul (δ 0)).add
      (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) 1).continuous.comp_continuousOn
      hf).const_smul (δ 1))
  have hC : ContinuousOn C (Icc 0 1) := hSum A hA p.2
  have hN : ContinuousOn N (Icc 0 1) := hSum A hA v.2
  have hD : ContinuousOn D (Icc 0 1) := hSum _ (hJ.clm_apply continuousOn_const) v.2
  have hM : ContinuousOn M (Icc 0 1) := hSum _ (hJ.clm_apply continuousOn_const) p.2
  have hρ (r : ℝ) (_ : r ∈ Ioo 0 1) : (ρ (C r)).adjoint = -ρ (C r) := by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
    calc
      inner ℝ u (ρ (C r) w) = inner ℝ (ρ (C r) w) u := real_inner_comm _ _
      _ = -inner ℝ w (ρ (C r) u) := hSkew (C r) w u
      _ = -inner ℝ (ρ (C r) u) w := congrArg Neg.neg (real_inner_comm _ _)
  have hPw := (transportAlongRay_spec act hSkew hB.continuousOn y p.2
    (Ioo_subset_Icc_self hp)).2.1
  have hP : ContinuousOn (P p) (Icc 0 1) := fun r hr => (hPw r hr).continuousWithinAt
  have hPt (r : ℝ) (hr : r ∈ Ioo 0 1) :
      HasDerivAt (P p) (-((ρ (C r)).comp (P p r))) r := by
    simpa only [ContinuousLinearMap.neg_comp] using
      (hPw r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hNt (r : ℝ) (hr : r ∈ Ioo 0 1) : HasDerivAt N (D r) r :=
    (hasDerivWithinAt_rayVariationCoefficient hB y (Ioo_subset_Icc_self hp) v.2
      (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hEq := adjoint_comp_fderiv_transportAlongRay_eq_integral act hSkew hB y hp v
  have hIntEq := integral_adjoint_rayCoefficientVariation_eq_endpoint_add
    ρ bracket hBracket hρ hPt hNt hP hC hN hD hM
  have hIntegrands :
      (∫ r in (0 : ℝ)..1, (P p r).adjoint.comp
        ((ρ (fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) =>
          connectionAlongRay B s y q.1 q.2 r) p v)).comp (P p r))) =
      ∫ r in (0 : ℝ)..1, (P p r).adjoint.comp ((ρ (N r + r • M r)).comp (P p r)) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    change (P p r).adjoint.comp ((ρ (fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) =>
      connectionAlongRay B s y q.1 q.2 r) p v)).comp (P p r)) =
      (P p r).adjoint.comp ((ρ (N r + r • M r)).comp (P p r))
    rw [fderiv_connectionAlongRay_param_apply hB y hp v hr]
  change (P p 1).adjoint.comp (fderiv ℝ (fun q => P q 1) p v) =
    -∫ r in (0 : ℝ)..1, (P p r).adjoint.comp
      ((ρ (fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) =>
        connectionAlongRay B s y q.1 q.2 r) p v)).comp (P p r)) at hEq
  rw [ContinuousLinearMap.comp_add, hEq, hIntegrands, hIntEq]
  calc
    _ = -(∫ r in (0 : ℝ)..1,
          r • (P p r).adjoint.comp ((ρ (M r - D r + bracket (N r) (C r))).comp (P p r))) := by
      abel
    _ = _ := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro r _
      have hCurv : D r - M r - bracket (N r) (C r) =
          -(M r - D r + bracket (N r) (C r)) := by abel
      change -(r • (P p r).adjoint.comp ((ρ (M r - D r +
        bracket (N r) (C r))).comp (P p r))) =
        r • (P p r).adjoint.comp ((ρ (D r - M r - bracket (N r) (C r))).comp (P p r))
      rw [hCurv]
      simp only [map_neg, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, smul_neg]

end CurvatureVariation

end YangMillsGlobal


open Filter MeasureTheory Set
open scoped ContDiff Interval InnerProductSpace Topology

namespace YangMillsGlobal

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ 𝔤] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Continuity in the ray parameter of the within-slab lag derivative of the actual
ray coefficient, at a lag wall or interior. -/
theorem continuousOn_fderivWithin_connectionAlongRay_apply_lagWalls
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) (hsT : s < T)
    {p : ℝ × (Fin 2 → ℝ)} (hp : p.1 ∈ Icc 0 (T - s)) (v : ℝ × (Fin 2 → ℝ)) :
    ContinuousOn (fun r => fderivWithin ℝ (fun q : ℝ × (Fin 2 → ℝ) =>
      connectionAlongRay B s y q.1 q.2 r) (Icc 0 (T - s) ×ˢ univ) p v) (Icc 0 1) := by
  let ray (r : ℝ) : ℝ × (Fin 2 → ℝ) := (s + r * p.1, y + r • p.2)
  have hRay : Continuous ray :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.smul continuous_const))
  have hMaps : MapsTo ray (Icc 0 1) (Icc s T ×ˢ (univ : Set (Fin 2 → ℝ))) := by
    intro r hr
    have hle : r * p.1 ≤ p.1 := mul_le_of_le_one_left hp.1 hr.2
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · exact le_add_of_nonneg_right (mul_nonneg hr.1 hp.1)
    · change s + r * p.1 ≤ T
      linarith [hp.2]
  have hSlab : UniqueDiffOn ℝ (Icc s T ×ˢ (univ : Set (Fin 2 → ℝ))) :=
    (uniqueDiffOn_Icc hsT).prod uniqueDiffOn_univ
  have hA : ContinuousOn (fun r => B (s + r * p.1) (torusProj (y + r • p.2))) (Icc 0 1) :=
    hB.continuousOn.comp hRay.continuousOn hMaps
  have hJ : ContinuousOn (fun r => fderivWithin ℝ
      (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc s T ×ˢ univ) (ray r))
      (Icc 0 1) :=
    (hB.fderivWithin hSlab (m := 0) (by simp)).continuousOn.comp hRay.continuousOn hMaps
  have hSum (f : ℝ → OneFormVal 𝔤) (hf : ContinuousOn f (Icc (0 : ℝ) 1))
      (δ : Fin 2 → ℝ) : ContinuousOn (fun r => ∑ j : Fin 2, δ j • f r j) (Icc 0 1) := by
    simp only [Fin.sum_univ_two]
    exact (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) 0).continuous.comp_continuousOn
      hf).const_smul (δ 0)).add
      (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) 1).continuous.comp_continuousOn
      hf).const_smul (δ 1))
  have hN := hSum _ hA v.2
  have hApp : ContinuousOn (fun r => (fderivWithin ℝ
      (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc s T ×ˢ univ) (ray r)) v)
      (Icc 0 1) := hJ.clm_apply continuousOn_const
  have hM := hSum _ hApp p.2
  exact (hN.add (continuousOn_id.smul hM)).congr fun r hr =>
    fderivWithin_connectionAlongRay_param_apply hB y hsT hp v hr

/-- Lag-wall version of `adjoint_comp_fderiv_transportAlongRay_eq_integral`. -/
theorem adjoint_comp_fderivWithin_transportAlongRay_eq_integral_lagWalls
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) (hsT : s < T)
    {p : ℝ × (Fin 2 → ℝ)} (hp : p.1 ∈ Icc 0 (T - s)) (v : ℝ × (Fin 2 → ℝ)) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let P (q : ℝ × (Fin 2 → ℝ)) := transportAlongRay act hSkew hB.continuousOn y q.1 q.2
    let Z (r : ℝ) := fderivWithin ℝ (fun q => P q r) (Icc 0 (T - s) ×ˢ univ) p v
    (P p 1).adjoint.comp (Z 1) = -∫ r in (0 : ℝ)..1,
      (P p r).adjoint.comp ((act.toContinuousBilinearMap (fderivWithin ℝ
        (fun q : ℝ × (Fin 2 → ℝ) => connectionAlongRay B s y q.1 q.2 r)
        (Icc 0 (T - s) ×ˢ univ) p v)).comp (P p r)) := by
  intro _ P Z
  let A (r : ℝ) := act.toContinuousBilinearMap (connectionAlongRay B s y p.1 p.2 r)
  let D (r : ℝ) := act.toContinuousBilinearMap (fderivWithin ℝ
    (fun q : ℝ × (Fin 2 → ℝ) => connectionAlongRay B s y q.1 q.2 r)
    (Icc 0 (T - s) ×ˢ univ) p v)
  let F (r : ℝ) := -((D r).comp (P p r))
  have hA (r : ℝ) (_ : r ∈ Ioo (0 : ℝ) 1) : (A r).adjoint = -(A r) := by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
    calc
      inner ℝ u (A r w) = inner ℝ (A r w) u := real_inner_comm _ _
      _ = -inner ℝ w (A r u) := hSkew (connectionAlongRay B s y p.1 p.2 r) w u
      _ = -inner ℝ (A r u) w := congrArg Neg.neg (real_inner_comm _ _)
  have hP (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (P p) (-((A r).comp (P p r))) (Icc 0 1) r := by
    simpa only [A, ContinuousLinearMap.neg_comp] using
      (transportAlongRay_spec act hSkew hB.continuousOn y p.2 hp).2.1 r hr
  have hZ (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt Z (-((A r).comp (Z r)) + F r) (Icc 0 1) r := by
    have h := hasDerivWithinAt_fderivWithin_transportAlongRay_lagWalls
      act hSkew hB y hsT hp v hr
    refine h.congr_deriv ?_
    simp only [D, Z, A, F, P, ContinuousLinearMap.neg_comp, sub_eq_add_neg]
    abel
  have hPc : ContinuousOn (P p) (Icc 0 1) := fun r hr => (hP r hr).continuousWithinAt
  have hZc : ContinuousOn Z (Icc 0 1) := fun r hr => (hZ r hr).continuousWithinAt
  have hDc : ContinuousOn D (Icc 0 1) :=
    act.toContinuousBilinearMap.continuous.comp_continuousOn
      (continuousOn_fderivWithin_connectionAlongRay_apply_lagWalls hB y hsT hp v)
  have hFc : ContinuousOn F (Icc 0 1) := (hDc.clm_comp hPc).neg
  have hZ₀ : Z 0 = 0 := by
    dsimp only [Z, P]
    rw [fderivWithin_transportAlongRay_zero_lagWalls act hSkew hB.continuousOn y hsT hp,
      zero_apply]
  have h := adjoint_comp_rayVariation_eq_integral hA hPc hZc hFc hZ₀
    (fun r hr => (hP r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
    (fun r hr => (hZ r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
  simpa only [F, D, ContinuousLinearMap.comp_neg, intervalIntegral.integral_neg] using h

/-- Lag-wall (closed slab, one-sided in lag) version of
`adjoint_comp_covariantVariation_transportAlongRay`. -/
theorem adjoint_comp_covariantVariation_transportAlongRay_lagWalls
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (bracket X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) (hsT : s < T)
    {p : ℝ × (Fin 2 → ℝ)} (hp : p.1 ∈ Icc 0 (T - s)) (v : ℝ × (Fin 2 → ℝ)) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let P (q : ℝ × (Fin 2 → ℝ)) := transportAlongRay act hSkew hB.continuousOn y q.1 q.2
    let C := connectionAlongRay B s y p.1 p.2
    let A (r : ℝ) := B (s + r * p.1) (torusProj (y + r • p.2))
    let N (r : ℝ) := ∑ j : Fin 2, v.2 j • A r j
    let J (r : ℝ) := fderivWithin ℝ
      (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc s T ×ˢ univ)
      (s + r * p.1, y + r • p.2)
    let D (r : ℝ) := ∑ j : Fin 2, v.2 j • J r p j
    let M (r : ℝ) := ∑ j : Fin 2, p.2 j • J r v j
    (P p 1).adjoint.comp
      (fderivWithin ℝ (fun q => P q 1) (Icc 0 (T - s) ×ˢ univ) p v +
        (act.toContinuousBilinearMap (N 1)).comp (P p 1)) =
      ∫ r in (0 : ℝ)..1,
        r • (P p r).adjoint.comp
          ((act.toContinuousBilinearMap (D r - M r - bracket (N r) (C r))).comp (P p r)) := by
  intro _ P C A N J D M
  let ρ := act.toContinuousBilinearMap
  let ray (r : ℝ) := (s + r * p.1, y + r • p.2)
  have hRay : Continuous ray :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.smul continuous_const))
  have hMaps : MapsTo ray (Icc 0 1) (Icc s T ×ˢ (univ : Set (Fin 2 → ℝ))) := by
    intro r hr
    have hle : r * p.1 ≤ p.1 := mul_le_of_le_one_left hp.1 hr.2
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · exact le_add_of_nonneg_right (mul_nonneg hr.1 hp.1)
    · change s + r * p.1 ≤ T
      linarith [hp.2]
  have hA : ContinuousOn A (Icc 0 1) := hB.continuousOn.comp hRay.continuousOn hMaps
  have hSlab : UniqueDiffOn ℝ (Icc s T ×ˢ (univ : Set (Fin 2 → ℝ))) :=
    (uniqueDiffOn_Icc hsT).prod uniqueDiffOn_univ
  have hJ : ContinuousOn J (Icc 0 1) :=
    (hB.fderivWithin hSlab (m := 0) (by simp)).continuousOn.comp hRay.continuousOn hMaps
  have hSum (f : ℝ → OneFormVal 𝔤) (hf : ContinuousOn f (Icc (0 : ℝ) 1))
      (δ : Fin 2 → ℝ) : ContinuousOn (fun r => ∑ j : Fin 2, δ j • f r j) (Icc 0 1) := by
    simp only [Fin.sum_univ_two]
    exact (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) 0).continuous.comp_continuousOn
      hf).const_smul (δ 0)).add
      (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) 1).continuous.comp_continuousOn
      hf).const_smul (δ 1))
  have hC : ContinuousOn C (Icc 0 1) := hSum A hA p.2
  have hN : ContinuousOn N (Icc 0 1) := hSum A hA v.2
  have hD : ContinuousOn D (Icc 0 1) := hSum _ (hJ.clm_apply continuousOn_const) v.2
  have hM : ContinuousOn M (Icc 0 1) := hSum _ (hJ.clm_apply continuousOn_const) p.2
  have hρ (r : ℝ) (_ : r ∈ Ioo 0 1) : (ρ (C r)).adjoint = -ρ (C r) := by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
    calc
      inner ℝ u (ρ (C r) w) = inner ℝ (ρ (C r) w) u := real_inner_comm _ _
      _ = -inner ℝ w (ρ (C r) u) := hSkew (C r) w u
      _ = -inner ℝ (ρ (C r) u) w := congrArg Neg.neg (real_inner_comm _ _)
  have hPw := (transportAlongRay_spec act hSkew hB.continuousOn y p.2 hp).2.1
  have hP : ContinuousOn (P p) (Icc 0 1) := fun r hr => (hPw r hr).continuousWithinAt
  have hPt (r : ℝ) (hr : r ∈ Ioo 0 1) :
      HasDerivAt (P p) (-((ρ (C r)).comp (P p r))) r := by
    simpa only [ContinuousLinearMap.neg_comp] using
      (hPw r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hNt (r : ℝ) (hr : r ∈ Ioo 0 1) : HasDerivAt N (D r) r :=
    (hasDerivWithinAt_rayVariationCoefficient hB y hp v.2
      (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hEq :=
    adjoint_comp_fderivWithin_transportAlongRay_eq_integral_lagWalls act hSkew hB y hsT hp v
  have hIntEq := integral_adjoint_rayCoefficientVariation_eq_endpoint_add
    ρ bracket hBracket hρ hPt hNt hP hC hN hD hM
  have hIntegrands :
      (∫ r in (0 : ℝ)..1, (P p r).adjoint.comp
        ((ρ (fderivWithin ℝ (fun q : ℝ × (Fin 2 → ℝ) =>
          connectionAlongRay B s y q.1 q.2 r) (Icc 0 (T - s) ×ˢ univ) p v)).comp (P p r))) =
      ∫ r in (0 : ℝ)..1, (P p r).adjoint.comp ((ρ (N r + r • M r)).comp (P p r)) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    change (P p r).adjoint.comp ((ρ (fderivWithin ℝ (fun q : ℝ × (Fin 2 → ℝ) =>
      connectionAlongRay B s y q.1 q.2 r) (Icc 0 (T - s) ×ˢ univ) p v)).comp (P p r)) =
      (P p r).adjoint.comp ((ρ (N r + r • M r)).comp (P p r))
    rw [fderivWithin_connectionAlongRay_param_apply hB y hsT hp v hr]
  change (P p 1).adjoint.comp (fderivWithin ℝ (fun q => P q 1) (Icc 0 (T - s) ×ˢ univ) p v) =
    -∫ r in (0 : ℝ)..1, (P p r).adjoint.comp
      ((ρ (fderivWithin ℝ (fun q : ℝ × (Fin 2 → ℝ) =>
        connectionAlongRay B s y q.1 q.2 r) (Icc 0 (T - s) ×ˢ univ) p v)).comp (P p r)) at hEq
  rw [ContinuousLinearMap.comp_add, hEq, hIntegrands, hIntEq]
  calc
    _ = -(∫ r in (0 : ℝ)..1,
          r • (P p r).adjoint.comp ((ρ (M r - D r + bracket (N r) (C r))).comp (P p r))) := by
      abel
    _ = _ := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro r _
      have hCurv : D r - M r - bracket (N r) (C r) =
          -(M r - D r + bracket (N r) (C r)) := by abel
      change -(r • (P p r).adjoint.comp ((ρ (M r - D r +
        bracket (N r) (C r))).comp (P p r))) =
        r • (P p r).adjoint.comp ((ρ (D r - M r - bracket (N r) (C r))).comp (P p r))
      rw [hCurv]
      simp only [map_neg, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, smul_neg]

end YangMillsGlobal


namespace YangMillsGlobal

open Filter MeasureTheory Set
open scoped ContDiff Interval InnerProductSpace Topology

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Terminal-lag-wall covariant gradient of the actual transported field. -/
theorem covD_actualTransport_lagWalls
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (bracket X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) (hsT : s < T)
    {lag : ℝ} (hlag : lag ∈ Icc 0 (T - s)) (δ : Fin 2 → ℝ) (j : Fin 2) (e : E)
    {U : Torus2 → E}
    (hU : (fun x : Fin 2 → ℝ => U (torusProj x)) =ᶠ[𝓝 (y + δ)]
      fun x => transportAlongRay act hSkew hB.continuousOn y lag (x - y) 1 e) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let P (q : ℝ × (Fin 2 → ℝ)) := transportAlongRay act hSkew hB.continuousOn y q.1 q.2
    let p : ℝ × (Fin 2 → ℝ) := (lag, δ)
    let v : ℝ × (Fin 2 → ℝ) := (0, Pi.single j 1)
    let C := connectionAlongRay B s y p.1 p.2
    let A (r : ℝ) := B (s + r * p.1) (torusProj (y + r • p.2))
    let N (r : ℝ) := ∑ i : Fin 2, v.2 i • A r i
    let J (r : ℝ) := fderivWithin ℝ
      (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc s T ×ˢ univ)
      (s + r * p.1, y + r • p.2)
    let D (r : ℝ) := ∑ i : Fin 2, v.2 i • J r p i
    let M (r : ℝ) := ∑ i : Fin 2, p.2 i • J r v i
    covD act (B (s + lag)) j U (torusProj (y + δ)) =
      ((P p 1).comp (∫ r in (0 : ℝ)..1, r • (P p r).adjoint.comp
        ((act.toContinuousBilinearMap (D r - M r - bracket (N r) (C r))).comp (P p r)))) e := by
  intro _ P p v C A N J D M
  set S : Set (ℝ × (Fin 2 → ℝ)) := Icc 0 (T - s) ×ˢ univ with hS
  have hpS : p ∈ S := ⟨hlag, mem_univ _⟩
  have hSu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc (sub_pos.mpr hsT)).prod uniqueDiffOn_univ
  have hmain := adjoint_comp_covariantVariation_transportAlongRay_lagWalls
    act bracket hSkew hBracket hB y hsT (p := p) hlag v
  have hinv : (P p 1).comp (P p 1).adjoint = ContinuousLinearMap.id ℝ E :=
    (transportAlongRay_adjoint_inverse act hSkew hB.continuousOn y p.2
    (r := 1) hlag ⟨zero_le_one, le_rfl⟩).2
  -- Z + ρ(N 1) P 1 = P 1 ∘ I
  set Z := fderivWithin ℝ (fun q => P q 1) S p v with hZ
  set I := ∫ r in (0 : ℝ)..1, r • (P p r).adjoint.comp
    ((act.toContinuousBilinearMap (D r - M r - bracket (N r) (C r))).comp (P p r)) with hI
  have hrec : Z + (act.toContinuousBilinearMap (N 1)).comp (P p 1) = (P p 1).comp I := by
    change (P p 1).adjoint.comp (Z + (act.toContinuousBilinearMap (N 1)).comp (P p 1)) = I at hmain
    have h := congrArg (fun X : E →L[ℝ] E => (P p 1).comp X) hmain
    change (P p 1).comp ((P p 1).adjoint.comp
      (Z + (act.toContinuousBilinearMap (N 1)).comp (P p 1))) = (P p 1).comp I at h
    rw [← ContinuousLinearMap.comp_assoc, hinv, ContinuousLinearMap.id_comp] at h
    exact h
  -- spatial slice: Z e = derivative of the lifted field
  have hd := differentiableWithinAt_transportAlongRay_lagWalls act hSkew hB y hsT hlag
    (r := 1) (p := p) ⟨zero_le_one, le_rfl⟩
  have hF : HasFDerivWithinAt (fun q => P q 1 e)
      ((ContinuousLinearMap.apply ℝ E e).comp (fderivWithin ℝ (fun q => P q 1) S p)) S p :=
    (ContinuousLinearMap.apply ℝ E e).hasFDerivAt.comp_hasFDerivWithinAt p
      hd.hasFDerivWithinAt
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ × (Fin 2 → ℝ) :=
    (0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)
  have hg : HasFDerivAt (fun w : Fin 2 → ℝ => ((lag, w) : ℝ × (Fin 2 → ℝ))) L δ :=
    (hasFDerivAt_const lag δ).prodMk (hasFDerivAt_id δ)
  have hSlice := hF.comp_hasFDerivAt δ hg
    (Filter.Eventually.of_forall fun w => (show ((lag, w) : ℝ × (Fin 2 → ℝ)) ∈ S from
      ⟨hlag, mem_univ _⟩))
  -- translate by y to match `hU`
  have hTr : HasFDerivAt (fun x : Fin 2 → ℝ => x - y) (ContinuousLinearMap.id ℝ _) (y + δ) :=
    (hasFDerivAt_id _).sub_const y
  have hBase : y + δ - y = δ := add_sub_cancel_left y δ
  have hShift : HasFDerivAt (fun w : Fin 2 → ℝ => P (lag, w) 1 e)
      (((ContinuousLinearMap.apply ℝ E e).comp
        (fderivWithin ℝ (fun q => P q 1) S p)).comp L) (y + δ - y) := by
    rw [hBase]
    exact hSlice
  have hSlice' := hShift.comp (y + δ) hTr
  have hUd := hSlice'.congr_of_eventuallyEq hU
  have hPart : torusPartial j U (torusProj (y + δ)) = Z e := by
    rw [torusPartial_torusProj hUd.differentiableAt]
    change fderiv ℝ (fun x => U (torusProj x)) (y + δ) (Pi.single j 1) = Z e
    rw [hUd.fderiv]
    simp [L, hZ, v]
  have hUpt : U (torusProj (y + δ)) = P p 1 e := by
    simpa using hU.self_of_nhds
  have hN1 : N 1 = B (s + lag) (torusProj (y + δ)) j := by
    simp [N, A, v, p, Pi.single_apply]
  rw [covD, hPart, hUpt]
  have := congrArg (fun X : E →L[ℝ] E => X e) hrec
  simpa [hN1] using this

end YangMillsGlobal

namespace YangMillsGlobal

section RayConjugateEstimate

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- Use the operator norm on the endomorphism space.
noncomputable local instance rayConjugateEndomorphismNorm : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance rayConjugateEndomorphismNormedSpace : NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

/-- The L5742 endpoint change for actual ray transport is bounded in operator
norm by a uniform bound on the coefficient derivative plus commutator. -/
theorem norm_transportAlongRay_conj_sub_le_of_rayDeriv
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (bracket X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y δ : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Icc 0 (T - s))
    {K K' : ℝ → 𝔤} (hKt : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt K (K' r) r)
    (hK : ContinuousOn K (Icc 0 1)) (hK' : ContinuousOn K' (Icc 0 1)) {M : ℝ}
    (hM : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖K' r + bracket (connectionAlongRay B s y lag δ r) (K r)‖ ≤ M) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let P := transportAlongRay act hSkew hB y lag δ
    ‖(P 1).adjoint.comp ((act.toContinuousBilinearMap (K 1)).comp (P 1)) -
        act.toContinuousBilinearMap (K 0)‖ ≤ ‖act.toContinuousBilinearMap‖ * M := by
  intro _ P
  let ρ := act.toContinuousBilinearMap
  let C := connectionAlongRay B s y lag δ
  have hspec := transportAlongRay_spec act hSkew hB y δ hlag
  have hPw := hspec.2.1
  have hP : ContinuousOn P (Icc 0 1) := fun r hr => (hPw r hr).continuousWithinAt
  have hPt (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : HasDerivAt P (-((ρ (C r)).comp (P r))) r := by
    simpa only [ContinuousLinearMap.neg_comp] using
      (hPw r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hρ (r : ℝ) (_ : r ∈ Ioo (0 : ℝ) 1) : (ρ (C r)).adjoint = -ρ (C r) := by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
    calc
      inner ℝ u (ρ (C r) w) = inner ℝ (ρ (C r) w) u := real_inner_comm _ _
      _ = -inner ℝ w (ρ (C r) u) := hSkew (C r) w u
      _ = -inner ℝ (ρ (C r) u) w := congrArg Neg.neg (real_inner_comm _ _)
  have hC : ContinuousOn C (Icc 0 1) := by
    let ray (r : ℝ) : ℝ × (Fin 2 → ℝ) := (s + r * lag, y + r • δ)
    have hRay : Continuous ray :=
      (continuous_const.add (continuous_id.mul continuous_const)).prodMk
        (continuous_const.add (continuous_id.smul continuous_const))
    have hMaps : MapsTo ray (Icc 0 1) (Icc s T ×ˢ (univ : Set (Fin 2 → ℝ))) := by
      intro r hr
      have hle : r * lag ≤ lag := mul_le_of_le_one_left hlag.1 hr.2
      refine ⟨⟨?_, ?_⟩, mem_univ _⟩
      · exact le_add_of_nonneg_right (mul_nonneg hr.1 hlag.1)
      · change s + r * lag ≤ T
        linarith [hlag.2]
    have hA : ContinuousOn (fun r => B (s + r * lag) (torusProj (y + r • δ))) (Icc 0 1) :=
      hB.comp hRay.continuousOn hMaps
    change ContinuousOn
      (fun r => ∑ j : Fin 2, δ j • B (s + r * lag) (torusProj (y + r • δ)) j) (Icc 0 1)
    simp only [Fin.sum_univ_two]
    have hComponent (j : Fin 2) :
        ContinuousOn (fun r => B (s + r * lag) (torusProj (y + r • δ)) j) (Icc 0 1) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp_continuousOn hA
    exact ((hComponent 0).const_smul (δ 0)).add ((hComponent 1).const_smul (δ 1))
  have hPn (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : ‖P r‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u =>
      ((norm_transportAlongRay_apply act hSkew hB y δ hlag hr u).trans (one_mul _).symm).le
  have hId := adjoint_comp_rayConjugate_sub_eq_integral ρ bracket hBracket hρ hPt hKt
    hP hC hK hK' hspec.1
  have hpt : ∀ r ∈ Set.uIoc (0 : ℝ) 1,
      ‖(P r).adjoint.comp ((ρ (K' r + bracket (C r) (K r))).comp (P r))‖ ≤ ‖ρ‖ * M := by
    intro r hr
    rw [uIoc_of_le zero_le_one] at hr
    have hr' : r ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hr
    have hAdj : ‖(P r).adjoint‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      exact hPn r hr'
    have hρr : ‖ρ (K' r + bracket (C r) (K r))‖ ≤ ‖ρ‖ * M :=
      (ρ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM r hr') (norm_nonneg ρ))
    have hM0 : 0 ≤ ‖ρ‖ * M := (norm_nonneg _).trans hρr
    calc ‖(P r).adjoint.comp ((ρ (K' r + bracket (C r) (K r))).comp (P r))‖
        ≤ ‖(P r).adjoint‖ * (‖ρ (K' r + bracket (C r) (K r))‖ * ‖P r‖) :=
          ((P r).adjoint.opNorm_comp_le _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * ((‖ρ‖ * M) * 1) :=
          mul_le_mul hAdj (mul_le_mul hρr (hPn r hr') (norm_nonneg _) hM0) (by positivity)
            zero_le_one
      _ = ‖ρ‖ * M := by ring
  have hInt := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_one, mul_one] at hInt
  calc _ = ‖∫ r in (0 : ℝ)..1,
          (P r).adjoint.comp ((ρ (K' r + bracket (C r) (K r))).comp (P r))‖ :=
        congrArg norm hId
    _ ≤ ‖ρ‖ * M := hInt

end RayConjugateEstimate

end YangMillsGlobal

end
