/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.Bracket
public import Mathlib.Analysis.ODE.ExistUnique

import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Linear transport for temporal gauge

On a compact time interval a continuous linear ODE has a solution on the entire
interval. The Picard operator acts on all continuous curves: its iterates have
the factorial bound, so some iterate is a contraction even on a long interval.

The intrinsic adjoint transport preserves brackets and the inner product. Both
left and right compositions are supported, together with the forced linear
equation for spatial logarithmic derivatives. These are the pointwise ODE
ingredients for gauge recovery; joint spatial smoothness and the spatial
covariance identities are separate obligations.
-/

public section

namespace YangMillsGlobal

open Set Function Metric MeasureTheory intervalIntegral
open scoped Topology Nat NNReal

namespace TemporalGauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b : ℝ}

private noncomputable def curveExtend (hab : a ≤ b) (u : C(Icc a b, E)) : ℝ → E :=
  fun t => u (projIcc a b hab t)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem curveExtend_continuous (hab : a ≤ b) (u : C(Icc a b, E)) :
    Continuous (curveExtend hab u) :=
  u.continuous.comp continuous_projIcc

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem curveExtend_of_mem (hab : a ≤ b) (u : C(Icc a b, E))
    {t : ℝ} (ht : t ∈ Icc a b) : curveExtend hab u t = u ⟨t, ht⟩ := by
  simp [curveExtend, projIcc_of_mem hab ht]

private noncomputable def linearPicard (hab : a ≤ b) (A : ℝ → E →L[ℝ] E)
    (hA : Continuous A) (x : E) (u : C(Icc a b, E)) : C(Icc a b, E) where
  toFun t := x + ∫ s in a..t.1, A s (curveExtend hab u s)
  continuous_toFun := by
    have hc : Continuous (fun s => A s (curveExtend hab u s)) :=
      hA.clm_apply (curveExtend_continuous hab u)
    exact (continuous_const.add
      (continuous_primitive (fun c d => hc.intervalIntegrable c d) a)).comp continuous_subtype_val

omit [CompleteSpace E] in
private theorem linearPicard_integrable (hab : a ≤ b) (A : ℝ → E →L[ℝ] E)
    (hA : Continuous A) (u : C(Icc a b, E)) (c d : ℝ) :
    IntervalIntegrable (fun s => A s (curveExtend hab u s)) volume c d :=
  (hA.clm_apply (curveExtend_continuous hab u)).intervalIntegrable c d

omit [CompleteSpace E] in
private theorem linearPicard_iterate_apply_le (hab : a ≤ b) (A : ℝ → E →L[ℝ] E)
    (hA : Continuous A) (K : ℝ≥0) (hK : ∀ t ∈ Icc a b, ‖A t‖ ≤ K)
    (x : E) (u v : C(Icc a b, E)) (n : ℕ) (t : Icc a b) :
    dist (((linearPicard hab A hA x)^[n]) u t)
      (((linearPicard hab A hA x)^[n]) v t) ≤
      (K * |t.1 - a|) ^ n / n ! * dist u v := by
  induction n generalizing t with
  | zero => simpa using ContinuousMap.dist_apply_le_dist (f := u) (g := v) t
  | succ n hn =>
    rw [iterate_succ_apply', iterate_succ_apply', dist_eq_norm]
    change ‖(x + ∫ s in a..t.1,
      A s (curveExtend hab ((linearPicard hab A hA x)^[n] u) s)) -
      (x + ∫ s in a..t.1,
      A s (curveExtend hab ((linearPicard hab A hA x)^[n] v) s))‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      (linearPicard_integrable hab A hA _ a t.1)
      (linearPicard_integrable hab A hA _ a t.1)]
    calc
      _ ≤ ∫ s in uIoc a t.1, K ^ (n + 1) * |s - a| ^ n / n ! * dist u v := by
        rw [intervalIntegral.norm_intervalIntegral_eq]
        apply MeasureTheory.norm_integral_le_of_norm_le
          (Continuous.integrableOn_uIoc (by fun_prop))
        apply (ae_restrict_mem measurableSet_Ioc).mono
        intro s hs
        have hs' : s ∈ Icc a b :=
          (uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, hab⟩ t.2)) hs
        rw [← map_sub, curveExtend_of_mem hab _ hs', curveExtend_of_mem hab _ hs']
        calc
          _ ≤ ‖A s‖ * ‖((linearPicard hab A hA x)^[n] u) ⟨s, hs'⟩ -
              ((linearPicard hab A hA x)^[n] v) ⟨s, hs'⟩‖ := (A s).le_opNorm _
          _ ≤ K * dist (((linearPicard hab A hA x)^[n] u) ⟨s, hs'⟩)
              (((linearPicard hab A hA x)^[n] v) ⟨s, hs'⟩) := by
            rw [dist_eq_norm]
            exact mul_le_mul_of_nonneg_right (hK s hs') (norm_nonneg _)
          _ ≤ K ^ (n + 1) * |s - a| ^ n / n ! * dist u v := by
            rw [pow_succ', mul_assoc, mul_div_assoc, mul_assoc]
            gcongr
            simpa [mul_pow] using hn ⟨s, hs'⟩
      _ ≤ (K * |t.1 - a|) ^ (n + 1) / (n + 1) ! * dist u v := by
        apply le_of_abs_le
        rw [← intervalIntegral.abs_intervalIntegral_eq, intervalIntegral.integral_mul_const,
          intervalIntegral.integral_div, intervalIntegral.integral_const_mul, abs_mul, abs_div,
          abs_mul, intervalIntegral.abs_intervalIntegral_eq, integral_pow_abs_sub_uIoc, abs_div,
          abs_pow, abs_pow, abs_dist, NNReal.abs_eq, abs_abs, mul_div, div_div, ← abs_mul,
          ← Nat.cast_succ, ← Nat.cast_mul, ← Nat.factorial_succ, Nat.abs_cast, ← mul_pow]

omit [CompleteSpace E] in
private theorem linearPicard_iterate_le (hab : a ≤ b) (A : ℝ → E →L[ℝ] E)
    (hA : Continuous A) (K : ℝ≥0) (hK : ∀ t ∈ Icc a b, ‖A t‖ ≤ K)
    (x : E) (u v : C(Icc a b, E)) (n : ℕ) :
    dist (((linearPicard hab A hA x)^[n]) u)
      (((linearPicard hab A hA x)^[n]) v) ≤
      (K * (b - a)) ^ n / n ! * dist u v := by
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  apply (linearPicard_iterate_apply_le hab A hA K hK x u v n t).trans
  gcongr
  rw [abs_of_nonneg (sub_nonneg.mpr t.2.1)]
  exact sub_le_sub_right t.2.2 a

/-- A continuous linear equation has a solution on a whole compact interval.
The derivative is within the closed interval, including its endpoints. -/
theorem exists_linearODE_Icc (hab : a ≤ b) (A : ℝ → E →L[ℝ] E)
    (hA : Continuous A) (x : E) :
    ∃ u : ℝ → E, u a = x ∧ ∀ t ∈ Icc a b,
      HasDerivWithinAt u (A t (u t)) (Icc a b) t := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hA.continuousOn
  let K' : ℝ≥0 := ⟨max K 0, le_max_right _ _⟩
  have hK' : ∀ t ∈ Icc a b, ‖A t‖ ≤ K' := fun t ht =>
    (hK t ht).trans (le_max_left _ _)
  obtain ⟨n, hn⟩ :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop (K' * (b - a))).eventually
      (gt_mem_nhds zero_lt_one) |>.exists
  have hnonneg : 0 ≤ (K' * (b - a)) ^ n / n ! := by positivity
  have hcontract : ContractingWith ⟨_, hnonneg⟩ (linearPicard hab A hA x)^[n] :=
    ⟨hn, LipschitzWith.of_dist_le_mul (fun u v => linearPicard_iterate_le hab A hA K' hK' x u v n)⟩
  obtain ⟨u, hu⟩ : ∃ u : C(Icc a b, E), IsFixedPt (linearPicard hab A hA x) u :=
    ⟨_, hcontract.isFixedPt_fixedPoint_iterate⟩
  have heq (t : ℝ) (ht : t ∈ Icc a b) : curveExtend hab u t =
      ODE.picard (fun s y => A s y) a x (curveExtend hab u) t := by
    rw [curveExtend_of_mem hab u ht]
    exact (congrArg (fun v : C(Icc a b, E) => v ⟨t, ht⟩) hu).symm
  refine ⟨curveExtend hab u, ?_, fun t ht => ?_⟩
  · rw [heq a ⟨le_rfl, hab⟩, ODE.picard_apply₀]
  · exact (ODE.hasDerivWithinAt_picard_Icc (f := fun s y => A s y) ⟨le_rfl, hab⟩
      (u := univ) (by fun_prop) (curveExtend_continuous hab u).continuousOn
      (fun _ _ => mem_univ _) x ht).congr_of_mem (fun s hs => heq s hs) ht

/-- The coefficient need only be continuous on the interval of interest. -/
theorem exists_linearODE_Icc_of_continuousOn (hab : a ≤ b) (A : ℝ → E →L[ℝ] E)
    (hA : ContinuousOn A (Icc a b)) (x : E) :
    ∃ u : ℝ → E, u a = x ∧ ∀ t ∈ Icc a b,
      HasDerivWithinAt u (A t (u t)) (Icc a b) t := by
  let A' : ℝ → E →L[ℝ] E := fun t => A (projIcc a b hab t)
  have hA' : Continuous A' :=
    hA.domRestrict.comp continuous_projIcc
  obtain ⟨u, hu, hdu⟩ := exists_linearODE_Icc hab A' hA' x
  refine ⟨u, hu, fun t ht => ?_⟩
  simpa [A', projIcc_of_mem hab ht] using hdu t ht

omit [CompleteSpace E] in
/-- Compact-interval uniqueness for linear transport, including initial data at
the left endpoint. -/
theorem linearODE_Icc_unique (A : ℝ → E →L[ℝ] E)
    (hA : ContinuousOn A (Icc a b)) (u v : ℝ → E)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (A t (u t)) (Icc a b) t)
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (A t (v t)) (Icc a b) t)
    (hinit : u a = v a) : EqOn u v (Icc a b) := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let K' : ℝ≥0 := ⟨max K 0, le_max_right _ _⟩
  apply ODE_solution_unique_of_mem_Icc_right (v := fun t y => A t y)
    (s := fun _ => univ) (K := K')
  · intro t ht
    apply LipschitzWith.lipschitzOnWith
    apply (ContinuousLinearMap.opNorm_le_iff_lipschitzWith (f := A t)).mp
    exact (hK t (Ico_subset_Icc_self ht)).trans (le_max_left _ _)
  · exact HasDerivWithinAt.continuousOn hu
  · intro t ht
    exact (hu t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  · exact fun _ _ => mem_univ _
  · exact HasDerivWithinAt.continuousOn hv
  · intro t ht
    exact (hv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  · exact fun _ _ => mem_univ _
  · exact hinit

/-- Time regularity of linear ODE solutions follows directly from that of the
coefficient; no loss of differentiability occurs at the interval endpoints. -/
theorem contDiffOn_linearODE_Icc {m : ℕ∞} (A : ℝ → E →L[ℝ] E)
    (hA : ContDiffOn ℝ m A (Icc a b)) (u : ℝ → E)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (A t (u t)) (Icc a b) t) :
    ContDiffOn ℝ m u (Icc a b) := by
  apply ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (u := univ) _ hu
    (fun _ _ => mem_univ _)
  have hAf : ContDiffOn ℝ m (fun z : ℝ × E => A z.1)
      ((Icc a b) ×ˢ (univ : Set E)) :=
    hA.comp contDiffOn_fst (fun _ hz => hz.1)
  exact hAf.clm_apply contDiffOn_snd

/-- A forced linear equation is a homogeneous linear equation on `E × ℝ`,
with a final coordinate that stays equal to one. -/
theorem exists_forcedLinearODE_Icc (hab : a ≤ b) (A : ℝ → E →L[ℝ] E)
    (hA : ContinuousOn A (Icc a b)) (f : ℝ → E) (hf : ContinuousOn f (Icc a b)) (x : E) :
    ∃ u : ℝ → E, u a = x ∧ ∀ t ∈ Icc a b,
      HasDerivWithinAt u (A t (u t) + f t) (Icc a b) t := by
  let B : ℝ → (E × ℝ) →L[ℝ] (E × ℝ) := fun t =>
    (ContinuousLinearMap.inl ℝ E ℝ).comp
      ((A t).comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (ContinuousLinearMap.toSpanSingleton ℝ (f t)).comp (ContinuousLinearMap.snd ℝ E ℝ))
  have hB : ContinuousOn B (Icc a b) := by
    have hspan : ContinuousOn (fun t => ContinuousLinearMap.toSpanSingleton ℝ (f t))
        (Icc a b) :=
      (ContinuousLinearMap.toSpanSingletonLIE ℝ E).continuous.comp_continuousOn hf
    exact continuousOn_const.clm_comp
      ((hA.clm_comp continuousOn_const).add (hspan.clm_comp continuousOn_const))
  obtain ⟨z, hza, hz⟩ := exists_linearODE_Icc_of_continuousOn hab B hB (x, 1)
  have hsnd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => (z s).2) 0 (Icc a b) t := by
    simpa [B, Function.comp_def] using
      (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)
  have hsnd_eq : ∀ t ∈ Icc a b, (z t).2 = 1 := by
    apply linearODE_Icc_unique (fun _ => (0 : ℝ →L[ℝ] ℝ)) continuousOn_const
      (fun t => (z t).2) (fun _ => 1)
      (by simpa using hsnd)
      (by simpa using fun t (_ : t ∈ Icc a b) => hasDerivWithinAt_const t (Icc a b) (1 : ℝ))
      (congrArg Prod.snd hza)
  refine ⟨fun t => (z t).1, congrArg Prod.fst hza, fun t ht => ?_⟩
  simpa [B, hsnd_eq t ht, Function.comp_def] using
    (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)

/-- Smooth coefficients and forcing give a smooth solution up to the time
endpoints. -/
theorem contDiffOn_forcedLinearODE_Icc {m : ℕ∞} (A : ℝ → E →L[ℝ] E)
    (hA : ContDiffOn ℝ m A (Icc a b)) (f : ℝ → E) (hf : ContDiffOn ℝ m f (Icc a b))
    (u : ℝ → E)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (A t (u t) + f t) (Icc a b) t) :
    ContDiffOn ℝ m u (Icc a b) := by
  apply ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (f := fun t y => A t y + f t)
    (u := univ) _ hu
    (fun _ _ => mem_univ _)
  have hAf : ContDiffOn ℝ m (fun z : ℝ × E => A z.1)
      ((Icc a b) ×ˢ (univ : Set E)) :=
    hA.comp contDiffOn_fst (fun _ hz => hz.1)
  exact (hAf.clm_apply contDiffOn_snd).add
    (hf.comp contDiffOn_fst (fun _ hz => hz.1))

omit [CompleteSpace E] in
/-- Uniqueness also holds for the inhomogeneous equation. -/
theorem forcedLinearODE_Icc_unique (A : ℝ → E →L[ℝ] E)
    (hA : ContinuousOn A (Icc a b)) (f : ℝ → E) (u v : ℝ → E)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (A t (u t) + f t) (Icc a b) t)
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (A t (v t) + f t) (Icc a b) t)
    (hinit : u a = v a) : EqOn u v (Icc a b) := by
  have hdiff (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => u s - v s) (A t (u t - v t)) (Icc a b) t := by
    simpa only [Pi.sub_def, map_sub, add_sub_add_right_eq_sub] using (hu t ht).sub (hv t ht)
  have heq := linearODE_Icc_unique A hA (fun s => u s - v s) (fun _ => 0) hdiff
    (by simpa using fun t (_ : t ∈ Icc a b) => hasDerivWithinAt_const t (Icc a b) (0 : E))
    (by simp [hinit])
  exact fun t ht => sub_eq_zero.mp (heq ht)

/-- Smooth global-in-slab linear existence, in a form that carries endpoint
regularity together with the initial condition and equation. -/
theorem exists_contDiff_linearODE_Icc {m : ℕ∞} (hab : a ≤ b)
    (A : ℝ → E →L[ℝ] E) (hA : ContDiffOn ℝ m A (Icc a b)) (x : E) :
    ∃ u : ℝ → E, u a = x ∧ ContDiffOn ℝ m u (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt u (A t (u t)) (Icc a b) t := by
  obtain ⟨u, hinit, hu⟩ := exists_linearODE_Icc_of_continuousOn hab A hA.continuousOn x
  exact ⟨u, hinit, contDiffOn_linearODE_Icc A hA u hu, hu⟩

/-- Smooth global-in-slab existence for a forced linear ODE. -/
theorem exists_contDiff_forcedLinearODE_Icc {m : ℕ∞} (hab : a ≤ b)
    (A : ℝ → E →L[ℝ] E) (hA : ContDiffOn ℝ m A (Icc a b))
    (f : ℝ → E) (hf : ContDiffOn ℝ m f (Icc a b)) (x : E) :
    ∃ u : ℝ → E, u a = x ∧ ContDiffOn ℝ m u (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt u (A t (u t) + f t) (Icc a b) t := by
  obtain ⟨u, hinit, hu⟩ := exists_forcedLinearODE_Icc hab A hA.continuousOn f hf.continuousOn x
  exact ⟨u, hinit, contDiffOn_forcedLinearODE_Icc A hA f hf u hu, hu⟩

end TemporalGauge

namespace TemporalGauge

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The setting's bracket as a continuous bilinear map. -/
@[expose] noncomputable def bracketCLM (S : YMHSetting n 𝔤 V) : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤 :=
  (((LinearMap.toContinuousLinearMap :
    (𝔤 →ₗ[ℝ] 𝔤) ≃ₗ[ℝ] (𝔤 →L[ℝ] 𝔤)).toLinearMap).comp S.bracket).toContinuousLinearMap

@[simp] theorem bracketCLM_apply (S : YMHSetting n 𝔤 V) (X Y : 𝔤) :
    bracketCLM S X Y = S.bracket X Y := rfl

/-- The commutator realization implies the Jacobi identity in derivation form. -/
theorem bracket_derivation (S : YMHSetting n 𝔤 V) (W X Y : 𝔤) :
    S.bracket W (S.bracket X Y) =
      S.bracket (S.bracket W X) Y + S.bracket X (S.bracket W Y) := by
  apply S.ι_injective
  simp only [map_add, S.ι_bracket]
  noncomm_ring

variable {a b : ℝ}

/-- Adjoint transport preserves the bracket. This follows from uniqueness of the
linear ODE and the Jacobi identity, with no matrix subgroup approximation. -/
theorem adTransport_preserves_bracket (S : YMHSetting n 𝔤 V)
    (w : ℝ → 𝔤) (hw : ContinuousOn w (Icc a b))
    (P : ℝ → 𝔤 →L[ℝ] 𝔤) (hinit : P a = ContinuousLinearMap.id ℝ 𝔤)
    (hP : ∀ t ∈ Icc a b, HasDerivWithinAt P
      ((bracketCLM S (w t)).comp (P t)) (Icc a b) t)
    (X Y : 𝔤) :
    ∀ t ∈ Icc a b, P t (S.bracket X Y) = S.bracket (P t X) (P t Y) := by
  have heval (Z : 𝔤) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => P s Z) (S.bracket (w t) (P t Z)) (Icc a b) t := by
    simpa using (hP t ht).clm_apply (hasDerivWithinAt_const t (Icc a b) Z)
  have hbr (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => S.bracket (P s X) (P s Y))
        (S.bracket (w t) (S.bracket (P t X) (P t Y))) (Icc a b) t := by
    have h1 := (bracketCLM S).hasFDerivAt.comp_hasDerivWithinAt t (heval X t ht)
    have h2 := h1.clm_apply (heval Y t ht)
    simpa only [Function.comp_apply, bracketCLM_apply, ← bracket_derivation] using h2
  exact linearODE_Icc_unique (fun t => bracketCLM S (w t))
    ((bracketCLM S).continuous.comp_continuousOn hw)
    (fun t => P t (S.bracket X Y)) (fun t => S.bracket (P t X) (P t Y))
    (heval (S.bracket X Y)) hbr (by simp [hinit])

/-- Adjoint transport is orthogonal because each infinitesimal adjoint action
is skew-adjoint for the setting's inner product. -/
theorem adTransport_preserves_inner (S : YMHSetting n 𝔤 V)
    (w : ℝ → 𝔤) (P : ℝ → 𝔤 →L[ℝ] 𝔤)
    (hinit : P a = ContinuousLinearMap.id ℝ 𝔤)
    (hP : ∀ t ∈ Icc a b, HasDerivWithinAt P
      ((bracketCLM S (w t)).comp (P t)) (Icc a b) t)
    (X Y : 𝔤) :
    ∀ t ∈ Icc a b, inner ℝ (P t X) (P t Y) = inner ℝ X Y := by
  have heval (Z : 𝔤) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => P s Z) (S.bracket (w t) (P t Z)) (Icc a b) t := by
    simpa using (hP t ht).clm_apply (hasDerivWithinAt_const t (Icc a b) Z)
  have hinner (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => inner ℝ (P s X) (P s Y)) 0 (Icc a b) t := by
    simpa only [S.inner_bracket_left, add_neg_cancel] using (heval X t ht).inner ℝ (heval Y t ht)
  apply linearODE_Icc_unique (fun _ => (0 : ℝ →L[ℝ] ℝ)) continuousOn_const
    (fun t => inner ℝ (P t X) (P t Y)) (fun _ => inner ℝ X Y)
    (by simpa using hinner)
    (by simpa using fun t (_ : t ∈ Icc a b) => hasDerivWithinAt_const t (Icc a b) (inner ℝ X Y))
    (by simp [hinit])

/-- An adjoint transport operator is invertible at each time in its slab. -/
theorem adTransport_bijective (S : YMHSetting n 𝔤 V)
    (w : ℝ → 𝔤) (P : ℝ → 𝔤 →L[ℝ] 𝔤)
    (hinit : P a = ContinuousLinearMap.id ℝ 𝔤)
    (hP : ∀ t ∈ Icc a b, HasDerivWithinAt P
      ((bracketCLM S (w t)).comp (P t)) (Icc a b) t)
    (t : ℝ) (ht : t ∈ Icc a b) : Function.Bijective (P t) := by
  have hinj : Function.Injective (P t) := by
    intro X Y hXY
    have h := adTransport_preserves_inner S w P hinit hP (X - Y) (X - Y) t ht
    rw [map_sub, hXY, sub_self, inner_zero_left] at h
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h.symm)
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (P t).toLinearMap) hinj⟩

/-- Adjoint transport exists on the entire compact interval, starts at the
identity, and preserves the Lie bracket. -/
theorem exists_adTransport_Icc (S : YMHSetting n 𝔤 V) (hab : a ≤ b)
    (w : ℝ → 𝔤) (hw : ContinuousOn w (Icc a b)) :
    ∃ P : ℝ → 𝔤 →L[ℝ] 𝔤, P a = ContinuousLinearMap.id ℝ 𝔤 ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt P
        ((bracketCLM S (w t)).comp (P t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, ∀ X Y, P t (S.bracket X Y) = S.bracket (P t X) (P t Y)) ∧
      (∀ t ∈ Icc a b, ∀ X Y, inner ℝ (P t X) (P t Y) = inner ℝ X Y) ∧
      ∀ t ∈ Icc a b, Function.Bijective (P t) := by
  let A : ℝ → (𝔤 →L[ℝ] 𝔤) →L[ℝ] (𝔤 →L[ℝ] 𝔤) :=
    fun t => ContinuousLinearMap.compL ℝ 𝔤 𝔤 𝔤 (bracketCLM S (w t))
  have hA : ContinuousOn A (Icc a b) :=
    (ContinuousLinearMap.compL ℝ 𝔤 𝔤 𝔤).continuous.comp_continuousOn
      ((bracketCLM S).continuous.comp_continuousOn hw)
  obtain ⟨P, hPa, hP⟩ := exists_linearODE_Icc_of_continuousOn hab A hA
    (ContinuousLinearMap.id ℝ 𝔤)
  exact ⟨P, hPa, hP,
    fun t ht X Y => adTransport_preserves_bracket S w hw P hPa hP X Y t ht,
    fun t ht X Y => adTransport_preserves_inner S w P hPa hP X Y t ht,
    fun t ht => adTransport_bijective S w P hPa hP t ht⟩

/-- The logarithmic spatial derivative equation is solved intrinsically in the
Lie algebra. Here `dw` is the corresponding spatial derivative of the temporal
coefficient; the ODE construction itself only needs its continuity. -/
theorem exists_logarithmicODE_Icc (S : YMHSetting n 𝔤 V) (hab : a ≤ b)
    (w dw : ℝ → 𝔤) (hw : ContinuousOn w (Icc a b)) (hdw : ContinuousOn dw (Icc a b)) :
    ∃ Q : ℝ → 𝔤, Q a = 0 ∧ ∀ t ∈ Icc a b,
      HasDerivWithinAt Q (dw t + S.bracket (Q t) (w t)) (Icc a b) t := by
  obtain ⟨Q, hQa, hQ⟩ := exists_forcedLinearODE_Icc hab
    (fun t => -(bracketCLM S (w t)))
    (((bracketCLM S).continuous.comp_continuousOn hw).neg) dw hdw 0
  refine ⟨Q, hQa, fun t ht => ?_⟩
  simpa only [neg_apply, bracketCLM_apply, ← S.bracket_swap,
    add_comm] using hQ t ht

/-- Right adjoint transport has the orientation used to remove the DeTurck
term. A left transport with the negative coefficient is its inverse. -/
theorem exists_rightAdTransport_Icc (S : YMHSetting n 𝔤 V) (hab : a ≤ b)
    (w : ℝ → 𝔤) (hw : ContinuousOn w (Icc a b)) :
    ∃ P : ℝ → 𝔤 →L[ℝ] 𝔤, P a = ContinuousLinearMap.id ℝ 𝔤 ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt P
        ((P t).comp (bracketCLM S (w t))) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, ∀ X Y, P t (S.bracket X Y) = S.bracket (P t X) (P t Y)) ∧
      (∀ t ∈ Icc a b, ∀ X Y, inner ℝ (P t X) (P t Y) = inner ℝ X Y) ∧
      ∀ t ∈ Icc a b, Function.Bijective (P t) := by
  let A : ℝ → (𝔤 →L[ℝ] 𝔤) →L[ℝ] (𝔤 →L[ℝ] 𝔤) :=
    fun t => (ContinuousLinearMap.compL ℝ 𝔤 𝔤 𝔤).flip (bracketCLM S (w t))
  have hA : ContinuousOn A (Icc a b) :=
    (ContinuousLinearMap.compL ℝ 𝔤 𝔤 𝔤).flip.continuous.comp_continuousOn
      ((bracketCLM S).continuous.comp_continuousOn hw)
  obtain ⟨P, hPa, hP⟩ := exists_linearODE_Icc_of_continuousOn hab A hA
    (ContinuousLinearMap.id ℝ 𝔤)
  obtain ⟨Q, hQa, hQ, hQbr, hQin, hQbij⟩ := exists_adTransport_Icc S hab
    (fun t => -w t) hw.neg
  have hcomp (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => (P s).comp (Q s)) 0 (Icc a b) t := by
    have h := (hP t ht).clm_comp (hQ t ht)
    simpa [A, ContinuousLinearMap.comp_assoc] using h
  have hinverse : ∀ t ∈ Icc a b, (P t).comp (Q t) = ContinuousLinearMap.id ℝ 𝔤 := by
    apply linearODE_Icc_unique (fun _ =>
      (0 : (𝔤 →L[ℝ] 𝔤) →L[ℝ] (𝔤 →L[ℝ] 𝔤))) continuousOn_const
      (fun s => (P s).comp (Q s)) (fun _ => ContinuousLinearMap.id ℝ 𝔤)
      (by simpa using hcomp)
      (by simpa using fun t (_ : t ∈ Icc a b) =>
        hasDerivWithinAt_const t (Icc a b) (ContinuousLinearMap.id ℝ 𝔤))
      (by simp [hPa, hQa])
  have hinverse_apply (t : ℝ) (ht : t ∈ Icc a b) (X : 𝔤) : P t (Q t X) = X :=
    congrArg (fun L : 𝔤 →L[ℝ] 𝔤 => L X) (hinverse t ht)
  have hPbr (t : ℝ) (ht : t ∈ Icc a b) (X Y : 𝔤) :
      P t (S.bracket X Y) = S.bracket (P t X) (P t Y) := by
    obtain ⟨X', rfl⟩ := (hQbij t ht).2 X
    obtain ⟨Y', rfl⟩ := (hQbij t ht).2 Y
    rw [← hQbr t ht, hinverse_apply t ht, hinverse_apply t ht, hinverse_apply t ht]
  have hPin (t : ℝ) (ht : t ∈ Icc a b) (X Y : 𝔤) :
      inner ℝ (P t X) (P t Y) = inner ℝ X Y := by
    obtain ⟨X', rfl⟩ := (hQbij t ht).2 X
    obtain ⟨Y', rfl⟩ := (hQbij t ht).2 Y
    rw [hinverse_apply t ht, hinverse_apply t ht, hQin t ht]
  refine ⟨P, hPa, hP, hPbr, hPin, fun t ht => ?_⟩
  have hsurj : Function.Surjective (P t) := fun X => ⟨Q t X, hinverse_apply t ht X⟩
  exact ⟨(LinearMap.injective_iff_surjective (f := (P t).toLinearMap)).mpr hsurj, hsurj⟩

end TemporalGauge

end YangMillsGlobal

end
