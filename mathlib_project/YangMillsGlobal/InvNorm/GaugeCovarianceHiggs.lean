/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Gauge.MatrixRepresentation
public import YangMillsGlobal.InvNorm.GaugeInvariance
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Module.FiniteDimension
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.InvNorm.GaugeLocalLog
import YangMillsGlobal.Prelim.CovarianceIdentities
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.Gauge.ExpChart
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Smooth gauge covariance of the Higgs covariant derivative

Internal helper for `lemma:invnorm-well-def` (#91). If a curve `c` in `G` has matrix derivative
`c(t₀) · ι X` at `t₀`, then `t ↦ ρ(c t)` has derivative `ρ(c t₀) ∘ ρ_*(X)` there. The curve is
compared with `c(t₀) · exp((t - t₀) ι X)` (frozen `mem_range_ι`, `ρ_exp`). The first-order
remainder is moved to `ρ` by the landed Lipschitz bound at the identity
(`exists_norm_representationOperator_sub_one_le`), via an entrywise comparison of norms.
Restriction to torus coordinate lines then gives the
covariance of the ρ_* covariant derivative under the actual smooth gauge action.
-/

public section

open Filter Asymptotics
open scoped Topology

namespace YangMillsGlobal

namespace YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

section Entrywise

open scoped Matrix.Norms.Elementwise

/-- The Lipschitz bound for `ρ` at the identity in terms of entrywise matrix bounds. -/
theorem exists_representationOperator_sub_one_le_of_entry :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (k : S.G) (r : ℝ), 0 ≤ r →
      (∀ i j, ‖(S.matrixOf k - 1) i j‖ ≤ r) →
        ‖S.representationOperator k - 1‖ ≤ L * r := by
  obtain ⟨L, hL, h⟩ := S.exists_norm_representationOperator_sub_one_le
  exact ⟨L, hL, fun k r hr hk =>
    (h k).trans (mul_le_mul_of_nonneg_left ((Matrix.norm_le_iff hr).2 hk) hL)⟩

end Entrywise

section Derivative

open scoped Matrix.Norms.Operator

noncomputable local instance representationDerivMatrixTopology {n : ℕ} :
    TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
  let m : MetricSpace (Matrix (Fin n) (Fin n) ℝ) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- Entries are bounded by the `L^∞`-operator norm. -/
private theorem norm_entry_le_linftyOp (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h : ‖A i j‖₊ ≤ Finset.univ.sup fun i' => ∑ j', ‖A i' j'‖₊ :=
    (Finset.single_le_sum (f := fun j' => ‖A i j'‖₊) (fun _ _ => zero_le)
      (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun i' => ∑ j', ‖A i' j'‖₊) (Finset.mem_univ i))
  exact_mod_cast h

/-- Internal helper: along a curve in `G` whose matrix derivative at `t₀` is `c(t₀) · ι X`,
the represented operator has derivative `ρ(c t₀) ∘ ρ_*(X)`. -/
theorem hasDerivAt_representationOperator_of_hasDerivAt (c : ℝ → S.G) {t₀ : ℝ} (X : 𝔤)
    (hc : HasDerivAt (fun t => S.matrixOf (c t)) (S.matrixOf (c t₀) * S.ι X) t₀) :
    HasDerivAt (fun t => S.representationOperator (c t))
      (S.representationOperator (c t₀) * S.ρStar X) t₀ := by
  have : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := FiniteDimensional.complete ℝ _
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  -- the comparison one-parameter subgroup `e t = exp((t - t₀) ι X) ∈ G`
  have hex (t : ℝ) := (S.mem_range_ι (S.ι X)).mp ⟨X, rfl⟩ (t - t₀)
  let e (t : ℝ) : S.G := ⟨Classical.choose (hex t), (Classical.choose_spec (hex t)).1⟩
  have he (t : ℝ) : S.matrixOf (e t) = NormedSpace.exp ((t - t₀) • S.ι X) :=
    (Classical.choose_spec (hex t)).2
  have hρe (t : ℝ) :
      S.representationOperator (e t) = NormedSpace.exp ((t - t₀) • S.ρStar X) :=
    S.ρ_exp X (t - t₀) (e t) (he t)
  have heinv (t : ℝ) :
      S.matrixOf (e t)⁻¹ = NormedSpace.exp ((t - t₀) • -S.ι X) := by
    have hcomm : Commute ((t - t₀) • S.ι X) ((t - t₀) • -S.ι X) :=
      (((Commute.refl (S.ι X)).neg_right).smul_left (t - t₀)).smul_right (t - t₀)
    have hprod : NormedSpace.exp ((t - t₀) • S.ι X) *
        NormedSpace.exp ((t - t₀) • -S.ι X) = 1 := by
      rw [← NormedSpace.exp_add_of_commute hcomm, smul_neg, add_neg_cancel,
        NormedSpace.exp_zero]
    calc S.matrixOf (e t)⁻¹
        = S.matrixOf (e t)⁻¹ * (S.matrixOf (e t) *
            NormedSpace.exp ((t - t₀) • -S.ι X)) := by rw [he, hprod, mul_one]
      _ = S.matrixOf ((e t)⁻¹ * e t) * NormedSpace.exp ((t - t₀) • -S.ι X) := by
          rw [matrixOf_mul, mul_assoc]
      _ = _ := by rw [inv_mul_cancel, matrixOf_one, one_mul]
  have he0 : e t₀ = 1 := S.matrixOf_injective (by
    rw [he, sub_self, zero_smul, NormedSpace.exp_zero, matrixOf_one])
  -- the first-order defect `d t = e(t)⁻¹ c(t₀)⁻¹ c(t)`
  let d (t : ℝ) : S.G := (e t)⁻¹ * ((c t₀)⁻¹ * c t)
  have hd0 : d t₀ = 1 := by
    change (e t₀)⁻¹ * ((c t₀)⁻¹ * c t₀) = 1
    rw [he0, inv_one, one_mul, inv_mul_cancel]
  have hdecomp (t : ℝ) : S.representationOperator (c t) =
      S.representationOperator (c t₀) * NormedSpace.exp ((t - t₀) • S.ρStar X) *
        S.representationOperator (d t) := by
    have hct : c t = c t₀ * e t * d t := by
      change c t = c t₀ * e t * ((e t)⁻¹ * ((c t₀)⁻¹ * c t))
      simp only [mul_assoc, mul_inv_cancel_left]
    conv_lhs => rw [hct]
    rw [representationOperator_mul, representationOperator_mul, hρe]
  have hdmat (t : ℝ) : S.matrixOf (d t) =
      NormedSpace.exp ((t - t₀) • -S.ι X) * (S.matrixOf (c t₀)⁻¹ * S.matrixOf (c t)) := by
    simp only [d, matrixOf_mul, heinv]
  -- derivative of the defect matrix is zero
  have hN : HasDerivAt (fun t => NormedSpace.exp ((t - t₀) • -S.ι X)) (-S.ι X) t₀ := by
    have h0 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • -S.ι X)) (-S.ι X) (t₀ - t₀) := by
      simpa only [sub_self, zero_smul, NormedSpace.exp_zero, one_mul] using
        hasDerivAt_exp_smul_const (-S.ι X) (t₀ - t₀)
    exact h0.comp_sub_const t₀ t₀
  have hK : HasDerivAt (fun t => S.matrixOf (c t₀)⁻¹ * S.matrixOf (c t)) (S.ι X) t₀ :=
    (hc.const_mul (S.matrixOf (c t₀)⁻¹)).congr_deriv (by
      rw [← mul_assoc, ← matrixOf_mul, inv_mul_cancel, matrixOf_one, one_mul])
  have hD : HasDerivAt (fun t => S.matrixOf (d t)) 0 t₀ := by
    have hfun : (fun t => S.matrixOf (d t)) = fun t =>
        NormedSpace.exp ((t - t₀) • -S.ι X) * (S.matrixOf (c t₀)⁻¹ * S.matrixOf (c t)) :=
      funext hdmat
    rw [hfun]
    exact (hN.mul hK).congr_deriv (by
      simp only [sub_self, zero_smul, NormedSpace.exp_zero, one_mul, ← matrixOf_mul,
        inv_mul_cancel, matrixOf_one, mul_one, neg_add_cancel])
  have hDo : (fun t => S.matrixOf (d t) - 1) =o[𝓝 t₀] fun t => t - t₀ := by
    simpa only [hd0, matrixOf_one, smul_zero, sub_zero] using hD.isLittleO
  -- transfer the remainder to `ρ` (landed Lipschitz bound + entrywise comparison)
  obtain ⟨L, -, hLip⟩ := S.exists_representationOperator_sub_one_le_of_entry
  have hRo : (fun t => S.representationOperator (d t) - 1) =o[𝓝 t₀] fun t => t - t₀ :=
    (IsBigO.of_bound L (Eventually.of_forall fun t =>
      hLip (d t) _ (norm_nonneg _) fun i j => norm_entry_le_linftyOp _ i j)).trans_isLittleO hDo
  have hR : HasDerivAt (fun t => S.representationOperator (d t)) 0 t₀ := by
    rw [hasDerivAt_iff_isLittleO]
    simpa only [hd0, representationOperator_one, smul_zero, sub_zero] using hRo
  -- differentiate the represented exponential and assemble
  have hE : HasDerivAt (fun t => NormedSpace.exp ((t - t₀) • S.ρStar X)) (S.ρStar X) t₀ := by
    have h0 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • S.ρStar X)) (S.ρStar X)
        (t₀ - t₀) := by
      simpa only [sub_self, zero_smul, NormedSpace.exp_zero, one_mul] using
        hasDerivAt_exp_smul_const (S.ρStar X) (t₀ - t₀)
    exact h0.comp_sub_const t₀ t₀
  have hfun : (fun t => S.representationOperator (c t)) = fun t =>
      S.representationOperator (c t₀) * NormedSpace.exp ((t - t₀) • S.ρStar X) *
        S.representationOperator (d t) := funext hdecomp
  rw [hfun]
  exact ((hE.const_mul (S.representationOperator (c t₀))).mul hR).congr_deriv (by
    simp only [sub_self, zero_smul, NormedSpace.exp_zero, hd0, representationOperator_one,
      mul_one, mul_zero, add_zero])

end Derivative

section EntrywiseLine

open scoped Matrix.Norms.Elementwise

/-- Line derivative of the actual smooth gauge matrix. -/
private theorem hasDerivAt_gaugeMatrix_line (g : Torus2 → S.G) (hg : IsSmoothGauge S g)
    (z : Fin 2 → ℝ) (k : Fin 2) :
    HasDerivAt (fun s : ℝ => gaugeMatrix S g (torusProj (z + s • Pi.single k (1 : ℝ))))
      (torusPartial k (gaugeMatrix S g) (torusProj z)) 0 := by
  let e : Fin 2 → ℝ := Pi.single k 1
  have hLine : HasDerivAt (fun s : ℝ => z + s • e) e 0 := by
    simpa only [id, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
  have hLine₀ : z + (0 : ℝ) • e = z := by simp
  have hGD := hg.differentiable (by simp) z
  rw [torusPartial_torusProj hGD]
  have h : HasFDerivAt (gaugeMatrix S g ∘ torusProj)
      (fderiv ℝ (gaugeMatrix S g ∘ torusProj) z) (z + (0 : ℝ) • e) :=
    hLine₀.symm ▸ hGD.hasFDerivAt
  exact h.comp_hasDerivAt 0 hLine

/-- Entrywise (norm-free) form: the line derivative of the gauge matrix is `g · ι q_k`. -/
private theorem hasDerivAt_gaugeMatrix_line_entry (g : Torus2 → S.G) (hg : IsSmoothGauge S g)
    (z : Fin 2 → ℝ) (k : Fin 2) (i j : Fin n) :
    HasDerivAt (fun s : ℝ => S.matrixOf (g (torusProj (z + s • Pi.single k (1 : ℝ)))) i j)
      ((S.matrixOf (g (torusProj z)) *
        S.ι (S.gaugeLeftMaurerCartan g (torusProj z) k)) i j) 0 := by
  have hinv : S.matrixOf (g (torusProj z)) * S.matrixOf (g (torusProj z))⁻¹ = 1 := by
    rw [← matrixOf_mul, mul_inv_cancel, matrixOf_one]
  have hq : S.matrixOf (g (torusProj z)) * S.ι (S.gaugeLeftMaurerCartan g (torusProj z) k) =
      torusPartial k (gaugeMatrix S g) (torusProj z) := by
    rw [S.iota_gaugeLeftMaurerCartan g hg, ← mul_assoc]
    change S.matrixOf (g (torusProj z)) * S.matrixOf (g (torusProj z))⁻¹ * _ = _
    rw [hinv, one_mul]
  rw [hq]
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp (S.hasDerivAt_gaugeMatrix_line g hg z k) i) j

end EntrywiseLine

section OperatorLine

open scoped Matrix.Norms.Operator

noncomputable local instance representationLineMatrixTopology {n : ℕ} :
    TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
  let m : MetricSpace (Matrix (Fin n) (Fin n) ℝ) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- Entrywise derivatives give the derivative in the operator-normed matrices. -/
private theorem hasDerivAt_matrix_of_entry {f : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s => f s i j) (f' i j) t) : HasDerivAt f f' t := by
  let φ : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have hp : HasDerivAt (fun s => (fun i j => f s i j : Fin n → Fin n → ℝ))
      (fun i j => f' i j) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => h i j
  exact φ.hasFDerivAt.comp_hasDerivAt t hp

/-- Derivative of the actual smooth representation along a torus coordinate line. -/
theorem hasDerivAt_representationOperator_torusLine (g : Torus2 → S.G)
    (hg : IsSmoothGauge S g) (z : Fin 2 → ℝ) (k : Fin 2) :
    HasDerivAt
      (fun s : ℝ => S.representationOperator (g (torusProj (z + s • Pi.single k (1 : ℝ)))))
      (S.representationOperator (g (torusProj z)) *
        S.ρStar (S.gaugeLeftMaurerCartan g (torusProj z) k)) 0 := by
  let c : ℝ → S.G := fun s => g (torusProj (z + s • Pi.single k (1 : ℝ)))
  have hc0 : c 0 = g (torusProj z) := by
    change g (torusProj (z + (0 : ℝ) • Pi.single k (1 : ℝ))) = g (torusProj z)
    rw [zero_smul, add_zero]
  have hmat : HasDerivAt (fun s => S.matrixOf (c s))
      (S.matrixOf (c 0) * S.ι (S.gaugeLeftMaurerCartan g (torusProj z) k)) 0 := by
    rw [hc0]
    exact hasDerivAt_matrix_of_entry fun i j =>
      S.hasDerivAt_gaugeMatrix_line_entry g hg z k i j
  have h := S.hasDerivAt_representationOperator_of_hasDerivAt c
    (S.gaugeLeftMaurerCartan g (torusProj z) k) hmat
  rwa [hc0] at h

end OperatorLine

/-- The coordinate-line lift translates the projected torus point. -/
private theorem torusProj_add_smul_single (y : Fin 2 → ℝ) (j : Fin 2) (t : ℝ) :
    torusProj (y + t • Pi.single j 1) =
      torusProj y + Pi.single j (t : AddCircle (2 * Real.pi)) := by
  ext i
  by_cases hij : i = j
  · subst i
    simp [torusProj]
  · simp [torusProj, hij]

/-- `torusPartial` from a derivative along the lifted coordinate line (no Fréchet hypothesis). -/
private theorem torusPartial_eq_of_hasDerivAt_line {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : Torus2 → E} {z : Fin 2 → ℝ} {k : Fin 2} {h' : E}
    (hd : HasDerivAt (fun s : ℝ => h (torusProj (z + s • Pi.single k (1 : ℝ)))) h' 0) :
    torusPartial k h (torusProj z) = h' := by
  unfold torusPartial
  have hcurve : (fun t : ℝ => h (torusProj z + Pi.single k (t : AddCircle (2 * Real.pi)))) =
      fun s : ℝ => h (torusProj (z + s • Pi.single k (1 : ℝ))) := by
    funext t
    rw [torusProj_add_smul_single]
  rw [hcurve]
  exact hd.deriv

/-- `∂_k ρ(g) = ρ(g) ∘ ρ_*(q_k)` for an actual smooth gauge, `ι q_k = g⁻¹ ∂_k g`. -/
theorem torusPartial_representationOperator (g : Torus2 → S.G) (hg : IsSmoothGauge S g)
    (x : Torus2) (k : Fin 2) :
    torusPartial k (fun y => S.representationOperator (g y)) x =
      S.representationOperator (g x) * S.ρStar (S.gaugeLeftMaurerCartan g x k) := by
  obtain ⟨z, rfl⟩ := torusProj_surjective x
  exact torusPartial_eq_of_hasDerivAt_line
    (S.hasDerivAt_representationOperator_torusLine g hg z k)

/-- `ρ_*(Ad_k Y) ρ(k) = ρ(k) ρ_*(Y)` for the actual adjoint operator. -/
theorem ρStar_matrixAdjointOperator_ρ (k : S.G) (Y : 𝔤) (w : V) :
    S.ρStar (S.matrixAdjointOperator k Y) (S.ρ k w) = S.ρ k (S.ρStar Y w) := by
  have hinv : S.ρ k⁻¹ (S.ρ k w) = w := by
    change (S.ρ k⁻¹ * S.ρ k) w = w
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  have h := congrArg (fun M : V →L[ℝ] V => M (S.ρ k w))
    (S.ρStar_conj_of_ι_eq k Y (S.matrixAdjointOperator k Y)
      (S.iota_matrixAdjointOperator k Y))
  change S.ρStar (S.matrixAdjointOperator k Y) (S.ρ k w) =
    S.ρ k (S.ρStar Y (S.ρ k⁻¹ (S.ρ k w))) at h
  rwa [hinv] at h

/-- Higgs covariance of the actual smooth action:
`∇_{g•A,k} (ρ(g) v) = ρ(g) ∇_{A,k} v`. Internal helper for `lemma:invnorm-well-def`. -/
theorem covD_ρStar_matrixGaugeActionConn (g : Torus2 → S.G) (hg : IsSmoothGauge S g)
    (A : Torus2 → OneFormVal 𝔤) {v : Torus2 → V} (hv : Differentiable ℝ (v ∘ torusProj))
    (k : Fin 2) (x : Torus2) :
    covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (S.matrixGaugeActionConn g A) k
        (fun y => S.ρ (g y) (v y)) x =
      S.ρ (g x) (covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A k v x) := by
  obtain ⟨z, rfl⟩ := torusProj_surjective x
  have hA : S.matrixGaugeActionConn g A (torusProj z) k =
      S.matrixAdjointOperator (g (torusProj z))
        (A (torusProj z) k - S.gaugeLeftMaurerCartan g (torusProj z) k) := by
    rw [S.matrixGaugeActionConn_eq_transformedConnection g hg A]
    simp only [TemporalGauge.transformedConnection, PiLp.toLp_apply]
  have hline := (S.hasDerivAt_representationOperator_torusLine g hg z k).clm_apply
    (hasDerivAt_torusLine (hv z) k)
  have hpart : torusPartial k (fun y => S.ρ (g y) (v y)) (torusProj z) =
      S.ρ (g (torusProj z))
          (S.ρStar (S.gaugeLeftMaurerCartan g (torusProj z) k) (v (torusProj z))) +
        S.ρ (g (torusProj z)) (torusPartial k v (torusProj z)) := by
    rw [torusPartial_eq_of_hasDerivAt_line (h := fun y => S.ρ (g y) (v y)) hline]
    simp only [zero_smul, add_zero, mul_apply_eq_comp, representationOperator_apply]
  change torusPartial k (fun y => S.ρ (g y) (v y)) (torusProj z) +
      S.ρStar (S.matrixGaugeActionConn g A (torusProj z) k)
        (S.ρ (g (torusProj z)) (v (torusProj z))) =
    S.ρ (g (torusProj z))
      (torusPartial k v (torusProj z) + S.ρStar (A (torusProj z) k) (v (torusProj z)))
  rw [hpart, hA, S.ρStar_matrixAdjointOperator_ρ]
  simp only [map_sub, sub_apply, map_add]
  abel

section RepresentationSmooth

open scoped ContDiff Matrix.Norms.Elementwise

/-- On an exponential chart element, `ρ` is the operator exponential of `ρ_*`. -/
private theorem representationOperator_gaugeExpElement (Z : 𝔤) :
    S.representationOperator (S.gaugeExpElement Z) = NormedSpace.exp (S.ρStar Z) := by
  have h := S.ρ_exp Z 1 (S.gaugeExpElement Z)
    (by rw [one_smul]; exact S.coe_gaugeExpElement Z)
  rw [one_smul] at h
  exact h

/-- For a smooth gauge, `y ↦ ρ(g(π y))` is smooth on the periodic lift. -/
theorem contDiff_representationOperator_of_isSmoothGauge
    {g : Torus2 → S.G} (hg : IsSmoothGauge S g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 2 → ℝ => S.representationOperator (g (torusProj y))) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨r, hr, -, log, hlog, -, -, hExp⟩ := S.exists_analytic_gaugeLocalLog_entrywise
  have hexpV : ContDiff ℝ (⊤ : ℕ∞) (NormedSpace.exp : (V →L[ℝ] V) → (V →L[ℝ] V)) :=
    (show AnalyticOnNhd ℝ (NormedSpace.exp : (V →L[ℝ] V) → (V →L[ℝ] V)) Set.univ from
      fun x _ => NormedSpace.exp_analytic x).contDiff
  rw [contDiff_iff_contDiffAt]
  intro y₀
  let k₀ : S.G := g (torusProj y₀)
  let M : (Fin 2 → ℝ) → GaugeMatrixSpace n := fun y => S.matrixOf (k₀⁻¹ * g (torusProj y))
  have hM : ContDiff ℝ (⊤ : ℕ∞) M :=
    (LinearMap.mulLeft ℝ (S.matrixOf k₀⁻¹)).toContinuousLinearMap.contDiff.comp hg
  have hM₀ : M y₀ = 1 := by
    change S.matrixOf (k₀⁻¹ * k₀) = 1
    rw [inv_mul_cancel, S.matrixOf_one]
  have hball : Metric.ball (1 : GaugeMatrixSpace n) r ∈ 𝓝 (M y₀) := by
    rw [hM₀]; exact Metric.ball_mem_nhds _ hr
  have heq : (fun y => S.representationOperator (g (torusProj y))) =ᶠ[𝓝 y₀]
      fun y => S.representationOperator k₀ * NormedSpace.exp (S.ρStar (log (M y))) := by
    filter_upwards [hM.continuous.continuousAt.preimage_mem_nhds hball] with y hy
    have hk : S.gaugeExpElement (log (M y)) = k₀⁻¹ * g (torusProj y) :=
      S.matrixOf_injective
        ((S.coe_gaugeExpElement _).trans (hExp (k₀⁻¹ * g (torusProj y)) hy))
    rw [← S.representationOperator_gaugeExpElement, hk, ← S.representationOperator_mul,
      mul_inv_cancel_left]
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hlogAt : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => log (M y)) y₀ :=
    ((hlog.contDiffAt hball).of_le le_top).comp y₀ hM.contDiffAt
  exact (contDiffAt_const (c := S.representationOperator k₀)).mul
    (hexpV.contDiffAt.comp y₀
      (S.ρStar.toContinuousLinearMap.contDiff.contDiffAt.comp y₀ hlogAt))

end RepresentationSmooth

section HeatCovariance

open Set

/-- A C¹ connection and a C² Higgs field give a differentiable lift of `∇_{A,k} v`. -/
theorem differentiable_covD_ρStar_lift (A : Torus2 → OneFormVal 𝔤)
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) {v : Torus2 → V} (hv : ContDiff ℝ 2 (v ∘ torusProj))
    (k : Fin 2) :
    Differentiable ℝ (covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A k v ∘ torusProj) := by
  have hAk : Differentiable ℝ (fun z : Fin 2 → ℝ => A (torusProj z) k) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).differentiable.comp
      (hA.differentiable (by norm_num))
  have hρ : Differentiable ℝ (fun z : Fin 2 → ℝ => S.ρStar (A (torusProj z) k)) :=
    (LinearMap.toContinuousLinearMap S.ρStar).differentiable.comp hAk
  have hv1 : Differentiable ℝ (v ∘ torusProj) := hv.differentiable (by norm_num)
  exact (differentiable_torusPartial_lift hv k).add (hρ.clm_apply hv1)

/-- Higgs covariance of the covariant Laplacian under the actual smooth action:
`Δ_{g•A} (ρ(g) v) = ρ(g) Δ_A v` for `A` C¹ and `v` C². Internal helper for
`lemma:invnorm-well-def`. -/
theorem covLap_ρStar_matrixGaugeActionConn (g : Torus2 → S.G) (hg : IsSmoothGauge S g)
    (A : Torus2 → OneFormVal 𝔤) (hA : ContDiff ℝ 1 (A ∘ torusProj))
    {v : Torus2 → V} (hv : ContDiff ℝ 2 (v ∘ torusProj)) (x : Torus2) :
    covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (S.matrixGaugeActionConn g A)
        (fun y => S.ρ (g y) (v y)) x =
      S.ρ (g x) (covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A v x) := by
  have hv1 : Differentiable ℝ (v ∘ torusProj) := hv.differentiable (by norm_num)
  unfold covLap
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hin : covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (S.matrixGaugeActionConn g A) j
      (fun y => S.ρ (g y) (v y)) =
      fun y => S.ρ (g y) (covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A j v y) :=
    funext fun y => S.covD_ρStar_matrixGaugeActionConn g hg A hv1 j y
  rw [hin]
  exact S.covD_ρStar_matrixGaugeActionConn g hg A
    (S.differentiable_covD_ρStar_lift A hA hv j) j x

/-- Gauge covariance of the classical propagation integrand: if `φ` solves
`∂_t φ = Δ_{A(t)} φ` classically on `I`, then at interior times `ρ(g) φ` has time derivative
`Δ_{g•A(t)} (ρ(g) φ(t))`. Internal helper. -/
theorem hasDerivAt_ρ_covLap_of_isClassicalSolOn (g : Torus2 → S.G) (hg : IsSmoothGauge S g)
    (A : ℝ → Torus2 → OneFormVal 𝔤) {I : Set ℝ} {φ : ℝ → Torus2 → V}
    (hφ : IsClassicalSolOn
      (fun t => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (A t)) I φ)
    {t : ℝ} (ht : t ∈ interior I) (hA : ContDiff ℝ 1 (A t ∘ torusProj)) (x : Torus2) :
    HasDerivAt (fun r => S.ρ (g x) (φ r x))
      (covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (S.matrixGaugeActionConn g (A t))
        (fun y => S.ρ (g y) (φ t y)) x) t := by
  have hv : ContDiff ℝ 2 (φ t ∘ torusProj) :=
    (contDiff_torusLift_slice hφ.1 (interior_subset ht)).of_le (by simp)
  rw [S.covLap_ρStar_matrixGaugeActionConn g hg (A t) hA hv x]
  have h := (S.representationOperator (g x)).hasFDerivAt.comp_hasDerivAt t (hφ.2 t ht x)
  simpa only [Function.comp_def, representationOperator_apply] using h

end HeatCovariance

end YMHSetting

end YangMillsGlobal

end
