module

public import YangMillsGlobal.Analysis.TorusC1
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # The first jet of a smooth periodic field -/

public section

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The scalar action on the derivative graph has its inherited product-norm bound. -/
@[expose] noncomputable instance instNormedSpaceTorusC1 : NormedSpace ℝ (torusC1Submodule E) where
  norm_smul_le r x := norm_smul_le r x.val

/-- A pointwise derivative reconstructed from its two coordinate directions. -/
@[expose] noncomputable def torusSpatialDerivative (f : Torus2 → E) (x : Torus2) :
    (Fin 2 → ℝ) →L[ℝ] E :=
  ∑ j : Fin 2, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).smulRight
    (torusPartial j f x)

theorem torusSpatialDerivative_proj {f : Torus2 → E} {y : Fin 2 → ℝ}
    (h : DifferentiableAt ℝ (f ∘ torusProj) y) :
    torusSpatialDerivative f (torusProj y) = fderiv ℝ (f ∘ torusProj) y := by
  ext v
  simp only [torusSpatialDerivative, sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, torusPartial_torusProj h,
    ← map_smul, ← map_sum]
  congr 1
  ext i
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

theorem continuous_torusSpatialDerivative {f : Torus2 → E} (h : ContDiff ℝ 1 (f ∘ torusProj)) :
    Continuous (torusSpatialDerivative f) := by
  apply continuous_finsetSum
  intro j _
  exact ((ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) E) _).continuous.comp
    (continuous_torusPartial h j)

@[expose] noncomputable def torusFirstJet (f : Torus2 → E) (h : ContDiff ℝ 1 (f ∘ torusProj)) :
    torusC1Submodule E :=
  ⟨(⟨f, continuous_of_continuous_comp_torusProj h.continuous⟩,
    ⟨torusSpatialDerivative f, continuous_torusSpatialDerivative h⟩), fun y => by
    have hd := h.differentiable (by simp) y
    change HasFDerivAt (f ∘ torusProj) (torusSpatialDerivative f (torusProj y)) y
    rw [torusSpatialDerivative_proj hd]
    exact hd.hasFDerivAt⟩

theorem torusC1_ext_value {f g : torusC1Submodule E} (h : ∀ x, f.1.1 x = g.1.1 x) : f = g := by
  apply Subtype.ext
  apply Prod.ext (ContinuousMap.ext h)
  ext x : 1
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hf : HasFDerivAt (f.1.1 ∘ torusProj) (f.1.2 (torusProj y)) y := f.2 y
  have hg : HasFDerivAt (g.1.1 ∘ torusProj) (g.1.2 (torusProj y)) y := g.2 y
  rw [show f.1.1 = g.1.1 from ContinuousMap.ext h] at hf
  exact hf.unique hg

/-- Coordinatewise bounds control the graph norm used in the heat fixed point. -/
theorem norm_torusFirstJet_le {f : Torus2 → E} (h : ContDiff ℝ 1 (f ∘ torusProj))
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x, ‖f x‖ ≤ M)
    (hd : ∀ x j, ‖torusPartial j f x‖ ≤ M) : ‖torusFirstJet f h‖ ≤ 2*M := by
  change max ‖(torusFirstJet f h).1.1‖ ‖(torusFirstJet f h).1.2‖ ≤ 2*M
  apply max_le
  · exact (ContinuousMap.norm_le _ hM |>.2 hf).trans (by linarith)
  · apply (ContinuousMap.norm_le _ (by positivity)).2
    intro x
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖torusSpatialDerivative f x v‖ ≤ _
    simp only [torusSpatialDerivative, Fin.sum_univ_two]
    apply (norm_add_le _ _).trans
    have bound (i : Fin 2) : ‖v i • torusPartial i f x‖ ≤ ‖v‖ * M :=
      (norm_smul_le _ _).trans (mul_le_mul (norm_le_pi_norm v i) (hd x i) (norm_nonneg _) (norm_nonneg _))
    exact (add_le_add (bound 0) (bound 1)).trans_eq (by ring)

end YangMillsGlobal

end
