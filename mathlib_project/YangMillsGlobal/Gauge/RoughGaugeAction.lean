module

public import YangMillsGlobal.Frozen.Analysis.NegHolderSpace
public import YangMillsGlobal.Frozen.Setting.YMHSetting

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Fixed linear isometries acting on test functionals

Postcomposition by a fixed real linear isometry transports represented distributions,
the Fourier heat flow, and the little negative Hölder spaces. These identities apply to
the orthogonal representation at a fixed gauge element.
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace YangMillsGlobal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Transport of `tsum` and of the Bochner integral -/

/-- A linear isometry equivalence commutes with `tsum`, in both the summable and the
non-summable branch. -/
theorem linearIsometryEquiv_map_tsum {ι : Type*} (e : E ≃ₗᵢ[ℝ] F) (f : ι → E) :
    e (∑' i, f i) = ∑' i, e (f i) := by
  by_cases hf : Summable f
  · exact ((hf.hasSum.map e e.continuous).tsum_eq).symm
  · have hef : ¬ Summable fun i => e (f i) := fun h => hf <| by
      have h2 := (h.hasSum.map e.symm e.symm.continuous).summable
      have h3 : (⇑e.symm ∘ fun i => e (f i)) = f :=
        funext fun i => e.symm_apply_apply (f i)
      rwa [h3] at h2
    rw [tsum_eq_zero_of_not_summable hf, tsum_eq_zero_of_not_summable hef, map_zero]

/-- A linear isometry equivalence commutes with the Bochner integral, integrable or not. -/
theorem integral_linearIsometryEquiv_comp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [CompleteSpace E] [CompleteSpace F] (e : E ≃ₗᵢ[ℝ] F) (g : X → E) :
    ∫ x, e (g x) ∂μ = e (∫ x, g x ∂μ) := by
  by_cases hg : Integrable g μ
  · simpa using (e.toContinuousLinearEquiv : E →L[ℝ] F).integral_comp_comm hg
  · have hg' : ¬ Integrable (fun x => e (g x)) μ := fun h => hg <| by
      have h2 := (e.symm.toContinuousLinearEquiv : F →L[ℝ] E).integrable_comp h
      have h3 : (fun x => (e.symm.toContinuousLinearEquiv : F →L[ℝ] E) (e (g x))) = g :=
        funext fun x => by simp
      rwa [h3] at h2
    rw [integral_undef hg, integral_undef hg', map_zero]

/-! ### The pointwise action on test functionals -/

/-- Postcomposition of a test functional with a fixed linear isometry equivalence. -/
@[expose] def testDualMapIsometry (e : E ≃ₗᵢ[ℝ] F) (u : TestDual E) : TestDual F :=
  e.toLinearEquiv.toLinearMap.comp u

@[simp] theorem testDualMapIsometry_apply (e : E ≃ₗᵢ[ℝ] F) (u : TestDual E)
    (φ : testFunctions) : testDualMapIsometry e u φ = e (u φ) := rfl

theorem testDualMapIsometry_sub (e : E ≃ₗᵢ[ℝ] F) (u v : TestDual E) :
    testDualMapIsometry e (u - v) = testDualMapIsometry e u - testDualMapIsometry e v :=
  LinearMap.ext fun φ => by simp

@[simp] theorem testDualMapIsometry_symm_apply_self (e : E ≃ₗᵢ[ℝ] F) (u : TestDual E) :
    testDualMapIsometry e.symm (testDualMapIsometry e u) = u :=
  LinearMap.ext fun φ => by simp

@[simp] theorem testDualMapIsometry_self_apply_symm (e : E ≃ₗᵢ[ℝ] F) (u : TestDual F) :
    testDualMapIsometry e (testDualMapIsometry e.symm u) = u :=
  LinearMap.ext fun φ => by simp

theorem isDistribution_testDualMapIsometry_iff (e : E ≃ₗᵢ[ℝ] F) (u : TestDual E) :
    IsDistribution (testDualMapIsometry e u) ↔ IsDistribution u := by
  simp only [IsDistribution, testDualMapIsometry_apply, LinearIsometryEquiv.norm_map]

/-- Pointwise action of `e` on a representative. -/
theorem IsRepresentedBy.mapIsometry [CompleteSpace E] [CompleteSpace F] (e : E ≃ₗᵢ[ℝ] F)
    {u : TestDual E} {f : Torus2 → E} (hu : IsRepresentedBy u f) :
    IsRepresentedBy (testDualMapIsometry e u) fun x => e (f x) := fun φ => by
  rw [testDualMapIsometry_apply, hu φ, ← integral_linearIsometryEquiv_comp]
  simp only [map_smul]

/-! ### Heat flow and negative Hölder norms -/

/-- The frozen heat flow commutes with a fixed linear isometry equivalence. -/
theorem heatFlow_testDualMapIsometry (e : E ≃ₗᵢ[ℝ] F) (t : ℝ) (u : TestDual E)
    (x : Torus2) : heatFlow t (testDualMapIsometry e u) x = e (heatFlow t u x) := by
  unfold heatFlow
  rw [map_smul e, linearIsometryEquiv_map_tsum]
  congr 1
  refine tsum_congr fun k => ?_
  simp only [testDualMapIsometry_apply, map_smul, map_add]

theorem norm_heatFlow_testDualMapIsometry (e : E ≃ₗᵢ[ℝ] F) (t : ℝ) (u : TestDual E)
    (x : Torus2) : ‖heatFlow t (testDualMapIsometry e u) x‖ = ‖heatFlow t u x‖ := by
  rw [heatFlow_testDualMapIsometry, LinearIsometryEquiv.norm_map]

/-- `negHolderNorm` is invariant under a fixed linear isometry equivalence, at every
exponent (both branches of the frozen `if`). -/
theorem negHolderNorm_testDualMapIsometry (e : E ≃ₗᵢ[ℝ] F) (α : ℝ) (u : TestDual E) :
    negHolderNorm α (testDualMapIsometry e u) = negHolderNorm α u := by
  have hd := isDistribution_testDualMapIsometry_iff e u
  unfold negHolderNorm
  by_cases h : α < 0 ∧ IsDistribution u
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, hd.2 h.2⟩]
    simp only [heatFlow_testDualMapIsometry, LinearIsometryEquiv.enorm_map]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.1, hd.1 h'.2⟩]

theorem negHolderNorm_testDualMapIsometry_sub (e : E ≃ₗᵢ[ℝ] F) (α : ℝ) (u v : TestDual E) :
    negHolderNorm α (testDualMapIsometry e u - testDualMapIsometry e v) =
      negHolderNorm α (u - v) := by
  rw [← testDualMapIsometry_sub, negHolderNorm_testDualMapIsometry]

/-- The frozen little space `negHolderSpace α` is preserved, by transporting the smooth
approximating sequence `f n ↦ e ∘ f n`. -/
theorem testDualMapIsometry_mem_negHolderSpace [CompleteSpace E] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℝ] F) {α : ℝ} {u : TestDual E} (hu : u ∈ negHolderSpace α) :
    testDualMapIsometry e u ∈ negHolderSpace α := by
  simp only [negHolderSpace, Set.mem_ofPred_eq] at hu ⊢
  obtain ⟨hd, f, v, hfv, hlim⟩ := hu
  refine ⟨(isDistribution_testDualMapIsometry_iff e u).2 hd, fun n x => e (f n x),
    fun n => testDualMapIsometry e (v n), fun n => ⟨?_, (hfv n).2.mapIsometry e⟩, ?_⟩
  · exact (e.toContinuousLinearEquiv : E →L[ℝ] F).contDiff.comp (hfv n).1
  · refine hlim.congr fun n => ?_
    rw [negHolderNorm_testDualMapIsometry_sub]

theorem testDualMapIsometry_mem_negHolderSpace_iff [CompleteSpace E] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℝ] F) {α : ℝ} (u : TestDual E) :
    testDualMapIsometry e u ∈ negHolderSpace α ↔ u ∈ negHolderSpace α := by
  refine ⟨fun h => ?_, testDualMapIsometry_mem_negHolderSpace e⟩
  have h' := testDualMapIsometry_mem_negHolderSpace e.symm h
  rwa [testDualMapIsometry_symm_apply_self] at h'

/-! ### The fixed orthogonal operator `ρ(g)` -/

section Gauge

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `ρ(g)` is norm preserving. -/
theorem YMHSetting.norm_ρ_apply (S : YMHSetting n 𝔤 V) (g : S.G) (v : V) :
    ‖S.ρ g v‖ = ‖v‖ :=
  (S.ρ g).norm_map v

/-- A constant gauge element acts on a represented functional through its representative,
in the pointwise shape `x ↦ ρ(g) (f x)` of the frozen `IsGaugeActionHiggs`. -/
theorem IsRepresentedBy.constGaugeAction [CompleteSpace V] (S : YMHSetting n 𝔤 V) (g : S.G)
    {u : TestDual V} {f : Torus2 → V} (hu : IsRepresentedBy u f) :
    IsRepresentedBy (testDualMapIsometry (S.ρ g) u) fun x => S.ρ g (f x) :=
  hu.mapIsometry (S.ρ g)

theorem heatFlow_constGaugeAction (S : YMHSetting n 𝔤 V) (g : S.G) (t : ℝ) (u : TestDual V)
    (x : Torus2) : heatFlow t (testDualMapIsometry (S.ρ g) u) x = S.ρ g (heatFlow t u x) :=
  heatFlow_testDualMapIsometry (S.ρ g) t u x

theorem negHolderNorm_constGaugeAction (S : YMHSetting n 𝔤 V) (g : S.G) (α : ℝ)
    (u : TestDual V) : negHolderNorm α (testDualMapIsometry (S.ρ g) u) = negHolderNorm α u :=
  negHolderNorm_testDualMapIsometry (S.ρ g) α u

theorem constGaugeAction_mem_negHolderSpace_iff [CompleteSpace V] (S : YMHSetting n 𝔤 V)
    (g : S.G) {α : ℝ} (u : TestDual V) :
    testDualMapIsometry (S.ρ g) u ∈ negHolderSpace α ↔ u ∈ negHolderSpace α :=
  testDualMapIsometry_mem_negHolderSpace_iff (S.ρ g) u

end Gauge

end YangMillsGlobal

end
