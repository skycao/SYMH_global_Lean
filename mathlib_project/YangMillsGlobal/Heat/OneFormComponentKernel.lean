/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Heat.KernelCurvatureDifference

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # The componentwise one-form heat kernel

The covariant heat kernel acts on each one-form component separately. For a skew action,
uniqueness identifies every one-form kernel with this componentwise lift
(`Yang-Mills_Global.tex` L4024–4040, L4355–4359).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology Interval

namespace YangMillsGlobal.Proofs

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (B1a). TeX L4024, L4335–4359 (the one-form fibre of `fp_B`, componentwise). -/
theorem isCovHeatKernel_oneFormHeatKernel (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p) :
    IsCovHeatKernel (oneFormAct act) T B (fun s y t x => oneFormHeatKernel (p s y t x)) := by
  change IsFundamentalSolOn (fun t => covLap act (B t)) T p at hp
  change IsFundamentalSolOn (fun t => covLap (oneFormAct act) (B t)) T
    (fun s y t x => oneFormHeatKernel (p s y t x))
  have hLift := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (⊤ : ℕ∞))
    (E := E →L[ℝ] E) (F := OneFormVal E →L[ℝ] OneFormVal E) oneFormHeatKernel
  refine ⟨hLift.comp_contDiffOn hp.1, ?_⟩
  intro s hs f hf
  let proj (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  have hfComponent (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) ((fun y => f y i) ∘ torusProj) :=
    (proj i).contDiff.comp hf
  choose u hu hinit hrep using fun i => hp.2 s hs (fun y => f y i) (hfComponent i)
  let v (t : ℝ) (x : Torus2) : OneFormVal E := WithLp.toLp 2 (fun i => u i t x)
  have hv : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => v q.1 (torusProj q.2)) (Icc s T ×ˢ univ) :=
    (contDiffOn_piLp 2).2 fun i => (hu i).1
  refine ⟨v, ⟨hv, ?_⟩, ?_, ?_⟩
  · intro t ht x
    have ht' : t ∈ Icc s T := interior_subset ht
    have hBt : ContDiff ℝ 1 (B t ∘ torusProj) :=
      (contDiff_torusLift_slice hB ⟨hs.1.trans_le ht'.1, ht'.2⟩).of_le (by simp)
    have hvt : ContDiff ℝ 2 (v t ∘ torusProj) :=
      (contDiff_torusLift_slice hv ht').of_le (by simp)
    change HasDerivAt (fun r => v r x) (covLap (oneFormAct act) (B t) (v t) x) t
    rw [covLap_oneFormAct_eq_covLapOneForm act hBt hvt]
    let assemble := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => E)).symm.toContinuousLinearMap
    have hd : HasDerivAt (fun r i => u i r x)
        (fun i => covLap act (B t) (u i t) x) t :=
      hasDerivAt_pi.mpr fun i => (hu i).2 t ht x
    exact assemble.hasFDerivAt.comp_hasDerivAt t hd
  · funext x
    exact PiLp.ext fun i => congrFun (hinit i) x
  · intro t ht x
    have hrow : Continuous (fun y => p s y t x) := by
      obtain ⟨ξ, rfl⟩ := torusProj_surjective x
      apply continuous_of_continuous_comp_torusProj
      exact continuousOn_univ.mp (hp.1.continuousOn.comp
        (continuous_const.prodMk (continuous_id.prodMk
          (continuous_const.prodMk continuous_const))).continuousOn
        (fun _ _ => ⟨hs.1, ht.1, ht.2⟩))
    have hfc : Continuous f := continuous_of_continuous_comp_torusProj hf.continuous
    have hInt : Integrable (fun y => oneFormHeatKernel (p s y t x) (f y)) volume :=
      ((oneFormHeatKernel.continuous.comp hrow).clm_apply hfc).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    apply PiLp.ext
    intro i
    change u i t x = proj i (∫ y, oneFormHeatKernel (p s y t x) (f y))
    rw [← (proj i).integral_comp_comm hInt]
    change u i t x = ∫ y, oneFormHeatKernel (p s y t x) (f y) i
    simpa only [oneFormHeatKernel_apply] using hrep i t ht x

/-- Internal (B1b).
Uniqueness identifies any one-form fibre kernel with the componentwise kernel. -/
theorem eq_oneFormHeatKernel_of_isCovHeatKernel_oneFormAct (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hp' : IsCovHeatKernel (oneFormAct act) T B p')
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (y x : Torus2) :
    p' s y t x = oneFormHeatKernel (p s y t x) := by
  exact (exists_isCovHeatKernel_and_unique_on_of_smooth_skewAction
    (oneFormAct act) (oneFormAct_skew act hSkew) hB).2
      p' _ hp' (isCovHeatKernel_oneFormHeatKernel act hB hp) s y t x hs hst ht

end YangMillsGlobal.Proofs

end
