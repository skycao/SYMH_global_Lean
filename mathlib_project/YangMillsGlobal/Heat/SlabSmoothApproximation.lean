/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import YangMillsGlobal.Frozen.Setting.TorusProj

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Smooth approximation on a time slab -/

public section

open Set
open scoped ContDiff

namespace YangMillsGlobal

/-- Internal. Approximate a continuous field uniformly on `[a, σ] × 𝕋²` by continuous fields
with smooth lift. `Stochastic/SlabTestDensity.lean` will switch to this theorem. -/
theorem exists_smooth_lift_uniform_approx_on_slab {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] {g : ℝ × Torus2 → Y} (hg : Continuous g)
    (a σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ℝ × Torus2 → Y, Continuous G ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => G (p.1, torusProj p.2)) ∧
      ∀ z : ℝ × Torus2, z.1 ∈ Icc a σ → ‖G z - g z‖ ≤ ε := by
  classical
  let A : Subalgebra ℝ C(ℝ × Torus2, ℝ) :=
    { carrier := {f | ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × (Fin 2 → ℝ) => f (p.1, torusProj p.2))}
      mul_mem' := by
        intro f g hf hg
        simp only [mem_ofPred_eq, ContinuousMap.coe_mul, Pi.mul_apply] at *
        exact hf.mul hg
      add_mem' := by
        intro f g hf hg
        simp only [mem_ofPred_eq, ContinuousMap.coe_add, Pi.add_apply] at *
        exact hf.add hg
      algebraMap_mem' := fun r => by
        change ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ × (Fin 2 → ℝ) => algebraMap ℝ ℝ r)
        exact contDiff_const }
  have hA : A.SeparatesPoints := by
    intro p q hpq
    by_contra h
    have heq (f : C(ℝ × Torus2, ℝ)) (hf : f ∈ A) : f p = f q := by
      by_contra hne
      exact h ⟨f, ⟨f, hf, rfl⟩, hne⟩
    apply hpq
    have htime : p.1 = q.1 := heq ⟨Prod.fst, continuous_fst⟩ (by
      change ContDiff ℝ (⊤ : ℕ∞) (Prod.fst : ℝ × (Fin 2 → ℝ) → ℝ)
      exact contDiff_fst)
    refine Prod.ext htime (funext fun i => ?_)
    have hc := heq ⟨fun z => Real.Angle.cos (z.2 i),
      Real.Angle.continuous_cos.comp ((continuous_apply i).comp continuous_snd)⟩
      (by
        change ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => Real.cos (z.2 i))
        exact Real.contDiff_cos.comp ((contDiff_apply ℝ _ i).comp contDiff_snd))
    have hs := heq ⟨fun z => Real.Angle.sin (z.2 i),
      Real.Angle.continuous_sin.comp ((continuous_apply i).comp continuous_snd)⟩
      (by
        change ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => Real.sin (z.2 i))
        exact Real.contDiff_sin.comp ((contDiff_apply ℝ _ i).comp contDiff_snd))
    obtain ⟨x, hx⟩ := torusProj_surjective p.2
    obtain ⟨y, hy⟩ := torusProj_surjective q.2
    change Real.Angle.cos (p.2 i) = Real.Angle.cos (q.2 i) at hc
    change Real.Angle.sin (p.2 i) = Real.Angle.sin (q.2 i) at hs
    rw [← hx, ← hy] at hc hs ⊢
    exact Real.Angle.cos_sin_inj hc hs
  let N := Module.finrank ℝ Y
  let e := stdOrthonormalBasis ℝ Y
  let η := ε / ((N : ℝ) + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hK : IsCompact (Icc a σ ×ˢ (univ : Set Torus2)) := isCompact_Icc.prod isCompact_univ
  have happrox (i : Fin N) : ∃ F ∈ A, ∀ z ∈ Icc a σ ×ˢ (univ : Set Torus2),
      ‖(F : C(ℝ × Torus2, ℝ)) z - inner ℝ (e i) (g z)‖ < η :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints hA
      ⟨fun z => inner ℝ (e i) (g z), (innerSL ℝ (e i)).continuous.comp hg⟩ hK hη
  choose F hFA hF using happrox
  refine ⟨fun z => ∑ i, F i z • e i,
    continuous_finsetSum _ (fun i _ => (F i).continuous.smul continuous_const),
    ContDiff.sum (fun i _ => ContDiff.smul (hFA i) contDiff_const), ?_⟩
  intro z hz
  rw [← e.sum_repr' (g z), ← Finset.sum_sub_distrib]
  simp_rw [← sub_smul]
  calc
    _ ≤ ∑ i, ‖(F i z - inner ℝ (e i) (g z)) • e i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, η := Finset.sum_le_sum fun i _ => by
      simpa only [norm_smul, e.orthonormal.norm_eq_one i, mul_one] using
        (hF i z ⟨hz, mem_univ _⟩).le
    _ ≤ ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc
        (N : ℝ) * η ≤ ((N : ℝ) + 1) * η :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le
        _ = ε := by dsimp [η]; field_simp

/-- Internal. A field continuous on `[a, σ] × 𝕋²` can be approximated uniformly there by
continuous fields with smooth lift, by extending it in time at the endpoints. -/
theorem exists_smooth_lift_uniform_approx_on_Icc_slab {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] {g : ℝ × Torus2 → Y}
    (a σ : ℝ) (haσ : a ≤ σ) (hg : ContinuousOn g (Icc a σ ×ˢ (univ : Set Torus2)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ℝ × Torus2 → Y, Continuous G ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => G (p.1, torusProj p.2)) ∧
      ∀ z : ℝ × Torus2, z.1 ∈ Icc a σ → ‖G z - g z‖ ≤ ε := by
  let clampTime (z : ℝ × Torus2) : ℝ × Torus2 := (projIcc a σ haσ z.1, z.2)
  have hclampTime : Continuous clampTime :=
    ((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk continuous_snd
  have hg_ext : Continuous (g ∘ clampTime) :=
    hg.comp_continuous hclampTime fun z => ⟨(projIcc a σ haσ z.1).property, mem_univ _⟩
  obtain ⟨G, hG, hG_smooth, hG_approx⟩ := exists_smooth_lift_uniform_approx_on_slab hg_ext a σ hε
  refine ⟨G, hG, hG_smooth, fun z hz => ?_⟩
  simpa [Function.comp_apply, clampTime, projIcc_of_mem haσ hz] using hG_approx z hz

end YangMillsGlobal
