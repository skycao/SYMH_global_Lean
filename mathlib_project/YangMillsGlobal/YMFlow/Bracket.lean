/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Setting.YMHSetting

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Bracket identities for the Yang–Mills flow

The matrix realization gives antisymmetry. Differentiating the Ad-invariance of the
inner product gives the skew-adjointness of the bracket.
-/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem YMHSetting.bracket_self (S : YMHSetting n 𝔤 V) (X : 𝔤) : S.bracket X X = 0 := by
  apply S.ι_injective
  rw [S.ι_bracket, map_zero, sub_self]

theorem YMHSetting.bracket_swap (S : YMHSetting n 𝔤 V) (X Y : 𝔤) :
    S.bracket Y X = -S.bracket X Y := by
  apply S.ι_injective
  rw [map_neg, S.ι_bracket, S.ι_bracket, neg_sub]

private theorem bracket_exp_conj_deriv {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (X Y : A) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) * Y * NormedSpace.exp (t • -X))
      (X * Y - Y * X) 0 := by
  have hpos : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const X (0 : ℝ)
  have hneg : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • -X)) (-X) 0 := by
    simpa using hasDerivAt_exp_smul_const (-X) (0 : ℝ)
  simpa [Pi.mul_def, sub_eq_add_neg, add_comm] using (hpos.mul_const Y).mul hneg

open scoped Matrix.Norms.Operator in
theorem YMHSetting.inner_bracket_left (S : YMHSetting n 𝔤 V) (X Y Z : 𝔤) :
    inner ℝ (S.bracket X Y) Z = -inner ℝ Y (S.bracket X Z) := by
  obtain ⟨L, hL⟩ := S.ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr S.ι_injective)
  have hLeft (W : 𝔤) : L (S.ι W) = W := LinearMap.congr_fun hL W
  let lift : Matrix (Fin n) (Fin n) ℝ →L[ℝ] 𝔤 := L.toContinuousLinearMap
  let adj (W : 𝔤) (t : ℝ) : 𝔤 :=
    lift (NormedSpace.exp (t • S.ι X) * S.ι W * NormedSpace.exp (t • -S.ι X))
  have hadj (W : 𝔤) : HasDerivAt (adj W) (S.bracket X W) 0 := by
    have hd := bracket_exp_conj_deriv (S.ι X) (S.ι W)
    rw [← S.ι_bracket] at hd
    have hcomp := lift.hasFDerivAt.comp_hasDerivAt 0 hd
    change HasDerivAt (adj W) (L (S.ι (S.bracket X W))) 0 at hcomp
    rwa [hLeft] at hcomp
  have hadj_zero (W : 𝔤) : adj W 0 = W := by
    simp [adj, lift, hLeft]
  have hinv (t : ℝ) : inner ℝ (adj Y t) (adj Z t) = inner ℝ Y Z := by
    obtain ⟨g, hg, hgexp⟩ := (S.mem_range_ι (S.ι X)).mp ⟨X, rfl⟩ t
    obtain ⟨gneg, _, hgnegexp⟩ := (S.mem_range_ι (S.ι X)).mp ⟨X, rfl⟩ (-t)
    have hneg_exp : NormedSpace.exp (t • -S.ι X) =
        ((g⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
      have hmul : (g : Matrix (Fin n) (Fin n) ℝ) *
          (gneg : Matrix (Fin n) (Fin n) ℝ) = 1 := by
        rw [hgexp, hgnegexp, ← Matrix.exp_add_of_commute]
        · simp [neg_smul]
        · exact ((Commute.refl (S.ι X)).smul_left t).smul_right (-t)
      have hgneg : gneg = g⁻¹ := by
        apply eq_inv_of_mul_eq_one_right
        exact Subtype.ext hmul
      simp only [smul_neg, ← neg_smul, ← hgnegexp, hgneg]
    have hconj (W : 𝔤) : S.ι (adj W t) =
        (g : Matrix (Fin n) (Fin n) ℝ) * S.ι W *
          ((g⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
      let u : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
        ⟨g, ↑(g⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ),
          congrArg Subtype.val (mul_inv_cancel g), congrArg Subtype.val (inv_mul_cancel g)⟩
      have hmem : (u : Matrix (Fin n) (Fin n) ℝ) * S.ι W *
          (↑(u⁻¹) : Matrix (Fin n) (Fin n) ℝ) ∈ LinearMap.range S.ι := by
        apply (S.mem_range_ι _).mpr
        intro s
        obtain ⟨h, hh, hhexp⟩ := (S.mem_range_ι (S.ι W)).mp ⟨W, rfl⟩ s
        refine ⟨g * h * g⁻¹, S.G.mul_mem (S.G.mul_mem hg hh) (S.G.inv_mem hg), ?_⟩
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.exp_units_conj, ← hhexp]
        rfl
      obtain ⟨W', hW'⟩ := hmem
      change S.ι (lift _) = (u : Matrix (Fin n) (Fin n) ℝ) * S.ι W *
        (↑(u⁻¹) : Matrix (Fin n) (Fin n) ℝ)
      rw [← hgexp, hneg_exp]
      change S.ι (L ((u : Matrix (Fin n) (Fin n) ℝ) * S.ι W *
        (↑(u⁻¹) : Matrix (Fin n) (Fin n) ℝ))) = _
      rw [← hW', hLeft]
    exact S.inner_Ad g hg Y Z _ _ (hconj Y) (hconj Z)
  have hderiv := (hadj Y).inner ℝ (hadj Z)
  have hconst : HasDerivAt (fun t => inner ℝ (adj Y t) (adj Z t)) 0 0 := by
    rw [show (fun t => inner ℝ (adj Y t) (adj Z t)) = fun _ => inner ℝ Y Z from funext hinv]
    exact hasDerivAt_const _ _
  have heq := hderiv.unique hconst
  rw [hadj_zero, hadj_zero] at heq
  exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using heq)

end YangMillsGlobal

end
