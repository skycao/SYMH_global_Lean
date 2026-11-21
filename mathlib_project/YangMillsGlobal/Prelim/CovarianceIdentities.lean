module

public import YangMillsGlobal.Frozen.Setting.YMHSetting

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Covariance identities for the representation derivative

Conjugating `exp (s • ι Y)` by `exp (t • ι X)` inside `G` and applying the exponential
compatibility of `ρ` gives `ρ_*` of the conjugate. Differentiating in `s` and then in `t`
at zero shows that `ρ_*` is a Lie algebra homomorphism (TeX L1059, L2708–2767).
-/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Derivative at zero of `t ↦ exp (t X) Y exp (-t X)`. -/
private theorem exp_conj_hasDerivAt_zero {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (X Y : A) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) * Y * NormedSpace.exp (t • -X))
      (X * Y - Y * X) 0 := by
  have hpos : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const X (0 : ℝ)
  have hneg : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • -X)) (-X) 0 := by
    simpa using hasDerivAt_exp_smul_const (-X) (0 : ℝ)
  simpa [Pi.mul_def, sub_eq_add_neg, add_comm] using (hpos.mul_const Y).mul hneg

/-- Derivative at zero of `s ↦ P exp (s Y) Q`. -/
private theorem sandwich_exp_hasDerivAt_zero {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (P Y Q : A) :
    HasDerivAt (fun s : ℝ => P * NormedSpace.exp (s • Y) * Q) (P * Y * Q) 0 := by
  have h : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • Y)) Y 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const Y (0 : ℝ)
  exact (h.const_mul P).mul_const Q

open scoped Matrix.Norms.Operator in
/-- The derivative `ρ_*` of the representation intertwines the bracket of `𝔤` with the
commutator of endomorphisms of `V`. -/
theorem YMHSetting.ρStar_bracket (S : YMHSetting n 𝔤 V) (X Y : 𝔤) :
    S.ρStar (S.bracket X Y) = S.ρStar X * S.ρStar Y - S.ρStar Y * S.ρStar X := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨L, hL⟩ := S.ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr S.ι_injective)
  have hLeft (W : 𝔤) : L (S.ι W) = W := LinearMap.congr_fun hL W
  let conj (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    NormedSpace.exp (t • S.ι X) * S.ι Y * NormedSpace.exp (t • -S.ι X)
  -- Step 1: for each `t`, differentiate `ρ (g_t h_s g_t⁻¹)` in `s` at zero.
  have hstep (t : ℝ) : S.ρStar (L (conj t)) =
      NormedSpace.exp (t • S.ρStar X) * S.ρStar Y * NormedSpace.exp (t • -S.ρStar X) := by
    obtain ⟨g, hg, hgexp⟩ := (S.mem_range_ι (S.ι X)).mp ⟨X, rfl⟩ t
    obtain ⟨gneg, hgnegG, hgnegexp⟩ := (S.mem_range_ι (S.ι X)).mp ⟨X, rfl⟩ (-t)
    have hmul : (g : Matrix (Fin n) (Fin n) ℝ) * (gneg : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      rw [hgexp, hgnegexp, ← Matrix.exp_add_of_commute]
      · simp [neg_smul]
      · exact ((Commute.refl (S.ι X)).smul_left t).smul_right (-t)
    have hgneg : gneg = g⁻¹ := eq_inv_of_mul_eq_one_right (Subtype.ext hmul)
    let u : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
      ⟨g, gneg, hmul, by rw [hgneg]; exact congrArg Subtype.val (inv_mul_cancel g)⟩
    have hconj : conj t = (u : Matrix (Fin n) (Fin n) ℝ) * S.ι Y *
        (↑(u⁻¹) : Matrix (Fin n) (Fin n) ℝ) := by
      change NormedSpace.exp (t • S.ι X) * S.ι Y * NormedSpace.exp (t • -S.ι X) =
        (g : Matrix (Fin n) (Fin n) ℝ) * S.ι Y * (gneg : Matrix (Fin n) (Fin n) ℝ)
      rw [hgexp, hgnegexp, neg_smul, smul_neg]
    have hmem : conj t ∈ LinearMap.range S.ι := by
      apply (S.mem_range_ι _).mpr
      intro s
      obtain ⟨h, hh, hhexp⟩ := (S.mem_range_ι (S.ι Y)).mp ⟨Y, rfl⟩ s
      refine ⟨g * h * gneg, S.G.mul_mem (S.G.mul_mem hg hh) hgnegG, ?_⟩
      rw [hconj, ← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.exp_units_conj, ← hhexp]
      rfl
    obtain ⟨W, hW⟩ := hmem
    have hLW : L (conj t) = W := by rw [← hW, hLeft]
    rw [hLW]
    have hfun : (fun s : ℝ => NormedSpace.exp (s • S.ρStar W)) = fun s : ℝ =>
        NormedSpace.exp (t • S.ρStar X) * NormedSpace.exp (s • S.ρStar Y) *
          NormedSpace.exp (t • -S.ρStar X) := by
      funext s
      obtain ⟨h, hh, hhexp⟩ := (S.mem_range_ι (S.ι Y)).mp ⟨Y, rfl⟩ s
      let k : S.G := ⟨g, hg⟩ * ⟨h, hh⟩ * ⟨gneg, hgnegG⟩
      have hk : ((k : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
          NormedSpace.exp (s • S.ι W) := by
        rw [hW, hconj, ← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.exp_units_conj, ← hhexp]
        rfl
      have hρk' : S.ρ k = S.ρ ⟨g, hg⟩ * S.ρ ⟨h, hh⟩ * S.ρ ⟨gneg, hgnegG⟩ := by
        simp only [k, map_mul]
      have hρk : ((S.ρ k : V ≃ₗᵢ[ℝ] V) : V →L[ℝ] V) =
          ((S.ρ ⟨g, hg⟩ : V ≃ₗᵢ[ℝ] V) : V →L[ℝ] V) *
            ((S.ρ ⟨h, hh⟩ : V ≃ₗᵢ[ℝ] V) : V →L[ℝ] V) *
              ((S.ρ ⟨gneg, hgnegG⟩ : V ≃ₗᵢ[ℝ] V) : V →L[ℝ] V) := by
        rw [hρk']
        exact ContinuousLinearMap.ext fun v => rfl
      rw [← S.ρ_exp W s k hk, hρk, S.ρ_exp X t ⟨g, hg⟩ hgexp, S.ρ_exp Y s ⟨h, hh⟩ hhexp,
        S.ρ_exp X (-t) ⟨gneg, hgnegG⟩ hgnegexp, neg_smul, smul_neg]
    have hL' : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • S.ρStar W)) (S.ρStar W) 0 := by
      simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
        hasDerivAt_exp_smul_const (S.ρStar W) (0 : ℝ)
    have hR := sandwich_exp_hasDerivAt_zero (NormedSpace.exp (t • S.ρStar X)) (S.ρStar Y)
      (NormedSpace.exp (t • -S.ρStar X))
    rw [← hfun] at hR
    exact hL'.unique hR
  -- Step 2: differentiate `hstep` in `t` at zero.
  let Φ : Matrix (Fin n) (Fin n) ℝ →L[ℝ] V →L[ℝ] V :=
    ((S.ρStar : 𝔤 →ₗ[ℝ] V →L[ℝ] V) ∘ₗ L).toContinuousLinearMap
  have hleft : HasDerivAt (fun t => S.ρStar (L (conj t))) (S.ρStar (S.bracket X Y)) 0 := by
    have hd := exp_conj_hasDerivAt_zero (S.ι X) (S.ι Y)
    rw [← S.ι_bracket] at hd
    have hcomp := Φ.hasFDerivAt.comp_hasDerivAt 0 hd
    change HasDerivAt (fun t => S.ρStar (L (conj t))) (S.ρStar (L (S.ι (S.bracket X Y)))) 0
      at hcomp
    rwa [hLeft] at hcomp
  rw [show (fun t => S.ρStar (L (conj t))) = fun t : ℝ =>
      NormedSpace.exp (t • S.ρStar X) * S.ρStar Y * NormedSpace.exp (t • -S.ρStar X)
      from funext hstep] at hleft
  exact hleft.unique (exp_conj_hasDerivAt_zero (S.ρStar X) (S.ρStar Y))

end YangMillsGlobal

end
