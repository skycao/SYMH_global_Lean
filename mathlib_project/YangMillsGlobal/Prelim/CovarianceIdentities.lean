/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Setting.YMHSetting
public import YangMillsGlobal.Frozen.Renorm.CasimirGG
public import YangMillsGlobal.Frozen.Renorm.CasimirGV
public import YangMillsGlobal.Frozen.Renorm.CasimirVG

import YangMillsGlobal.Frozen.Renorm.CasimirBasisIndep
import YangMillsGlobal.Frozen.Renorm.InnerBil
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Gauge covariance of the Lie algebra and Higgs representation

Conjugating `exp (s • ι Y)` by `exp (t • ι X)` inside `G` and applying the exponential
compatibility of `ρ` gives `ρ_*` of the conjugate. Differentiating in `s` and then in `t`
at zero shows that `ρ_*` is a Lie algebra homomorphism (TeX L1059). Gauge conjugation
also intertwines the Higgs contraction and the Casimir operators (TeX L2683–2707,
L3322–3340).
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


section Conjugation

open scoped Matrix.Norms.Operator

private noncomputable def gaugeMatrixUnit (S : YMHSetting n 𝔤 V) (g : S.G) :
    (Matrix (Fin n) (Fin n) ℝ)ˣ :=
  ⟨g.1, (g⁻¹).1, congrArg Subtype.val (mul_inv_cancel g.1),
    congrArg Subtype.val (inv_mul_cancel g.1)⟩

/-- Matrix conjugation by a gauge element preserves the embedded Lie algebra. -/
theorem YMHSetting.conj_mem_range_ι (S : YMHSetting n 𝔤 V) (g : S.G) (X : 𝔤) :
    (g.1 : Matrix (Fin n) (Fin n) ℝ) * S.ι X * (g⁻¹).1 ∈ LinearMap.range S.ι := by
  let u := gaugeMatrixUnit S g
  apply (S.mem_range_ι _).mpr
  intro t
  obtain ⟨h, hh, he⟩ := (S.mem_range_ι (S.ι X)).mp ⟨X, rfl⟩ t
  let k : S.G := g * ⟨h, hh⟩ * g⁻¹
  refine ⟨k.1, k.2, ?_⟩
  change _ = NormedSpace.exp
    (t • ((u : Matrix (Fin n) (Fin n) ℝ) * S.ι X * (↑(u⁻¹) : Matrix (Fin n) (Fin n) ℝ)))
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.exp_units_conj, ← he]
  rfl

/-- The Higgs infinitesimal action intertwines conjugation on the embedded Lie algebra
with conjugation by the representation. -/
theorem YMHSetting.ρStar_conj_of_ι_eq (S : YMHSetting n 𝔤 V) (g : S.G) (X Z : 𝔤)
    (hZ : S.ι Z = (g.1 : Matrix (Fin n) (Fin n) ℝ) * S.ι X * (g⁻¹).1) :
    S.ρStar Z = (S.ρ g : V →L[ℝ] V) * S.ρStar X * (S.ρ g⁻¹ : V →L[ℝ] V) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let u := gaugeMatrixUnit S g
  have hfun : (fun t : ℝ => NormedSpace.exp (t • S.ρStar Z)) =
      fun t : ℝ => (S.ρ g : V →L[ℝ] V) * NormedSpace.exp (t • S.ρStar X) *
        (S.ρ g⁻¹ : V →L[ℝ] V) := by
    funext t
    obtain ⟨h, hh, he⟩ := (S.mem_range_ι (S.ι X)).mp ⟨X, rfl⟩ t
    let k : S.G := g * ⟨h, hh⟩ * g⁻¹
    have hk : (k.1 : Matrix (Fin n) (Fin n) ℝ) = NormedSpace.exp (t • S.ι Z) := by
      rw [hZ]
      change _ = NormedSpace.exp
        (t • ((u : Matrix (Fin n) (Fin n) ℝ) * S.ι X * (↑(u⁻¹) : Matrix (Fin n) (Fin n) ℝ)))
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.exp_units_conj, ← he]
      rfl
    have hρk : (S.ρ k : V →L[ℝ] V) =
        (S.ρ g : V →L[ℝ] V) * (S.ρ ⟨h, hh⟩ : V →L[ℝ] V) * (S.ρ g⁻¹ : V →L[ℝ] V) := by
      change (S.ρ (g * ⟨h, hh⟩ * g⁻¹) : V →L[ℝ] V) = _
      simp only [map_mul]
      exact ContinuousLinearMap.ext fun v => rfl
    rw [← S.ρ_exp Z t k hk, hρk, S.ρ_exp X t ⟨h, hh⟩ he]
  have hz : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • S.ρStar Z)) (S.ρStar Z) 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const (S.ρStar Z) (0 : ℝ)
  rw [hfun] at hz
  exact hz.unique (sandwich_exp_hasDerivAt_zero (S.ρ g : V →L[ℝ] V) (S.ρStar X)
    (S.ρ g⁻¹ : V →L[ℝ] V))

end Conjugation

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
    obtain ⟨gneg, _, hgnegexp⟩ := (S.mem_range_ι (S.ι X)).mp ⟨X, rfl⟩ (-t)
    have hmul : (g : Matrix (Fin n) (Fin n) ℝ) * (gneg : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      rw [hgexp, hgnegexp, ← Matrix.exp_add_of_commute]
      · simp [neg_smul]
      · exact ((Commute.refl (S.ι X)).smul_left t).smul_right (-t)
    have hgneg : gneg = g⁻¹ := eq_inv_of_mul_eq_one_right (Subtype.ext hmul)
    let g' : S.G := ⟨g, hg⟩
    have hnegTime : ((g'⁻¹).1 : Matrix (Fin n) (Fin n) ℝ) =
        NormedSpace.exp ((-t) • S.ι X) := by
      change ((g⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = _
      rw [← hgneg, hgnegexp]
    have hneg : ((g'⁻¹).1 : Matrix (Fin n) (Fin n) ℝ) =
        NormedSpace.exp (t • -S.ι X) := by
      simpa only [neg_smul, smul_neg] using hnegTime
    have hconj : conj t = (g'.1 : Matrix (Fin n) (Fin n) ℝ) * S.ι Y * (g'⁻¹).1 := by
      change NormedSpace.exp (t • S.ι X) * S.ι Y * NormedSpace.exp (t • -S.ι X) = _
      rw [hneg, ← hgexp]
    have hmem : conj t ∈ LinearMap.range S.ι := by
      rw [hconj]
      exact S.conj_mem_range_ι g' Y
    obtain ⟨W, hW⟩ := hmem
    have hLW : L (conj t) = W := by rw [← hW, hLeft]
    have hρneg := S.ρ_exp X (-t) g'⁻¹ hnegTime
    rw [hLW, S.ρStar_conj_of_ι_eq g' Y W (hW.trans hconj), S.ρ_exp X t g' hgexp, hρneg,
      neg_smul, smul_neg]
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


section GaugeEquivariance

open scoped Matrix.Norms.Operator

/-- Conjugation of the embedded Lie algebra is represented by a linear isometry. -/
theorem YMHSetting.exists_conjLinearIsometryEquiv (S : YMHSetting n 𝔤 V) (g : S.G) :
    ∃ e : 𝔤 ≃ₗᵢ[ℝ] 𝔤, ∀ X,
      S.ι (e X) = (g.1 : Matrix (Fin n) (Fin n) ℝ) * S.ι X * (g⁻¹).1 := by
  obtain ⟨L, hL⟩ := S.ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr S.ι_injective)
  have hLeft (X : 𝔤) : L (S.ι X) = X := LinearMap.congr_fun hL X
  let C (k : S.G) : 𝔤 →ₗ[ℝ] 𝔤 :=
    { toFun := fun X => L ((k.1 : Matrix (Fin n) (Fin n) ℝ) * S.ι X * (k⁻¹).1)
      map_add' := fun X Y => by simp [mul_add, add_mul]
      map_smul' := fun c X => by simp }
  have hC (k : S.G) (X : 𝔤) :
      S.ι (C k X) = (k.1 : Matrix (Fin n) (Fin n) ℝ) * S.ι X * (k⁻¹).1 := by
    obtain ⟨Y, hY⟩ := S.conj_mem_range_ι k X
    change S.ι (L _) = _
    rw [← hY, hLeft]
  have hcancel (k : S.G) :
      ((k⁻¹).1 : Matrix (Fin n) (Fin n) ℝ) * (k.1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    congrArg Subtype.val (inv_mul_cancel k.1)
  have hCinv (k : S.G) : (C k⁻¹).comp (C k) = LinearMap.id := by
    apply LinearMap.ext
    intro X
    apply S.ι_injective
    change S.ι (C k⁻¹ (C k X)) = S.ι X
    rw [hC, hC, inv_inv]
    calc
      _ = (((k⁻¹).1 : Matrix (Fin n) (Fin n) ℝ) * k.1) * S.ι X *
          (((k⁻¹).1 : Matrix (Fin n) (Fin n) ℝ) * k.1) := by simp only [mul_assoc]
      _ = _ := by rw [hcancel, one_mul, mul_one]
  let e : 𝔤 ≃ₗ[ℝ] 𝔤 := LinearEquiv.ofLinearMap (f := C g) (g := C g⁻¹)
    (by simpa only [inv_inv] using hCinv g⁻¹) (hCinv g)
  have hn (X : 𝔤) : ‖e X‖ = ‖X‖ := by
    have hi := S.inner_Ad g.1 g.2 X X (C g X) (C g X) (hC g X) (hC g X)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hi
    change ‖C g X‖ = ‖X‖
    nlinarith [norm_nonneg (C g X), norm_nonneg X]
  exact ⟨⟨e, hn⟩, hC g⟩


/-- Matrix gauge conjugation preserves the Lie bracket. -/
theorem YMHSetting.bracket_conj (S : YMHSetting n 𝔤 V) (g : S.G)
    (e : 𝔤 ≃ₗᵢ[ℝ] 𝔤)
    (he : ∀ X, S.ι (e X) = (g.1 : Matrix (Fin n) (Fin n) ℝ) * S.ι X * (g⁻¹).1)
    (X Y : 𝔤) : S.bracket (e X) (e Y) = e (S.bracket X Y) := by
  have hcancel :
      ((g⁻¹).1 : Matrix (Fin n) (Fin n) ℝ) * (g.1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    congrArg Subtype.val (inv_mul_cancel g.1)
  have hmul (A B : Matrix (Fin n) (Fin n) ℝ) :
      ((g.1 : Matrix (Fin n) (Fin n) ℝ) * A * (g⁻¹).1) *
        ((g.1 : Matrix (Fin n) (Fin n) ℝ) * B * (g⁻¹).1) =
        (g.1 : Matrix (Fin n) (Fin n) ℝ) * (A * B) * (g⁻¹).1 := by
    calc
      _ = (g.1 : Matrix (Fin n) (Fin n) ℝ) * A *
          (((g⁻¹).1 : Matrix (Fin n) (Fin n) ℝ) * g.1) * B * (g⁻¹).1 := by
        simp only [mul_assoc]
      _ = _ := by simp only [hcancel, mul_one, mul_assoc]
  apply S.ι_injective
  rw [S.ι_bracket, he X, he Y, he (S.bracket X Y), S.ι_bracket, hmul, hmul, mul_sub, sub_mul]

/-- The action on Higgs vectors intertwines the two gauge actions. -/
theorem YMHSetting.ρStar_conj_apply (S : YMHSetting n 𝔤 V) (g : S.G)
    (e : 𝔤 ≃ₗᵢ[ℝ] 𝔤)
    (he : ∀ X, S.ι (e X) = (g.1 : Matrix (Fin n) (Fin n) ℝ) * S.ι X * (g⁻¹).1)
    (X : 𝔤) (v : V) : S.ρStar (e X) (S.ρ g v) = S.ρ g (S.ρStar X v) := by
  have hinv : S.ρ g⁻¹ (S.ρ g v) = v := by
    change (S.ρ g⁻¹ * S.ρ g) v = v
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  have h := congrArg (fun M : V →L[ℝ] V => M (S.ρ g v))
    (S.ρStar_conj_of_ι_eq g X (e X) (he X))
  change S.ρStar (e X) (S.ρ g v) =
    S.ρ g (S.ρStar X (S.ρ g⁻¹ (S.ρ g v))) at h
  rwa [hinv] at h

open scoped TensorProduct in
/-- The contraction of two Higgs vectors is equivariant on simple tensors. -/
theorem YMHSetting.bil_conj_tmul (S : YMHSetting n 𝔤 V) (g : S.G)
    (e : 𝔤 ≃ₗᵢ[ℝ] 𝔤)
    (he : ∀ X, S.ι (e X) = (g.1 : Matrix (Fin n) (Fin n) ℝ) * S.ι X * (g⁻¹).1)
    (u v : V) :
    bil S (S.ρ g u ⊗ₜ[ℝ] S.ρ g v) = e (bil S (u ⊗ₜ[ℝ] v)) := by
  apply ext_inner_right ℝ
  intro w
  obtain ⟨X, rfl⟩ := e.surjective w
  rw [inner_bil, S.ρStar_conj_apply g e he, (S.ρ g).inner_map_map, e.inner_map_map, inner_bil]

open scoped TensorProduct in
/-- The Higgs contraction intertwines the tensor representation with gauge conjugation. -/
theorem YMHSetting.bil_conj (S : YMHSetting n 𝔤 V) (g : S.G)
    (e : 𝔤 ≃ₗᵢ[ℝ] 𝔤)
    (he : ∀ X, S.ι (e X) = (g.1 : Matrix (Fin n) (Fin n) ℝ) * S.ι X * (g⁻¹).1)
    (w : V ⊗[ℝ] V) :
    bil S (TensorProduct.map (S.ρ g).toLinearEquiv.toLinearMap
      (S.ρ g).toLinearEquiv.toLinearMap w) = e (bil S w) := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
      rw [TensorProduct.map_tmul]
      exact S.bil_conj_tmul g e he u v
  | add u v hu hv => simp only [map_add, hu, hv]


open scoped TensorProduct in
/-- The three basis-independent Casimir operators intertwine the gauge actions. -/
theorem YMHSetting.casimir_conj (S : YMHSetting n 𝔤 V) (g : S.G)
    (e : 𝔤 ≃ₗᵢ[ℝ] 𝔤)
    (he : ∀ X, S.ι (e X) = (g.1 : Matrix (Fin n) (Fin n) ℝ) * S.ι X * (g⁻¹).1)
    {ι μ : Type*} [Fintype ι] [Fintype μ]
    (u : OrthonormalBasis ι ℝ 𝔤) (v : OrthonormalBasis μ ℝ V) :
    (∀ X, casimirGG S u (e X) = e (casimirGG S u X)) ∧
      (∀ X, casimirGV S v (e X) = e (casimirGV S v X)) ∧
      ∀ y, casimirVG S u (S.ρ g y) = S.ρ g (casimirVG S u y) := by
  obtain ⟨hGG, hGV, hVG⟩ := casimir_basis_indep S u (u.map e) v (v.map (S.ρ g))
  refine ⟨?_, ?_, ?_⟩
  · intro X
    conv_lhs => rw [hGG]
    simp only [casimirGG, LinearMap.sum_apply, LinearMap.comp_apply, OrthonormalBasis.map_apply,
      map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [S.bracket_conj g e he, S.bracket_conj g e he]
  · intro X
    conv_lhs => rw [hGV]
    simp only [casimirGV, LinearMap.sum_apply, LinearMap.comp_apply, OrthonormalBasis.map_apply,
      TensorProduct.mk_apply, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change bil S (S.ρ g (v i) ⊗ₜ[ℝ] S.ρStar (e X) (S.ρ g (v i))) =
      e (bil S (v i ⊗ₜ[ℝ] S.ρStar X (v i)))
    rw [S.ρStar_conj_apply g e he, S.bil_conj_tmul g e he]
  · intro y
    conv_lhs => rw [hVG]
    simp only [casimirVG, LinearMap.sum_apply, LinearMap.comp_apply, OrthonormalBasis.map_apply,
      map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change S.ρStar (e (u i)) (S.ρStar (e (u i)) (S.ρ g y)) =
      S.ρ g (S.ρStar (u i) (S.ρStar (u i) y))
    rw [S.ρStar_conj_apply g e he, S.ρStar_conj_apply g e he]

end GaugeEquivariance

end YangMillsGlobal

end
