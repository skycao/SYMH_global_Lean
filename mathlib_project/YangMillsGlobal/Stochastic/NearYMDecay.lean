/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.TorusProj
public import YangMillsGlobal.Heat.MehlerModel

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Central projection for Yang–Mills decay

Internal helpers for #107 from `le:semisimple_part` in `Yang-Mills_Global.tex` L13044–13051.
-/

public section

open Submodule

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]


/-! ## Semisimple algebraic core (L13044–13051) → Stochastic/NearYMDecay.lean

The centre of `𝔤` is `𝔷 := LinearMap.ker S.bracket = {X | ad X = 0}`; `π_𝔷` is its orthogonal
projection `(LinearMap.ker S.bracket).starProjection`. -/

/-- Internal (L13044–13046, `𝔤 = 𝔷 ⊕ 𝔤_ss` with `[𝔤, 𝔤] ⊥ 𝔷`). Ad-invariance
(`YMHSetting.inner_bracket_left`) gives `⟨[X, Y], Z⟩ = −⟨Y, [X, Z]⟩ = 0` for central `Z`. -/
theorem inner_bracket_eq_zero_of_mem_ker_bracket (S : YMHSetting n 𝔤 V) (X Y : 𝔤) {Z : 𝔤}
    (hZ : Z ∈ LinearMap.ker S.bracket) :
    inner ℝ (S.bracket X Y) Z = 0 := by
  have hZX : S.bracket Z X = 0 := by
    rw [LinearMap.mem_ker.mp hZ, LinearMap.zero_apply]
  rw [S.inner_bracket_left, S.bracket_swap Z X, hZX, neg_zero, inner_zero_right, neg_zero]

/-- Internal (L13046). The central projection kills brackets: `π_𝔷 [X, Y] = 0`
(`[X, Y] ∈ 𝔷^⊥` by `inner_bracket_eq_zero_of_mem_ker_bracket`). -/
theorem starProjection_ker_bracket_bracket (S : YMHSetting n 𝔤 V) (X Y : 𝔤) :
    (LinearMap.ker S.bracket).starProjection (S.bracket X Y) = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal']
  exact fun _ hZ => inner_bracket_eq_zero_of_mem_ker_bracket S X Y hZ

/-- Internal (L13046). Central elements bracket to zero: `[π_𝔷 X, Y] = 0`. -/
theorem bracket_starProjection_ker_bracket_left (S : YMHSetting n 𝔤 V) (X Y : 𝔤) :
    S.bracket ((LinearMap.ker S.bracket).starProjection X) Y = 0 := by
  rw [LinearMap.mem_ker.mp ((LinearMap.ker S.bracket).starProjection_apply_mem X),
    LinearMap.zero_apply]

/-- Internal (L13046). `[X, π_𝔷 Y] = 0`; with `starProjection_ker_bracket_bracket`, `π_𝔷`
commutes with every `ad X` (both composites vanish). -/
theorem bracket_starProjection_ker_bracket_right (S : YMHSetting n 𝔤 V) (X Y : 𝔤) :
    S.bracket X ((LinearMap.ker S.bracket).starProjection Y) = 0 := by
  rw [S.bracket_swap ((LinearMap.ker S.bracket).starProjection Y) X,
    bracket_starProjection_ker_bracket_left, neg_zero]

/-- Internal (L13046, `|ad F_B^{12}|_op ∼_𝔤 |F_{B_ss}|`). There are `0 < c ≤ C` depending only
on `𝔤` with `c |X − π_𝔷 X| ≤ |ad X|_op ≤ C |X − π_𝔷 X|`: `ad` vanishes on `𝔷` and is injective on
`𝔷^⊥` (finite dimension). -/
theorem exists_norm_bracket_equiv_norm_sub_starProjection (S : YMHSetting n 𝔤 V) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ X : 𝔤,
      c * ‖X - (LinearMap.ker S.bracket).starProjection X‖ ≤
          ‖LinearMap.toContinuousLinearMap (S.bracket X)‖ ∧
        ‖LinearMap.toContinuousLinearMap (S.bracket X)‖ ≤
          C * ‖X - (LinearMap.ker S.bracket).starProjection X‖ := by
  let centre := LinearMap.ker S.bracket
  let ad := S.bracket.toContinuousBilinearMap
  let restricted := ad.toLinearMap.domRestrict centreᗮ
  have hinj : Function.Injective restricted := by
    apply (injective_iff_map_eq_zero restricted).mpr
    intro v hv
    have hcentral : (v : 𝔤) ∈ centre := by
      apply LinearMap.mem_ker.mpr
      ext Y
      exact DFunLike.congr_fun hv Y
    apply Subtype.ext
    exact Submodule.disjoint_def.mp centre.orthogonal_disjoint v hcentral v.property
  let equiv := (LinearEquiv.ofInjective restricted hinj).toContinuousLinearEquiv
  let inverse := equiv.symm.toContinuousLinearMap
  let K : ℝ := ‖inverse‖ + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos (norm_nonneg inverse) zero_lt_one
  refine ⟨K⁻¹, max K⁻¹ ‖ad‖, inv_pos.mpr hK, le_max_left _ _, ?_⟩
  intro X
  let v : centreᗮ := ⟨X - centre.starProjection X, centre.sub_starProjection_mem_orthogonal X⟩
  have had : ad (v : 𝔤) = ad X := by
    change ad (X - centre.starProjection X) = ad X
    rw [map_sub]
    ext Y
    change S.bracket X Y - S.bracket (centre.starProjection X) Y = S.bracket X Y
    rw [bracket_starProjection_ker_bracket_left, sub_zero]
  have hlower : ‖v‖ ≤ K * ‖ad X‖ := calc
    ‖v‖ = ‖inverse (equiv v)‖ := by
      change ‖v‖ = ‖equiv.symm (equiv v)‖
      rw [equiv.symm_apply_apply]
    _ ≤ ‖inverse‖ * ‖equiv v‖ := inverse.le_opNorm _
    _ ≤ K * ‖ad X‖ := by
      change ‖inverse‖ * ‖ad (v : 𝔤)‖ ≤ K * ‖ad X‖
      rw [had]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  change K⁻¹ * ‖v‖ ≤ ‖ad X‖ ∧ ‖ad X‖ ≤ max K⁻¹ ‖ad‖ * ‖v‖
  refine ⟨(inv_mul_le_iff₀ hK).mpr hlower, ?_⟩
  calc
    ‖ad X‖ = ‖ad (v : 𝔤)‖ := by rw [had]
    _ ≤ ‖ad‖ * ‖v‖ := ad.le_opNorm _
    _ ≤ max K⁻¹ ‖ad‖ * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

private theorem nearYM_torusPartial_clm_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : Torus2 → E} (hf : Differentiable ℝ (f ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    L (torusPartial j f x) = torusPartial j (fun y => L (f y)) x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have h := L.hasFDerivAt.comp y (hf y).hasFDerivAt
  change HasFDerivAt ((fun z => L (f z)) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj (hf y) j, torusPartial_torusProj h.differentiableAt j, h.fderiv]
  rfl

/-- Internal (L13051, `∇_B F_B = ∇_{B_𝔷} F_{B_𝔷} + ∇_{B_ss} F_{B_ss}`). The central projection
commutes with `∇_{A,j}` on differentiable 𝔤-valued maps: `π_𝔷 ∂_j φ = ∂_j(π_𝔷 φ)` and both
bracket terms vanish. Differentiability is needed (otherwise `torusPartial` takes the junk value
`0` on one side only). -/
theorem starProjection_ker_bracket_covD (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    {φ : Torus2 → 𝔤} (hφ : Differentiable ℝ (φ ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    (LinearMap.ker S.bracket).starProjection (covD S.bracket A j φ x) =
      covD S.bracket A j (fun y => (LinearMap.ker S.bracket).starProjection (φ y)) x := by
  simp only [covD, map_add, starProjection_ker_bracket_bracket,
    bracket_starProjection_ker_bracket_right, add_zero]
  exact nearYM_torusPartial_clm_comp _ hφ j x

/-- Internal (L13045, `F_B = F_{B_𝔷} + F_{B_ss}`, central part). The central projection of the
curvature is the curvature of the centrally projected connection, `π_𝔷 F_A = F_{π_𝔷 A}` (the
bracket term of `F_A` is killed by `π_𝔷`, that of `F_{π_𝔷 A}` vanishes). -/
theorem starProjection_ker_bracket_curvature (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} (hA : ∀ j, Differentiable ℝ (fun y => A (torusProj y) j))
    (x : Torus2) (i j : Fin 2) :
    (LinearMap.ker S.bracket).starProjection (curvature S A x i j) =
      curvature S
        (fun y => WithLp.toLp 2 fun k => (LinearMap.ker S.bracket).starProjection (A y k))
        x i j := by
  simp only [curvature, map_add, map_sub, starProjection_ker_bracket_bracket,
    bracket_starProjection_ker_bracket_left, add_zero]
  rw [nearYM_torusPartial_clm_comp _ (f := fun y => A y j) (hA j) i x,
    nearYM_torusPartial_clm_comp _ (f := fun y => A y i) (hA i) j x]

/-! ## Mode calculus of `pr:decay_mechanism_expectation` (L12698–12804), corrected signs
→ Stochastic/NearYMDecay.lean

Q5b: under the outer `−½` the `+λ` modes are negative, the `−λ` modes positive and the kernel
modes zero (the source's signs at L12765, L12767, L12792 are typos; conclusion unchanged).
The Mehler kernel lives on `ℝ²` (`Fin 2 → ℝ`, `planeSq` the Euclidean square); the cutoff
`ptcutoff` and the Mehler operator `S^F` (#108) are not used. -/

open MeasureTheory

/-- Internal (L12698–12700). For `X ∈ 𝔤` and a `𝔤`-valued one-form value `C`,
`⟨X, [C₁, C₂]⟩ = −½ ⟨C, Rot(ad X) C⟩_{𝔤²}`; with `curvAct_eq_rotBlock` (`F_B = Rot(ad F_B^{12})`)
this is `⟨F_B^{12}, [C₁, C₂]⟩ = −½⟨C, F_B C⟩`. Two applications of ad-invariance
(`YMHSetting.inner_bracket_left`) and `bracket_swap`. -/
theorem inner_bracket_eq_neg_half_inner_rotBlock (S : YMHSetting n 𝔤 V) (X : 𝔤)
    (C : OneFormVal 𝔤) :
    inner ℝ X (S.bracket (C 0) (C 1)) = -(1 / 2) * inner ℝ C (rotBlock (S.bracket X) C) := by
  have h₀ := S.inner_bracket_left (C 1) X (C 0)
  rw [S.bracket_swap X (C 1), S.bracket_swap (C 0) (C 1), inner_neg_left,
    inner_neg_right, neg_neg, real_inner_comm (C 0)] at h₀
  have h₁ := S.inner_bracket_left (C 0) X (C 1)
  rw [S.bracket_swap X (C 0), inner_neg_left, real_inner_comm (C 1)] at h₁
  simp only [PiLp.inner_apply, Fin.sum_univ_two, rotBlock_apply_zero, rotBlock_apply_one,
    inner_neg_right]
  linarith

/-- Internal (L12765, L12792, Case 3 at L12802; corrected signs, Q5b). Let `T u = −λ v`,
`T v = λ u` with `‖u‖ = ‖v‖ = 1`, and `c ∈ ℝ` (in the source `c = χ e^{±2λ(T−s)} 𝔪_λ`). For the
normalised `+λ` eigenvectors `w = (u, v)/√2, (v, −u)/√2` of `Rot(T)` (`rotBlock_pair_pos`),
`−½⟨c w, Rot(T)(c w)⟩ = −½ λ c²`; for the `−λ` eigenvectors `(v, u)/√2, (u, −v)/√2`
(`rotBlock_pair_neg`) it is `+½ λ c²`; for `w` in the kernel of `Rot(T)` it is `0`. -/
theorem neg_half_inner_rotBlock_modes {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →ₗ[ℝ] E} {lam : ℝ} {u v : E} (hu : T u = -(lam • v))
    (hv : T v = lam • u) (hnu : ‖u‖ = 1) (hnv : ‖v‖ = 1) (c : ℝ) :
    let f : OneFormVal E → ℝ := fun w => -(1 / 2) * inner ℝ (c • w) (rotBlock T (c • w))
    f ((Real.sqrt 2)⁻¹ • blockPair u v) = -(1 / 2) * lam * c ^ 2 ∧
      f ((Real.sqrt 2)⁻¹ • blockPair v (-u)) = -(1 / 2) * lam * c ^ 2 ∧
      f ((Real.sqrt 2)⁻¹ • blockPair v u) = (1 / 2) * lam * c ^ 2 ∧
      f ((Real.sqrt 2)⁻¹ • blockPair u (-v)) = (1 / 2) * lam * c ^ 2 ∧
      ∀ w, rotBlock T w = 0 → f w = 0 := by
  intro f
  have hsmul (a : ℝ) (w : OneFormVal E) : rotBlock T (a • w) = a • rotBlock T w := by
    refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp [PiLp.smul_apply]
  have heval (d : ℝ) (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
      (he : rotBlock T (blockPair a b) = d • blockPair a b) :
      f ((Real.sqrt 2)⁻¹ • blockPair a b) = -(1 / 2) * d * c ^ 2 := by
    have hnorm : inner ℝ (blockPair a b) (blockPair a b) = 2 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, blockPair_apply_zero, blockPair_apply_one]
      norm_num [real_inner_self_eq_norm_sq, ha, hb]
    have hsqrt : (Real.sqrt (2 : ℝ))⁻¹ ^ 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    dsimp only [f]
    rw [hsmul, hsmul, he]
    simp only [real_inner_smul_left, real_inner_smul_right, hnorm]
    calc
      _ = -(1 / 2) * d * c ^ 2 * ((Real.sqrt 2)⁻¹ ^ 2 * 2) := by ring
      _ = _ := by rw [hsqrt]; ring
  obtain ⟨hp₁, hp₂⟩ := rotBlock_pair_pos hu hv
  obtain ⟨hn₁, hn₂⟩ := rotBlock_pair_neg hu hv
  refine ⟨heval lam u v hnu hnv hp₁, heval lam v (-u) hnv (by simpa) hp₂, ?_, ?_, ?_⟩
  · rw [heval (-lam) v u hnv hnu hn₁]
    ring
  · rw [heval (-lam) u (-v) hnu (by simpa) hn₂]
    ring
  · intro w hw
    simp [f, hsmul, hw]

private theorem nearYM_mehlerKernel_sq_eq (lam τ : ℝ) (x : Fin 2 → ℝ) :
    mehlerKernel lam τ x ^ 2 =
      mehlerAmp lam τ ^ 2 * Real.exp (-(2 * mehlerRate lam τ * planeSq x)) := by
  rw [mehlerKernel, mul_pow, sq (Real.exp _), ← Real.exp_add]
  congr 2
  ring

private theorem nearYM_planeGaussian_integrable_and_integral {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Fin 2 → ℝ => Real.exp (-(b * planeSq x))) ∧
      (∫ x : Fin 2 → ℝ, Real.exp (-(b * planeSq x))) = Real.pi / b := by
  let g : ℝ → ℝ := fun x => Real.exp (-b * x ^ 2)
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  have hg : Integrable g := integrable_exp_neg_mul_sq hb
  have hsplit (x : Fin 2 → ℝ) : Real.exp (-(b * planeSq x)) = g (e x).1 * g (e x).2 := by
    change Real.exp (-(b * planeSq x)) = Real.exp (-b * x 0 ^ 2) * Real.exp (-b * x 1 ^ 2)
    rw [← Real.exp_add, planeSq]
    congr 1
    ring
  simp_rw [hsplit]
  refine ⟨(he.integrable_comp_emb e.measurableEmbedding).2 (hg.mul_prod hg), ?_⟩
  calc
    _ = ∫ p : ℝ × ℝ, g p.1 * g p.2 := he.integral_comp' _
    _ = (∫ x : ℝ, g x) * (∫ x : ℝ, g x) := integral_prod_mul g g
    _ = Real.pi / b := by
      dsimp only [g]
      rw [integral_gaussian, ← sq, Real.sq_sqrt (by positivity)]

/-- Internal (L12777–12778, integrating out `x`). For `λ ≠ 0`, `τ > 0`,
`∫_{ℝ²} 𝔪_λ(τ, x)² dx = (λ/(4π sinh λτ))² · 2π tanh(λτ)/λ = λ/(4π sinh 2λτ)`: the Gaussian
integral `∫ e^{−2b|x|²} = π/(2b)` with `b = λ/(4 tanh λτ)` (`integral_gaussian` twice on
`Fin 2 → ℝ`), and `sinh x cosh x = ½ sinh 2x`. -/
theorem integral_mehlerKernel_sq {lam τ : ℝ} (hlam : lam ≠ 0) (hτ : 0 < τ) :
    (∫ x : Fin 2 → ℝ, mehlerKernel lam τ x ^ 2) =
      lam / (4 * Real.pi * Real.sinh (2 * lam * τ)) := by
  have hs := Real.sinh_ne_zero.mpr (mul_ne_zero hlam hτ.ne')
  have hc := Real.cosh_pos (lam * τ)
  have hr : 0 < 2 * mehlerRate lam τ := by
    rw [mehlerRate_of_ne hlam]
    rcases lt_or_gt_of_ne hlam with hl | hl
    · have hsin := Real.sinh_neg_iff.mpr (mul_neg_of_neg_of_pos hl hτ)
      exact mul_pos zero_lt_two (div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hl hc)
        (mul_neg_of_pos_of_neg (by norm_num) hsin))
    · have hsin := Real.sinh_pos_iff.mpr (mul_pos hl hτ)
      positivity
  simp_rw [nearYM_mehlerKernel_sq_eq]
  rw [integral_const_mul, (nearYM_planeGaussian_integrable_and_integral hr).2,
    mehlerAmp_of_ne hlam, mehlerRate_of_ne hlam, mul_assoc 2 lam τ, Real.sinh_two_mul]
  field_simp [Real.pi_ne_zero, hs, hc.ne', hlam]

/-- Internal (L12777–12780, Case 1, corrected sign). For `λ > 0`, `τ > 0`,
`−½ λ e^{4λτ} ∫ 𝔪_λ(τ, x)² dx ≤ −(4π)⁻¹ λ² e^{2λτ}`: by `integral_mehlerKernel_sq` the left side
is `−λ² e^{4λτ}/(8π sinh 2λτ)`, and `2 sinh 2λτ = e^{2λτ} − e^{−2λτ} ≤ e^{2λτ}`. -/
theorem neg_half_mul_exp_integral_mehlerKernel_sq_le {lam τ : ℝ} (hlam : 0 < lam)
    (hτ : 0 < τ) :
    -(1 / 2) * (lam * Real.exp (4 * lam * τ) * ∫ x : Fin 2 → ℝ, mehlerKernel lam τ x ^ 2) ≤
      -(1 / (4 * Real.pi)) * lam ^ 2 * Real.exp (2 * lam * τ) := by
  rw [integral_mehlerKernel_sq hlam.ne' hτ]
  set z := 2 * lam * τ
  have hz : 0 < z := by dsimp [z]; positivity
  have hs := Real.sinh_pos_iff.mpr hz
  have hexp : 1 ≤ Real.exp z / (2 * Real.sinh z) := by
    apply (le_div_iff₀ (mul_pos zero_lt_two hs)).mpr
    rw [one_mul, Real.sinh_eq]
    linarith [Real.exp_pos (-z)]
  rw [show 4 * lam * τ = z + z by dsimp [z]; ring, Real.exp_add]
  calc
    _ = (-(1 / (4 * Real.pi)) * lam ^ 2 * Real.exp z) *
        (Real.exp z / (2 * Real.sinh z)) := by
      field_simp [Real.pi_ne_zero, hs.ne']
    _ ≤ _ := mul_le_of_one_le_right (by
      rw [neg_mul, neg_mul]
      exact neg_nonpos.mpr (by positivity)) hexp

/-- Internal (L12761–12764, the step "`tanh x ≲ x ≲ sinh x`"). For all `λ` and `τ > 0`,
`𝔪_λ(τ, x)² ≤ (4πτ)⁻² e^{−|x|²/(2τ)}`: `λ/sinh(λτ) ≤ 1/τ` (`sinh y ≥ y` for `y ≥ 0`, both sides
even in `λ`) and `λ/tanh(λτ) ≥ 1/τ` (`tanh y ≤ y`); equality for `λ = 0`. -/
theorem mehlerKernel_sq_le_gaussian (lam : ℝ) {τ : ℝ} (hτ : 0 < τ) (x : Fin 2 → ℝ) :
    mehlerKernel lam τ x ^ 2 ≤
      (1 / (4 * Real.pi * τ)) ^ 2 * Real.exp (-(planeSq x / (2 * τ))) := by
  have hpos (mu : ℝ) (hmu : 0 < mu) : mehlerKernel mu τ x ^ 2 ≤
      (1 / (4 * Real.pi * τ)) ^ 2 * Real.exp (-(planeSq x / (2 * τ))) := by
    have hz : 0 < mu * τ := mul_pos hmu hτ
    have hs := Real.sinh_pos_iff.mpr hz
    have hamp : mehlerAmp mu τ ≤ 1 / (4 * Real.pi * τ) := by
      rw [mehlerAmp_of_ne hmu.ne']
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      simpa only [one_mul, mul_comm mu, mul_assoc] using
        (mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.mpr hz.le)
          (show 0 ≤ 4 * Real.pi by positivity))
    have hderiv (y : ℝ) : HasDerivAt (fun y => y * Real.cosh y - Real.sinh y)
        (y * Real.sinh y) y := by
      simpa using (((hasDerivAt_id' (x := y)).fun_mul (Real.hasDerivAt_cosh y)).fun_sub
        (Real.hasDerivAt_sinh y))
    have hmono : MonotoneOn (fun y => y * Real.cosh y - Real.sinh y) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _) (by fun_prop)
        (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt) ?_
      intro y hy
      have hy' : 0 ≤ y := interior_subset hy
      rw [(hderiv y).deriv]
      exact mul_nonneg hy' (Real.sinh_nonneg_iff.mpr hy')
    have hsc : Real.sinh (mu * τ) ≤ mu * τ * Real.cosh (mu * τ) := by
      simpa using hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz.le) hz.le
    have hrate : 1 / (4 * τ) ≤ mehlerRate mu τ := by
      rw [mehlerRate_of_ne hmu.ne']
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      calc
        1 * (4 * Real.sinh (mu * τ)) ≤ 4 * (mu * τ * Real.cosh (mu * τ)) := by linarith
        _ = _ := by ring
    rw [nearYM_mehlerKernel_sq_eq]
    apply mul_le_mul
    · exact pow_le_pow_left₀ (by rw [mehlerAmp_of_ne hmu.ne']; positivity) hamp 2
    · apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right hrate
        (show 0 ≤ 2 * planeSq x by unfold planeSq; positivity)
      calc
        -(2 * mehlerRate mu τ * planeSq x) ≤ -(1 / (4 * τ) * (2 * planeSq x)) := by linarith
        _ = _ := by ring
    · positivity
    · positivity
  rcases lt_trichotomy lam 0 with hl | rfl | hl
  · have hneg : mehlerKernel (-lam) τ x = mehlerKernel lam τ x := by
      simp only [mehlerKernel, mehlerAmp_of_ne (ne_of_lt hl),
        mehlerAmp_of_ne (neg_ne_zero.mpr (ne_of_lt hl)), mehlerRate_of_ne (ne_of_lt hl),
        mehlerRate_of_ne (neg_ne_zero.mpr (ne_of_lt hl)), neg_mul, Real.sinh_neg, Real.cosh_neg,
        mul_neg, neg_div_neg_eq]
    rw [← hneg]
    exact hpos (-lam) (neg_pos.mpr hl)
  · rw [nearYM_mehlerKernel_sq_eq, mehlerAmp_zero, mehlerRate_zero]
    apply le_of_eq
    congr 3
    ring
  · exact hpos lam hl

private theorem nearYM_inv_time_le_exp {A k τ : ℝ} (hA : 0 < A) (hk : 0 < k)
    (hτ : 0 < τ) (hsmall : τ ≤ k ^ 2 / (2 * A)) :
    A / τ ≤ Real.exp (k / τ) := by
  have h := (le_div_iff₀ (mul_pos zero_lt_two hA)).mp hsmall
  have hpoly : (k / τ) ^ 2 / 2 ≤ Real.exp (k / τ) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (k / τ) (div_nonneg hk.le hτ.le) 2
  apply le_trans _ hpoly
  field_simp [hτ.ne']
  linarith

/-- Internal (L12759–12764, the cutoff replacement in Case 1). For every cutoff radius
`r₀ > 0` there are `c > 0` and `T₀ > 0` such that `𝔪_λ(τ, x)² ≤ e^{−c/T}` whenever
`0 < τ ≤ T ≤ T₀` and `|x| ≥ r₀` (the region where `1 − χ(x)² ≠ 0`), for every `λ`. By
`mehlerKernel_sq_le_gaussian` with `c = r₀²/4`: `(4πτ)⁻² e^{−r₀²/(2τ)} ≤ e^{−r₀²/(4T)}` once
`(4πτ)⁻² ≤ e^{r₀²/(4τ)}`, which holds for `τ ≤ T₀(r₀)`. -/
theorem exists_mehlerKernel_sq_le_exp_neg_div {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ c T₀ : ℝ, 0 < c ∧ 0 < T₀ ∧ ∀ (lam : ℝ) {τ T : ℝ} (x : Fin 2 → ℝ), 0 < τ → τ ≤ T →
      T ≤ T₀ → r₀ ^ 2 ≤ planeSq x → mehlerKernel lam τ x ^ 2 ≤ Real.exp (-(c / T)) := by
  let k : ℝ := r₀ ^ 2 / 8
  let A : ℝ := 1 / (4 * Real.pi)
  have hk : 0 < k := by dsimp [k]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨r₀ ^ 2 / 4, k ^ 2 / (2 * A), by positivity, by positivity, ?_⟩
  intro lam τ T x hτ hτT hT hx
  have hpref := nearYM_inv_time_le_exp hA hk hτ (hτT.trans hT)
  have htime : (r₀ ^ 2 / 4) / T ≤ (r₀ ^ 2 / 4) / τ :=
    div_le_div_of_nonneg_left (by positivity) hτ hτT
  calc
    _ ≤ (1 / (4 * Real.pi * τ)) ^ 2 * Real.exp (-(planeSq x / (2 * τ))) :=
      mehlerKernel_sq_le_gaussian lam hτ x
    _ ≤ Real.exp (k / τ) ^ 2 * Real.exp (-(r₀ ^ 2 / (2 * τ))) := by
      rw [← div_div]
      change (A / τ) ^ 2 * _ ≤ _
      gcongr
    _ = Real.exp (-((r₀ ^ 2 / 4) / τ)) := by
      rw [sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [k]
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg htime)

/-- Internal (L12759–12766, the integrated cutoff error in Case 1). For every `r₀ > 0` there
are `c > 0` and `T₀ > 0` such that `∫_{|x| ≥ r₀} 𝔪_λ(τ, x)² dx ≤ e^{−c/T}` whenever
`0 < τ ≤ T ≤ T₀`, for every `λ`. By `mehlerKernel_sq_le_gaussian` the tail is at most
`(4πτ)⁻² ∫_{|x| ≥ r₀} e^{−|x|²/(2τ)} dx = (8πτ)⁻¹ e^{−r₀²/(2τ)}` (polar coordinates, or the
bound `e^{−|x|²/(2τ)} ≤ e^{−r₀²/(4τ)} e^{−|x|²/(4τ)}` on the region and the full Gaussian
integral). With `c = r₀²/4`: `e^{−r₀²/(2τ)} ≤ e^{−r₀²/(4τ)} e^{−c/T}` (`τ ≤ T`) and
`(8πτ)⁻¹ e^{−r₀²/(4τ)} ≤ 1` for `τ ≤ T₀(r₀)`. -/
theorem exists_setIntegral_mehlerKernel_sq_le_exp_neg_div {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ c T₀ : ℝ, 0 < c ∧ 0 < T₀ ∧ ∀ (lam : ℝ) {τ T : ℝ}, 0 < τ → τ ≤ T → T ≤ T₀ →
      (∫ x in {x : Fin 2 → ℝ | r₀ ^ 2 ≤ planeSq x}, mehlerKernel lam τ x ^ 2) ≤
        Real.exp (-(c / T)) := by
  let k : ℝ := r₀ ^ 2 / 8
  let A : ℝ := 1 / (2 * Real.pi)
  have hk : 0 < k := by dsimp [k]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨r₀ ^ 2 / 4, k ^ 2 / (2 * A), by positivity, by positivity, ?_⟩
  intro lam τ T hτ hτT hT
  let s := {x : Fin 2 → ℝ | r₀ ^ 2 ≤ planeSq x}
  let b : ℝ := 1 / (8 * τ)
  let D : ℝ := (1 / (4 * Real.pi * τ)) ^ 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hsq : Continuous planeSq := by unfold planeSq; fun_prop
  have hs : MeasurableSet s := measurableSet_le measurable_const hsq.measurable
  have hG := nearYM_planeGaussian_integrable_and_integral hb
  have hf : Integrable (fun x : Fin 2 → ℝ => mehlerKernel lam τ x ^ 2) := by
    have hdom := (nearYM_planeGaussian_integrable_and_integral
      (show 0 < 1 / (2 * τ) by positivity)).1.const_mul D
    apply hdom.mono' _ (ae_of_all _ fun x => ?_)
    · simp only [nearYM_mehlerKernel_sq_eq]
      exact ((Real.continuous_exp.comp ((continuous_const.mul hsq).neg)).const_mul
        (mehlerAmp lam τ ^ 2)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      change _ ≤ D * Real.exp (-(1 / (2 * τ) * planeSq x))
      rw [show 1 / (2 * τ) * planeSq x = planeSq x / (2 * τ) by ring]
      exact mehlerKernel_sq_le_gaussian lam hτ x
  -- Keep one quarter of the Gaussian exponent for the full-plane integral.
  have htail (x : Fin 2 → ℝ) (hx : x ∈ s) :
      mehlerKernel lam τ x ^ 2 ≤
        (D * Real.exp (-(3 * k / τ))) * Real.exp (-(b * planeSq x)) := by
    apply (mehlerKernel_sq_le_gaussian lam hτ x).trans
    rw [mul_assoc D, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    have hx' : 0 ≤ (planeSq x - r₀ ^ 2) * (3 * b) :=
      mul_nonneg (sub_nonneg.mpr hx) (by positivity)
    have h₁ : planeSq x / (2 * τ) = 4 * b * planeSq x := by dsimp [b]; ring
    have h₂ : 3 * k / τ = 3 * b * r₀ ^ 2 := by dsimp [b, k]; ring
    rw [h₁, h₂]
    nlinarith only [hx']
  have htime : (r₀ ^ 2 / 4) / T ≤ (r₀ ^ 2 / 4) / τ :=
    div_le_div_of_nonneg_left (by positivity) hτ hτT
  calc
    _ ≤ ∫ x in s, (D * Real.exp (-(3 * k / τ))) * Real.exp (-(b * planeSq x)) :=
      setIntegral_mono_on hf.integrableOn (hG.1.const_mul _).integrableOn hs htail
    _ ≤ ∫ x : Fin 2 → ℝ, (D * Real.exp (-(3 * k / τ))) * Real.exp (-(b * planeSq x)) :=
      setIntegral_le_integral (hG.1.const_mul _) (ae_of_all _ fun _ => by dsimp [D]; positivity)
    _ = (A / τ) * Real.exp (-(3 * k / τ)) := by
      rw [integral_const_mul, hG.2]
      dsimp [A, D, b]
      field_simp [Real.pi_ne_zero, hτ.ne']
      ring
    _ ≤ Real.exp (k / τ) * Real.exp (-(3 * k / τ)) :=
      mul_le_mul_of_nonneg_right (nearYM_inv_time_le_exp hA hk hτ (hτT.trans hT))
        (Real.exp_pos _).le
    _ = Real.exp (-((r₀ ^ 2 / 4) / τ)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [k]
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg htime)

/-- Internal (L12794–12797, Case 2, corrected sign: the contribution is positive). For
`λ > 0`, `τ > 0`, `½ λ e^{−4λτ} ∫ 𝔪_λ(τ, x)² dx ≤ (8π)⁻¹ (λ² + λ/τ)`: the left side is
`λ² e^{−4λτ}/(8π sinh 2λτ) ≤ λ²/(8π sinh 2λτ)` and `1/sinh y ≤ 1 + 1/y` for `y > 0`. -/
theorem half_mul_exp_neg_integral_mehlerKernel_sq_le {lam τ : ℝ} (hlam : 0 < lam)
    (hτ : 0 < τ) :
    (1 / 2) * (lam * Real.exp (-(4 * lam * τ)) * ∫ x : Fin 2 → ℝ, mehlerKernel lam τ x ^ 2) ≤
      (1 / (8 * Real.pi)) * (lam ^ 2 + lam / τ) := by
  rw [integral_mehlerKernel_sq hlam.ne' hτ]
  have hz : 0 < 2 * lam * τ := by positivity
  have hs := Real.sinh_pos_iff.mpr hz
  have he : Real.exp (-(4 * lam * τ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  calc
    _ ≤ (1 / 2) * (lam * 1 * (lam / (4 * Real.pi * Real.sinh (2 * lam * τ)))) := by
      gcongr
    _ = (1 / (8 * Real.pi)) * (lam ^ 2 / Real.sinh (2 * lam * τ)) := by
      field_simp [Real.pi_ne_zero, hs.ne']
      ring
    _ ≤ (1 / (8 * Real.pi)) * (lam / τ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (div_le_iff₀ hs).mpr ?_
      calc
        lam ^ 2 = (lam / τ) * (lam * τ) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by linarith [Real.self_le_sinh_iff.mpr hz.le, mul_pos hlam hτ]) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

/-- Internal (L12797–12800, the time integral in Case 2 with `e:lambda_i_F_relation`). For
`T > 0`, `0 ≤ σ ≤ T/2`, `0 ≤ c`, `1 ≤ ℓ` (in the source `ℓ = log|log T|`) and
`0 ≤ L ≤ c ℓ / T` (the bound on `max λ_i`),
`∫_0^σ (L² + L/(T − s)) ds = σL² + L log(T/(T − σ)) ≤ (c² + c) ℓ²/T`
(`log(T/(T − σ)) ≤ log 2 ≤ 1 ≤ ℓ`). The integrand bounds the Case 2 mode pointwise, since
`λ ↦ λ² + λ/τ` is monotone on `λ ≥ 0`. -/
theorem intervalIntegral_sq_add_div_sub_le {T σ c ℓ L : ℝ} (hT : 0 < T) (hσ : 0 ≤ σ)
    (hσT : σ ≤ T / 2) (hc : 0 ≤ c) (hℓ : 1 ≤ ℓ) (hL : 0 ≤ L) (hLc : L ≤ c * ℓ / T) :
    (∫ s in (0 : ℝ)..σ, (L ^ 2 + L / (T - s))) ≤ (c ^ 2 + c) * ℓ ^ 2 / T := by
  have hgap : 0 < T - σ := by linarith
  have hi : IntervalIntegrable (fun s : ℝ => L / (T - s)) volume 0 σ := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hσ]
    exact continuousOn_const.div (by fun_prop) fun s hs =>
      (hgap.trans_le (sub_le_sub_left hs.2 T)).ne'
  have hlog : Real.log (T / (T - σ)) ≤ ℓ := by
    have hratio : T / (T - σ) ≤ 2 := (div_le_iff₀ hgap).mpr (by linarith)
    linarith [Real.log_le_sub_one_of_pos (div_pos hT hgap)]
  have hlinear : L * Real.log (T / (T - σ)) ≤ (c * ℓ / T) * ℓ := by
    exact (mul_le_mul_of_nonneg_left hlog hL).trans
      (mul_le_mul_of_nonneg_right hLc (zero_le_one.trans hℓ))
  have hquad : σ * L ^ 2 ≤ T * (c * ℓ / T) ^ 2 := by
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ hL hLc 2) (sq_nonneg _) hT.le
  rw [intervalIntegral.integral_add intervalIntegrable_const hi, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul, div_eq_mul_inv L]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left,
    sub_zero, integral_inv_of_pos hgap hT]
  calc
    _ ≤ T * (c * ℓ / T) ^ 2 + (c * ℓ / T) * ℓ := add_le_add hquad hlinear
    _ = _ := by field_simp

end YangMillsGlobal

end
