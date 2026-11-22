module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.TorusProj

import Mathlib.Analysis.Calculus.FDeriv.Comp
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

end YangMillsGlobal

end
