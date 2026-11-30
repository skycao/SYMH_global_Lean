/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.SYMHEps.ZeroTimeShift

public import YangMillsGlobal.SYMHEps.AdjointCoefficientRegularity
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.SYMHEps.IsSYMHEpsSol
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import YangMillsGlobal.Heat.RoughCoefficientBounds

/-!
# Growth of the coefficients of the coupled SYMH-ε difference

Finite-dimensional operator-norm bounds for the coefficients of the coupled regularized SYMH
difference (`Yang-Mills_Global.tex` L1705–1720, `main:eq-SYMH-eps`), and the time weights that
`IsSYMHEpsSol` and `IsInitialClassFlow` give the fields entering them. Internal helpers for the
zero-time uniqueness argument; nothing here is a source-facing statement.
-/

public section

open Set MeasureTheory
open scoped TensorProduct

namespace YangMillsGlobal

/-! ### Scalar helpers -/

section ScalarHelpers

theorem symhNorm_add_le_of_le {E : Type*} [SeminormedAddCommGroup E] {u v : E} {r₁ r₂ : ℝ}
    (h₁ : ‖u‖ ≤ r₁) (h₂ : ‖v‖ ≤ r₂) : ‖u + v‖ ≤ r₁ + r₂ :=
  (norm_add_le u v).trans (add_le_add h₁ h₂)

theorem symhNorm_sub_le_of_le {E : Type*} [SeminormedAddCommGroup E] {u v : E} {r₁ r₂ : ℝ}
    (h₁ : ‖u‖ ≤ r₁) (h₂ : ‖v‖ ≤ r₂) : ‖u - v‖ ≤ r₁ + r₂ :=
  (norm_sub_le u v).trans (add_le_add h₁ h₂)

theorem symhNorm_two_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (y : E) :
    ‖(2 : ℝ) • y‖ ≤ 2 * ‖y‖ := by
  rw [two_smul]
  linarith [norm_add_le y y]

/-- `c x y ≤ L (X Y)` for `0 ≤ c ≤ L`, `0 ≤ x ≤ X`, `0 ≤ y ≤ Y`. -/
theorem symhConst_mul_prod2_le {c x y L X Y : ℝ} (hc : 0 ≤ c) (hcL : c ≤ L) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hxX : x ≤ X) (hyY : y ≤ Y) : c * x * y ≤ L * (X * Y) := by
  rw [mul_assoc]
  exact mul_le_mul hcL (mul_le_mul hxX hyY hy (hx.trans hxX)) (mul_nonneg hx hy) (hc.trans hcL)

/-- `c₁ c₂ x y z ≤ L² (X Y Z)` for `0 ≤ cᵢ ≤ L` and `0 ≤ x ≤ X`, `0 ≤ y ≤ Y`, `0 ≤ z ≤ Z`. -/
theorem symhConst_mul_prod3_le {c₁ c₂ x y z L X Y Z : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc₁L : c₁ ≤ L) (hc₂L : c₂ ≤ L) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxX : x ≤ X) (hyY : y ≤ Y) (hzZ : z ≤ Z) :
    c₁ * c₂ * x * y * z ≤ L * L * (X * Y * Z) := by
  have hL : 0 ≤ L := hc₁.trans hc₁L
  have h₁ : c₁ * c₂ ≤ L * L := mul_le_mul hc₁L hc₂L hc₂ hL
  have h₂ : x * y * z ≤ X * Y * Z :=
    mul_le_mul (mul_le_mul hxX hyY hy (hx.trans hxX)) hzZ hz
      (mul_nonneg (hx.trans hxX) (hy.trans hyY))
  calc c₁ * c₂ * x * y * z = (c₁ * c₂) * (x * y * z) := by ring
    _ ≤ L * L * (X * Y * Z) :=
      mul_le_mul h₁ h₂ (mul_nonneg (mul_nonneg hx hy) hz) (mul_nonneg hL hL)

end ScalarHelpers

/-! ### Bilinear maps on finite-dimensional spaces -/

section GenericBilinear

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

omit [FiniteDimensional ℝ G] in
/-- A real bilinear map on finite-dimensional normed spaces is bounded by the norm of the
associated continuous bilinear map. -/
theorem norm_bilinear_apply_le [FiniteDimensional ℝ G] (f : E →ₗ[ℝ] F →ₗ[ℝ] G) (x : E) (y : F) :
    ‖f x y‖ ≤ ‖f.toContinuousBilinearMap‖ * ‖x‖ * ‖y‖ := by
  simpa only [LinearMap.toContinuousBilinearMap_apply] using
    f.toContinuousBilinearMap.le_opNorm₂ x y

end GenericBilinear

/-! ### Norms on the Hilbert pair space `𝔤² × V` -/

section PairNorm

variable {𝔤 V : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem norm_oneFormVal_le (f : OneFormVal 𝔤) : ‖f‖ ≤ ‖f 0‖ + ‖f 1‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_two]
  rw [add_sq]
  have h := mul_nonneg (mul_nonneg zero_le_two (norm_nonneg (f 0))) (norm_nonneg (f 1))
  linarith

omit [InnerProductSpace ℝ 𝔤] in
theorem norm_pi_single_apply_le [InnerProductSpace ℝ 𝔤] (j k : Fin 2) (c : 𝔤) :
    ‖Pi.single (M := fun _ : Fin 2 => 𝔤) j c k‖ ≤ ‖c‖ := by
  by_cases h : k = j
  · subst h
    simp
  · simp [h]

omit [InnerProductSpace ℝ V] in
theorem norm_symhPair_sq [InnerProductSpace ℝ V] (a : OneFormVal 𝔤) (w : V) :
    ‖(WithLp.toLp 2 (a, w) : WithLp 2 (OneFormVal 𝔤 × V))‖ ^ 2 = ‖a‖ ^ 2 + ‖w‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

theorem norm_le_norm_symhPair_fst (a : OneFormVal 𝔤) (w : V) :
    ‖a‖ ≤ ‖(WithLp.toLp 2 (a, w) : WithLp 2 (OneFormVal 𝔤 × V))‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_symhPair_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem norm_le_norm_symhPair_snd (a : OneFormVal 𝔤) (w : V) :
    ‖w‖ ≤ ‖(WithLp.toLp 2 (a, w) : WithLp 2 (OneFormVal 𝔤 × V))‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_symhPair_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem norm_symhPair_le (a : OneFormVal 𝔤) (w : V) :
    ‖(WithLp.toLp 2 (a, w) : WithLp 2 (OneFormVal 𝔤 × V))‖ ≤ ‖a‖ + ‖w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [norm_symhPair_sq, add_sq]
  have h := mul_nonneg (mul_nonneg zero_le_two (norm_nonneg a)) (norm_nonneg w)
  linarith

/-- Operator norm on the pair space from componentwise bounds: if every connection component
and the Higgs component of `T (a, w)` are at most `M (‖a‖ + ‖w‖)`, then `‖T‖ ≤ 6 M`. -/
theorem norm_symhPairCLM_le
    {T : WithLp 2 (OneFormVal 𝔤 × V) →L[ℝ] WithLp 2 (OneFormVal 𝔤 × V)} {M : ℝ} (hM : 0 ≤ M)
    (hfst : ∀ (a : OneFormVal 𝔤) (w : V) (k : Fin 2),
      ‖(WithLp.ofLp (T (WithLp.toLp 2 (a, w)))).1 k‖ ≤ M * (‖a‖ + ‖w‖))
    (hsnd : ∀ (a : OneFormVal 𝔤) (w : V),
      ‖(WithLp.ofLp (T (WithLp.toLp 2 (a, w)))).2‖ ≤ M * (‖a‖ + ‖w‖)) :
    ‖T‖ ≤ 6 * M := by
  refine T.opNorm_le_bound (mul_nonneg (by norm_num) hM) fun e => ?_
  obtain ⟨a, w, rfl⟩ : ∃ (a : OneFormVal 𝔤) (w : V), e = WithLp.toLp 2 (a, w) :=
    ⟨_, _, rfl⟩
  have hy : T (WithLp.toLp 2 (a, w)) =
      WithLp.toLp 2 ((WithLp.ofLp (T (WithLp.toLp 2 (a, w)))).1,
        (WithLp.ofLp (T (WithLp.toLp 2 (a, w)))).2) := rfl
  have h₁ := norm_symhPair_le (WithLp.ofLp (T (WithLp.toLp 2 (a, w)))).1
    (WithLp.ofLp (T (WithLp.toLp 2 (a, w)))).2
  rw [← hy] at h₁
  have h₂ := norm_oneFormVal_le (WithLp.ofLp (T (WithLp.toLp 2 (a, w)))).1
  have ha := mul_le_mul_of_nonneg_left (norm_le_norm_symhPair_fst a w) hM
  have hw := mul_le_mul_of_nonneg_left (norm_le_norm_symhPair_snd a w) hM
  linarith [hfst a w 0, hfst a w 1, hsnd a w]

/-- `‖(‖u‖² + ⟨u+v, ·⟩ v) w‖ ≤ (‖u‖² + ‖u + v‖ ‖v‖) ‖w‖`. -/
theorem norm_cubicDiffCLM_apply_le (u v w : V) :
    ‖cubicDiffCLM u v w‖ ≤ (‖u‖ ^ 2 + ‖u + v‖ * ‖v‖) * ‖w‖ := by
  rw [cubicDiffCLM_apply]
  calc ‖‖u‖ ^ 2 • w + inner ℝ (u + v) w • v‖
      ≤ ‖‖u‖ ^ 2 • w‖ + ‖inner ℝ (u + v) w • v‖ := norm_add_le _ _
    _ ≤ ‖u‖ ^ 2 * ‖w‖ + ‖u + v‖ * ‖w‖ * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg ‖u‖)]
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _))
    _ = _ := by ring

end PairNorm

/-! ### Constants of the setting and the coefficients `P`, `Q` -/

section SymhConstants

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `‖[X, Y]‖ ≤ c_b ‖X‖ ‖Y‖`. -/
noncomputable def symhBracketConst (S : YMHSetting n 𝔤 V) : ℝ :=
  ‖S.bracket.toContinuousBilinearMap‖

/-- `‖ρ_*(X) v‖ ≤ c_ρ ‖X‖ ‖v‖`. -/
noncomputable def symhRhoConst (S : YMHSetting n 𝔤 V) : ℝ :=
  ‖((ContinuousLinearMap.coeLM ℝ).comp S.ρStar).toContinuousBilinearMap‖

/-- `‖𝐁(u ⊗ v)‖ ≤ c_𝐁 ‖u‖ ‖v‖`. -/
noncomputable def symhBilConst (S : YMHSetting n 𝔤 V) : ℝ :=
  ‖((TensorProduct.mk ℝ V V).compr₂ (bil S)).toContinuousBilinearMap‖

/-- `L = 1 + c_b + c_ρ + c_𝐁`. -/
noncomputable def symhConst (S : YMHSetting n 𝔤 V) : ℝ :=
  1 + symhBracketConst S + symhRhoConst S + symhBilConst S

theorem symhBracketConst_nonneg (S : YMHSetting n 𝔤 V) : 0 ≤ symhBracketConst S := by
  unfold symhBracketConst
  exact norm_nonneg S.bracket.toContinuousBilinearMap

theorem symhRhoConst_nonneg (S : YMHSetting n 𝔤 V) : 0 ≤ symhRhoConst S := by
  unfold symhRhoConst
  exact norm_nonneg (((ContinuousLinearMap.coeLM ℝ).comp S.ρStar).toContinuousBilinearMap)

theorem symhBilConst_nonneg (S : YMHSetting n 𝔤 V) : 0 ≤ symhBilConst S := by
  unfold symhBilConst
  exact norm_nonneg (((TensorProduct.mk ℝ V V).compr₂ (bil S)).toContinuousBilinearMap)

theorem one_le_symhConst (S : YMHSetting n 𝔤 V) : 1 ≤ symhConst S := by
  unfold symhConst
  linarith [symhBracketConst_nonneg S, symhRhoConst_nonneg S, symhBilConst_nonneg S]

theorem symhBracketConst_le (S : YMHSetting n 𝔤 V) : symhBracketConst S ≤ symhConst S := by
  unfold symhConst
  linarith [symhRhoConst_nonneg S, symhBilConst_nonneg S]

theorem symhRhoConst_le (S : YMHSetting n 𝔤 V) : symhRhoConst S ≤ symhConst S := by
  unfold symhConst
  linarith [symhBracketConst_nonneg S, symhBilConst_nonneg S]

theorem symhBilConst_le (S : YMHSetting n 𝔤 V) : symhBilConst S ≤ symhConst S := by
  unfold symhConst
  linarith [symhBracketConst_nonneg S, symhRhoConst_nonneg S]

theorem norm_symhBracket_le (S : YMHSetting n 𝔤 V) (X Y : 𝔤) :
    ‖S.bracket X Y‖ ≤ symhBracketConst S * ‖X‖ * ‖Y‖ :=
  norm_bilinear_apply_le S.bracket X Y

theorem norm_symhRhoStar_le (S : YMHSetting n 𝔤 V) (X : 𝔤) (v : V) :
    ‖S.ρStar X v‖ ≤ symhRhoConst S * ‖X‖ * ‖v‖ :=
  norm_bilinear_apply_le ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) X v

theorem norm_symhBil_tmul_le (S : YMHSetting n 𝔤 V) (u v : V) :
    ‖bil S (u ⊗ₜ[ℝ] v)‖ ≤ symhBilConst S * ‖u‖ * ‖v‖ :=
  norm_bilinear_apply_le ((TensorProduct.mk ℝ V V).compr₂ (bil S)) u v

theorem norm_symhBracket_bracket_le (S : YMHSetting n 𝔤 V) (X Y Z : 𝔤) :
    ‖S.bracket X (S.bracket Y Z)‖ ≤
      symhBracketConst S * symhBracketConst S * ‖X‖ * ‖Y‖ * ‖Z‖ := by
  have hb := symhBracketConst_nonneg S
  calc ‖S.bracket X (S.bracket Y Z)‖
      ≤ symhBracketConst S * ‖X‖ * ‖S.bracket Y Z‖ := norm_symhBracket_le S _ _
    _ ≤ symhBracketConst S * ‖X‖ * (symhBracketConst S * ‖Y‖ * ‖Z‖) :=
        mul_le_mul_of_nonneg_left (norm_symhBracket_le S _ _) (mul_nonneg hb (norm_nonneg _))
    _ = _ := by ring

theorem norm_symhRhoStar_rhoStar_le (S : YMHSetting n 𝔤 V) (X Y : 𝔤) (v : V) :
    ‖S.ρStar X (S.ρStar Y v)‖ ≤ symhRhoConst S * symhRhoConst S * ‖X‖ * ‖Y‖ * ‖v‖ := by
  have hρ := symhRhoConst_nonneg S
  calc ‖S.ρStar X (S.ρStar Y v)‖
      ≤ symhRhoConst S * ‖X‖ * ‖S.ρStar Y v‖ := norm_symhRhoStar_le S _ _
    _ ≤ symhRhoConst S * ‖X‖ * (symhRhoConst S * ‖Y‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_symhRhoStar_le S _ _) (mul_nonneg hρ (norm_nonneg _))
    _ = _ := by ring

theorem norm_symhRhoStar_bracket_le (S : YMHSetting n 𝔤 V) (X Y : 𝔤) (v : V) :
    ‖S.ρStar (S.bracket X Y) v‖ ≤
      symhRhoConst S * symhBracketConst S * ‖X‖ * ‖Y‖ * ‖v‖ := by
  have hρ := symhRhoConst_nonneg S
  calc ‖S.ρStar (S.bracket X Y) v‖
      ≤ symhRhoConst S * ‖S.bracket X Y‖ * ‖v‖ := norm_symhRhoStar_le S _ _
    _ ≤ symhRhoConst S * (symhBracketConst S * ‖X‖ * ‖Y‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (norm_symhBracket_le S _ _) hρ) (norm_nonneg _)
    _ = _ := by ring

theorem norm_symhBil_tmul_rhoStar_le (S : YMHSetting n 𝔤 V) (u : V) (X : 𝔤) (v : V) :
    ‖bil S (u ⊗ₜ[ℝ] S.ρStar X v)‖ ≤
      symhBilConst S * symhRhoConst S * ‖u‖ * ‖X‖ * ‖v‖ := by
  calc ‖bil S (u ⊗ₜ[ℝ] S.ρStar X v)‖
      ≤ symhBilConst S * ‖u‖ * ‖S.ρStar X v‖ := norm_symhBil_tmul_le S _ _
    _ ≤ symhBilConst S * ‖u‖ * (symhRhoConst S * ‖X‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_symhRhoStar_le S _ _)
          (mul_nonneg (symhBilConst_nonneg S) (norm_nonneg _))
    _ = _ := by ring

theorem norm_symhBracket_sum_le (S : YMHSetting n 𝔤 V) (a b : OneFormVal 𝔤) :
    ‖∑ i : Fin 2, S.bracket (a i) (b i)‖ ≤ 2 * symhBracketConst S * ‖a‖ * ‖b‖ := by
  have hb := symhBracketConst_nonneg S
  have h (i : Fin 2) : ‖S.bracket (a i) (b i)‖ ≤ symhBracketConst S * ‖a‖ * ‖b‖ :=
    (norm_symhBracket_le S _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le a i) hb) (PiLp.norm_apply_le b i)
      (norm_nonneg _) (mul_nonneg hb (norm_nonneg _)))
  simp only [Fin.sum_univ_two]
  linarith [norm_add_le (S.bracket (a 0) (b 0)) (S.bracket (a 1) (b 1)), h 0, h 1]

/-- `‖P_j(x)‖ ≤ 4 c_b ‖B(x)‖`. -/
theorem norm_symhDiffDivCoeff_le (S : YMHSetting n 𝔤 V) (B : Torus2 → OneFormVal 𝔤)
    (j : Fin 2) (x : Torus2) :
    ‖symhDiffDivCoeff (V := V) S B j x‖ ≤ 4 * symhBracketConst S * ‖B x‖ := by
  have hb := symhBracketConst_nonneg S
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (by norm_num) hb) (norm_nonneg _)) fun e => ?_
  obtain ⟨a, w, rfl⟩ : ∃ (a : OneFormVal 𝔤) (w : V), e = WithLp.toLp 2 (a, w) :=
    ⟨_, _, rfl⟩
  rw [symhDiffDivCoeff_apply, neg_apply, norm_neg, symhDiffSingleCLM_apply]
  simp only
  have hc := norm_symhBracket_sum_le S a (B x)
  have h₁ := norm_symhPair_le (V := V) (WithLp.toLp 2
    (Pi.single (M := fun _ : Fin 2 => 𝔤) j (∑ i : Fin 2, S.bracket (a i) (B x i))) :
      OneFormVal 𝔤) 0
  have h₂ := norm_oneFormVal_le (WithLp.toLp 2
    (Pi.single (M := fun _ : Fin 2 => 𝔤) j (∑ i : Fin 2, S.bracket (a i) (B x i))) :
      OneFormVal 𝔤)
  have h₃ (k : Fin 2) := norm_pi_single_apply_le j k (∑ i : Fin 2, S.bracket (a i) (B x i))
  simp only [norm_zero, add_zero] at h₁ h₂
  have ha := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_le_norm_symhPair_fst (V := V) a w) hb) (norm_nonneg (B x))
  linarith [h₃ 0, h₃ 1]

/-- `‖Q_m(x)‖ ≤ 30 L N` whenever `‖A'(x)‖, ‖Φ'(x)‖ ≤ N`. -/
theorem norm_symhDiffDriftCoeff_le (S : YMHSetting n 𝔤 V) (A' : Torus2 → OneFormVal 𝔤)
    (Φ' : Torus2 → V) (m : Fin 2) (x : Torus2) {N : ℝ}
    (hA' : ‖A' x‖ ≤ N) (hΦ' : ‖Φ' x‖ ≤ N) :
    ‖symhDiffDriftCoeff S A' Φ' m x‖ ≤ 6 * (5 * symhConst S * N) := by
  have hN : 0 ≤ N := (norm_nonneg _).trans hA'
  have hL : 0 ≤ symhConst S := zero_le_one.trans (one_le_symhConst S)
  have hcb := symhBracketConst_nonneg S
  have hcρ := symhRhoConst_nonneg S
  have hcB := symhBilConst_nonneg S
  have hcbL := symhBracketConst_le S
  have hcρL := symhRhoConst_le S
  have hcBL := symhBilConst_le S
  have hA'i (i : Fin 2) : ‖A' x i‖ ≤ N := (PiLp.norm_apply_le _ i).trans hA'
  refine norm_symhPairCLM_le (mul_nonneg (mul_nonneg (by norm_num) hL) hN) ?_ ?_
  · intro c z k
    rw [symhDiffDriftCoeff_apply]
    simp only
    have hck (i : Fin 2) : ‖c i‖ ≤ ‖c‖ + ‖z‖ :=
      (PiLp.norm_apply_le c i).trans (le_add_of_nonneg_right (norm_nonneg z))
    have hcs : ‖c‖ ≤ ‖c‖ + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
    have hz : ‖z‖ ≤ ‖c‖ + ‖z‖ := le_add_of_nonneg_left (norm_nonneg c)
    have t₁ : ‖S.bracket (A' x m) (c k)‖ ≤ symhConst S * (N * (‖c‖ + ‖z‖)) :=
      (norm_symhBracket_le S _ _).trans (symhConst_mul_prod2_le hcb hcbL (norm_nonneg _)
        (norm_nonneg _) (hA'i m) (hck k))
    have t₂ : ‖∑ i : Fin 2, S.bracket (A' x i) (c i)‖ ≤ 2 * (symhConst S * (N * (‖c‖ + ‖z‖))) := by
      have h := norm_symhBracket_sum_le S (A' x) c
      have h' := symhConst_mul_prod2_le hcb hcbL (norm_nonneg _) (norm_nonneg _) hA' hcs
      linarith
    have t₃ : ‖bil S (Φ' x ⊗ₜ[ℝ] z)‖ ≤ symhConst S * (N * (‖c‖ + ‖z‖)) :=
      (norm_symhBil_tmul_le S _ _).trans
        (symhConst_mul_prod2_le hcB hcBL (norm_nonneg _) (norm_nonneg _) hΦ' hz)
    have t₄ := norm_pi_single_apply_le m k
      (-(∑ i : Fin 2, S.bracket (A' x i) (c i)) + bil S (Φ' x ⊗ₜ[ℝ] z))
    have t₅ : ‖-(∑ i : Fin 2, S.bracket (A' x i) (c i)) + bil S (Φ' x ⊗ₜ[ℝ] z)‖ ≤
        3 * (symhConst S * (N * (‖c‖ + ‖z‖))) := by
      have h := norm_add_le (-(∑ i : Fin 2, S.bracket (A' x i) (c i))) (bil S (Φ' x ⊗ₜ[ℝ] z))
      rw [norm_neg] at h
      linarith
    refine (symhNorm_add_le_of_le (symhNorm_two_smul_le _) t₄).trans ?_
    linarith
  · intro c z
    rw [symhDiffDriftCoeff_apply]
    simp only
    have hz : ‖z‖ ≤ ‖c‖ + ‖z‖ := le_add_of_nonneg_left (norm_nonneg c)
    have t₁ : ‖S.ρStar (A' x m) z‖ ≤ symhConst S * (N * (‖c‖ + ‖z‖)) :=
      (norm_symhRhoStar_le S _ _).trans
        (symhConst_mul_prod2_le hcρ hcρL (norm_nonneg _) (norm_nonneg _) (hA'i m) hz)
    have hpos : 0 ≤ symhConst S * (N * (‖c‖ + ‖z‖)) :=
      mul_nonneg hL (mul_nonneg hN (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    refine (symhNorm_two_smul_le _).trans ?_
    linarith

end SymhConstants

/-! ### Time weights from the frozen classes -/

section TimeWeights

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem le_mul_rpow_neg_of_rpow_mul_le {t p y C : ℝ} (ht : 0 < t)
    (h : t ^ p * y ≤ C) : y ≤ max C 0 * t ^ (-p) := by
  have hpos : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  calc y = t ^ (-p) * (t ^ p * y) := by
        rw [Real.rpow_neg ht.le, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ t ^ (-p) * max C 0 :=
        mul_le_mul_of_nonneg_left (h.trans (le_max_left _ _)) (Real.rpow_nonneg ht.le _)
    _ = max C 0 * t ^ (-p) := mul_comm _ _

private theorem one_le_rpow_mul_rpow_neg {t T p : ℝ} (ht : 0 < t) (htT : t ≤ T) (hp : 0 ≤ p) :
    1 ≤ T ^ p * t ^ (-p) := by
  have hpos : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  calc (1 : ℝ) = t ^ p * t ^ (-p) := by rw [Real.rpow_neg ht.le, mul_inv_cancel₀ hpos.ne']
    _ ≤ T ^ p * t ^ (-p) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.le htT hp) (Real.rpow_nonneg ht.le _)

/-- For two solutions in the frozen class over the same initial-class background,
`‖A‖ + ‖A'‖ + ‖B‖ + ‖Φ‖ + ‖Φ'‖ ≤ K t^{-κ/2}` on `(0, T]`. -/
theorem exists_symhDiffFields_norm_le_rpow (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {Φ₀ : TestDual V} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {CA : 𝔤 →ₗ[ℝ] 𝔤} {CΦ : V →ₗ[ℝ] V} {ξε : ℝ → Torus2 → OneFormVal 𝔤}
    {ζε : ℝ → Torus2 → V} {A A' : ℝ → Torus2 → OneFormVal 𝔤} {Φ Φ' : ℝ → Torus2 → V}
    (hκ : 0 < κ) (hB : IsInitialClassFlow S κ T A₀ B)
    (h : IsSYMHEpsSol S κ T A₀ Φ₀ B CA CΦ ξε ζε A Φ)
    (h' : IsSYMHEpsSol S κ T A₀ Φ₀ B CA CΦ ξε ζε A' Φ') :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      ‖A t x‖ + ‖A' t x‖ + ‖B t x‖ + ‖Φ t x‖ + ‖Φ' t x‖ ≤ K * t ^ (-(κ / 2)) := by
  have hT : 0 < T := h.1
  obtain ⟨CB, hCB₀, hCB⟩ := exists_weighted_norm_ymFlow hκ hT hB.1.2.1 hB.2.2
  obtain ⟨CΦ₁, hΦ₁⟩ := h.2.2.2.2.2.2.1
  obtain ⟨CA₁, hA₁⟩ := h.2.2.2.2.2.2.2
  obtain ⟨CΦ₂, hΦ₂⟩ := h'.2.2.2.2.2.2.1
  obtain ⟨CA₂, hA₂⟩ := h'.2.2.2.2.2.2.2
  have hp : 0 ≤ κ / 2 := by positivity
  have hTp : 0 ≤ T ^ (κ / 2) := Real.rpow_nonneg hT.le _
  refine ⟨(max CA₁ 0 + max CA₂ 0) * T ^ (κ / 2) + 3 * CB + max CΦ₁ 0 + max CΦ₂ 0, ?_, ?_⟩
  · have h₁ := le_max_right CA₁ 0
    have h₂ := le_max_right CA₂ 0
    have h₃ := le_max_right CΦ₁ 0
    have h₄ := le_max_right CΦ₂ 0
    have h₅ := mul_nonneg (add_nonneg h₁ h₂) hTp
    linarith
  · intro t ht x
    have hone := one_le_rpow_mul_rpow_neg ht.1 ht.2 hp
    have hBx : ‖B t x‖ ≤ CB * t ^ (-(κ / 2)) := by
      simpa only [max_eq_left hCB₀] using le_mul_rpow_neg_of_rpow_mul_le ht.1 (hCB t ht x)
    have hΦx := le_mul_rpow_neg_of_rpow_mul_le ht.1 (hΦ₁ t ht x)
    have hΦx' := le_mul_rpow_neg_of_rpow_mul_le ht.1 (hΦ₂ t ht x)
    have hAB (C : ℝ) (F : ℝ → Torus2 → OneFormVal 𝔤) (hF : ‖F t x - B t x‖ ≤ C) :
        ‖F t x‖ ≤ max C 0 * T ^ (κ / 2) * t ^ (-(κ / 2)) + CB * t ^ (-(κ / 2)) := by
      have h₁ : ‖F t x‖ ≤ ‖F t x - B t x‖ + ‖B t x‖ := by
        calc ‖F t x‖ = ‖(F t x - B t x) + B t x‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      have h₂ : max C 0 ≤ max C 0 * (T ^ (κ / 2) * t ^ (-(κ / 2))) :=
        le_mul_of_one_le_right (le_max_right _ _) hone
      have h₃ := hF.trans (le_max_left C 0)
      rw [← mul_assoc] at h₂
      linarith
    have hAx := hAB CA₁ A (hA₁ t ht x)
    have hAx' := hAB CA₂ A' (hA₂ t ht x)
    linarith

end TimeWeights

/-! ### The energy weight and its integral -/

section EnergyWeight

/-- If `p_j, q_j ≤ c N`, `r ≤ c (N² + 1)` and `0 ≤ N ≤ K t^{-κ/2}`, then
`½ Σ_j (p_j + q_j)² + r ≤ (4c² + c) K² t^{-κ} + c`. -/
theorem symhEnergyWeight_le {p q : Fin 2 → ℝ} {r c N K t κ : ℝ} (ht : 0 < t) (hc : 0 ≤ c)
    (hN₀ : 0 ≤ N) (hp₀ : ∀ j, 0 ≤ p j) (hq₀ : ∀ j, 0 ≤ q j)
    (hp : ∀ j, p j ≤ c * N) (hq : ∀ j, q j ≤ c * N) (hr : r ≤ c * (N ^ 2 + 1))
    (hN : N ≤ K * t ^ (-(κ / 2))) :
    (1 / 2) * ∑ j, (p j + q j) ^ 2 + r ≤ (4 * c ^ 2 + c) * K ^ 2 * t ^ (-κ) + c := by
  have hw : t ^ (-κ) = t ^ (-(κ / 2)) * t ^ (-(κ / 2)) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  have hsq : N ^ 2 ≤ K ^ 2 * t ^ (-κ) := by
    calc N ^ 2 ≤ (K * t ^ (-(κ / 2))) ^ 2 := pow_le_pow_left₀ hN₀ hN 2
      _ = K ^ 2 * t ^ (-κ) := by rw [hw]; ring
  have hpq (j : Fin 2) : (p j + q j) ^ 2 ≤ 4 * c ^ 2 * N ^ 2 := by
    calc (p j + q j) ^ 2 ≤ (2 * (c * N)) ^ 2 :=
          pow_le_pow_left₀ (add_nonneg (hp₀ j) (hq₀ j)) (by linarith [hp j, hq j]) 2
      _ = 4 * c ^ 2 * N ^ 2 := by ring
  have hk : (4 * c ^ 2 + c) * N ^ 2 ≤ (4 * c ^ 2 + c) * (K ^ 2 * t ^ (-κ)) :=
    mul_le_mul_of_nonneg_left hsq (add_nonneg (by positivity) hc)
  simp only [Fin.sum_univ_two]
  linarith [hpq 0, hpq 1]

/-- The reversed-time energy weight `r ↦ K (1 + (−r)^{−κ})` is continuous on `[−b, −a]`, `a > 0`. -/
theorem continuousOn_symhEnergyWeight (K κ : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun r : ℝ => K * (1 + (-r) ^ (-κ))) (Icc (-b) (-a)) :=
  continuousOn_const.mul (continuousOn_const.add
    (continuous_neg.continuousOn.rpow_const fun r hr =>
      Or.inl (by linarith [hr.2] : (0 : ℝ) < -r).ne'))

theorem integral_rpow_neg_le {a b κ : ℝ} (ha : 0 ≤ a) (hκ : κ < 1) :
    ∫ r in a..b, r ^ (-κ) ≤ b ^ (1 - κ) / (1 - κ) := by
  rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -κ)), show -κ + 1 = 1 - κ by ring]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg ha _)) (by linarith)

/-- `∫_{−b}^{−a} 2K(1 + (−r)^{−κ}) dr ≤ 2K(b + b^{1−κ}/(1−κ))`, uniformly in `a ∈ (0, b]`. -/
theorem integral_symhEnergyWeight_le {K κ a b : ℝ} (hK : 0 ≤ K) (ha : 0 < a) (_hab : a ≤ b)
    (hκ : κ < 1) :
    ∫ r in (-b)..(-a), 2 * (K * (1 + (-r) ^ (-κ))) ≤ 2 * K * (b + b ^ (1 - κ) / (1 - κ)) := by
  have hneg : ∫ r in (-b)..(-a), 2 * (K * (1 + (-r) ^ (-κ))) =
      ∫ r in a..b, 2 * (K * (1 + r ^ (-κ))) := by
    simpa only [neg_neg] using intervalIntegral.integral_comp_neg (a := -b) (b := -a)
      (fun r : ℝ => 2 * (K * (1 + r ^ (-κ))))
  have hInt : IntervalIntegrable (fun r : ℝ => r ^ (-κ)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hI := integral_rpow_neg_le (b := b) ha.le hκ
  rw [hneg, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const hInt, intervalIntegral.integral_const,
    smul_eq_mul, mul_one]
  have h₁ := mul_le_mul_of_nonneg_left hI hK
  have h₂ : K * (b - a) ≤ K * b := mul_le_mul_of_nonneg_left (by linarith) hK
  linarith

/-- `s ↦ (s − a)^r` is integrable on `[a, b]` for `r > −1`. With `κ < 1/2` this covers the
pairing weights `(s − a)^{−(1+2κ)/2}` and `(s − a)^{−2κ}`. -/
theorem intervalIntegrable_sub_rpow {r a b : ℝ} (hr : -1 < r) :
    IntervalIntegrable (fun s : ℝ => (s - a) ^ r) volume a b := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - a) hr).comp_sub_right a
  simpa only [zero_add, sub_add_cancel] using h

end EnergyWeight

end YangMillsGlobal

end

public section

open Set
open scoped TensorProduct

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `‖D_j‖ ≤ 36 L N` whenever `‖A‖, ‖B‖, ‖Φ‖ ≤ N`. -/
theorem norm_symhDiffShiftVal_le (S : YMHSetting n 𝔤 V) (Ax Bx : OneFormVal 𝔤) (Φx : V)
    (j : Fin 2) {N : ℝ} (hA : ‖Ax‖ ≤ N) (hB : ‖Bx‖ ≤ N) (hΦ : ‖Φx‖ ≤ N) :
    ‖symhDiffShiftVal S Ax Bx Φx j‖ ≤ 6 * (6 * symhConst S * N) := by
  have hN : 0 ≤ N := (norm_nonneg _).trans hA
  have hL : 0 ≤ symhConst S := zero_le_one.trans (one_le_symhConst S)
  have hcb := symhBracketConst_nonneg S
  have hcρ := symhRhoConst_nonneg S
  have hcB := symhBilConst_nonneg S
  have hcbL := symhBracketConst_le S
  have hcρL := symhRhoConst_le S
  have hcBL := symhBilConst_le S
  have hAi (i : Fin 2) : ‖Ax i‖ ≤ N := (PiLp.norm_apply_le Ax i).trans hA
  have hBi (i : Fin 2) : ‖Bx i‖ ≤ N := (PiLp.norm_apply_le Bx i).trans hB
  refine norm_symhPairCLM_le (mul_nonneg (mul_nonneg (by norm_num) hL) hN) ?_ ?_
  · intro a w k
    rw [symhDiffShiftVal_apply]
    simp only
    have hai (i : Fin 2) : ‖a i‖ ≤ ‖a‖ + ‖w‖ :=
      (PiLp.norm_apply_le a i).trans (le_add_of_nonneg_right (norm_nonneg w))
    have hs : ‖a‖ ≤ ‖a‖ + ‖w‖ := le_add_of_nonneg_right (norm_nonneg w)
    have hws : ‖w‖ ≤ ‖a‖ + ‖w‖ := le_add_of_nonneg_left (norm_nonneg a)
    have t₁ : ‖S.bracket (a j) (Ax k)‖ ≤ symhConst S * ((‖a‖ + ‖w‖) * N) :=
      (norm_symhBracket_le S _ _).trans (symhConst_mul_prod2_le hcb hcbL (norm_nonneg _)
        (norm_nonneg _) (hai j) (hAi k))
    have t₂ : ‖S.bracket (a k) (Bx j)‖ ≤ symhConst S * ((‖a‖ + ‖w‖) * N) :=
      (norm_symhBracket_le S _ _).trans (symhConst_mul_prod2_le hcb hcbL (norm_nonneg _)
        (norm_nonneg _) (hai k) (hBi j))
    have t₃ : ‖∑ i : Fin 2, S.bracket (a i) (Ax i)‖ ≤ 2 * (symhConst S * ((‖a‖ + ‖w‖) * N)) := by
      have h₁ := norm_symhBracket_sum_le S a Ax
      have h₂ := symhConst_mul_prod2_le hcb hcbL (norm_nonneg _) (norm_nonneg _) hs hA
      linarith
    have t₄ : ‖bil S (w ⊗ₜ[ℝ] Φx)‖ ≤ symhConst S * ((‖a‖ + ‖w‖) * N) :=
      (norm_symhBil_tmul_le S _ _).trans
        (symhConst_mul_prod2_le hcB hcBL (norm_nonneg _) (norm_nonneg _) hws hΦ)
    have t₅ : ‖-(∑ i : Fin 2, S.bracket (a i) (Ax i)) + bil S (w ⊗ₜ[ℝ] Φx)‖ ≤
        3 * (symhConst S * ((‖a‖ + ‖w‖) * N)) := by
      have h := norm_add_le (-(∑ i : Fin 2, S.bracket (a i) (Ax i))) (bil S (w ⊗ₜ[ℝ] Φx))
      rw [norm_neg] at h
      linarith
    have t₆ := norm_pi_single_apply_le j k
      (-(∑ i : Fin 2, S.bracket (a i) (Ax i)) + bil S (w ⊗ₜ[ℝ] Φx))
    refine (symhNorm_add_le_of_le
      (symhNorm_sub_le_of_le (symhNorm_two_smul_le _) t₂) t₆).trans ?_
    linarith
  · intro a w
    rw [symhDiffShiftVal_apply]
    simp only
    have hai (i : Fin 2) : ‖a i‖ ≤ ‖a‖ + ‖w‖ :=
      (PiLp.norm_apply_le a i).trans (le_add_of_nonneg_right (norm_nonneg w))
    have hws : ‖w‖ ≤ ‖a‖ + ‖w‖ := le_add_of_nonneg_left (norm_nonneg a)
    have t₁ : ‖S.ρStar (a j) Φx‖ ≤ symhConst S * ((‖a‖ + ‖w‖) * N) :=
      (norm_symhRhoStar_le S _ _).trans
        (symhConst_mul_prod2_le hcρ hcρL (norm_nonneg _) (norm_nonneg _) (hai j) hΦ)
    have t₂ : ‖S.ρStar (Bx j) w‖ ≤ symhConst S * (N * (‖a‖ + ‖w‖)) :=
      (norm_symhRhoStar_le S _ _).trans
        (symhConst_mul_prod2_le hcρ hcρL (norm_nonneg _) (norm_nonneg _) (hBi j) hws)
    have hpos : 0 ≤ symhConst S * (N * (‖a‖ + ‖w‖)) :=
      mul_nonneg hL (mul_nonneg hN (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    refine (symhNorm_add_le_of_le (symhNorm_two_smul_le _) t₂).trans ?_
    linarith

theorem norm_symhDiffShiftCoeff_le (S : YMHSetting n 𝔤 V) (A B : Torus2 → OneFormVal 𝔤)
    (Φ : Torus2 → V) (j : Fin 2) (x : Torus2) {N : ℝ}
    (hA : ‖A x‖ ≤ N) (hB : ‖B x‖ ≤ N) (hΦ : ‖Φ x‖ ≤ N) :
    ‖symhDiffShiftCoeff S A B Φ j x‖ ≤ 6 * (6 * symhConst S * N) :=
  norm_symhDiffShiftVal_le S (A x) (B x) (Φ x) j hA hB hΦ

/-- `‖R̃(x)‖ ≤ 6 (13 L² N² + ‖C^A‖ + ‖C^Φ‖)` whenever all five fields are bounded by `N` at `x`. -/
theorem norm_symhDiffReducedZerothCoeff_le (S : YMHSetting n 𝔤 V) (CA : 𝔤 →ₗ[ℝ] 𝔤)
    (CΦ : V →ₗ[ℝ] V) (A A' B : Torus2 → OneFormVal 𝔤) (Φ Φ' : Torus2 → V) (x : Torus2)
    {N : ℝ} (hA : ‖A x‖ ≤ N) (hA' : ‖A' x‖ ≤ N) (hB : ‖B x‖ ≤ N) (hΦ : ‖Φ x‖ ≤ N)
    (hΦ' : ‖Φ' x‖ ≤ N) :
    ‖symhDiffReducedZerothCoeff S CA CΦ A A' B Φ Φ' x‖ ≤
      6 * (13 * (symhConst S * symhConst S * (N * N)) +
        ‖LinearMap.toContinuousLinearMap CA‖ + ‖LinearMap.toContinuousLinearMap CΦ‖) := by
  have hN : 0 ≤ N := (norm_nonneg _).trans hA
  have hL1 := one_le_symhConst S
  have hL : 0 ≤ symhConst S := zero_le_one.trans hL1
  have hLL : 1 ≤ symhConst S * symhConst S := one_le_mul_of_one_le_of_one_le hL1 hL1
  have hcb := symhBracketConst_nonneg S
  have hcρ := symhRhoConst_nonneg S
  have hcB := symhBilConst_nonneg S
  have hcbL := symhBracketConst_le S
  have hcρL := symhRhoConst_le S
  have hcBL := symhBilConst_le S
  have hCA := norm_nonneg (LinearMap.toContinuousLinearMap CA)
  have hCΦ := norm_nonneg (LinearMap.toContinuousLinearMap CΦ)
  have hLLNN : 0 ≤ symhConst S * symhConst S * (N * N) :=
    mul_nonneg (mul_nonneg hL hL) (mul_nonneg hN hN)
  have hAi (i : Fin 2) : ‖A x i‖ ≤ N := (PiLp.norm_apply_le _ i).trans hA
  have hA'i (i : Fin 2) : ‖A' x i‖ ≤ N := (PiLp.norm_apply_le _ i).trans hA'
  have hBi (i : Fin 2) : ‖B x i‖ ≤ N := (PiLp.norm_apply_le _ i).trans hB
  refine norm_symhPairCLM_le
    (add_nonneg (add_nonneg (mul_nonneg (by norm_num) hLLNN) hCA) hCΦ) ?_ ?_
  · -- connection components
    intro a w k
    rw [symhDiffReducedZerothCoeff_apply]
    simp only [symhConnDiffReducedComp,
      symhCurrentDiffConnCoeff, LinearMap.coe_mk, AddHom.coe_mk]
    have hai (i : Fin 2) : ‖a i‖ ≤ ‖a‖ + ‖w‖ :=
      (PiLp.norm_apply_le a i).trans (le_add_of_nonneg_right (norm_nonneg w))
    have hs : ‖a‖ ≤ ‖a‖ + ‖w‖ := le_add_of_nonneg_right (norm_nonneg w)
    have hws : ‖w‖ ≤ ‖a‖ + ‖w‖ := le_add_of_nonneg_left (norm_nonneg a)
    have hs₀ : 0 ≤ ‖a‖ + ‖w‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have b₁ (j : Fin 2) : ‖S.bracket (a j) (S.bracket (A x j) (A x k))‖ ≤
        symhConst S * symhConst S * ((‖a‖ + ‖w‖) * N * N) :=
      (norm_symhBracket_bracket_le S _ _ _).trans (symhConst_mul_prod3_le hcb hcb hcbL hcbL
        (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hai j) (hAi j) (hAi k))
    have b₂ (j : Fin 2) : ‖S.bracket (A' x j) (S.bracket (a j) (A x k))‖ ≤
        symhConst S * symhConst S * (N * (‖a‖ + ‖w‖) * N) :=
      (norm_symhBracket_bracket_le S _ _ _).trans (symhConst_mul_prod3_le hcb hcb hcbL hcbL
        (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hA'i j) (hai j) (hAi k))
    have b₃ (j : Fin 2) : ‖S.bracket (A' x j) (S.bracket (A' x j) (a k))‖ ≤
        symhConst S * symhConst S * (N * N * (‖a‖ + ‖w‖)) :=
      (norm_symhBracket_bracket_le S _ _ _).trans (symhConst_mul_prod3_le hcb hcb hcbL hcbL
        (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hA'i j) (hA'i j) (hai k))
    have hBracketSum : ‖∑ j : Fin 2, (S.bracket (a j) (S.bracket (A x j) (A x k))
          + S.bracket (A' x j) (S.bracket (a j) (A x k))
          + S.bracket (A' x j) (S.bracket (A' x j) (a k)))‖ ≤
        6 * (symhConst S * symhConst S * ((‖a‖ + ‖w‖) * N * N)) := by
      refine (norm_sum_le _ _).trans ?_
      simp only [Fin.sum_univ_two]
      linarith [symhNorm_add_le_of_le (symhNorm_add_le_of_le (b₁ 0) (b₂ 0)) (b₃ 0),
        symhNorm_add_le_of_le (symhNorm_add_le_of_le (b₁ 1) (b₂ 1)) (b₃ 1)]
    have b₄ : ‖S.bracket (a k) (∑ j : Fin 2, S.bracket (A x j) (B x j))‖ ≤
        2 * (symhConst S * symhConst S * ((‖a‖ + ‖w‖) * N * N)) := by
      have h₁ := norm_symhBracket_le S (a k) (∑ j : Fin 2, S.bracket (A x j) (B x j))
      have h₂ := mul_le_mul_of_nonneg_left (norm_symhBracket_sum_le S (A x) (B x))
        (mul_nonneg hcb (norm_nonneg (a k)))
      have h₃ := symhConst_mul_prod3_le hcb hcb hcbL hcbL (norm_nonneg (a k))
        (norm_nonneg (A x)) (norm_nonneg (B x)) (hai k) hA hB
      linarith
    have b₅ : ‖S.bracket (A' x k) (∑ j : Fin 2, S.bracket (a j) (B x j))‖ ≤
        2 * (symhConst S * symhConst S * (N * (‖a‖ + ‖w‖) * N)) := by
      have h₁ := norm_symhBracket_le S (A' x k) (∑ j : Fin 2, S.bracket (a j) (B x j))
      have h₂ := mul_le_mul_of_nonneg_left (norm_symhBracket_sum_le S a (B x))
        (mul_nonneg hcb (norm_nonneg (A' x k)))
      have h₃ := symhConst_mul_prod3_le hcb hcb hcbL hcbL (norm_nonneg (A' x k))
        (norm_nonneg a) (norm_nonneg (B x)) (hA'i k) hs hB
      linarith
    have b₆ : ‖bil S (Φ' x ⊗ₜ[ℝ] S.ρStar (a k) (Φ x))‖ ≤
        symhConst S * symhConst S * (N * (‖a‖ + ‖w‖) * N) :=
      (norm_symhBil_tmul_rhoStar_le S _ _ _).trans (symhConst_mul_prod3_le hcB hcρ hcBL hcρL
        (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hΦ' (hai k) hΦ)
    have b₇ : ‖bil S (w ⊗ₜ[ℝ] S.ρStar (A x k) (Φ x))‖ ≤
        symhConst S * symhConst S * ((‖a‖ + ‖w‖) * N * N) :=
      (norm_symhBil_tmul_rhoStar_le S _ _ _).trans (symhConst_mul_prod3_le hcB hcρ hcBL hcρL
        (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hws (hAi k) hΦ)
    have b₈ : ‖bil S (Φ' x ⊗ₜ[ℝ] S.ρStar (A' x k) w)‖ ≤
        symhConst S * symhConst S * (N * N * (‖a‖ + ‖w‖)) :=
      (norm_symhBil_tmul_rhoStar_le S _ _ _).trans (symhConst_mul_prod3_le hcB hcρ hcBL hcρL
        (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hΦ' (hA'i k) hws)
    have b₉ : ‖CA (a k)‖ ≤ ‖LinearMap.toContinuousLinearMap CA‖ * (‖a‖ + ‖w‖) := by
      have h := (LinearMap.toContinuousLinearMap CA).le_opNorm (a k)
      simp only [LinearMap.coe_toContinuousLinearMap'] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hai k) hCA)
    refine (symhNorm_add_le_of_le (symhNorm_add_le_of_le
      (symhNorm_sub_le_of_le hBracketSum (symhNorm_add_le_of_le b₄ b₅))
      (symhNorm_add_le_of_le b₆ (symhNorm_add_le_of_le b₇ b₈))) b₉).trans ?_
    have hCΦs := mul_nonneg hCΦ hs₀
    linarith
  · -- Higgs component
    intro a w
    rw [symhDiffReducedZerothCoeff_apply]
    simp only [symhHiggsDiffReducedConnCoeff, symhHiggsDiffReducedHiggsCoeff,
      LinearMap.coe_mk, AddHom.coe_mk, add_apply,
      sub_apply, sum_apply,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
    have hai (i : Fin 2) : ‖a i‖ ≤ ‖a‖ + ‖w‖ :=
      (PiLp.norm_apply_le a i).trans (le_add_of_nonneg_right (norm_nonneg w))
    have hws : ‖w‖ ≤ ‖a‖ + ‖w‖ := le_add_of_nonneg_left (norm_nonneg a)
    have hs₀ : 0 ≤ ‖a‖ + ‖w‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have h₁ (j : Fin 2) : ‖S.ρStar (a j) (S.ρStar (A x j) (Φ x))‖ ≤
        symhConst S * symhConst S * ((‖a‖ + ‖w‖) * N * N) :=
      (norm_symhRhoStar_rhoStar_le S _ _ _).trans (symhConst_mul_prod3_le hcρ hcρ hcρL hcρL
        (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hai j) (hAi j) hΦ)
    have h₂ (j : Fin 2) : ‖S.ρStar (A' x j) (S.ρStar (a j) (Φ x))‖ ≤
        symhConst S * symhConst S * (N * (‖a‖ + ‖w‖) * N) :=
      (norm_symhRhoStar_rhoStar_le S _ _ _).trans (symhConst_mul_prod3_le hcρ hcρ hcρL hcρL
        (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hA'i j) (hai j) hΦ)
    have h₃ (j : Fin 2) : ‖S.ρStar (S.bracket (a j) (B x j)) (Φ x)‖ ≤
        symhConst S * symhConst S * ((‖a‖ + ‖w‖) * N * N) :=
      (norm_symhRhoStar_bracket_le S _ _ _).trans (symhConst_mul_prod3_le hcρ hcb hcρL hcbL
        (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hai j) (hBi j) hΦ)
    have hDriftSum : ‖∑ j : Fin 2, (S.ρStar (a j) (S.ρStar (A x j) (Φ x))
          + S.ρStar (A' x j) (S.ρStar (a j) (Φ x))
          + S.ρStar (S.bracket (a j) (B x j)) (Φ x))‖ ≤
        6 * (symhConst S * symhConst S * ((‖a‖ + ‖w‖) * N * N)) := by
      refine (norm_sum_le _ _).trans ?_
      simp only [Fin.sum_univ_two]
      linarith [symhNorm_add_le_of_le (symhNorm_add_le_of_le (h₁ 0) (h₂ 0)) (h₃ 0),
        symhNorm_add_le_of_le (symhNorm_add_le_of_le (h₁ 1) (h₂ 1)) (h₃ 1)]
    have h₄ (j : Fin 2) : ‖S.ρStar (A' x j) (S.ρStar (A' x j) w)‖ ≤
        symhConst S * symhConst S * (N * N * (‖a‖ + ‖w‖)) :=
      (norm_symhRhoStar_rhoStar_le S _ _ _).trans (symhConst_mul_prod3_le hcρ hcρ hcρL hcρL
        (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hA'i j) (hA'i j) hws)
    have hActionSum : ‖∑ j : Fin 2, S.ρStar (A' x j) (S.ρStar (A' x j) w)‖ ≤
        2 * (symhConst S * symhConst S * (N * N * (‖a‖ + ‖w‖))) := by
      refine (norm_sum_le _ _).trans ?_
      simp only [Fin.sum_univ_two]
      linarith [h₄ 0, h₄ 1]
    have h₅ : ‖S.ρStar (∑ j : Fin 2, S.bracket (A' x j) (B x j)) w‖ ≤
        2 * (symhConst S * symhConst S * (N * N * (‖a‖ + ‖w‖))) := by
      have e₁ := norm_symhRhoStar_le S (∑ j : Fin 2, S.bracket (A' x j) (B x j)) w
      have e₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (norm_symhBracket_sum_le S (A' x) (B x)) hcρ) (norm_nonneg w)
      have e₃ := symhConst_mul_prod3_le hcρ hcb hcρL hcbL (norm_nonneg (A' x))
        (norm_nonneg (B x)) (norm_nonneg w) hA' hB hws
      linarith
    have h₆ : ‖cubicDiffCLM (Φ x) (Φ' x) w‖ ≤
        3 * (symhConst S * symhConst S * (N * N * (‖a‖ + ‖w‖))) := by
      have e₀ := norm_cubicDiffCLM_apply_le (Φ x) (Φ' x) w
      have hsum : ‖Φ x + Φ' x‖ ≤ 2 * N := (norm_add_le _ _).trans (by linarith)
      have e₁ : ‖Φ x‖ ^ 2 * ‖w‖ ≤ N * N * (‖a‖ + ‖w‖) := by
        rw [sq]
        exact mul_le_mul (mul_le_mul hΦ hΦ (norm_nonneg _) hN) hws (norm_nonneg _)
          (mul_nonneg hN hN)
      have e₂ : ‖Φ x + Φ' x‖ * ‖Φ' x‖ * ‖w‖ ≤ 2 * N * N * (‖a‖ + ‖w‖) :=
        mul_le_mul (mul_le_mul hsum hΦ' (norm_nonneg _) (by linarith)) hws (norm_nonneg _)
          (mul_nonneg (by linarith) hN)
      have e₃ : N * N * (‖a‖ + ‖w‖) ≤ symhConst S * symhConst S * (N * N * (‖a‖ + ‖w‖)) :=
        le_mul_of_one_le_left (mul_nonneg (mul_nonneg hN hN) hs₀) hLL
      linarith
    have h₇ : ‖CΦ w‖ ≤ ‖LinearMap.toContinuousLinearMap CΦ‖ * (‖a‖ + ‖w‖) := by
      have h := (LinearMap.toContinuousLinearMap CΦ).le_opNorm w
      simp only [LinearMap.coe_toContinuousLinearMap'] at h
      exact h.trans (mul_le_mul_of_nonneg_left hws hCΦ)
    refine (symhNorm_add_le_of_le hDriftSum (symhNorm_add_le_of_le
      (symhNorm_sub_le_of_le (symhNorm_add_le_of_le hActionSum h₅) h₆) h₇)).trans ?_
    have hCAs := mul_nonneg hCA hs₀
    linarith

/-- On `(0, T]`, the energy weight of the adjusted coefficients `P + D`, `Q − D`, `R̃` of two
solutions in the frozen class is `O(1 + t^{-κ})`. -/
theorem exists_symhAdjustedCoeff_energyWeight_le (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {Φ₀ : TestDual V} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {CA : 𝔤 →ₗ[ℝ] 𝔤} {CΦ : V →ₗ[ℝ] V} {ξε : ℝ → Torus2 → OneFormVal 𝔤}
    {ζε : ℝ → Torus2 → V} {A A' : ℝ → Torus2 → OneFormVal 𝔤} {Φ Φ' : ℝ → Torus2 → V}
    (hκ : 0 < κ) (hB : IsInitialClassFlow S κ T A₀ B)
    (h : IsSYMHEpsSol S κ T A₀ Φ₀ B CA CΦ ξε ζε A Φ)
    (h' : IsSYMHEpsSol S κ T A₀ Φ₀ B CA CΦ ξε ζε A' Φ') :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      (1 / 2) * ∑ j, (‖symhDiffDivCoeff (V := V) S (B t) j x +
            symhDiffShiftCoeff S (A t) (B t) (Φ t) j x‖ +
          ‖symhDiffDriftCoeff S (A' t) (Φ' t) j x -
            symhDiffShiftCoeff S (A t) (B t) (Φ t) j x‖) ^ 2 +
        ‖symhDiffReducedZerothCoeff S CA CΦ (A t) (A' t) (B t) (Φ t) (Φ' t) x‖ ≤
      K * (1 + t ^ (-κ)) := by
  obtain ⟨K₀, -, hK⟩ := exists_symhDiffFields_norm_le_rpow S hκ hB h h'
  have hL1 := one_le_symhConst S
  have hL : 0 ≤ symhConst S := zero_le_one.trans hL1
  have hLL : 0 ≤ symhConst S * symhConst S := mul_nonneg hL hL
  have hCA := norm_nonneg (LinearMap.toContinuousLinearMap CA)
  have hCΦ := norm_nonneg (LinearMap.toContinuousLinearMap CΦ)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 66 * symhConst S + 78 * (symhConst S * symhConst S) +
      6 * (‖LinearMap.toContinuousLinearMap CA‖ + ‖LinearMap.toContinuousLinearMap CΦ‖) :=
    ⟨_, rfl⟩
  have hc₀ : 0 ≤ c := by rw [hc]; linarith
  have hc₁ : 66 * symhConst S ≤ c := by linarith
  have hc₂ : 78 * (symhConst S * symhConst S) ≤ c := by linarith
  have hc₃ : 6 * (‖LinearMap.toContinuousLinearMap CA‖ +
      ‖LinearMap.toContinuousLinearMap CΦ‖) ≤ c := by linarith
  refine ⟨(4 * c ^ 2 + c) * K₀ ^ 2 + c,
    add_nonneg (mul_nonneg (add_nonneg (by positivity) hc₀) (sq_nonneg _)) hc₀, ?_⟩
  intro t ht x
  have n₁ := norm_nonneg (A t x)
  have n₂ := norm_nonneg (A' t x)
  have n₃ := norm_nonneg (B t x)
  have n₄ := norm_nonneg (Φ t x)
  have n₅ := norm_nonneg (Φ' t x)
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ‖A t x‖ + ‖A' t x‖ + ‖B t x‖ + ‖Φ t x‖ + ‖Φ' t x‖ :=
    ⟨_, rfl⟩
  have hAN : ‖A t x‖ ≤ N := by rw [hN]; linarith
  have hA'N : ‖A' t x‖ ≤ N := by rw [hN]; linarith
  have hBN : ‖B t x‖ ≤ N := by rw [hN]; linarith
  have hΦN : ‖Φ t x‖ ≤ N := by rw [hN]; linarith
  have hΦ'N : ‖Φ' t x‖ ≤ N := by rw [hN]; linarith
  have hN₀ : 0 ≤ N := n₁.trans hAN
  have hNK : N ≤ K₀ * t ^ (-(κ / 2)) := by rw [hN]; exact hK t ht x
  have hLN : 0 ≤ symhConst S * N := mul_nonneg hL hN₀
  have hbB : symhBracketConst S * ‖B t x‖ ≤ symhConst S * N :=
    mul_le_mul (symhBracketConst_le S) hBN n₃ hL
  have hcN₁ : 66 * symhConst S * N ≤ c * N := mul_le_mul_of_nonneg_right hc₁ hN₀
  have hcN₂ : 78 * (symhConst S * symhConst S) * (N * N) ≤ c * (N * N) :=
    mul_le_mul_of_nonneg_right hc₂ (mul_nonneg hN₀ hN₀)
  have hp (j : Fin 2) : ‖symhDiffDivCoeff (V := V) S (B t) j x +
      symhDiffShiftCoeff S (A t) (B t) (Φ t) j x‖ ≤ c * N := by
    have e₀ := norm_add_le (symhDiffDivCoeff (V := V) S (B t) j x)
      (symhDiffShiftCoeff S (A t) (B t) (Φ t) j x)
    have e₁ := norm_symhDiffDivCoeff_le S (B t) j x
    have e₂ := norm_symhDiffShiftCoeff_le S (A t) (B t) (Φ t) j x hAN hBN hΦN
    linarith
  have hq (j : Fin 2) : ‖symhDiffDriftCoeff S (A' t) (Φ' t) j x -
      symhDiffShiftCoeff S (A t) (B t) (Φ t) j x‖ ≤ c * N := by
    have e₀ := norm_sub_le (symhDiffDriftCoeff S (A' t) (Φ' t) j x)
      (symhDiffShiftCoeff S (A t) (B t) (Φ t) j x)
    have e₁ := norm_symhDiffDriftCoeff_le S (A' t) (Φ' t) j x hA'N hΦ'N
    have e₂ := norm_symhDiffShiftCoeff_le S (A t) (B t) (Φ t) j x hAN hBN hΦN
    linarith
  have hr : ‖symhDiffReducedZerothCoeff S CA CΦ (A t) (A' t) (B t) (Φ t) (Φ' t) x‖ ≤
      c * (N ^ 2 + 1) := by
    have e₁ := norm_symhDiffReducedZerothCoeff_le S CA CΦ (A t) (A' t) (B t) (Φ t) (Φ' t) x
      hAN hA'N hBN hΦN hΦ'N
    linarith
  have hW := symhEnergyWeight_le
    (p := fun j => ‖symhDiffDivCoeff (V := V) S (B t) j x +
      symhDiffShiftCoeff S (A t) (B t) (Φ t) j x‖)
    (q := fun j => ‖symhDiffDriftCoeff S (A' t) (Φ' t) j x -
      symhDiffShiftCoeff S (A t) (B t) (Φ t) j x‖)
    ht.1 hc₀ hN₀ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hp hq hr hNK
  have htk : 0 ≤ t ^ (-κ) := Real.rpow_nonneg ht.1.le _
  have h₄ : 0 ≤ (4 * c ^ 2 + c) * K₀ ^ 2 :=
    mul_nonneg (add_nonneg (by positivity) hc₀) (sq_nonneg _)
  linarith [mul_nonneg hc₀ htk]

end YangMillsGlobal

end
