module

public import YangMillsGlobal.SYMHEps.UniquenessEstimates
public import YangMillsGlobal.Heat.FormalAdjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Difference identities for two smooth SYMH-ε slabs

Algebraic difference identities for the regularized SYMH right-hand sides
(`Yang-Mills_Global.tex` L1705–1720, `main:eq-SYMH-eps`) of two smooth configurations
`(A, Φ)` and `(A', Φ')` with the same background `B`, the same counterterms and the same
noise. They are generic smooth-slab algebra, intended for the duality argument behind the
zero-time uniqueness of SYMH-ε; nothing here is a source-facing result.

The Higgs difference (`symhEpsRhsHiggs_sub_eq`) is the flat Laplacian of `Φ − Φ'`, an exact
first-order term in `Φ − Φ'` with coefficient `2 ρ_*(A'_j)`, and a real-linear zeroth-order
operator applied to `(A − A', Φ − Φ')`. The cubic contraction enters through the continuous
linear map `cubicDiffCLM`. Counterterm `C^Φ` enters only through `C^Φ (Φ − Φ')`, and the noise
cancels.
-/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### Linearity of flat derivatives on smooth differences -/

private theorem torusPartial_sub_of_contDiff_unique {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u v : Torus2 → E}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => u y - v y) x = torusPartial j u x - torusPartial j v x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hud := hu.differentiable (by simp) y
  have hvd := hv.differentiable (by simp) y
  have h := hud.hasFDerivAt.sub hvd.hasFDerivAt
  change HasFDerivAt ((fun z => u z - v z) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hud,
    torusPartial_torusProj hvd, h.fderiv]
  rfl

private theorem contDiff_torusPartial_of_contDiff_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : Torus2 → E} (hu : ContDiff ℝ 2 (u ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ 1 (torusPartial j u ∘ torusProj) := by
  have hDer : ContDiff ℝ 1 (fderiv ℝ (u ∘ torusProj)) := hu.fderiv_right (by norm_num)
  have hExact : torusPartial j u ∘ torusProj =
      fun z => fderiv ℝ (u ∘ torusProj) z (Pi.single j 1) :=
    funext fun z => torusPartial_torusProj (hu.differentiable (by norm_num) z) j
  rw [hExact]
  exact hDer.clm_apply contDiff_const

/-- The flat Laplacian is additive on `C²` differences. -/
theorem flatLap_sub_of_contDiff_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : Torus2 → E} (hu : ContDiff ℝ 2 (u ∘ torusProj)) (hv : ContDiff ℝ 2 (v ∘ torusProj))
    (x : Torus2) :
    flatLap (fun y => u y - v y) x = flatLap u x - flatLap v x := by
  have h₁ (j : Fin 2) : torusPartial j (fun y => u y - v y) =
      fun y => torusPartial j u y - torusPartial j v y :=
    funext fun y => torusPartial_sub_of_contDiff_unique (hu.of_le (by norm_num))
      (hv.of_le (by norm_num)) j y
  simp only [flatLap, h₁]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact torusPartial_sub_of_contDiff_unique (contDiff_torusPartial_of_contDiff_two hu j)
    (contDiff_torusPartial_of_contDiff_two hv j) j x

/-! ### The cubic contraction as a linear operator -/

omit [FiniteDimensional ℝ V] in
/-- The linear operator of the cubic difference: `w ↦ ‖u‖² w + ⟪u + v, w⟫ v`. -/
noncomputable def cubicDiffCLM (u v : V) : V →L[ℝ] V :=
  (‖u‖ ^ 2) • ContinuousLinearMap.id ℝ V + (innerSL ℝ (u + v)).smulRight v

omit [FiniteDimensional ℝ V] in
theorem cubicDiffCLM_apply (u v w : V) :
    cubicDiffCLM u v w = ‖u‖ ^ 2 • w + (inner ℝ (u + v) w) • v := by
  simp [cubicDiffCLM, inner_add_left]

omit [FiniteDimensional ℝ V] in
/-- `‖u‖² u − ‖v‖² v = ‖u‖² (u − v) + ⟪u + v, u − v⟫ v`. -/
theorem norm_sq_smul_sub_norm_sq_smul_eq_cubicDiffCLM (u v : V) :
    ‖u‖ ^ 2 • u - ‖v‖ ^ 2 • v = cubicDiffCLM u v (u - v) := by
  rw [cubicDiffCLM_apply]
  have h : inner ℝ (u + v) (u - v) = ‖u‖ ^ 2 - ‖v‖ ^ 2 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm u v]
    ring
  rw [h, sub_smul, smul_sub]
  abel

/-! ### Zeroth-order coefficients of the Higgs difference -/

/-- Zeroth-order dependence of the Higgs difference on `a = A − A'` at `x`:
`a ↦ ∑_j (2 ρ_*(a_j) ∂_j Φ + ρ_*(a_j) ρ_*(A_j) Φ + ρ_*(A'_j) ρ_*(a_j) Φ + ρ_*([a_j, B_j]) Φ)`. -/
noncomputable def symhHiggsDiffConnCoeff (S : YMHSetting n 𝔤 V)
    (A A' B : Torus2 → OneFormVal 𝔤) (Φ : Torus2 → V) (x : Torus2) :
    OneFormVal 𝔤 →ₗ[ℝ] V where
  toFun a := ∑ j : Fin 2,
    ((2 : ℝ) • S.ρStar (a j) (torusPartial j Φ x) + S.ρStar (a j) (S.ρStar (A x j) (Φ x))
      + S.ρStar (A' x j) (S.ρStar (a j) (Φ x)) + S.ρStar (S.bracket (a j) (B x j)) (Φ x))
  map_add' a b := by
    simp only [PiLp.add_apply, map_add, LinearMap.add_apply, ContinuousLinearMap.add_apply,
      smul_add, Finset.sum_add_distrib]
    abel
  map_smul' c a := by
    simp only [PiLp.smul_apply, map_smul, LinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      RingHom.id_apply, Finset.smul_sum, smul_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm c (2 : ℝ)]

/-- Zeroth-order dependence of the Higgs difference on `w = Φ − Φ'` at `x`:
`∑_j ρ_*(A'_j)² + ρ_*(div B + ∑_j [A'_j, B_j]) − cubicDiffCLM Φ Φ' + C^Φ`. -/
noncomputable def symhHiggsDiffHiggsCoeff (S : YMHSetting n 𝔤 V) (CΦ : V →ₗ[ℝ] V)
    (A' B : Torus2 → OneFormVal 𝔤) (Φ Φ' : Torus2 → V) (x : Torus2) : V →L[ℝ] V :=
  (∑ j : Fin 2, (S.ρStar (A' x j)).comp (S.ρStar (A' x j)))
    + S.ρStar (divFlat B x + ∑ j : Fin 2, S.bracket (A' x j) (B x j))
    - cubicDiffCLM (Φ x) (Φ' x) + LinearMap.toContinuousLinearMap CΦ

/-- The full zeroth-order operator of the Higgs difference, acting on
`(A − A', Φ − Φ')` at `x`. -/
noncomputable def symhHiggsDiffZeroth (S : YMHSetting n 𝔤 V) (CΦ : V →ₗ[ℝ] V)
    (A A' B : Torus2 → OneFormVal 𝔤) (Φ Φ' : Torus2 → V) (x : Torus2) :
    OneFormVal 𝔤 × V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    ((symhHiggsDiffConnCoeff S A A' B Φ x).coprod
      (symhHiggsDiffHiggsCoeff S CΦ A' B Φ Φ' x).toLinearMap)

theorem symhHiggsDiffZeroth_apply (S : YMHSetting n 𝔤 V) (CΦ : V →ₗ[ℝ] V)
    (A A' B : Torus2 → OneFormVal 𝔤) (Φ Φ' : Torus2 → V) (x : Torus2)
    (a : OneFormVal 𝔤) (w : V) :
    symhHiggsDiffZeroth S CΦ A A' B Φ Φ' x (a, w) =
      symhHiggsDiffConnCoeff S A A' B Φ x a + symhHiggsDiffHiggsCoeff S CΦ A' B Φ Φ' x w := by
  simp [symhHiggsDiffZeroth]

/-! ### The Higgs difference identity -/

/-- Difference of the regularized Higgs right-hand sides of two smooth configurations with
common background, counterterms and noise (`main:eq-SYMH-eps`, L1710–1711, L1715): the flat
Laplacian of `Φ − Φ'`, the exact first-order term `2 ∑_j ρ_*(A'_j) ∂_j (Φ − Φ')`, and the
zeroth-order operator `symhHiggsDiffZeroth` applied to `(A − A', Φ − Φ')`. The noise `ζ`
cancels. -/
theorem symhEpsRhsHiggs_sub_eq (S : YMHSetting n 𝔤 V) (CΦ : V →ₗ[ℝ] V)
    {A A' B : Torus2 → OneFormVal 𝔤} {Φ Φ' : Torus2 → V} (ζ : Torus2 → V)
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hA' : ContDiff ℝ 1 (A' ∘ torusProj))
    (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (hΦ : ContDiff ℝ 2 (Φ ∘ torusProj)) (hΦ' : ContDiff ℝ 2 (Φ' ∘ torusProj)) (x : Torus2) :
    symhEpsRhsHiggs S CΦ A B Φ ζ x - symhEpsRhsHiggs S CΦ A' B Φ' ζ x =
      flatLap (fun y => Φ y - Φ' y) x
        + ∑ j : Fin 2, (2 : ℝ) • S.ρStar (A' x j) (torusPartial j (fun y => Φ y - Φ' y) x)
        + symhHiggsDiffZeroth S CΦ A A' B Φ Φ' x (A x - A' x, Φ x - Φ' x) := by
  have hD (j : Fin 2) : torusPartial j (fun y => Φ y - Φ' y) x =
      torusPartial j Φ x - torusPartial j Φ' x :=
    torusPartial_sub_of_contDiff_unique (hΦ.of_le (by norm_num)) (hΦ'.of_le (by norm_num)) j x
  rw [symhEpsRhsHiggs_eq_flat S CΦ ζ hA hB hΦ x, symhEpsRhsHiggs_eq_flat S CΦ ζ hA' hB hΦ' x,
    flatLap_sub_of_contDiff_two hΦ hΦ' x, symhHiggsDiffZeroth_apply]
  have hCubic := norm_sq_smul_sub_norm_sq_smul_eq_cubicDiffCLM (Φ x) (Φ' x)
  simp only [symhHiggsDiffConnCoeff, symhHiggsDiffHiggsCoeff, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', ← hCubic, hD]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, map_sub, map_add, map_neg, map_zero,
    LinearMap.sub_apply, LinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.zero_apply,
    S.bracket_self, smul_sub, smul_add]
  abel

open scoped TensorProduct

/-! ### The Higgs current in the connection difference -/

private theorem symhRhoStarCovD_apply (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    (k : Fin 2) (Φ : Torus2 → V) (x : Torus2) :
    covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A k Φ x =
      torusPartial k Φ x + S.ρStar (A x k) (Φ x) :=
  rfl

/-- Zeroth-order dependence of the Higgs-current difference on `a = A − A'` at `x`, component
`k`: `a ↦ 𝐁(Φ' ⊗ ρ_*(a_k) Φ)`. -/
noncomputable def symhCurrentDiffConnCoeff (S : YMHSetting n 𝔤 V) (Φ Φ' : Torus2 → V)
    (k : Fin 2) (x : Torus2) : OneFormVal 𝔤 →ₗ[ℝ] 𝔤 where
  toFun a := bil S (Φ' x ⊗ₜ[ℝ] S.ρStar (a k) (Φ x))
  map_add' a b := by
    simp only [PiLp.add_apply, map_add, LinearMap.add_apply, ContinuousLinearMap.add_apply,
      TensorProduct.tmul_add]
  map_smul' c a := by
    simp only [PiLp.smul_apply, map_smul, LinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      TensorProduct.tmul_smul, RingHom.id_apply]

/-- Zeroth-order dependence of the Higgs-current difference on `w = Φ − Φ'` at `x`, component
`k`: `w ↦ 𝐁(w ⊗ ∇_{A,k} Φ) + 𝐁(Φ' ⊗ ρ_*(A'_k) w)`. -/
noncomputable def symhCurrentDiffHiggsCoeff (S : YMHSetting n 𝔤 V)
    (A A' : Torus2 → OneFormVal 𝔤) (Φ Φ' : Torus2 → V) (k : Fin 2) (x : Torus2) :
    V →ₗ[ℝ] 𝔤 where
  toFun w := bil S (w ⊗ₜ[ℝ] (torusPartial k Φ x + S.ρStar (A x k) (Φ x)))
    + bil S (Φ' x ⊗ₜ[ℝ] S.ρStar (A' x k) w)
  map_add' w v := by
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
    abel
  map_smul' c w := by
    simp only [← TensorProduct.smul_tmul', map_smul, TensorProduct.tmul_smul, RingHom.id_apply,
      smul_add]

/-- The zeroth-order operator of the Higgs-current difference, acting on
`(A − A', Φ − Φ')` at `x`, component `k`. -/
noncomputable def symhCurrentDiffZeroth (S : YMHSetting n 𝔤 V)
    (A A' : Torus2 → OneFormVal 𝔤) (Φ Φ' : Torus2 → V) (k : Fin 2) (x : Torus2) :
    OneFormVal 𝔤 × V →L[ℝ] 𝔤 :=
  LinearMap.toContinuousLinearMap
    ((symhCurrentDiffConnCoeff S Φ Φ' k x).coprod (symhCurrentDiffHiggsCoeff S A A' Φ Φ' k x))

theorem symhCurrentDiffZeroth_apply (S : YMHSetting n 𝔤 V)
    (A A' : Torus2 → OneFormVal 𝔤) (Φ Φ' : Torus2 → V) (k : Fin 2) (x : Torus2)
    (a : OneFormVal 𝔤) (w : V) :
    symhCurrentDiffZeroth S A A' Φ Φ' k x (a, w) =
      symhCurrentDiffConnCoeff S Φ Φ' k x a + symhCurrentDiffHiggsCoeff S A A' Φ Φ' k x w := by
  simp [symhCurrentDiffZeroth]

/-- Difference of the Higgs currents `𝐁(Φ ⊗ ∇_{A,k} Φ)` of the connection equation
(`main:eq-SYMH-eps`, L1709) for two `C¹` Higgs fields: a drift term linear in the first
derivative of `Φ − Φ'`, with coefficient `Φ'`, plus the zeroth-order operator
`symhCurrentDiffZeroth` applied to `(A − A', Φ − Φ')`. It contains no flux term. -/
theorem symhHiggsCurrent_sub_eq (S : YMHSetting n 𝔤 V) {A A' : Torus2 → OneFormVal 𝔤}
    {Φ Φ' : Torus2 → V} (hΦ : ContDiff ℝ 1 (Φ ∘ torusProj))
    (hΦ' : ContDiff ℝ 1 (Φ' ∘ torusProj)) (k : Fin 2) (x : Torus2) :
    bil S (Φ x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A k Φ x)
        - bil S (Φ' x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A' k Φ' x) =
      bil S (Φ' x ⊗ₜ[ℝ] torusPartial k (fun y => Φ y - Φ' y) x)
        + symhCurrentDiffZeroth S A A' Φ Φ' k x (A x - A' x, Φ x - Φ' x) := by
  have hD : torusPartial k (fun y => Φ y - Φ' y) x =
      torusPartial k Φ x - torusPartial k Φ' x :=
    torusPartial_sub_of_contDiff_unique hΦ hΦ' k x
  rw [symhCurrentDiffZeroth_apply, hD, symhRhoStarCovD_apply, symhRhoStarCovD_apply]
  simp only [symhCurrentDiffConnCoeff, symhCurrentDiffHiggsCoeff, LinearMap.coe_mk,
    AddHom.coe_mk, PiLp.sub_apply, map_sub, LinearMap.sub_apply, ContinuousLinearMap.sub_apply,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.add_tmul,
    TensorProduct.tmul_add, map_add]
  abel

/-! ### The DeTurck nonlinearity in the connection difference -/

/-- Zeroth-order dependence of the DeTurck-nonlinearity difference on `a = A − A'` at `x`,
component `i`: `a ↦ ∑_j (2[a_j, ∂_j A_i] − [a_j, ∂_i A_j] + [a_j, [A_j, A_i]]
+ [A'_j, [a_j, A_i]] + [A'_j, [A'_j, a_i]])`. -/
noncomputable def deturckDiffZerothComp (S : YMHSetting n 𝔤 V)
    (A A' : Torus2 → OneFormVal 𝔤) (i : Fin 2) (x : Torus2) : OneFormVal 𝔤 →ₗ[ℝ] 𝔤 where
  toFun a := ∑ j : Fin 2,
    ((2 : ℝ) • S.bracket (a j) (torusPartial j (fun y => A y i) x)
      - S.bracket (a j) (torusPartial i (fun y => A y j) x)
      + S.bracket (a j) (S.bracket (A x j) (A x i))
      + S.bracket (A' x j) (S.bracket (a j) (A x i))
      + S.bracket (A' x j) (S.bracket (A' x j) (a i)))
  map_add' a b := by
    simp only [Fin.sum_univ_two, PiLp.add_apply, map_add, LinearMap.add_apply, smul_add]
    abel
  map_smul' c a := by
    simp only [Fin.sum_univ_two, PiLp.smul_apply, map_smul, LinearMap.smul_apply,
      RingHom.id_apply, smul_add, smul_sub]
    simp only [smul_comm c (2 : ℝ)]

/-- Componentwise difference of the DeTurck nonlinearities of two `C¹` connections: the drift
`∑_j (2[A'_j, ∂_j a_i] − [A'_j, ∂_i a_j])` in the first derivatives of `a = A − A'`, plus the
zeroth-order operator `deturckDiffZerothComp` applied to `a`. -/
theorem deturckNonlinear_sub_apply_eq (S : YMHSetting n 𝔤 V) {A A' : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hA' : ContDiff ℝ 1 (A' ∘ torusProj))
    (x : Torus2) (i : Fin 2) :
    deturckNonlinear S A x i - deturckNonlinear S A' x i =
      ∑ j : Fin 2, ((2 : ℝ) • S.bracket (A' x j) (torusPartial j (fun y => A y i - A' y i) x)
          - S.bracket (A' x j) (torusPartial i (fun y => A y j - A' y j) x))
        + deturckDiffZerothComp S A A' i x (A x - A' x) := by
  have hD (j k : Fin 2) : torusPartial j (fun y => A y k - A' y k) x =
      torusPartial j (fun y => A y k) x - torusPartial j (fun y => A' y k) x :=
    torusPartial_sub_of_contDiff_unique
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).contDiff.comp hA)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).contDiff.comp hA') j x
  simp only [deturckNonlinear, WithLp.ofLp_toLp, deturckDiffZerothComp, LinearMap.coe_mk,
    AddHom.coe_mk, hD]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, map_sub, LinearMap.sub_apply, smul_sub]
  abel

/-- Vector form of `deturckNonlinear_sub_apply_eq`. -/
theorem deturckNonlinear_sub_eq (S : YMHSetting n 𝔤 V) {A A' : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hA' : ContDiff ℝ 1 (A' ∘ torusProj))
    (x : Torus2) :
    deturckNonlinear S A x - deturckNonlinear S A' x =
      WithLp.toLp 2 (fun i =>
        ∑ j : Fin 2, ((2 : ℝ) • S.bracket (A' x j) (torusPartial j (fun y => A y i - A' y i) x)
            - S.bracket (A' x j) (torusPartial i (fun y => A y j - A' y j) x))
          + deturckDiffZerothComp S A A' i x (A x - A' x)) := by
  apply PiLp.ext
  intro i
  rw [PiLp.sub_apply]
  exact deturckNonlinear_sub_apply_eq S hA hA' x i

/-! ### The connection difference identity -/

/-- Componentwise difference of the regularized connection right-hand sides of two smooth
configurations with common background, counterterm and noise (`main:eq-SYMH-eps`, L1709).
The pieces are: the flat Laplacian of `A − A'`; the DeTurck drift and its zeroth-order
operator; minus the background flux `∂_k Q`, `Q = ∑_j [a_j, B_j]`, which carries every
differentiated `B` term, and minus the background brackets `[a_k, G_A] + [A'_k, Q]`,
`G_A = div B + ∑_j [A_j, B_j]`; the Higgs-current drift and its zeroth-order operator; and
`C^A (a_k)`. The noise cancels. -/
theorem symhEpsRhsConn_sub_apply_eq (S : YMHSetting n 𝔤 V) (CA : 𝔤 →ₗ[ℝ] 𝔤)
    {A A' B : Torus2 → OneFormVal 𝔤} {Φ Φ' : Torus2 → V} (ξ : Torus2 → OneFormVal 𝔤)
    (hA : ContDiff ℝ 2 (A ∘ torusProj)) (hA' : ContDiff ℝ 2 (A' ∘ torusProj))
    (hB : ContDiff ℝ 2 (B ∘ torusProj))
    (hΦ : ContDiff ℝ 1 (Φ ∘ torusProj)) (hΦ' : ContDiff ℝ 1 (Φ' ∘ torusProj))
    (x : Torus2) (k : Fin 2) :
    symhEpsRhsConn S CA A B Φ ξ x k - symhEpsRhsConn S CA A' B Φ' ξ x k =
      flatLap (fun y => A y - A' y) x k
        + (∑ j : Fin 2,
              ((2 : ℝ) • S.bracket (A' x j) (torusPartial j (fun y => A y k - A' y k) x)
                - S.bracket (A' x j) (torusPartial k (fun y => A y j - A' y j) x))
            + deturckDiffZerothComp S A A' k x (A x - A' x))
        - (torusPartial k (fun y => ∑ j : Fin 2, S.bracket ((A y - A' y) j) (B y j)) x
            + S.bracket ((A x - A' x) k) (divFlat B x + ∑ j : Fin 2, S.bracket (A x j) (B x j))
            + S.bracket (A' x k) (∑ j : Fin 2, S.bracket ((A x - A' x) j) (B x j)))
        + (bil S (Φ' x ⊗ₜ[ℝ] torusPartial k (fun y => Φ y - Φ' y) x)
            + symhCurrentDiffZeroth S A A' Φ Φ' k x (A x - A' x, Φ x - Φ' x))
        + CA ((A x - A' x) k) := by
  have hA₁ : ContDiff ℝ 1 (A ∘ torusProj) := hA.of_le (by norm_num)
  have hA'₁ : ContDiff ℝ 1 (A' ∘ torusProj) := hA'.of_le (by norm_num)
  have h1 := deturckNonlinear_sub_apply_eq S hA₁ hA'₁ x k
  have h2 := symhEps_backgroundCovD_sub_eq S hA₁ hA'₁ hB k x
  dsimp only at h2
  have h3 := symhHiggsCurrent_sub_eq S (A := A) (A' := A') hΦ hΦ' k x
  rw [← h1, ← h2, ← h3, flatLap_sub_of_contDiff_two hA hA' x,
    symhEpsRhsConn_eq_flatLap_sub_covD_background S CA hA hB Φ ξ x,
    symhEpsRhsConn_eq_flatLap_sub_covD_background S CA hA' hB Φ' ξ x]
  simp only [PiLp.add_apply, PiLp.sub_apply, WithLp.ofLp_toLp, map_sub]
  abel


/-! ### Divergence-form operators, formal adjoints and the first L² estimate -/

private theorem torusPartial_add_of_contDiff_unique {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u v : Torus2 → E}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => u y + v y) x = torusPartial j u x + torusPartial j v x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hud := hu.differentiable (by simp) y
  have hvd := hv.differentiable (by simp) y
  have h := hud.hasFDerivAt.add hvd.hasFDerivAt
  change HasFDerivAt ((fun z => u z + v z) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hud,
    torusPartial_torusProj hvd, h.fderiv]
  rfl

section DivergenceForm

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem integral_inner_torusPartial_eq_neg_unique {u v : Torus2 → E}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj)) (j : Fin 2) :
    ∫ x, inner ℝ (torusPartial j u x) (v x) =
      -∫ x, inner ℝ (u x) (torusPartial j v x) := by
  let pairing (x : Torus2) := inner ℝ (u x) (v x)
  have hp : ContDiff ℝ 1 (pairing ∘ torusProj) := hu.inner ℝ hv
  have hPartial (x : Torus2) :
      torusPartial j pairing x =
        inner ℝ (torusPartial j u x) (v x) + inner ℝ (u x) (torusPartial j v x) := by
    obtain ⟨y, rfl⟩ := torusProj_surjective x
    have hud := hu.differentiable (by simp) y
    have hvd := hv.differentiable (by simp) y
    rw [torusPartial_torusProj (hp.differentiable (by simp) y),
      torusPartial_torusProj hud, torusPartial_torusProj hvd]
    simpa only [pairing, Function.comp_def, add_comm] using
      fderiv_inner_apply ℝ hud hvd (Pi.single j 1)
  have huc := continuous_of_continuous_comp_torusProj hu.continuous
  have hvc := continuous_of_continuous_comp_torusProj hv.continuous
  have hLeft : Continuous (fun x => inner ℝ (torusPartial j u x) (v x)) :=
    (continuous_torusPartial hu j).inner hvc
  have hRight : Continuous (fun x => inner ℝ (u x) (torusPartial j v x)) :=
    huc.inner (continuous_torusPartial hv j)
  have hZero := integral_torusPartial_eq_zero hp j
  rw [show torusPartial j pairing = _ from funext hPartial,
    integral_add (hLeft.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hRight.integrable_of_hasCompactSupport (.of_compactSpace _))] at hZero
  exact eq_neg_of_add_eq_zero_left hZero

omit [FiniteDimensional ℝ E] in
private theorem integral_inner_torusPartial_add_eq_zero_unique {u w : Torus2 → E}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hw : ContDiff ℝ 1 (w ∘ torusProj)) (j : Fin 2) :
    ∫ x, (inner ℝ (u x) (torusPartial j w x) + inner ℝ (torusPartial j u x) (w x)) = 0 := by
  have huc := continuous_of_continuous_comp_torusProj hu.continuous
  have hwc := continuous_of_continuous_comp_torusProj hw.continuous
  rw [integral_add
      ((huc.inner (continuous_torusPartial hw j)).integrable_of_hasCompactSupport
        (.of_compactSpace _))
      (((continuous_torusPartial hu j).inner hwc).integrable_of_hasCompactSupport
        (.of_compactSpace _)),
    integral_inner_torusPartial_eq_neg_unique hu hw j, add_neg_cancel]

private noncomputable def uniqAdjointCLM : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
  ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap

omit [FiniteDimensional ℝ E] in
private theorem torusPartial_clm_apply_unique {b : Torus2 → E →L[ℝ] E} {v : Torus2 → E}
    (hb : ContDiff ℝ 1 (b ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj)) (j : Fin 2)
    (x : Torus2) :
    torusPartial j (fun z => b z (v z)) x =
      (torusPartial j b x) (v x) + b x (torusPartial j v x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hbd := hb.differentiable (by simp) y
  have hvd := hv.differentiable (by simp) y
  have h := hbd.hasFDerivAt.clm_apply hvd.hasFDerivAt
  change HasFDerivAt ((fun z => b z (v z)) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, h.fderiv,
    torusPartial_torusProj hbd, torusPartial_torusProj hvd]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, Function.comp_apply]
  exact add_comm _ _

private theorem torusPartial_adjoint_unique {b : Torus2 → E →L[ℝ] E}
    (hb : ContDiff ℝ 1 (b ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    torusPartial j (fun z => ContinuousLinearMap.adjoint (b z)) x =
      ContinuousLinearMap.adjoint (torusPartial j b x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hd := hb.differentiable (by simp) y
  have h := (uniqAdjointCLM (E := E)).hasFDerivAt.comp y hd.hasFDerivAt
  change HasFDerivAt ((fun z => ContinuousLinearMap.adjoint (b z)) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, h.fderiv, torusPartial_torusProj hd]
  rfl

/-- The divergence-form operator `L u = Δu + ∑ᵢ ∂ᵢ(Pᵢ u) + ∑ᵢ Qᵢ ∂ᵢ u + R u`. -/
noncomputable def divergenceFormOp (P Q : Fin 2 → Torus2 → E →L[ℝ] E)
    (R : Torus2 → E →L[ℝ] E) (u : Torus2 → E) (x : Torus2) : E :=
  flatLap u x + ∑ j, torusPartial j (fun z => P j z (u z)) x
    + ∑ j, Q j x (torusPartial j u x) + R x (u x)

/-- The formal adjoint `L* v = Δv − ∑ᵢ Pᵢ* ∂ᵢ v − ∑ᵢ ∂ᵢ(Qᵢ* v) + R* v`. -/
noncomputable def divergenceFormAdjointOp (P Q : Fin 2 → Torus2 → E →L[ℝ] E)
    (R : Torus2 → E →L[ℝ] E) (v : Torus2 → E) (x : Torus2) : E :=
  flatLap v x - ∑ j, ContinuousLinearMap.adjoint (P j x) (torusPartial j v x)
    - ∑ j, torusPartial j (fun z => ContinuousLinearMap.adjoint (Q j z) (v z)) x
    + ContinuousLinearMap.adjoint (R x) (v x)

/-- `divergenceFormAdjointOp` is the formal adjoint of `divergenceFormOp` on the torus. This is
`integral_inner_parabolicOperator_eq` with `bⱼ = Pⱼ + Qⱼ` and `c = R + ∑ⱼ ∂ⱼ Pⱼ`, with the
divergence terms put back in product form. -/
theorem integral_inner_divergenceFormOp_eq {P Q : Fin 2 → Torus2 → E →L[ℝ] E}
    {R : Torus2 → E →L[ℝ] E} {u v : Torus2 → E}
    (hP : ∀ j, ContDiff ℝ 1 (P j ∘ torusProj)) (hQ : ∀ j, ContDiff ℝ 1 (Q j ∘ torusProj))
    (hR : Continuous R) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (hv : ContDiff ℝ 2 (v ∘ torusProj)) :
    (∫ x, inner ℝ (divergenceFormOp P Q R u x) (v x)) =
      ∫ x, inner ℝ (u x) (divergenceFormAdjointOp P Q R v x) := by
  have hu₁ : ContDiff ℝ 1 (u ∘ torusProj) := hu.of_le (by simp)
  have hv₁ : ContDiff ℝ 1 (v ∘ torusProj) := hv.of_le (by simp)
  have hPQ (j : Fin 2) : ContDiff ℝ 1 ((fun x => P j x + Q j x) ∘ torusProj) :=
    (hP j).add (hQ j)
  have hC : Continuous (fun x => R x + ∑ j, torusPartial j (P j) x) :=
    hR.add (continuous_finsetSum _ (fun j _ => continuous_torusPartial (hP j) j))
  have hMain := integral_inner_parabolicOperator_eq (b := fun j x => P j x + Q j x)
    (c := fun x => R x + ∑ j, torusPartial j (P j) x) hPQ hC hu hv
  have hPu (j : Fin 2) (x : Torus2) : torusPartial j (fun z => P j z (u z)) x =
      torusPartial j (P j) x (u x) + P j x (torusPartial j u x) :=
    torusPartial_clm_apply_unique (hP j) hu₁ j x
  have hQv (j : Fin 2) (x : Torus2) :
      torusPartial j (fun z => ContinuousLinearMap.adjoint (Q j z) (v z)) x =
        ContinuousLinearMap.adjoint (torusPartial j (Q j) x) (v x) +
          ContinuousLinearMap.adjoint (Q j x) (torusPartial j v x) := by
    have hQa : ContDiff ℝ 1 ((fun z => ContinuousLinearMap.adjoint (Q j z)) ∘ torusProj) :=
      (uniqAdjointCLM (E := E)).contDiff.comp (hQ j)
    rw [torusPartial_clm_apply_unique hQa hv₁ j x, torusPartial_adjoint_unique (hQ j) j x]
  have hPQd (j : Fin 2) (x : Torus2) :
      torusPartial j (fun y => P j y + Q j y) x =
        torusPartial j (P j) x + torusPartial j (Q j) x :=
    torusPartial_add_of_contDiff_unique (hP j) (hQ j) j x
  calc (∫ x, inner ℝ (divergenceFormOp P Q R u x) (v x))
      = ∫ x, inner ℝ ((∑ j, (torusPartial j (torusPartial j u) x +
          (P j x + Q j x) (torusPartial j u x))) +
          (R x + ∑ j, torusPartial j (P j) x) (u x)) (v x) := by
        apply integral_congr_ae
        filter_upwards with x
        congr 1
        simp only [divergenceFormOp, flatLap, hPu, Fin.sum_univ_two,
          ContinuousLinearMap.add_apply]
        abel
    _ = ∫ x, inner ℝ (u x) ((∑ j, (torusPartial j (torusPartial j v) x -
          (ContinuousLinearMap.adjoint (torusPartial j (fun y => P j y + Q j y) x) (v x) +
            ContinuousLinearMap.adjoint (P j x + Q j x) (torusPartial j v x)))) +
          ContinuousLinearMap.adjoint (R x + ∑ j, torusPartial j (P j) x) (v x)) := hMain
    _ = ∫ x, inner ℝ (u x) (divergenceFormAdjointOp P Q R v x) := by
        apply integral_congr_ae
        filter_upwards with x
        congr 1
        simp only [divergenceFormAdjointOp, flatLap, hQv, hPQd, Fin.sum_univ_two, map_add,
          ContinuousLinearMap.add_apply]
        abel

/-- First L² square estimate for the formal adjoint on one time slice: integration by parts
in `Δ` and in `∂ᵢ(Qᵢ* v)`, then Young's inequality with the pointwise coefficient norms. -/
theorem integral_inner_divergenceFormAdjointOp_le {P Q : Fin 2 → Torus2 → E →L[ℝ] E}
    {R : Torus2 → E →L[ℝ] E} {v : Torus2 → E}
    (hP : ∀ j, Continuous (P j)) (hQ : ∀ j, ContDiff ℝ 1 (Q j ∘ torusProj))
    (hR : Continuous R) (hv : ContDiff ℝ 2 (v ∘ torusProj)) :
    (∫ x, inner ℝ (v x) (divergenceFormAdjointOp P Q R v x)) ≤
      ∫ x, (-(1 / 2) * ∑ j, ‖torusPartial j v x‖ ^ 2 +
        ((1 / 2) * ∑ j, (‖P j x‖ + ‖Q j x‖) ^ 2 + ‖R x‖) * ‖v x‖ ^ 2) := by
  have hv₁ : ContDiff ℝ 1 (v ∘ torusProj) := hv.of_le (by simp)
  have hvc := continuous_of_continuous_comp_torusProj hv.continuous
  have hI {f : Torus2 → ℝ} (hf : Continuous f) : Integrable f volume :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hAdj := (uniqAdjointCLM (E := E)).continuous
  have hdv (j : Fin 2) := continuous_torusPartial hv₁ j
  have hdd (j : Fin 2) := contDiff_torusPartial_of_contDiff_two hv j
  have hQc (j : Fin 2) := continuous_of_continuous_comp_torusProj (hQ j).continuous
  have hQv (j : Fin 2) :
      ContDiff ℝ 1 ((fun z => ContinuousLinearMap.adjoint (Q j z) (v z)) ∘ torusProj) := by
    have hQa : ContDiff ℝ 1 ((fun z => ContinuousLinearMap.adjoint (Q j z)) ∘ torusProj) :=
      (uniqAdjointCLM (E := E)).contDiff.comp (hQ j)
    exact hQa.clm_apply hv₁
  let N (j : Fin 2) (x : Torus2) : ℝ := inner ℝ (torusPartial j v x) (torusPartial j v x)
  let Bt (j : Fin 2) (x : Torus2) : ℝ :=
    inner ℝ (v x) (ContinuousLinearMap.adjoint (P j x) (torusPartial j v x))
  let Et (j : Fin 2) (x : Torus2) : ℝ :=
    inner ℝ (torusPartial j v x) (ContinuousLinearMap.adjoint (Q j x) (v x))
  let D (x : Torus2) : ℝ := inner ℝ (v x) (ContinuousLinearMap.adjoint (R x) (v x))
  let G (x : Torus2) : ℝ := -(∑ j, N j x) - ∑ j, Bt j x + ∑ j, Et j x + D x
  let Z (j : Fin 2) (x : Torus2) : ℝ :=
    inner ℝ (v x) (torusPartial j (torusPartial j v) x) + N j x
  let Y (j : Fin 2) (x : Torus2) : ℝ :=
    inner ℝ (v x) (torusPartial j (fun z => ContinuousLinearMap.adjoint (Q j z) (v z)) x)
      + Et j x
  have hNc (j : Fin 2) : Continuous (N j) := (hdv j).inner (hdv j)
  have hBc (j : Fin 2) : Continuous (Bt j) :=
    hvc.inner ((hAdj.comp (hP j)).clm_apply (hdv j))
  have hEc (j : Fin 2) : Continuous (Et j) :=
    (hdv j).inner ((hAdj.comp (hQc j)).clm_apply hvc)
  have hDc : Continuous D := hvc.inner ((hAdj.comp hR).clm_apply hvc)
  have hGc : Continuous G :=
    (((continuous_finsetSum _ fun j _ => hNc j).neg.sub
      (continuous_finsetSum _ fun j _ => hBc j)).add
        (continuous_finsetSum _ fun j _ => hEc j)).add hDc
  have hZc (j : Fin 2) : Continuous (Z j) :=
    (hvc.inner (continuous_torusPartial (hdd j) j)).add (hNc j)
  have hYc (j : Fin 2) : Continuous (Y j) :=
    (hvc.inner (continuous_torusPartial (hQv j) j)).add (hEc j)
  have hZ (j : Fin 2) : ∫ x, Z j x = 0 :=
    integral_inner_torusPartial_add_eq_zero_unique hv₁ (hdd j) j
  have hY (j : Fin 2) : ∫ x, Y j x = 0 :=
    integral_inner_torusPartial_add_eq_zero_unique hv₁ (hQv j) j
  have hPt (x : Torus2) : inner ℝ (v x) (divergenceFormAdjointOp P Q R v x) =
      G x + (Z 0 x + Z 1 x) - (Y 0 x + Y 1 x) := by
    simp only [divergenceFormAdjointOp, flatLap, G, Z, Y, N, Bt, Et, D, Fin.sum_univ_two,
      inner_add_right, inner_sub_right]
    ring
  have hYoung (j : Fin 2) (x : Torus2) :
      -N j x - Bt j x + Et j x ≤
        -(1 / 2) * ‖torusPartial j v x‖ ^ 2 + (1 / 2) * (‖P j x‖ + ‖Q j x‖) ^ 2 * ‖v x‖ ^ 2 := by
    have hN : N j x = ‖torusPartial j v x‖ ^ 2 := real_inner_self_eq_norm_sq _
    have hB : -Bt j x ≤ ‖v x‖ * (‖P j x‖ * ‖torusPartial j v x‖) := by
      have hop : ‖ContinuousLinearMap.adjoint (P j x) (torusPartial j v x)‖ ≤
          ‖P j x‖ * ‖torusPartial j v x‖ := by
        calc _ ≤ ‖ContinuousLinearMap.adjoint (P j x)‖ * ‖torusPartial j v x‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = _ := by rw [LinearIsometryEquiv.norm_map]
      calc -Bt j x ≤ |Bt j x| := neg_le_abs _
        _ ≤ ‖v x‖ * ‖ContinuousLinearMap.adjoint (P j x) (torusPartial j v x)‖ :=
              abs_real_inner_le_norm (v x) _
        _ ≤ _ := mul_le_mul_of_nonneg_left hop (norm_nonneg _)
    have hE : Et j x ≤ ‖torusPartial j v x‖ * (‖Q j x‖ * ‖v x‖) := by
      have hop : ‖ContinuousLinearMap.adjoint (Q j x) (v x)‖ ≤ ‖Q j x‖ * ‖v x‖ := by
        calc _ ≤ ‖ContinuousLinearMap.adjoint (Q j x)‖ * ‖v x‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = _ := by rw [LinearIsometryEquiv.norm_map]
      calc Et j x ≤ |Et j x| := le_abs_self _
        _ ≤ ‖torusPartial j v x‖ * ‖ContinuousLinearMap.adjoint (Q j x) (v x)‖ :=
              abs_real_inner_le_norm (torusPartial j v x) _
        _ ≤ _ := mul_le_mul_of_nonneg_left hop (norm_nonneg _)
    rw [hN]
    nlinarith [sq_nonneg (‖torusPartial j v x‖ - (‖P j x‖ + ‖Q j x‖) * ‖v x‖)]
  have hRb (x : Torus2) : D x ≤ ‖R x‖ * ‖v x‖ ^ 2 := by
    have hop : ‖ContinuousLinearMap.adjoint (R x) (v x)‖ ≤ ‖R x‖ * ‖v x‖ := by
      calc _ ≤ ‖ContinuousLinearMap.adjoint (R x)‖ * ‖v x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = _ := by rw [LinearIsometryEquiv.norm_map]
    calc D x ≤ |D x| := le_abs_self _
      _ ≤ ‖v x‖ * ‖ContinuousLinearMap.adjoint (R x) (v x)‖ := abs_real_inner_le_norm (v x) _
      _ ≤ ‖v x‖ * (‖R x‖ * ‖v x‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg _)
      _ = ‖R x‖ * ‖v x‖ ^ 2 := by ring
  have hBound (x : Torus2) : G x ≤ -(1 / 2) * ∑ j, ‖torusPartial j v x‖ ^ 2 +
      ((1 / 2) * ∑ j, (‖P j x‖ + ‖Q j x‖) ^ 2 + ‖R x‖) * ‖v x‖ ^ 2 := by
    have h0 := hYoung 0 x
    have h1 := hYoung 1 x
    have h2 := hRb x
    simp only [G, Fin.sum_univ_two]
    linarith
  have hBdc : Continuous (fun x => -(1 / 2) * ∑ j, ‖torusPartial j v x‖ ^ 2 +
      ((1 / 2) * ∑ j, (‖P j x‖ + ‖Q j x‖) ^ 2 + ‖R x‖) * ‖v x‖ ^ 2) := by
    have hs := continuous_finsetSum Finset.univ fun j _ => (hdv j).norm.pow 2
    have hc := continuous_finsetSum Finset.univ fun j _ => ((hP j).norm.add (hQc j).norm).pow 2
    exact (continuous_const.mul hs).add
      (((continuous_const.mul hc).add hR.norm).mul (hvc.norm.pow 2))
  calc (∫ x, inner ℝ (v x) (divergenceFormAdjointOp P Q R v x))
      = ∫ x, (G x + (Z 0 x + Z 1 x) - (Y 0 x + Y 1 x)) :=
        integral_congr_ae (Filter.Eventually.of_forall hPt)
    _ = ∫ x, G x := by
        have hZsum : Integrable (fun x => Z 0 x + Z 1 x) := hI ((hZc 0).add (hZc 1))
        have hYsum : Integrable (fun x => Y 0 x + Y 1 x) := hI ((hYc 0).add (hYc 1))
        have hGZ : Integrable (fun x => G x + (Z 0 x + Z 1 x)) :=
          hI (hGc.add ((hZc 0).add (hZc 1)))
        rw [integral_sub hGZ hYsum, integral_add (hI hGc) hZsum,
          integral_add (hI (hZc 0)) (hI (hZc 1)), integral_add (hI (hYc 0)) (hI (hYc 1)),
          hZ 0, hZ 1, hY 0, hY 1]
        ring
    _ ≤ _ := integral_mono (hI hGc) (hI hBdc) hBound

end DivergenceForm

end YangMillsGlobal
