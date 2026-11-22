module

public import YangMillsGlobal.SYMHEps.UniquenessEstimates
public import YangMillsGlobal.Heat.FormalAdjoint
public import YangMillsGlobal.Heat.PositiveTimeDuality
public import YangMillsGlobal.Heat.PositiveTimeHigherTimeSpaceRegularity
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import YangMillsGlobal.Heat.PositiveTimeEvolution

/-!
# Difference identities and adjoint energy for smooth SYMH-ε slabs

Algebraic difference identities for the regularized SYMH right-hand sides
(`Yang-Mills_Global.tex` L1705–1720, `main:eq-SYMH-eps`) of two smooth configurations
`(A, Φ)` and `(A', Φ')` with the same background `B`, the same counterterms and the same
noise. These identities supply the coupled divergence-form operator for the duality argument
behind zero-time uniqueness. The adjoint energy on a positive slab controls the combined
squared norm and spatial dissipation on `WithLp 2 (OneFormVal 𝔤 × V)`.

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

theorem contDiff_torusPartial_of_contDiff_two {E : Type*} [NormedAddCommGroup E]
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
@[expose] noncomputable def symhHiggsDiffConnCoeff (S : YMHSetting n 𝔤 V)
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
@[expose] noncomputable def symhHiggsDiffHiggsCoeff (S : YMHSetting n 𝔤 V) (CΦ : V →ₗ[ℝ] V)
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
@[expose] noncomputable def symhCurrentDiffConnCoeff (S : YMHSetting n 𝔤 V) (Φ Φ' : Torus2 → V)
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
@[expose] noncomputable def symhCurrentDiffHiggsCoeff (S : YMHSetting n 𝔤 V)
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
@[expose] noncomputable def deturckDiffZerothComp (S : YMHSetting n 𝔤 V)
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
theorem integral_inner_torusPartial_add_eq_zero_unique {u w : Torus2 → E}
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
@[expose] noncomputable def divergenceFormAdjointOp (P Q : Fin 2 → Torus2 → E →L[ℝ] E)
    (R : Torus2 → E →L[ℝ] E) (v : Torus2 → E) (x : Torus2) : E :=
  flatLap v x - ∑ j, ContinuousLinearMap.adjoint (P j x) (torusPartial j v x)
    - ∑ j, torusPartial j (fun z => ContinuousLinearMap.adjoint (Q j z) (v z)) x
    + ContinuousLinearMap.adjoint (R x) (v x)

/-- Evaluate the divergence-form adjoint at a spatial point. -/
theorem divergenceFormAdjointOp_apply (P Q : Fin 2 → Torus2 → E →L[ℝ] E)
    (R : Torus2 → E →L[ℝ] E) (v : Torus2 → E) (x : Torus2) :
    divergenceFormAdjointOp P Q R v x =
      flatLap v x - ∑ j, ContinuousLinearMap.adjoint (P j x) (torusPartial j v x)
        - ∑ j, torusPartial j (fun z => ContinuousLinearMap.adjoint (Q j z) (v z)) x
        + ContinuousLinearMap.adjoint (R x) (v x) := rfl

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

/-- With `Bⱼ = Pⱼ + Qⱼ` and divergence-form potential `c = R − ∑ⱼ ∂ⱼ Qⱼ`, the spatial operator of
the time-reversed adjoint mild equation at reversed time `s` (in the form returned by
`exists_hasDerivAt_heatSlabMild`) is `divergenceFormAdjointOp` at the forward time `-s`. -/
theorem reversedAdjointHeatOp_eq_divergenceFormAdjointOp
    {P Q : ℝ → Fin 2 → Torus2 → E →L[ℝ] E} {R : ℝ → Torus2 → E →L[ℝ] E} {s : ℝ}
    (hP : ∀ j, ContDiff ℝ 1 (P (-s) j ∘ torusProj))
    (hQ : ∀ j, ContDiff ℝ 1 (Q (-s) j ∘ torusProj))
    {v : Torus2 → E} (hv : ContDiff ℝ 1 (v ∘ torusProj)) (x : Torus2) :
    (∑ j, torusPartial j (torusPartial j v) x) +
      ((∑ j, reversedAdjointDrift (fun j t y => P t j y + Q t j y) j s x
          (torusPartial j v x)) +
        (reversedAdjointPotential (fun j t y => P t j y + Q t j y)
            (fun t y => R t y - ∑ j, torusPartial j (Q t j) y) s x +
          ∑ j, torusPartial j (reversedAdjointDrift (fun j t y => P t j y + Q t j y) j s) x)
          (v x)) =
      divergenceFormAdjointOp (P (-s)) (Q (-s)) (R (-s)) v x := by
  have hB (j : Fin 2) : ContDiff ℝ 1 ((fun y => P (-s) j y + Q (-s) j y) ∘ torusProj) :=
    (hP j).add (hQ j)
  have hPot := reversedAdjointPotential_add_divergence
    (B := fun j t y => P t j y + Q t j y) (t := -s)
    (fun t y => R t y - ∑ j, torusPartial j (Q t j) y) hB x
  rw [neg_neg] at hPot
  have hQv (j : Fin 2) :
      torusPartial j (fun z => ContinuousLinearMap.adjoint (Q (-s) j z) (v z)) x =
        ContinuousLinearMap.adjoint (torusPartial j (Q (-s) j) x) (v x) +
          ContinuousLinearMap.adjoint (Q (-s) j x) (torusPartial j v x) := by
    have hQa : ContDiff ℝ 1
        ((fun z => ContinuousLinearMap.adjoint (Q (-s) j z)) ∘ torusProj) :=
      (uniqAdjointCLM (E := E)).contDiff.comp (hQ j)
    rw [torusPartial_clm_apply_unique hQa hv j x, torusPartial_adjoint_unique (hQ j) j x]
  rw [hPot]
  simp only [divergenceFormAdjointOp, flatLap, reversedAdjointDrift, neg_neg, hQv,
    Fin.sum_univ_two, map_add, map_sub, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
  abel

/-- Moving a divergence `∑ⱼ ∂ⱼ Dⱼ` out of the potential of the formal adjoint: divergence
coefficients `Pⱼ + Dⱼ`, drift coefficients `Qⱼ − Dⱼ`, potential `R`. No derivative of `D`
survives, so the energy estimate only sees `‖D‖`. -/
theorem divergenceFormAdjointOp_add_divergence {P Q D : Fin 2 → Torus2 → E →L[ℝ] E}
    {R : Torus2 → E →L[ℝ] E} {v : Torus2 → E}
    (hQ : ∀ j, ContDiff ℝ 1 (Q j ∘ torusProj)) (hD : ∀ j, ContDiff ℝ 1 (D j ∘ torusProj))
    (hv : ContDiff ℝ 1 (v ∘ torusProj)) (x : Torus2) :
    divergenceFormAdjointOp P Q (fun y => R y + ∑ j, torusPartial j (D j) y) v x =
      divergenceFormAdjointOp (fun j y => P j y + D j y) (fun j y => Q j y - D j y) R v x := by
  have hQa (j : Fin 2) :
      ContDiff ℝ 1 ((fun z => ContinuousLinearMap.adjoint (Q j z)) ∘ torusProj) :=
    (uniqAdjointCLM (E := E)).contDiff.comp (hQ j)
  have hDa (j : Fin 2) :
      ContDiff ℝ 1 ((fun z => ContinuousLinearMap.adjoint (D j z)) ∘ torusProj) :=
    (uniqAdjointCLM (E := E)).contDiff.comp (hD j)
  have hQv (j : Fin 2) :
      ContDiff ℝ 1 ((fun z => ContinuousLinearMap.adjoint (Q j z) (v z)) ∘ torusProj) :=
    (hQa j).clm_apply hv
  have hDv (j : Fin 2) :
      ContDiff ℝ 1 ((fun z => ContinuousLinearMap.adjoint (D j z) (v z)) ∘ torusProj) :=
    (hDa j).clm_apply hv
  have hFlux (j : Fin 2) :
      torusPartial j (fun z => ContinuousLinearMap.adjoint (Q j z - D j z) (v z)) x =
        torusPartial j (fun z => ContinuousLinearMap.adjoint (Q j z) (v z)) x -
          (ContinuousLinearMap.adjoint (torusPartial j (D j) x) (v x) +
            ContinuousLinearMap.adjoint (D j x) (torusPartial j v x)) := by
    have hfun : (fun z => ContinuousLinearMap.adjoint (Q j z - D j z) (v z)) =
        fun z => ContinuousLinearMap.adjoint (Q j z) (v z) -
          ContinuousLinearMap.adjoint (D j z) (v z) := by
      funext z
      rw [map_sub, ContinuousLinearMap.sub_apply]
    rw [hfun, torusPartial_sub_of_contDiff_unique (hQv j) (hDv j) j x,
      torusPartial_clm_apply_unique (hDa j) hv j x, torusPartial_adjoint_unique (hD j) j x]
  simp only [divergenceFormAdjointOp, hFlux, Fin.sum_univ_two, map_add,
    ContinuousLinearMap.add_apply]
  abel

/-- With `Bⱼ = Pⱼ + Qⱼ` and `c = R − ∑ⱼ ∂ⱼ Qⱼ`, the classical operator of the lifted mild equation
is `divergenceFormOp`; both product rules `∂ⱼ(Pⱼ u)` and `∂ⱼ(Pⱼ + Qⱼ)` are used. -/
theorem torusDivergenceHeatOperator_eq_divergenceFormOp
    {P Q : ℝ → Fin 2 → Torus2 → E →L[ℝ] E} {R : ℝ → Torus2 → E →L[ℝ] E} {t : ℝ}
    (hP : ∀ j, ContDiff ℝ 1 (P t j ∘ torusProj)) (hQ : ∀ j, ContDiff ℝ 1 (Q t j ∘ torusProj))
    {u : Torus2 → E} (hu : ContDiff ℝ 1 (u ∘ torusProj)) (x : Torus2) :
    torusDivergenceHeatOperator (fun j t y => P t j y + Q t j y)
        (fun t y => R t y - ∑ j, torusPartial j (Q t j) y) t u x =
      divergenceFormOp (P t) (Q t) (R t) u x := by
  have hPu (j : Fin 2) : torusPartial j (fun z => P t j z (u z)) x =
      torusPartial j (P t j) x (u x) + P t j x (torusPartial j u x) :=
    torusPartial_clm_apply_unique (hP j) hu j x
  have hPQ (j : Fin 2) : torusPartial j (fun y => P t j y + Q t j y) x =
      torusPartial j (P t j) x + torusPartial j (Q t j) x :=
    torusPartial_add_of_contDiff_unique (hP j) (hQ j) j x
  simp only [torusDivergenceHeatOperator, divergenceFormOp, flatLap, hPu, hPQ,
    Fin.sum_univ_two, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
  abel

end DivergenceForm


section SlabEnergy

open Filter MeasureTheory Set

private theorem hasDerivAt_slabPrimitive_unique {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) {r : ℝ} (hr : r ∈ Ioo a b) :
    HasDerivAt (fun t => ∫ v in a..t, f v) (f r) r := by
  let F : C(Icc a b, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hf⟩
  let g := IccExtend hab F
  have hgc : Continuous g := F.continuous.Icc_extend'
  have hg (v : ℝ) (hv : v ∈ Icc a b) : g v = f v := by
    rw [show g = IccExtend hab F from rfl, IccExtend_of_mem _ _ hv]
    rfl
  have hpre := intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable a r)
    hgc.aestronglyMeasurable.stronglyMeasurableAtFilter hgc.continuousAt
  rw [hg r (Ioo_subset_Icc_self hr)] at hpre
  refine hpre.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le ht.1.le] at hv
  exact (hg v ⟨hv.1, hv.2.trans ht.2.le⟩).symm

private theorem continuousOn_slabPrimitive_unique {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun t => ∫ v in a..t, f v) (Icc a b) := by
  have hI : IntegrableOn f (uIcc a b) volume := by
    rw [uIcc_of_le hab]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      (hf.intervalIntegrable_of_Icc hab)
  simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hI

private theorem slabEnergy_integratingFactor_endpoint {a b : ℝ} (hab : a < b)
    {e de d β : ℝ → ℝ} (he : ContinuousOn e (Icc a b)) (hd : ContinuousOn d (Icc a b))
    (hβ : ContinuousOn β (Icc a b)) (hdn : ∀ r ∈ Icc a b, 0 ≤ d r)
    (hβn : ∀ r ∈ Icc a b, 0 ≤ β r) (hde : ∀ r ∈ Ioo a b, HasDerivAt e (de r) r)
    (hineq : ∀ r ∈ Ioo a b, de r + d r ≤ β r * e r) :
    e b + ∫ r in a..b, d r ≤ Real.exp (∫ r in a..b, β r) * e a := by
  let P (r : ℝ) := e r + ∫ v in a..r, d v
  let M (r : ℝ) := Real.exp (-∫ v in a..r, β v)
  have hPc : ContinuousOn P (Icc a b) := he.add (continuousOn_slabPrimitive_unique hab.le hd)
  have hMc : ContinuousOn M (Icc a b) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_slabPrimitive_unique hab.le hβ).neg
  have hProd (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt (fun v => M v * P v) (M r * (de r + d r - β r * P r)) r := by
    have hPd : HasDerivAt P (de r + d r) r :=
      (hde r hr).add (hasDerivAt_slabPrimitive_unique hab.le hd hr)
    have hMd : HasDerivAt M (M r * -(β r)) r :=
      (hasDerivAt_slabPrimitive_unique hab.le hβ hr).neg.exp
    convert hMd.mul hPd using 1
    ring
  have hAnti : AntitoneOn (fun r => M r * P r) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) (hMc.mul hPc)
    · intro r hr
      rw [interior_Icc] at hr
      exact (hProd r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      change deriv (fun v => M v * P v) r ≤ 0
      rw [(hProd r hr).deriv]
      have hdi : 0 ≤ ∫ v in a..r, d v :=
        intervalIntegral.integral_nonneg hr.1.le (fun v hv =>
          hdn v (Icc_subset_Icc_right hr.2.le hv))
      have heP : e r ≤ P r := by dsimp [P]; linarith
      have hβP := mul_le_mul_of_nonneg_left heP (hβn r (Ioo_subset_Icc_self hr))
      have hi := hineq r hr
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith)
  have hb := hAnti (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  have ha : M a * P a = e a := by simp [M, P]
  change M b * P b ≤ M a * P a at hb
  rw [ha] at hb
  calc
    e b + ∫ r in a..b, d r = P b := rfl
    _ = Real.exp (∫ r in a..b, β r) * (M b * P b) := by
      rw [← mul_assoc, show M b = Real.exp (-∫ r in a..b, β r) from rfl,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)

/-- Integrating-factor energy inequality on a closed slab. -/
theorem slabEnergy_integratingFactor_le {a b : ℝ}
    {e de d β : ℝ → ℝ} (he : ContinuousOn e (Icc a b)) (hd : ContinuousOn d (Icc a b))
    (hβ : ContinuousOn β (Icc a b)) (hdn : ∀ r ∈ Icc a b, 0 ≤ d r)
    (hβn : ∀ r ∈ Icc a b, 0 ≤ β r) (hde : ∀ r ∈ Ioo a b, HasDerivAt e (de r) r)
    (hineq : ∀ r ∈ Ioo a b, de r + d r ≤ β r * e r) (t : ℝ) (ht : t ∈ Icc a b) :
    e t + ∫ r in a..t, d r ≤ Real.exp (∫ r in a..t, β r) * e a := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h
    simp
  · have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hsubo : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2
    exact slabEnergy_integratingFactor_endpoint h (he.mono hsub) (hd.mono hsub) (hβ.mono hsub)
      (fun r hr => hdn r (hsub hr)) (fun r hr => hβn r (hsub hr))
      (fun r hr => hde r (hsubo hr)) (fun r hr => hineq r (hsubo hr))

end SlabEnergy

section AdjointTimeEnergy

open Filter MeasureTheory Set
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniform time-slice form of the checked adjoint estimate. -/
theorem two_integral_inner_divergenceFormAdjointOp_add_le {P Q : Fin 2 → Torus2 → E →L[ℝ] E}
    {R : Torus2 → E →L[ℝ] E} {v : Torus2 → E}
    (hP : ∀ j, Continuous (P j)) (hQ : ∀ j, ContDiff ℝ 1 (Q j ∘ torusProj))
    (hR : Continuous R) (hv : ContDiff ℝ 2 (v ∘ torusProj)) {k : ℝ}
    (hk : ∀ x, (1 / 2) * ∑ j, (‖P j x‖ + ‖Q j x‖) ^ 2 + ‖R x‖ ≤ k) :
    2 * (∫ x, inner ℝ (v x) (divergenceFormAdjointOp P Q R v x)) +
        ∫ x, ∑ j, ‖torusPartial j v x‖ ^ 2 ≤
      2 * k * ∫ x, ‖v x‖ ^ 2 := by
  have hmain := integral_inner_divergenceFormAdjointOp_le hP hQ hR hv
  have hv₁ : ContDiff ℝ 1 (v ∘ torusProj) := hv.of_le (by simp)
  have hvc := continuous_of_continuous_comp_torusProj hv.continuous
  have hI {f : Torus2 → ℝ} (hf : Continuous f) : Integrable f volume :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hS : Continuous (fun x => ∑ j, ‖torusPartial j v x‖ ^ 2) :=
    continuous_finsetSum _ fun j _ => (continuous_torusPartial hv₁ j).norm.pow 2
  have hN : Continuous (fun x => ‖v x‖ ^ 2) := hvc.norm.pow 2
  have hQc (j : Fin 2) := continuous_of_continuous_comp_torusProj (hQ j).continuous
  have hK : Continuous (fun x => (1 / 2) * ∑ j, (‖P j x‖ + ‖Q j x‖) ^ 2 + ‖R x‖) :=
    (continuous_const.mul (continuous_finsetSum _ fun j _ =>
      ((hP j).norm.add (hQc j).norm).pow 2)).add hR.norm
  have hA : Continuous (fun x => -(1 / 2) * ∑ j, ‖torusPartial j v x‖ ^ 2) :=
    continuous_const.mul hS
  have hB : Continuous (fun x => k * ‖v x‖ ^ 2) := continuous_const.mul hN
  have hmono : (∫ x, (-(1 / 2) * ∑ j, ‖torusPartial j v x‖ ^ 2 +
        ((1 / 2) * ∑ j, (‖P j x‖ + ‖Q j x‖) ^ 2 + ‖R x‖) * ‖v x‖ ^ 2)) ≤
      ∫ x, (-(1 / 2) * ∑ j, ‖torusPartial j v x‖ ^ 2 + k * ‖v x‖ ^ 2) :=
    integral_mono (hI (hA.add (hK.mul hN))) (hI (hA.add hB))
      (fun x => add_le_add_right (mul_le_mul_of_nonneg_right (hk x) (sq_nonneg ‖v x‖)) _)
  rw [integral_add (hI hA) (hI hB), integral_const_mul, integral_const_mul] at hmono
  linarith

/- Copied from the private `hasDerivAt_rowIntegral`
(`Heat/CurvatureKernelRowEnergy.lean`, L54–75). -/
theorem hasDerivAt_sliceIntegral_unique {a b : ℝ} {f df : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun q : Icc a b × Torus2 => f q.1 q.2))
    (hdf : Continuous (fun q : Icc a b × Torus2 => df q.1 q.2))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => f s x) (df t x) t)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ x, f s x) (∫ x, df t x) t := by
  let I := Icc a b
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcont (g : ℝ → Torus2 → ℝ) (hg : Continuous (fun q : I × Torus2 => g q.1 q.2))
      (s : ℝ) (hs : s ∈ I) : Continuous (g s) :=
    hg.comp (continuous_const (y := (⟨s, hs⟩ : I)) |>.prodMk continuous_id)
  obtain ⟨L, hL⟩ := isCompact_univ.bddAbove_image hdf.norm.continuousOn
  have hneigh : ∀ᶠ s in 𝓝 t, s ∈ Ioo a b := Ioo_mem_nhds ht.1 ht.2
  have htI : t ∈ I := Ioo_subset_Icc_self ht
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (f s) (volume : Measure Torus2) :=
    hneigh.mono fun s hs => (hcont f hf s (Ioo_subset_Icc_self hs)).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hneigh hm
    ((hcont f hf t htI).integrable_of_hasCompactSupport (.of_compactSpace _))
    (hcont df hdf t htI).aestronglyMeasurable
    (Eventually.of_forall fun x s hs =>
      hL ⟨(⟨s, Ioo_subset_Icc_self hs⟩, x), mem_univ _, rfl⟩)
    (integrable_const L) (Eventually.of_forall fun x s hs => hd s hs x)).2

/-- Time derivative of the integrated squared norm on a closed slab, for a field with a jointly
continuous time derivative `g`. -/
theorem hasDerivAt_integral_norm_sq_of_slab {a b : ℝ} {v g : ℝ → Torus2 → E}
    (hv : Continuous (fun q : Icc a b × Torus2 => v q.1 q.2))
    (hg : Continuous (fun q : Icc a b × Torus2 => g q.1 q.2))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => v s x) (g t x) t)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ x, ‖v s x‖ ^ 2) (2 * ∫ x, inner ℝ (v t x) (g t x)) t := by
  have h := hasDerivAt_sliceIntegral_unique (f := fun s x => ‖v s x‖ ^ 2)
    (df := fun s x => 2 * inner ℝ (v s x) (g s x)) (hv.norm.pow 2)
    (continuous_const.mul (hv.inner hg)) (fun s hs x => (hd s hs x).norm_sq) ht
  simp only [integral_const_mul] at h
  exact h

/-- The energy derivative along the time-reversed adjoint equation `∂ₛ v = L*ₛ vₛ`, given
joint continuity of the adjoint field. -/
theorem hasDerivAt_integral_norm_sq_divergenceFormAdjointOp {a b : ℝ}
    {P Q : ℝ → Fin 2 → Torus2 → E →L[ℝ] E} {R : ℝ → Torus2 → E →L[ℝ] E}
    {v : ℝ → Torus2 → E}
    (hv : Continuous (fun q : Icc a b × Torus2 => v q.1 q.2))
    (hL : Continuous (fun q : Icc a b × Torus2 =>
      divergenceFormAdjointOp (P q.1) (Q q.1) (R q.1) (v q.1) q.2))
    (hpde : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => v s x)
      (divergenceFormAdjointOp (P t) (Q t) (R t) (v t) x) t)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ x, ‖v s x‖ ^ 2)
      (2 * ∫ x, inner ℝ (v t x) (divergenceFormAdjointOp (P t) (Q t) (R t) (v t) x)) t :=
  hasDerivAt_integral_norm_sq_of_slab
    (g := fun s x => divergenceFormAdjointOp (P s) (Q s) (R s) (v s) x) hv hL hpde ht

/-- The formal adjoint along a smooth closed slab is jointly continuous,
including at the two time faces. -/
theorem continuous_divergenceFormAdjointOp_slab {a b : ℝ} (hab : a < b)
    {P Q : ℝ → Fin 2 → Torus2 → E →L[ℝ] E} {R : ℝ → Torus2 → E →L[ℝ] E}
    {v : ℝ → Torus2 → E}
    (hP : ∀ j, ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => P q.1 j (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hQ : ∀ j, ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => Q q.1 j (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hR : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => R q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hv : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => v q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) :
    Continuous (fun q : Icc a b × Torus2 =>
      divergenceFormAdjointOp (P q.1) (Q q.1) (R q.1) (v q.1) q.2) := by
  let adjoint : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hv₁ := hv.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hvc := continuous_torusLift_slab (f := v) hv.continuousOn
  have hPartial (j : Fin 2) :=
    contDiffOn_torusPartial_lift (f := v) hab (m := 1)
      (by simpa only [one_add_one_eq_two] using hv) j
  have hLap : Continuous (fun q : Icc a b × Torus2 => flatLap (v q.1) q.2) := by
    unfold flatLap
    refine continuous_finsetSum _ fun j _ => ?_
    have h := contDiffOn_torusPartial_lift (f := fun r => torusPartial j (v r)) hab (m := 0)
      (by simpa only [zero_add] using hPartial j) j
    exact continuous_torusLift_slab (f := fun r => torusPartial j (torusPartial j (v r)))
      h.continuousOn
  have hDrift : Continuous (fun q : Icc a b × Torus2 =>
      ∑ j, ContinuousLinearMap.adjoint (P q.1 j q.2) (torusPartial j (v q.1) q.2)) := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact (adjoint.continuous.comp (continuous_torusLift_slab (f := fun r => P r j) (hP j)))
      |>.clm_apply (continuous_torusLift_slab (f := fun r => torusPartial j (v r))
        (hPartial j).continuousOn)
  have hFlux : Continuous (fun q : Icc a b × Torus2 =>
      ∑ j, torusPartial j (fun y => ContinuousLinearMap.adjoint (Q q.1 j y) (v q.1 y)) q.2) := by
    refine continuous_finsetSum _ fun j _ => ?_
    let flux (r : ℝ) (x : Torus2) := ContinuousLinearMap.adjoint (Q r j x) (v r x)
    have hFlux₁ : ContDiffOn ℝ 1
        (fun q : ℝ × (Fin 2 → ℝ) => flux q.1 (torusProj q.2)) (Icc a b ×ˢ univ) :=
      (adjoint.contDiff.comp_contDiffOn (hQ j)).clm_apply hv₁
    have h := contDiffOn_torusPartial_lift (f := flux) hab (m := 0)
      (by simpa only [zero_add] using hFlux₁) j
    exact continuous_torusLift_slab (f := fun r => torusPartial j (flux r)) h.continuousOn
  have hZeroth : Continuous (fun q : Icc a b × Torus2 =>
      ContinuousLinearMap.adjoint (R q.1 q.2) (v q.1 q.2)) :=
    (adjoint.continuous.comp (continuous_torusLift_slab (f := R) hR)).clm_apply hvc
  apply (((hLap.sub hDrift).sub hFlux).add hZeroth).congr
  intro q
  simp only [divergenceFormAdjointOp, Pi.sub_apply, Pi.add_apply]

private theorem continuousOn_adjoint_sliceIntegral {a b : ℝ} {f : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun q : Icc a b × Torus2 => f q.1 q.2)) :
    ContinuousOn (fun t => ∫ x, f t x) (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun t : Icc a b => ∫ x, f t x)
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ) (f := fun (t : Icc a b) x => f t x)
    hf isCompact_univ

/-- Energy and time-integrated gradient dissipation for a smooth solution
of the time-reversed divergence-form adjoint equation on a closed slab. -/
theorem integral_norm_sq_add_dissipation_le_of_divergenceFormAdjointOp {a b : ℝ} (hab : a < b)
    {P Q : ℝ → Fin 2 → Torus2 → E →L[ℝ] E} {R : ℝ → Torus2 → E →L[ℝ] E}
    {v : ℝ → Torus2 → E} {k : ℝ → ℝ}
    (hP : ∀ j, ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => P q.1 j (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hQ : ∀ j, ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => Q q.1 j (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hR : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => R q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hv : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => v q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hk : ContinuousOn k (Icc a b))
    (hkBound : ∀ r ∈ Icc a b, ∀ x,
      (1 / 2) * ∑ j, (‖P r j x‖ + ‖Q r j x‖) ^ 2 + ‖R r x‖ ≤ k r)
    (hpde : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => v s x)
      (divergenceFormAdjointOp (P r) (Q r) (R r) (v r) x) r)
    {t : ℝ} (ht : t ∈ Icc a b) :
    (∫ x, ‖v t x‖ ^ 2) + (∫ r in a..t, ∫ x, ∑ j, ‖torusPartial j (v r) x‖ ^ 2) ≤
      Real.exp (∫ r in a..t, 2 * k r) * ∫ x, ‖v a x‖ ^ 2 := by
  have hvC := continuous_torusLift_slab (f := v) hv.continuousOn
  have hP' (j : Fin 2) := continuous_torusLift_slab (f := fun r => P r j) (hP j)
  have hR' := continuous_torusLift_slab (f := R) hR
  have hD (j : Fin 2) : Continuous (fun q : Icc a b × Torus2 =>
      torusPartial j (v q.1) q.2) := by
    have h := contDiffOn_torusPartial_lift (f := v) hab (m := 1)
      (by simpa only [one_add_one_eq_two] using hv) j
    exact continuous_torusLift_slab (f := fun r => torusPartial j (v r)) h.continuousOn
  have hAdj := continuous_divergenceFormAdjointOp_slab hab hP hQ hR hv
  refine slabEnergy_integratingFactor_le
    (continuousOn_adjoint_sliceIntegral (f := fun r x => ‖v r x‖ ^ 2) (hvC.norm.pow 2))
    (continuousOn_adjoint_sliceIntegral
      (f := fun r x => ∑ j, ‖torusPartial j (v r) x‖ ^ 2)
      (continuous_finsetSum _ fun j _ => (hD j).norm.pow 2))
    (continuousOn_const.mul hk)
    (fun r _ => integral_nonneg fun x => Finset.sum_nonneg fun j _ => sq_nonneg _)
    (fun r hr => mul_nonneg zero_le_two
      ((add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => sq_nonneg _))
        (norm_nonneg (R r 0))).trans (hkBound r hr 0)))
    (fun r hr => hasDerivAt_integral_norm_sq_divergenceFormAdjointOp hvC hAdj hpde hr)
    (fun r hr => ?_) t ht
  have hr' := Ioo_subset_Icc_self hr
  exact two_integral_inner_divergenceFormAdjointOp_add_le
    (fun j => (hP' j).comp
      (continuous_const (y := (⟨r, hr'⟩ : Icc a b)) |>.prodMk continuous_id))
    (fun j => contDiff_torusLift_slice (f := fun s => Q s j) (hQ j) hr')
    (hR'.comp (continuous_const (y := (⟨r, hr'⟩ : Icc a b)) |>.prodMk continuous_id))
    (contDiff_torusLift_slice (f := v) hv hr') (hkBound r hr')

end AdjointTimeEnergy

/-! ### The coupled smooth-slab difference in divergence form -/

section SymhCoupledDifference

private theorem torusPartial_clm_comp_coupled {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {f : Torus2 → F} (hf : ContDiff ℝ 1 (f ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => L (f y)) x = L (torusPartial j f x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hd := hf.differentiable (by simp) y
  have h := L.hasFDerivAt.comp y hd.hasFDerivAt
  change HasFDerivAt ((fun z => L (f z)) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, h.fderiv, torusPartial_torusProj hd]
  rfl

private theorem flatLap_clm_comp_coupled {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {f : Torus2 → F} (hf : ContDiff ℝ 2 (f ∘ torusProj)) (x : Torus2) :
    flatLap (fun y => L (f y)) x = L (flatLap f x) := by
  have h₁ (j : Fin 2) : torusPartial j (fun y => L (f y)) = fun y => L (torusPartial j f y) :=
    funext fun y => torusPartial_clm_comp_coupled L (hf.of_le (by norm_num)) j y
  simp only [flatLap, h₁, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact torusPartial_clm_comp_coupled L (contDiff_torusPartial_of_contDiff_two hf j) j x

/-- Lift a linear map to the Hilbert product on `𝔤² × V`. The product norm gives the
combined squared energy of the connection and Higgs components and defines the adjoint. -/
noncomputable def symhDiffLift (T : OneFormVal 𝔤 × V →ₗ[ℝ] OneFormVal 𝔤 × V) :
    WithLp 2 (OneFormVal 𝔤 × V) →L[ℝ] WithLp 2 (OneFormVal 𝔤 × V) :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℝ (OneFormVal 𝔤 × V)).symm.toLinearMap ∘ₗ T ∘ₗ
      (WithLp.linearEquiv 2 ℝ (OneFormVal 𝔤 × V)).toLinearMap)

theorem symhDiffLift_apply (T : OneFormVal 𝔤 × V →ₗ[ℝ] OneFormVal 𝔤 × V)
    (e : WithLp 2 (OneFormVal 𝔤 × V)) :
    symhDiffLift T e = WithLp.toLp 2 (T (WithLp.ofLp e)) := by
  unfold symhDiffLift
  rfl

/-- `c ↦ (c e_j, 0)`. -/
noncomputable def symhDiffSingleCLM (j : Fin 2) : 𝔤 →L[ℝ] WithLp 2 (OneFormVal 𝔤 × V) :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℝ (OneFormVal 𝔤 × V)).symm.toLinearMap ∘ₗ
      LinearMap.inl ℝ (OneFormVal 𝔤) V ∘ₗ
      (WithLp.linearEquiv 2 ℝ (∀ _ : Fin 2, 𝔤)).symm.toLinearMap ∘ₗ
      LinearMap.single ℝ (fun _ : Fin 2 => 𝔤) j)

theorem symhDiffSingleCLM_apply (j : Fin 2) (c : 𝔤) :
    symhDiffSingleCLM (V := V) j c =
      WithLp.toLp 2 ((WithLp.toLp 2 (Pi.single j c) : OneFormVal 𝔤), (0 : V)) := by
  unfold symhDiffSingleCLM
  rfl

/-- The background flux `a ↦ ∑_j [a_j, B_j(x)]`. -/
@[expose] noncomputable def symhDiffFluxLM (S : YMHSetting n 𝔤 V) (B : Torus2 → OneFormVal 𝔤)
    (x : Torus2) : OneFormVal 𝔤 →ₗ[ℝ] 𝔤 where
  toFun a := ∑ j : Fin 2, S.bracket (a j) (B x j)
  map_add' a b := by
    simp only [PiLp.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [PiLp.smul_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply,
      Finset.smul_sum]

/-- Divergence coefficient `P_j(x)(a, w) = (−(∑_i [a_i, B_i(x)]) e_j, 0)`. -/
@[expose] noncomputable def symhDiffDivCoeff (S : YMHSetting n 𝔤 V) (B : Torus2 → OneFormVal 𝔤)
    (j : Fin 2) (x : Torus2) :
    WithLp 2 (OneFormVal 𝔤 × V) →L[ℝ] WithLp 2 (OneFormVal 𝔤 × V) :=
  (-symhDiffSingleCLM j).comp (LinearMap.toContinuousLinearMap
    (symhDiffFluxLM S B x ∘ₗ LinearMap.fst ℝ (OneFormVal 𝔤) V ∘ₗ
      (WithLp.linearEquiv 2 ℝ (OneFormVal 𝔤 × V)).toLinearMap))

/-- Diagonal drift component `(c, z) ↦ 2 [A'_m, c_k]`. -/
noncomputable def symhDiffDriftDiagComp (S : YMHSetting n 𝔤 V) (A' : Torus2 → OneFormVal 𝔤)
    (m k : Fin 2) (x : Torus2) : OneFormVal 𝔤 × V →ₗ[ℝ] 𝔤 where
  toFun p := (2 : ℝ) • S.bracket (A' x m) (p.1 k)
  map_add' p q := by simp only [Prod.fst_add, PiLp.add_apply, map_add, smul_add]
  map_smul' c p := by
    simp only [Prod.smul_fst, PiLp.smul_apply, map_smul, RingHom.id_apply]
    rw [smul_comm c (2 : ℝ)]

/-- Trace drift `(c, z) ↦ −∑_i [A'_i, c_i] + 𝐁(Φ' ⊗ z)`, placed in component `m` of `Q_m`. -/
noncomputable def symhDiffDriftTrace (S : YMHSetting n 𝔤 V) (A' : Torus2 → OneFormVal 𝔤)
    (Φ' : Torus2 → V) (x : Torus2) : OneFormVal 𝔤 × V →ₗ[ℝ] 𝔤 where
  toFun p := -(∑ i : Fin 2, S.bracket (A' x i) (p.1 i)) + bil S (Φ' x ⊗ₜ[ℝ] p.2)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, map_add, Finset.sum_add_distrib,
      TensorProduct.tmul_add, neg_add]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, map_smul,
      TensorProduct.tmul_smul, RingHom.id_apply, ← Finset.smul_sum, smul_add, smul_neg]

/-- Drift coefficient `Q_m(x)`. -/
noncomputable def symhDiffDriftCoeff (S : YMHSetting n 𝔤 V) (A' : Torus2 → OneFormVal 𝔤)
    (Φ' : Torus2 → V) (m : Fin 2) (x : Torus2) :
    WithLp 2 (OneFormVal 𝔤 × V) →L[ℝ] WithLp 2 (OneFormVal 𝔤 × V) :=
  symhDiffLift (LinearMap.prod
    ((WithLp.linearEquiv 2 ℝ (∀ _ : Fin 2, 𝔤)).symm.toLinearMap ∘ₗ
      (LinearMap.pi (fun k => symhDiffDriftDiagComp S A' m k x) +
        LinearMap.single ℝ (fun _ : Fin 2 => 𝔤) m ∘ₗ symhDiffDriftTrace S A' Φ' x))
    ((2 : ℝ) • ((S.ρStar (A' x m) : V →ₗ[ℝ] V) ∘ₗ LinearMap.snd ℝ (OneFormVal 𝔤) V)))

theorem symhDiffDriftCoeff_apply (S : YMHSetting n 𝔤 V) (A' : Torus2 → OneFormVal 𝔤)
    (Φ' : Torus2 → V) (m : Fin 2) (x : Torus2) (c : OneFormVal 𝔤) (z : V) :
    symhDiffDriftCoeff S A' Φ' m x (WithLp.toLp 2 (c, z)) =
      WithLp.toLp 2 ((WithLp.toLp 2 (fun k => (2 : ℝ) • S.bracket (A' x m) (c k) +
          Pi.single (M := fun _ : Fin 2 => 𝔤) m
            (-(∑ i : Fin 2, S.bracket (A' x i) (c i)) + bil S (Φ' x ⊗ₜ[ℝ] z)) k) :
            OneFormVal 𝔤),
        (2 : ℝ) • S.ρStar (A' x m) z) := by
  unfold symhDiffDriftCoeff symhDiffDriftDiagComp symhDiffDriftTrace
  rw [symhDiffLift_apply]
  rfl

/-- Zeroth-order connection component `k` of the coupled difference. -/
@[expose] noncomputable def symhConnDiffZerothComp (S : YMHSetting n 𝔤 V) (CA : 𝔤 →ₗ[ℝ] 𝔤)
    (A A' B : Torus2 → OneFormVal 𝔤) (Φ Φ' : Torus2 → V) (k : Fin 2) (x : Torus2) :
    OneFormVal 𝔤 × V →ₗ[ℝ] 𝔤 where
  toFun p := deturckDiffZerothComp S A A' k x p.1
      - (S.bracket (p.1 k) (divFlat B x + ∑ j : Fin 2, S.bracket (A x j) (B x j))
        + S.bracket (A' x k) (∑ j : Fin 2, S.bracket (p.1 j) (B x j)))
      + symhCurrentDiffZeroth S A A' Φ Φ' k x p + CA (p.1 k)
  map_add' p q := by
    simp only [Prod.fst_add, PiLp.add_apply, map_add, LinearMap.add_apply,
      Finset.sum_add_distrib]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, PiLp.smul_apply, map_smul, LinearMap.smul_apply,
      RingHom.id_apply, ← Finset.smul_sum, smul_add, smul_sub]

/-- Zeroth-order coefficient `R(x)` of the coupled difference. -/
noncomputable def symhDiffZerothCoeff (S : YMHSetting n 𝔤 V) (CA : 𝔤 →ₗ[ℝ] 𝔤)
    (CΦ : V →ₗ[ℝ] V) (A A' B : Torus2 → OneFormVal 𝔤) (Φ Φ' : Torus2 → V) (x : Torus2) :
    WithLp 2 (OneFormVal 𝔤 × V) →L[ℝ] WithLp 2 (OneFormVal 𝔤 × V) :=
  symhDiffLift (LinearMap.prod
    ((WithLp.linearEquiv 2 ℝ (∀ _ : Fin 2, 𝔤)).symm.toLinearMap ∘ₗ
      LinearMap.pi (fun k => symhConnDiffZerothComp S CA A A' B Φ Φ' k x))
    (symhHiggsDiffZeroth S CΦ A A' B Φ Φ' x : OneFormVal 𝔤 × V →ₗ[ℝ] V))

theorem symhDiffZerothCoeff_apply (S : YMHSetting n 𝔤 V) (CA : 𝔤 →ₗ[ℝ] 𝔤)
    (CΦ : V →ₗ[ℝ] V) (A A' B : Torus2 → OneFormVal 𝔤) (Φ Φ' : Torus2 → V) (x : Torus2)
    (a : OneFormVal 𝔤) (w : V) :
    symhDiffZerothCoeff S CA CΦ A A' B Φ Φ' x (WithLp.toLp 2 (a, w)) =
      WithLp.toLp 2 ((WithLp.toLp 2
          (fun k => symhConnDiffZerothComp S CA A A' B Φ Φ' k x (a, w)) :
          OneFormVal 𝔤),
        symhHiggsDiffZeroth S CΦ A A' B Φ Φ' x (a, w)) := by
  unfold symhDiffZerothCoeff
  rw [symhDiffLift_apply]
  rfl

/-- The coupled difference of the regularized SYMH right-hand sides (`main:eq-SYMH-eps`,
L1709–1711) of two smooth configurations with common background, counterterms and noise, as a
divergence-form operator on `(A − A', Φ − Φ')`. This gives the coefficients for smooth-slab
duality. -/
theorem symhEpsRhs_sub_eq_divergenceFormOp (S : YMHSetting n 𝔤 V) (CA : 𝔤 →ₗ[ℝ] 𝔤)
    (CΦ : V →ₗ[ℝ] V) {A A' B : Torus2 → OneFormVal 𝔤} {Φ Φ' : Torus2 → V}
    (ξ : Torus2 → OneFormVal 𝔤) (ζ : Torus2 → V)
    (hA : ContDiff ℝ 2 (A ∘ torusProj)) (hA' : ContDiff ℝ 2 (A' ∘ torusProj))
    (hB : ContDiff ℝ 2 (B ∘ torusProj))
    (hΦ : ContDiff ℝ 2 (Φ ∘ torusProj)) (hΦ' : ContDiff ℝ 2 (Φ' ∘ torusProj)) (x : Torus2) :
    WithLp.toLp 2 (symhEpsRhsConn S CA A B Φ ξ x - symhEpsRhsConn S CA A' B Φ' ξ x,
        symhEpsRhsHiggs S CΦ A B Φ ζ x - symhEpsRhsHiggs S CΦ A' B Φ' ζ x) =
      divergenceFormOp (symhDiffDivCoeff S B) (symhDiffDriftCoeff S A' Φ')
        (symhDiffZerothCoeff S CA CΦ A A' B Φ Φ')
        (fun y => WithLp.toLp 2 (A y - A' y, Φ y - Φ' y)) x := by
  let fstC : WithLp 2 (OneFormVal 𝔤 × V) →L[ℝ] OneFormVal 𝔤 :=
    LinearMap.toContinuousLinearMap (WithLp.fstₗ 2 ℝ (OneFormVal 𝔤) V)
  let sndC : WithLp 2 (OneFormVal 𝔤 × V) →L[ℝ] V :=
    LinearMap.toContinuousLinearMap (WithLp.sndₗ 2 ℝ (OneFormVal 𝔤) V)
  have key (e : WithLp 2 (OneFormVal 𝔤 × V)) : e = WithLp.toLp 2 (fstC e, sndC e) := rfl
  have hA₁ : ContDiff ℝ 1 (A ∘ torusProj) := hA.of_le (by norm_num)
  have hA'₁ : ContDiff ℝ 1 (A' ∘ torusProj) := hA'.of_le (by norm_num)
  have hB₁ : ContDiff ℝ 1 (B ∘ torusProj) := hB.of_le (by norm_num)
  have hΦ₁ : ContDiff ℝ 1 (Φ ∘ torusProj) := hΦ.of_le (by norm_num)
  have hΦ'₁ : ContDiff ℝ 1 (Φ' ∘ torusProj) := hΦ'.of_le (by norm_num)
  have ha : ContDiff ℝ 2 ((fun y => A y - A' y) ∘ torusProj) := hA.sub hA'
  have hw : ContDiff ℝ 2 ((fun y => Φ y - Φ' y) ∘ torusProj) := hΦ.sub hΦ'
  have hu : ContDiff ℝ 2
      ((fun y => WithLp.toLp 2 (A y - A' y, Φ y - Φ' y)) ∘ torusProj) :=
    (LinearMap.toContinuousLinearMap
      (WithLp.linearEquiv 2 ℝ (OneFormVal 𝔤 × V)).symm.toLinearMap).contDiff.comp
      (ha.prodMk hw)
  have hu₁ := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hQf : ContDiff ℝ 1
      ((fun y => ∑ i : Fin 2, S.bracket ((A y - A' y) i) (B y i)) ∘ torusProj) := by
    have hPart (i : Fin 2) :
        ContDiff ℝ 1 ((fun y => S.bracket ((A y - A' y) i) (B y i)) ∘ torusProj) := by
      let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
      exact (S.bracket.toContinuousBilinearMap.contDiff.comp
        (P.contDiff.comp (ha.of_le (by norm_num)))).clm_apply (P.contDiff.comp hB₁)
    simpa only [Function.comp_def, Fin.sum_univ_two] using (hPart 0).add (hPart 1)
  have hDu (j : Fin 2) :
      torusPartial j (fun y => WithLp.toLp 2 (A y - A' y, Φ y - Φ' y)) x =
        WithLp.toLp 2 (torusPartial j (fun y => A y - A' y) x,
          torusPartial j (fun y => Φ y - Φ' y) x) :=
    (key _).trans (congrArg (WithLp.toLp 2) (Prod.ext
      (torusPartial_clm_comp_coupled fstC hu₁ j x).symm
      (torusPartial_clm_comp_coupled sndC hu₁ j x).symm))
  have hPflux (j : Fin 2) :
      torusPartial j (fun z => symhDiffDivCoeff S B j z
          (WithLp.toLp 2 (A z - A' z, Φ z - Φ' z))) x =
        -symhDiffSingleCLM j
          (torusPartial j (fun y => ∑ i : Fin 2, S.bracket ((A y - A' y) i) (B y i)) x) := by
    have heq : (fun z => symhDiffDivCoeff S B j z
          (WithLp.toLp 2 (A z - A' z, Φ z - Φ' z))) =
        fun z => (-symhDiffSingleCLM (V := V) j)
          (∑ i : Fin 2, S.bracket ((A z - A' z) i) (B z i)) := by
      funext z
      unfold symhDiffDivCoeff symhDiffFluxLM
      rfl
    rw [heq]
    simpa only [ContinuousLinearMap.neg_apply] using torusPartial_clm_comp_coupled
      (-symhDiffSingleCLM (𝔤 := 𝔤) (V := V) j) hQf j x
  have hcomp (j m : Fin 2) :
      (torusPartial j (fun y => A y - A' y) x) m =
        torusPartial j (fun y => A y m - A' y m) x :=
    (torusPartial_clm_comp_coupled (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) m)
      (ha.of_le (by norm_num)) j x).symm
  refine Eq.trans ?_ (key _).symm
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_) <;> dsimp only
  · -- connection component
    apply PiLp.ext
    intro k
    let πk : WithLp 2 (OneFormVal 𝔤 × V) →L[ℝ] 𝔤 :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).comp fstC
    have hπ_apply (u : WithLp 2 (OneFormVal 𝔤 × V)) : πk u = (fstC u) k := by
      simp only [πk, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
    have hπ (c : OneFormVal 𝔤) (z : V) : πk (WithLp.toLp 2 (c, z)) = c k := rfl
    have hLapA : flatLap (fun y => A y - A' y) x k =
        flatLap (fun y => A y k - A' y k) x :=
      (flatLap_clm_comp_coupled (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k) ha x).symm
    have hLapU : πk (flatLap (fun y => WithLp.toLp 2 (A y - A' y, Φ y - Φ' y)) x) =
        flatLap (fun y => A y k - A' y k) x :=
      (flatLap_clm_comp_coupled πk hu x).symm
    have hsingle (f : Fin 2 → 𝔤) : ∑ j : Fin 2, Pi.single j (f j) k = f k := by
      fin_cases k <;> simp [Fin.sum_univ_two]
    have hFlux (j : Fin 2) :
        πk (torusPartial j (fun z => symhDiffDivCoeff S B j z
          (WithLp.toLp 2 (A z - A' z, Φ z - Φ' z))) x) =
        -(Pi.single (M := fun _ : Fin 2 => 𝔤) j
          (torusPartial j (fun y => ∑ i : Fin 2, S.bracket ((A y - A' y) i) (B y i)) x) k) := by
      rw [hPflux, map_neg, symhDiffSingleCLM_apply]
      exact congrArg Neg.neg (hπ _ _)
    rw [PiLp.sub_apply, symhEpsRhsConn_sub_apply_eq S CA ξ hA hA' hB hΦ₁ hΦ'₁ x k, hLapA]
    rw [← hπ_apply]
    simp only [divergenceFormOp, map_add, map_sum]
    rw [hLapU]
    simp only [hFlux, hDu, symhDiffDriftCoeff_apply,
      symhDiffZerothCoeff_apply, hπ, WithLp.ofLp_toLp, hcomp, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, PiLp.toLp_apply, hsingle,
      symhConnDiffZerothComp,
      LinearMap.coe_mk, AddHom.coe_mk]
    simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply]
    abel
  · -- Higgs component
    have hs (c : OneFormVal 𝔤) (z : V) : sndC (WithLp.toLp 2 (c, z)) = z := rfl
    have hFlux (j : Fin 2) : sndC (torusPartial j (fun z => symhDiffDivCoeff S B j z
        (WithLp.toLp 2 (A z - A' z, Φ z - Φ' z))) x) = 0 := by
      rw [hPflux, map_neg, symhDiffSingleCLM_apply]
      exact neg_eq_zero.mpr (hs _ _)
    have hLapU : sndC (flatLap (fun y => WithLp.toLp 2 (A y - A' y, Φ y - Φ' y)) x) =
        flatLap (fun y => Φ y - Φ' y) x :=
      (flatLap_clm_comp_coupled sndC hu x).symm
    rw [symhEpsRhsHiggs_sub_eq S CΦ ζ hA₁ hA'₁ hB₁ hΦ hΦ' x]
    simp only [divergenceFormOp, map_add, map_sum]
    rw [hLapU]
    simp only [hFlux, hDu, symhDiffDriftCoeff_apply, symhDiffZerothCoeff_apply,
      hs, Finset.sum_const_zero, add_zero]

end SymhCoupledDifference

end YangMillsGlobal
