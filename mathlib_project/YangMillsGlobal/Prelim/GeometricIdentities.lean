module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.TorusProj

import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # Geometric identities for changing the background connection -/

public section

namespace YangMillsGlobal

/-- Coordinate differentiation distributes over a sum of differentiable lifts. -/
theorem torusPartial_add_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Torus2 → E} (hf : Differentiable ℝ (f ∘ torusProj))
    (hg : Differentiable ℝ (g ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    torusPartial j (f + g) x = torusPartial j f x + torusPartial j g x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hsum : (f + g) ∘ torusProj = (f ∘ torusProj) + (g ∘ torusProj) := rfl
  have hd : DifferentiableAt ℝ ((f + g) ∘ torusProj) y := by
    rw [hsum]
    exact (hf.add hg).differentiableAt
  have hderiv := (hf y).hasFDerivAt.add (hg y).hasFDerivAt
  rw [torusPartial_torusProj hd j, torusPartial_torusProj (hf y) j,
    torusPartial_torusProj (hg y) j, hsum, hderiv.fderiv]
  rfl

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ 𝔤] in
/-- Adding a one-form to the connection adds its infinitesimal action to the derivative. -/
theorem covD_add_connection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B C : Torus2 → OneFormVal 𝔤)
    (j : Fin 2) (f : Torus2 → E) (x : Torus2) :
    covD act (B + C) j f x = covD act B j f x + act (C x j) (f x) := by
  simp only [covD, Pi.add_apply, PiLp.add_apply, map_add, LinearMap.add_apply, add_assoc]

/-- The curvature expansion about a background connection on the two-torus. -/
theorem curvature_add_connection (S : YMHSetting n 𝔤 V) {B C : Torus2 → OneFormVal 𝔤}
    (hB : ∀ j, Differentiable ℝ (fun y => B (torusProj y) j))
    (hC : ∀ j, Differentiable ℝ (fun y => C (torusProj y) j))
    (x : Torus2) (j k : Fin 2) :
    curvature S (B + C) x j k =
      curvature S B x j k +
        (covD S.bracket B j (fun y => C y k) x - covD S.bracket B k (fun y => C y j) x) +
        S.bracket (C x j) (C x k) := by
  simp only [curvature, covD, Pi.add_apply, PiLp.add_apply]
  rw [show (fun y => B y k + C y k) = (fun y => B y k) + (fun y => C y k) from rfl,
    show (fun y => B y j + C y j) = (fun y => B y j) + (fun y => C y j) from rfl,
    torusPartial_add_lift (f := fun y => B y k) (g := fun y => C y k) (hB k) (hC k),
    torusPartial_add_lift (f := fun y => B y j) (g := fun y => C y j) (hB j) (hC j)]
  simp only [map_add, LinearMap.add_apply]
  rw [S.bracket_swap (C x j) (B x k)]
  abel

/-- The bracket acts as a derivation of itself, by the matrix commutator identity. -/
theorem YMHSetting.bracket_leibniz (S : YMHSetting n 𝔤 V) (A X Y : 𝔤) :
    S.bracket A (S.bracket X Y) =
      S.bracket (S.bracket A X) Y + S.bracket X (S.bracket A Y) := by
  apply S.ι_injective
  simp only [map_add, S.ι_bracket]
  noncomm_ring

private theorem torusPartial_bracket_apply (S : YMHSetting n 𝔤 V) {f g : Torus2 → 𝔤}
    (hf : Differentiable ℝ (f ∘ torusProj)) (hg : Differentiable ℝ (g ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => S.bracket (f y) (g y)) x =
      S.bracket (torusPartial j f x) (g x) + S.bracket (f x) (torusPartial j g x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let br := S.bracket.toContinuousBilinearMap
  have hleft := br.hasFDerivAt.comp y (hf y).hasFDerivAt
  have hd := hleft.clm_apply (hg y).hasFDerivAt
  change HasFDerivAt ((fun z : Torus2 => S.bracket (f z) (g z)) ∘ torusProj) _ y at hd
  rw [torusPartial_torusProj hd.differentiableAt j, torusPartial_torusProj (hf y) j,
    torusPartial_torusProj (hg y) j, hd.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, Function.comp_apply, br,
    LinearMap.toContinuousBilinearMap_apply, add_comm]

/-- The adjoint covariant derivative obeys the Leibniz rule for the Lie bracket. -/
theorem covD_bracket_apply (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    {f g : Torus2 → 𝔤} (hf : Differentiable ℝ (f ∘ torusProj))
    (hg : Differentiable ℝ (g ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    covD S.bracket A j (fun y => S.bracket (f y) (g y)) x =
      S.bracket (covD S.bracket A j f x) (g x) + S.bracket (f x) (covD S.bracket A j g x) := by
  simp only [covD, torusPartial_bracket_apply S hf hg, map_add, LinearMap.add_apply]
  rw [S.bracket_leibniz (A x j) (f x) (g x)]
  abel

/-- The lift of a torus partial derivative evaluates the Fréchet derivative on a basis vector. -/
theorem torusPartial_lift_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Torus2 → E} (hf : Differentiable ℝ (f ∘ torusProj)) (i : Fin 2) :
    torusPartial i f ∘ torusProj = fun y => fderiv ℝ (f ∘ torusProj) y (Pi.single i 1) :=
  funext fun y => torusPartial_torusProj (hf y) i

/-- A twice continuously differentiable lift has differentiable coordinate derivatives. -/
theorem differentiable_torusPartial_lift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Torus2 → E} (hf : ContDiff ℝ 2 (f ∘ torusProj)) (i : Fin 2) :
    Differentiable ℝ (torusPartial i f ∘ torusProj) := by
  rw [torusPartial_lift_eq (hf.differentiable (by norm_num)) i]
  exact (ContinuousLinearMap.apply ℝ E (Pi.single i 1)).differentiable.comp
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))

/-- Partial derivatives commute for twice continuously differentiable lifts. -/
theorem torusPartial_commute_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Torus2 → E} (hf : ContDiff ℝ 2 (f ∘ torusProj)) (j k : Fin 2) (x : Torus2) :
    torusPartial j (torusPartial k f) x = torusPartial k (torusPartial j f) x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (f ∘ torusProj)) y :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) y
  have hF (i : Fin 2) :
      fderiv ℝ (torusPartial i f ∘ torusProj) y =
        (ContinuousLinearMap.apply ℝ E (Pi.single i 1)).comp
          (fderiv ℝ (fderiv ℝ (f ∘ torusProj)) y) := by
    rw [torusPartial_lift_eq (hf.differentiable (by norm_num)) i]
    exact ((ContinuousLinearMap.apply ℝ E (Pi.single i 1)).hasFDerivAt.comp y
      hdiff.hasFDerivAt).fderiv
  rw [torusPartial_torusProj (differentiable_torusPartial_lift hf k y) j,
    torusPartial_torusProj (differentiable_torusPartial_lift hf j y) k, hF k, hF j]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq _ _

/-- The commutator of adjoint covariant derivatives acts by the curvature. -/
theorem covD_commutator_eq_bracket_curvature (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    (hA : ∀ i, Differentiable ℝ ((fun y : Torus2 => A y i) ∘ torusProj))
    (f : Torus2 → 𝔤) (hf : ContDiff ℝ 2 (f ∘ torusProj)) (j k : Fin 2) (x : Torus2) :
    covD S.bracket A j (covD S.bracket A k f) x -
        covD S.bracket A k (covD S.bracket A j f) x =
      S.bracket (curvature S A x j k) (f x) := by
  have hfd := hf.differentiable (by norm_num)
  have hbr (i : Fin 2) :
      Differentiable ℝ ((fun y => S.bracket (A y i) (f y)) ∘ torusProj) :=
    (S.bracket.toContinuousBilinearMap.differentiable.comp (hA i)).clm_apply hfd
  have hexpand (i l : Fin 2) :
      covD S.bracket A i (covD S.bracket A l f) x =
        torusPartial i (torusPartial l f) x + S.bracket (torusPartial i (fun y => A y l) x) (f x) +
          S.bracket (A x l) (torusPartial i f x) + S.bracket (A x i) (covD S.bracket A l f x) := by
    conv_lhs => rw [covD]
    rw [show covD S.bracket A l f = torusPartial l f + fun y => S.bracket (A y l) (f y) from rfl,
      torusPartial_add_lift (differentiable_torusPartial_lift hf l) (hbr l),
      torusPartial_bracket_apply S (hA l) hfd]
    simp only [add_assoc]
  rw [hexpand j k, hexpand k j, torusPartial_commute_lift hf j k]
  simp only [covD, curvature, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  rw [S.bracket_leibniz (A x j) (A x k) (f x)]
  abel

end YangMillsGlobal
