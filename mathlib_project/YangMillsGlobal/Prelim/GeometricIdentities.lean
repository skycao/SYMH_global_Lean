module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.TorusProj
public import YangMillsGlobal.YMFlow.Defs

import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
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


section Bochner

variable {𝔨 E : Type*}
  [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ 𝔨] [FiniteDimensional ℝ E] in
/-- The ordinary derivative of a paired field is the sum of its covariant derivatives
when the infinitesimal action is skew-adjoint. -/
theorem torusPartial_inner_eq_covD_of_skew
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (A : Torus2 → OneFormVal 𝔨) {u v : Torus2 → E}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => inner ℝ (u y) (v y)) x =
      inner ℝ (covD act A j u x) (v x) + inner ℝ (u x) (covD act A j v x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hu' := hu.differentiable (by simp) y
  have hv' := hv.differentiable (by simp) y
  have hpair : ContDiff ℝ 1 ((fun z => inner ℝ (u z) (v z)) ∘ torusProj) := hu.inner ℝ hv
  have hp := fderiv_inner_apply ℝ hu' hv' (Pi.single j 1)
  change fderiv ℝ ((fun z => inner ℝ (u z) (v z)) ∘ torusProj) y (Pi.single j 1) = _ at hp
  rw [torusPartial_torusProj (hpair.differentiable (by simp) y), hp, covD, covD,
    torusPartial_torusProj hu', torusPartial_torusProj hv',
    inner_add_left, inner_add_right, hact]
  simp only [Function.comp_apply]
  abel

/-- The spatial Bochner formula for a skew-adjoint infinitesimal action. -/
theorem flatLap_norm_sq_eq_covLap_of_skew
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {A : Torus2 → OneFormVal 𝔨} {u : Torus2 → E}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (x : Torus2) :
    flatLap (fun y => ‖u y‖ ^ 2) x =
      2 * inner ℝ (u x) (covLap act A u x) +
        2 * ∑ j : Fin 2, ‖covD act A j u x‖ ^ 2 := by
  have hu₁ := hu.of_le one_le_two
  have hu₂ : ContDiff ℝ (1 + 1) (u ∘ torusProj) := hu.of_le (by norm_num)
  have hgrad (j : Fin 2) := contDiff_covD_comp_torusProj act hA hu₂ j
  have hfirst (j : Fin 2) :
      torusPartial j (fun y => ‖u y‖ ^ 2) =
        (fun y => inner ℝ (u y) (covD act A j u y)) +
        (fun y => inner ℝ (u y) (covD act A j u y)) := by
    funext y
    simp only [Pi.add_apply, ← real_inner_self_eq_norm_sq]
    rw [torusPartial_inner_eq_covD_of_skew act hact A hu₁ hu₁ j y,
      real_inner_comm (covD act A j u y)]
  have hsecond (j : Fin 2) :
      torusPartial j (torusPartial j (fun y => ‖u y‖ ^ 2)) x =
        2 * (‖covD act A j u x‖ ^ 2 +
          inner ℝ (u x) (covD act A j (covD act A j u) x)) := by
    have hp : Differentiable ℝ ((fun y => inner ℝ (u y) (covD act A j u y)) ∘ torusProj) :=
      (hu₁.inner ℝ (hgrad j)).differentiable (by simp)
    rw [hfirst, torusPartial_add_lift hp hp,
      torusPartial_inner_eq_covD_of_skew act hact A hu₁ (hgrad j), real_inner_self_eq_norm_sq]
    ring
  simp only [flatLap, covLap, hsecond, Fin.sum_univ_two, inner_add_right]
  ring

/-- The parabolic Bochner formula at a time with a derivative, for the spatial
connection and field at that time. -/
theorem hasDerivAt_norm_sq_covHeat_of_skew
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {A : Torus2 → OneFormVal 𝔨} {u : ℝ → Torus2 → E} {t : ℝ}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u t ∘ torusProj))
    (x : Torus2) {du : E} (hd : HasDerivAt (fun s => u s x) du t) :
    HasDerivAt (fun s => ‖u s x‖ ^ 2)
      (flatLap (fun y => ‖u t y‖ ^ 2) x +
        2 * inner ℝ (u t x) (du - covLap act A (u t) x) -
        2 * ∑ j : Fin 2, ‖covD act A j (u t) x‖ ^ 2) t := by
  convert hd.norm_sq using 1
  rw [flatLap_norm_sq_eq_covLap_of_skew act hact hA hu, inner_sub_right]
  ring

end Bochner

/-- The spatial Bochner formula for the Higgs representation. -/
theorem flatLap_norm_sq_eq_covLap_ρStar (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → V}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (x : Torus2) :
    let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
    flatLap (fun y => ‖u y‖ ^ 2) x =
      2 * inner ℝ (u x) (covLap act A u x) +
        2 * ∑ j : Fin 2, ‖covD act A j u x‖ ^ 2 :=
  flatLap_norm_sq_eq_covLap_of_skew ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
    S.inner_rhoStar_left hA hu x

/-- The parabolic Bochner formula for the Higgs representation. -/
theorem hasDerivAt_norm_sq_covHeat_ρStar (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → V} {t : ℝ}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u t ∘ torusProj))
    (x : Torus2) {du : V} (hd : HasDerivAt (fun s => u s x) du t) :
    let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
    HasDerivAt (fun s => ‖u s x‖ ^ 2)
      (flatLap (fun y => ‖u t y‖ ^ 2) x +
        2 * inner ℝ (u t x) (du - covLap act A (u t) x) -
        2 * ∑ j : Fin 2, ‖covD act A j (u t) x‖ ^ 2) t :=
  hasDerivAt_norm_sq_covHeat_of_skew ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
    S.inner_rhoStar_left hA hu x hd

end YangMillsGlobal
