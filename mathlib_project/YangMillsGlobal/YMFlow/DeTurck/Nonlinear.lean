/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Analysis.TorusC1
public import YangMillsGlobal.YMFlow.DeTurck.Equation
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # The DeTurck polynomial on periodic C¹ connections -/

public section

namespace YangMillsGlobal

noncomputable section

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local instance deturckNonlinearJetGroup :
    NormedAddCommGroup (torusC1Submodule (OneFormVal 𝔤)) := inferInstance
local instance deturckNonlinearJetSpace :
    NormedSpace ℝ (torusC1Submodule (OneFormVal 𝔤)) := inferInstance
local instance deturckNonlinearScalarFieldGroup : NormedAddCommGroup C(Torus2, 𝔤) := inferInstance
local instance deturckNonlinearScalarFieldSpace : NormedSpace ℝ C(Torus2, 𝔤) := inferInstance
local instance deturckNonlinearConnFieldGroup :
    NormedAddCommGroup C(Torus2, OneFormVal 𝔤) := inferInstance
local instance deturckNonlinearConnFieldSpace :
    NormedSpace ℝ C(Torus2, OneFormVal 𝔤) := inferInstance

@[expose] noncomputable def nonlinearPost₂ {X E F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (E →L[ℝ] F) →L[ℝ] (X →L[ℝ] X →L[ℝ] E) →L[ℝ] X →L[ℝ] X →L[ℝ] F :=
  (ContinuousLinearMap.compL ℝ X (X →L[ℝ] E) (X →L[ℝ] F)).comp
    (ContinuousLinearMap.compL ℝ X E F)

@[expose] noncomputable def nonlinearPost₃ {X E F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (E →L[ℝ] F) →L[ℝ] (X →L[ℝ] X →L[ℝ] X →L[ℝ] E) →L[ℝ]
      X →L[ℝ] X →L[ℝ] X →L[ℝ] F :=
  (ContinuousLinearMap.compL ℝ X (X →L[ℝ] X →L[ℝ] E) (X →L[ℝ] X →L[ℝ] F)).comp
    nonlinearPost₂

@[expose] noncomputable def nonlinearBracketLinear (S : YMHSetting n 𝔤 V) :
    C(Torus2, 𝔤) →ₗ[ℝ] C(Torus2, 𝔤) →ₗ[ℝ] C(Torus2, 𝔤) :=
  LinearMap.mk₂ ℝ
    (fun f g => ⟨fun x => S.bracket (f x) (g x),
      (S.bracket.toContinuousBilinearMap.continuous.comp f.continuous).clm_apply g.continuous⟩)
    (by intros; ext x; simp [map_add, LinearMap.add_apply]; rfl)
    (by intros; ext x; simp; rfl)
    (by intros; ext x; simp; rfl)
    (by intros; ext x; simp; rfl)

theorem nonlinearBracket_bound (S : YMHSetting n 𝔤 V) (f g : C(Torus2, 𝔤)) :
    ‖nonlinearBracketLinear S f g‖ ≤ ‖S.bracket.toContinuousBilinearMap‖ * ‖f‖ * ‖g‖ := by
  apply ContinuousMap.norm_le _ (by positivity) |>.mpr
  intro x
  change ‖S.bracket (f x) (g x)‖ ≤ _
  calc
    _ ≤ ‖S.bracket.toContinuousBilinearMap‖ * ‖f x‖ * ‖g x‖ :=
      S.bracket.toContinuousBilinearMap.le_opNorm₂ _ _
    _ ≤ _ := by gcongr <;> apply ContinuousMap.norm_coe_le_norm

/-- The pointwise Lie bracket as a bounded bilinear map on continuous fields. -/
@[expose] noncomputable def deturckBracket (S : YMHSetting n 𝔤 V) :
    C(Torus2, 𝔤) →L[ℝ] C(Torus2, 𝔤) →L[ℝ] C(Torus2, 𝔤) :=
  (nonlinearBracketLinear S).mkContinuous₂ ‖S.bracket.toContinuousBilinearMap‖
    (nonlinearBracket_bound S)

/-- A component of the value part of the first jet. -/
@[expose] noncomputable def deturckJetValue (i : Fin 2) :
    torusC1Submodule (OneFormVal 𝔤) →L[ℝ] C(Torus2, 𝔤) :=
  ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).compLeftContinuous ℝ Torus2).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (torusC1Submodule (OneFormVal 𝔤)).subtypeL)

/-- A component of a spatial derivative in the first jet. -/
@[expose] noncomputable def deturckJetPartial (j i : Fin 2) :
    torusC1Submodule (OneFormVal 𝔤) →L[ℝ] C(Torus2, 𝔤) :=
  (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).comp
    (ContinuousLinearMap.apply ℝ (OneFormVal 𝔤)
      (Pi.single j (1 : ℝ)))).compLeftContinuous ℝ Torus2).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (torusC1Submodule (OneFormVal 𝔤)).subtypeL)

@[expose] noncomputable def nonlinearInsert (i : Fin 2) :
    C(Torus2, 𝔤) →L[ℝ] C(Torus2, OneFormVal 𝔤) :=
  (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin 2 => 𝔤) i)).compLeftContinuous ℝ Torus2

/-- The quadratic part of the DeTurck polynomial, retaining its two inputs. -/
@[expose] noncomputable def deturckQuadratic (S : YMHSetting n 𝔤 V) :
    torusC1Submodule (OneFormVal 𝔤) →L[ℝ]
      torusC1Submodule (OneFormVal 𝔤) →L[ℝ] C(Torus2, OneFormVal 𝔤) :=
  ∑ i : Fin 2, nonlinearPost₂ (nonlinearInsert i)
    (∑ j : Fin 2, ((2 : ℝ) • (deturckBracket S).bilinearComp (deturckJetValue j)
      (deturckJetPartial j i) -
        (deturckBracket S).bilinearComp (deturckJetValue j) (deturckJetPartial i j)))

@[expose] noncomputable def nonlinearCubicTerm (S : YMHSetting n 𝔤 V) (i j : Fin 2) :
    torusC1Submodule (OneFormVal 𝔤) →L[ℝ]
      torusC1Submodule (OneFormVal 𝔤) →L[ℝ]
        torusC1Submodule (OneFormVal 𝔤) →L[ℝ] C(Torus2, 𝔤) :=
  ((nonlinearPost₂ (X := torusC1Submodule (OneFormVal 𝔤))
    (E := C(Torus2, 𝔤)) (F := C(Torus2, 𝔤))).flip
      ((deturckBracket S).bilinearComp (deturckJetValue j) (deturckJetValue i))).comp
        ((deturckBracket S).comp (deturckJetValue j))

/-- The cubic part of the DeTurck polynomial, retaining its three inputs. -/
@[expose] noncomputable def deturckCubic (S : YMHSetting n 𝔤 V) :
    torusC1Submodule (OneFormVal 𝔤) →L[ℝ]
      torusC1Submodule (OneFormVal 𝔤) →L[ℝ]
        torusC1Submodule (OneFormVal 𝔤) →L[ℝ] C(Torus2, OneFormVal 𝔤) :=
  ∑ i : Fin 2, nonlinearPost₃ (nonlinearInsert i)
    (∑ j : Fin 2, nonlinearCubicTerm S i j)

/-- The actual DeTurck nonlinearity on the periodic C¹ space. -/
@[expose] noncomputable def deturckNonlinearC1 (S : YMHSetting n 𝔤 V)
    (A : torusC1Submodule (OneFormVal 𝔤)) : C(Torus2, OneFormVal 𝔤) :=
  deturckQuadratic S A A + deturckCubic S A A A

private theorem nonlinearPost₂_apply {X E F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (Q : X →L[ℝ] X →L[ℝ] E) (a b : X) :
    nonlinearPost₂ L Q a b = L (Q a b) := rfl

private theorem nonlinearPost₃_apply {X E F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (C : X →L[ℝ] X →L[ℝ] X →L[ℝ] E) (a b c : X) :
    nonlinearPost₃ L C a b c = L (C a b c) := rfl

private theorem nonlinearCubicTerm_apply (S : YMHSetting n 𝔤 V) (i j : Fin 2)
    (A B C : torusC1Submodule (OneFormVal 𝔤)) :
    nonlinearCubicTerm S i j A B C =
      deturckBracket S (deturckJetValue j A)
        (deturckBracket S (deturckJetValue j B) (deturckJetValue i C)) := rfl

omit [FiniteDimensional ℝ 𝔤] in
private theorem nonlinearInsert_apply (i : Fin 2) (f : C(Torus2, 𝔤)) (x : Torus2)
    (k : Fin 2) : nonlinearInsert i f x k = (Pi.single i (f x) : Fin 2 → 𝔤) k := rfl

private theorem nonlinearBracket_apply (S : YMHSetting n 𝔤 V) (f g : C(Torus2, 𝔤))
    (x : Torus2) : deturckBracket S f g x = S.bracket (f x) (g x) := rfl

omit [FiniteDimensional ℝ 𝔤] in
private theorem nonlinearJetValue_apply (i : Fin 2)
    (A : torusC1Submodule (OneFormVal 𝔤)) (x : Torus2) :
    deturckJetValue i A x = A.1.1 x i := rfl

/-- The nonlinearity is a smooth polynomial in the value and first derivative. -/
theorem contDiff_deturckNonlinearC1 (S : YMHSetting n 𝔤 V) :
    ContDiff ℝ (⊤ : ℕ∞) (deturckNonlinearC1 S) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun A => deturckQuadratic S A A + deturckCubic S A A A)
  exact ((deturckQuadratic S).contDiff.clm_apply contDiff_id).add
    (((deturckCubic S).contDiff.clm_apply contDiff_id).clm_apply contDiff_id)

theorem continuous_deturckNonlinearC1 (S : YMHSetting n 𝔤 V) :
    Continuous (deturckNonlinearC1 S) :=
  (contDiff_deturckNonlinearC1 S).continuous

omit [FiniteDimensional ℝ 𝔤] in
private theorem nonlinearJetPartial_apply (A : torusC1Submodule (OneFormVal 𝔤))
    (j i : Fin 2) (x : Torus2) :
    deturckJetPartial j i A x = torusPartial j (fun y => A.1.1 y i) x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have hd := p.hasFDerivAt.comp y (A.2 y)
  change HasFDerivAt ((fun y => A.1.1 y i) ∘ torusProj) _ y at hd
  rw [torusPartial_torusProj hd.differentiableAt, hd.fderiv]
  rfl

private theorem nonlinearQuadratic_apply (S : YMHSetting n 𝔤 V)
    (A B : torusC1Submodule (OneFormVal 𝔤)) :
    deturckQuadratic S A B = ∑ i : Fin 2, nonlinearInsert i
      (∑ j : Fin 2, ((2 : ℝ) • deturckBracket S (deturckJetValue j A) (deturckJetPartial j i B) -
        deturckBracket S (deturckJetValue j A) (deturckJetPartial i j B))) := by
  simp only [deturckQuadratic, sum_apply, nonlinearPost₂_apply, map_sum, map_sub,
    map_smul, sub_apply, smul_apply, ContinuousLinearMap.bilinearComp_apply]

private theorem nonlinearCubic_apply (S : YMHSetting n 𝔤 V)
    (A B C : torusC1Submodule (OneFormVal 𝔤)) :
    deturckCubic S A B C = ∑ i : Fin 2, nonlinearInsert i
      (∑ j : Fin 2, deturckBracket S (deturckJetValue j A)
        (deturckBracket S (deturckJetValue j B) (deturckJetValue i C))) := by
  simp only [deturckCubic, Fin.sum_univ_two, add_apply, nonlinearPost₃_apply,
    nonlinearCubicTerm_apply]

/-- Evaluation of the polynomial agrees with the frozen-operator expansion. -/
theorem deturckNonlinearC1_apply (S : YMHSetting n 𝔤 V)
    (A : torusC1Submodule (OneFormVal 𝔤)) (x : Torus2) :
    deturckNonlinearC1 S A x = deturckNonlinear S A.1.1 x := by
  simp only [deturckNonlinearC1, nonlinearQuadratic_apply, nonlinearCubic_apply]
  apply PiLp.ext
  intro k
  fin_cases k <;>
    simp [Fin.sum_univ_two, PiLp.add_apply, nonlinearInsert_apply,
      nonlinearBracket_apply, nonlinearJetValue_apply,
      ContinuousMap.smul_apply, deturckNonlinear, ← nonlinearJetPartial_apply,
      zero_add, add_zero] <;> abel

private theorem nonlinear_norm_trilinear {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (C : X →L[ℝ] X →L[ℝ] X →L[ℝ] Y) (a b c : X) :
    ‖C a b c‖ ≤ ‖C‖ * ‖a‖ * ‖b‖ * ‖c‖ := by
  calc
    _ ≤ ‖C a‖ * ‖b‖ * ‖c‖ := (C a).le_opNorm₂ b c
    _ ≤ _ := by gcongr; exact C.le_opNorm a

private theorem nonlinear_bilinear_sub_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Q : X →L[ℝ] X →L[ℝ] Y) {a b : X} {R : ℝ}
    (_hR : 0 ≤ R) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖Q a a - Q b b‖ ≤ 2 * ‖Q‖ * R * ‖a - b‖ := by
  have heq : Q a a - Q b b = Q (a - b) a + Q b (a - b) := by
    simp only [map_sub, sub_apply]
    abel
  rw [heq]
  calc
    _ ≤ ‖Q (a - b) a‖ + ‖Q b (a - b)‖ := norm_add_le _ _
    _ ≤ ‖Q‖ * ‖a - b‖ * R + ‖Q‖ * R * ‖a - b‖ := by
      apply add_le_add
      · exact (Q.le_opNorm₂ _ _).trans (by gcongr)
      · exact (Q.le_opNorm₂ _ _).trans (by gcongr)
    _ = _ := by ring

private theorem nonlinear_trilinear_sub_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (C : X →L[ℝ] X →L[ℝ] X →L[ℝ] Y) {a b : X} {R : ℝ}
    (hR : 0 ≤ R) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖C a a a - C b b b‖ ≤ 3 * ‖C‖ * R ^ 2 * ‖a - b‖ := by
  have heq : C a a a - C b b b =
      C (a - b) a a + C b (a - b) a + C b b (a - b) := by
    simp only [map_sub, sub_apply]
    abel
  rw [heq]
  calc
    _ ≤ ‖C (a - b) a a‖ + ‖C b (a - b) a‖ + ‖C b b (a - b)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖C‖ * ‖a - b‖ * R * R + ‖C‖ * R * ‖a - b‖ * R +
        ‖C‖ * R * R * ‖a - b‖ := by
      apply add_le_add
      · apply add_le_add
        · exact (nonlinear_norm_trilinear C _ _ _).trans (by gcongr)
        · exact (nonlinear_norm_trilinear C _ _ _).trans (by gcongr)
      · exact (nonlinear_norm_trilinear C _ _ _).trans (by gcongr)
    _ = _ := by ring

private theorem nonlinear_polynomial_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Q : X →L[ℝ] X →L[ℝ] Y) (C : X →L[ℝ] X →L[ℝ] X →L[ℝ] Y)
    {R : ℝ} (hR : 0 ≤ R) {a : X} (ha : ‖a‖ ≤ R) :
    ‖Q a a + C a a a‖ ≤ ‖Q‖ * R ^ 2 + ‖C‖ * R ^ 3 := by
  calc
    _ ≤ ‖Q a a‖ + ‖C a a a‖ := norm_add_le _ _
    _ ≤ ‖Q‖ * R * R + ‖C‖ * R * R * R := by
      apply add_le_add
      · exact (Q.le_opNorm₂ _ _).trans (by gcongr)
      · exact (nonlinear_norm_trilinear C _ _ _).trans (by gcongr)
    _ = _ := by ring

/-- A uniform bound on every C¹ ball. The constants are the operator norms of
the explicitly constructed quadratic and cubic maps. -/
theorem norm_deturckNonlinearC1_le (S : YMHSetting n 𝔤 V) {R : ℝ} (hR : 0 ≤ R)
    {A : torusC1Submodule (OneFormVal 𝔤)} (hA : ‖A‖ ≤ R) :
    ‖deturckNonlinearC1 S A‖ ≤ ‖deturckQuadratic S‖ * R ^ 2 + ‖deturckCubic S‖ * R ^ 3 :=
  nonlinear_polynomial_bound _ _ hR hA

/-- A uniform Lipschitz estimate on each bounded C¹ ball. -/
theorem norm_deturckNonlinearC1_sub_le (S : YMHSetting n 𝔤 V) {R : ℝ} (hR : 0 ≤ R)
    {A B : torusC1Submodule (OneFormVal 𝔤)} (hA : ‖A‖ ≤ R) (hB : ‖B‖ ≤ R) :
    ‖deturckNonlinearC1 S A - deturckNonlinearC1 S B‖ ≤
      (2 * ‖deturckQuadratic S‖ * R + 3 * ‖deturckCubic S‖ * R ^ 2) * ‖A - B‖ := by
  have heq : deturckNonlinearC1 S A - deturckNonlinearC1 S B =
      (deturckQuadratic S A A - deturckQuadratic S B B) +
        (deturckCubic S A A A - deturckCubic S B B B) := by
    unfold deturckNonlinearC1
    abel
  rw [heq]
  calc
    _ ≤ ‖deturckQuadratic S A A - deturckQuadratic S B B‖ +
        ‖deturckCubic S A A A - deturckCubic S B B B‖ := norm_add_le _ _
    _ ≤ 2 * ‖deturckQuadratic S‖ * R * ‖A - B‖ +
        3 * ‖deturckCubic S‖ * R ^ 2 * ‖A - B‖ :=
      add_le_add (nonlinear_bilinear_sub_le _ hR hA hB)
        (nonlinear_trilinear_sub_le _ hR hA hB)
    _ = _ := by ring

end

end YangMillsGlobal

end
