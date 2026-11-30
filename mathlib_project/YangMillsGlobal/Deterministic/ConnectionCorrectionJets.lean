/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module
public import YangMillsGlobal.Deterministic.ConnectionCorrection
public import YangMillsGlobal.Frozen.CurvNorm.CovariantDerivativeWord
public import YangMillsGlobal.Frozen.CurvNorm.CovariantDerivativeWords
public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Local.OneFormAct

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.CurvedTerminalForcedWordEstimates
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.HigherCurvatureKernelComparison
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.SYMHEps.CoefficientGrowth
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantForcedHessian
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantGradientEnergy
import YangMillsGlobal.YMFlow.RoughBackgroundRemainderRunningHessian
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Jet bounds of the deterministic forces

Pointwise bounds for the two force polynomials and their differences on a fixed background,
from `Yang-Mills_Global.tex` L6856–6872 and L6890–6914.
This file also proves the conditional zeroth-order energy bound for the connection correction
and integration by parts for the covariant divergence (`Yang-Mills_Global.tex` L6967–6985).
It gives terminal forcing bounds, the weighted connection energy bound, and the divergence
form of the Higgs force (L6864–6874, L6906–6915, L6979–6991 and L7140–7146).
-/

@[expose] public section
open MeasureTheory Set
open scoped TensorProduct
open scoped ENNReal

namespace YangMillsGlobal
variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section FieldBounds
variable {E E₁ E₂ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

private def PairNormBound (u v : E) (a d : ℝ) : Prop :=
  ‖u‖ ≤ a ∧ ‖v‖ ≤ a ∧ ‖u - v‖ ≤ d

omit [InnerProductSpace ℝ E] in
private theorem PairNormBound.add {u u' v v' : E} {a b da db : ℝ}
    (hu : PairNormBound u u' a da) (hv : PairNormBound v v' b db) :
    PairNormBound (u + v) (u' + v') (a + b) (da + db) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add hu.1 hv.1),
    (norm_add_le _ _).trans (add_le_add hu.2.1 hv.2.1), ?_⟩
  rw [show u + v - (u' + v') = (u - u') + (v - v') by abel]
  exact (norm_add_le _ _).trans (add_le_add hu.2.2 hv.2.2)

omit [InnerProductSpace ℝ E] in
private theorem PairNormBound.sub {u u' v v' : E} {a b da db : ℝ}
    (hu : PairNormBound u u' a da) (hv : PairNormBound v v' b db) :
    PairNormBound (u - v) (u' - v') (a + b) (da + db) := by
  refine ⟨(norm_sub_le _ _).trans (add_le_add hu.1 hv.1),
    (norm_sub_le _ _).trans (add_le_add hu.2.1 hv.2.1), ?_⟩
  rw [show u - v - (u' - v') = (u - u') - (v - v') by abel]
  exact (norm_sub_le _ _).trans (add_le_add hu.2.2 hv.2.2)

private theorem PairNormBound.bilin (Q : E₁ →L[ℝ] E₂ →L[ℝ] E) {M : ℝ}
    (hM : ‖Q‖ ≤ M) {u u' : E₁} {v v' : E₂} {a b da db : ℝ}
    (hu : PairNormBound u u' a da) (hv : PairNormBound v v' b db) :
    PairNormBound (Q u v) (Q u' v') (M * a * b) (M * da * b + M * a * db) := by
  have norm_Q (p : E₁) (q : E₂) : ‖Q p q‖ ≤ M * ‖p‖ * ‖q‖ :=
    ((Q p).le_opNorm q).trans
      (mul_le_mul_of_nonneg_right ((Q.le_opNorm p).trans
        (mul_le_mul_of_nonneg_right hM (norm_nonneg p))) (norm_nonneg q))
  have bound {p : E₁} {q : E₂} {e f : ℝ} (hp : ‖p‖ ≤ e) (hq : ‖q‖ ≤ f) :
      ‖Q p q‖ ≤ M * e * f := by
    have := (norm_nonneg Q).trans hM
    have := (norm_nonneg p).trans hp
    have := (norm_nonneg q).trans hq
    exact (norm_Q p q).trans (by gcongr)
  refine ⟨bound hu.1 hv.1, bound hu.2.1 hv.2.1, ?_⟩
  rw [show Q u v - Q u' v' = Q (u - u') v + Q u' (v - v') by
    simp only [map_sub, sub_apply]
    abel]
  exact (norm_add_le _ _).trans (add_le_add (bound hu.2.2 hv.1) (bound hu.2.1 hv.2.2))

-- One direction at a time, retain bounds for both fields and their difference.
private structure ForceFieldBound (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : Torus2 → OneFormVal 𝔤) (k : Fin 2) (x : Torus2)
    (u v : Torus2 → E) (a₀ a₁ d₀ d₁ : ℝ) : Prop where
  left : ContDiff ℝ 1 (u ∘ torusProj)
  right : ContDiff ℝ 1 (v ∘ torusProj)
  value : PairNormBound (u x) (v x) a₀ d₀
  deriv : PairNormBound (covD act B k u x) (covD act B k v x) a₁ d₁

variable {A₁ : 𝔤 →ₗ[ℝ] E₁ →ₗ[ℝ] E₁} {A₂ : 𝔤 →ₗ[ℝ] E₂ →ₗ[ℝ] E₂}
  {A : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : Torus2 → OneFormVal 𝔤} {k : Fin 2} {x : Torus2}
  {a₀ a₁ b₀ b₁ da₀ da₁ db₀ db₁ : ℝ}

omit [FiniteDimensional ℝ 𝔤] in
private theorem ForceFieldBound.add {u u' v v' : Torus2 → E}
    (hu : ForceFieldBound A B k x u u' a₀ a₁ da₀ da₁)
    (hv : ForceFieldBound A B k x v v' b₀ b₁ db₀ db₁) :
    ForceFieldBound A B k x (u + v) (u' + v')
      (a₀ + b₀) (a₁ + b₁) (da₀ + db₀) (da₁ + db₁) := by
  refine ⟨hu.left.add hv.left, hu.right.add hv.right, hu.value.add hv.value, ?_⟩
  change PairNormBound (covD A B k (fun y => u y + v y) x)
    (covD A B k (fun y => u' y + v' y) x) _ _
  rw [Proofs.covD_add_of_differentiable A B (u := u) (v := v)
    (hu.left.differentiable one_ne_zero) (hv.left.differentiable one_ne_zero),
    Proofs.covD_add_of_differentiable A B (u := u') (v := v')
      (hu.right.differentiable one_ne_zero) (hv.right.differentiable one_ne_zero)]
  exact hu.deriv.add hv.deriv

omit [FiniteDimensional ℝ 𝔤] in
private theorem ForceFieldBound.sub {u u' v v' : Torus2 → E}
    (hu : ForceFieldBound A B k x u u' a₀ a₁ da₀ da₁)
    (hv : ForceFieldBound A B k x v v' b₀ b₁ db₀ db₁) :
    ForceFieldBound A B k x (u - v) (u' - v')
      (a₀ + b₀) (a₁ + b₁) (da₀ + db₀) (da₁ + db₁) := by
  refine ⟨hu.left.sub hv.left, hu.right.sub hv.right, hu.value.sub hv.value, ?_⟩
  rw [covD_sub_of_contDiff A B (u := u) (v := v) hu.left hv.left,
    covD_sub_of_contDiff A B (u := u') (v := v') hu.right hv.right]
  exact hu.deriv.sub hv.deriv

omit [FiniteDimensional ℝ 𝔤] in
private theorem ForceFieldBound.bilin (Q : E₁ →L[ℝ] E₂ →L[ℝ] E) {M : ℝ}
    (hM : ‖Q‖ ≤ M)
    (hQ : ∀ X u v, A X (Q u v) = Q (A₁ X u) v + Q u (A₂ X v))
    {u u' : Torus2 → E₁} {v v' : Torus2 → E₂}
    (hu : ForceFieldBound A₁ B k x u u' a₀ a₁ da₀ da₁)
    (hv : ForceFieldBound A₂ B k x v v' b₀ b₁ db₀ db₁) :
    ForceFieldBound A B k x (fun y => Q (u y) (v y)) (fun y => Q (u' y) (v' y))
      (M * a₀ * b₀) (M * a₁ * b₀ + M * a₀ * b₁)
      (M * da₀ * b₀ + M * a₀ * db₀)
      ((M * da₁ * b₀ + M * a₁ * db₀) + (M * da₀ * b₁ + M * a₀ * db₁)) := by
  refine ⟨(Q.contDiff.comp hu.left).clm_apply hv.left,
    (Q.contDiff.comp hu.right).clm_apply hv.right, hu.value.bilin Q hM hv.value, ?_⟩
  rw [covD_bilin_apply A₁ A₂ A Q hQ B (u := u) (v := v)
    (hu.left.differentiable one_ne_zero) (hv.left.differentiable one_ne_zero),
    covD_bilin_apply A₁ A₂ A Q hQ B (u := u') (v := v')
      (hu.right.differentiable one_ne_zero) (hv.right.differentiable one_ne_zero)]
  exact (hu.deriv.bilin Q hM hv.value).add (hu.value.bilin Q hM hv.deriv)

end FieldBounds

omit [FiniteDimensional ℝ 𝔤] in
private theorem covD_oneFormAct_component {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : Torus2 → OneFormVal 𝔤)
    {u : Torus2 → OneFormVal E} (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (j i : Fin 2) (x : Torus2) :
    covD (oneFormAct act) B j u x i = covD act B j (fun y => u y i) x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  have hu' := hu.differentiable one_ne_zero y
  have hp := P.hasFDerivAt.comp y hu'.hasFDerivAt
  change HasFDerivAt ((fun z => u z i) ∘ torusProj) _ y at hp
  change torusPartial j u (torusProj y) i + _ =
    torusPartial j (fun z => u z i) (torusProj y) + _
  rw [torusPartial_torusProj hu', torusPartial_torusProj hp.differentiableAt, hp.fderiv]
  rfl

omit [FiniteDimensional ℝ 𝔤] in
private theorem forceJetSize_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : Torus2 → OneFormVal 𝔤) (u : Torus2 → E) (x : Torus2) :
    deterministicForceJetSize act B u x 0 = ‖u x‖ := by
  simp [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord]

omit [FiniteDimensional ℝ 𝔤] in
private theorem forceJetSize_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : Torus2 → OneFormVal 𝔤) (u : Torus2 → E) (x : Torus2) :
    deterministicForceJetSize act B u x 1 = ‖covD act B 0 u x‖ + ‖covD act B 1 u x‖ := by
  simp [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord]

omit [FiniteDimensional ℝ 𝔤] in
private theorem norm_word_le_forceJetSize {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : Torus2 → OneFormVal 𝔤) (u : Torus2 → E) (x : Torus2)
    {w : List (Fin 2)} {m : ℕ} (hw : w ∈ covariantDerivativeWords m) :
    ‖covariantDerivativeWord act B u w x‖ ≤ deterministicForceJetSize act B u x m := by
  unfold deterministicForceJetSize
  apply List.single_le_sum _ _ (List.mem_map_of_mem hw)
  intro a hv
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hv
  exact norm_nonneg _

omit [FiniteDimensional ℝ 𝔤] in
private theorem norm_covD_le_forceJetSize {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : Torus2 → OneFormVal 𝔤) (u : Torus2 → E) (x : Torus2)
    (j : Fin 2) : ‖covD act B j u x‖ ≤ deterministicForceJetSize act B u x 1 :=
  norm_word_le_forceJetSize act B u x (w := [j]) (by fin_cases j <;> decide)

omit [FiniteDimensional ℝ 𝔤] in
private theorem norm_covD_covD_le_forceJetSize {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : Torus2 → OneFormVal 𝔤) (u : Torus2 → E) (x : Torus2)
    (j k : Fin 2) : ‖covD act B j (covD act B k u) x‖ ≤
      deterministicForceJetSize act B u x 2 :=
  norm_word_le_forceJetSize act B u x (w := [j, k]) (by fin_cases j <;> fin_cases k <;> decide)

private theorem inputForceFieldBounds {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B : Torus2 → OneFormVal 𝔤}
    (hB : ContDiff ℝ 1 (B ∘ torusProj)) {u v : Torus2 → E}
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (hv : ContDiff ℝ 2 (v ∘ torusProj))
    (x : Torus2) (k : Fin 2) {a d : ℕ → ℝ}
    (ha : ∀ m, deterministicForceJetSize act B u x m ≤ a m ∧
      deterministicForceJetSize act B v x m ≤ a m)
    (hd : ∀ m, deterministicForceJetSize act B (u - v) x m ≤ d m) :
    ForceFieldBound act B k x u v (a 0) (a 1) (d 0) (d 1) ∧
      ∀ j : Fin 2, ForceFieldBound act B k x (covD act B j u) (covD act B j v)
        (a 1) (a 2) (d 1) (d 2) := by
  have hu₁ : ContDiff ℝ 1 (u ∘ torusProj) := hu.of_le (by norm_num)
  have hv₁ : ContDiff ℝ 1 (v ∘ torusProj) := hv.of_le (by norm_num)
  have huD (j : Fin 2) : ContDiff ℝ 1 (covD act B j u ∘ torusProj) :=
    contDiff_covD_comp_torusProj act hB (by simpa only [one_add_one_eq_two] using hu) j
  have hvD (j : Fin 2) : ContDiff ℝ 1 (covD act B j v ∘ torusProj) :=
    contDiff_covD_comp_torusProj act hB (by simpa only [one_add_one_eq_two] using hv) j
  have h₁ (j : Fin 2) : PairNormBound (covD act B j u x) (covD act B j v x) (a 1) (d 1) := by
    refine ⟨(norm_covD_le_forceJetSize act B u x j).trans (ha 1).1,
      (norm_covD_le_forceJetSize act B v x j).trans (ha 1).2, ?_⟩
    rw [← Pi.sub_apply, ← covD_sub_of_contDiff act B hu₁ hv₁]
    exact (norm_covD_le_forceJetSize act B (u - v) x j).trans (hd 1)
  refine ⟨⟨hu₁, hv₁, ?_, h₁ k⟩, fun j => ⟨huD j, hvD j, h₁ j, ?_⟩⟩
  · exact ⟨by simpa only [forceJetSize_zero] using (ha 0).1,
      by simpa only [forceJetSize_zero] using (ha 0).2,
      by simpa only [forceJetSize_zero, Pi.sub_apply] using hd 0⟩
  · refine ⟨(norm_covD_covD_le_forceJetSize act B u x k j).trans (ha 2).1,
      (norm_covD_covD_le_forceJetSize act B v x k j).trans (ha 2).2, ?_⟩
    rw [← Pi.sub_apply, ← covD_sub_of_contDiff act B (huD j) (hvD j),
      ← covD_sub_of_contDiff act B hu₁ hv₁]
    exact (norm_covD_covD_le_forceJetSize act B (u - v) x k j).trans (hd 2)

omit [FiniteDimensional ℝ 𝔤] in
private theorem ForceFieldBound.component {act : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] 𝔤}
    {B u v : Torus2 → OneFormVal 𝔤} {k : Fin 2} {x : Torus2} {a₀ a₁ d₀ d₁ : ℝ}
    (hu : ForceFieldBound (oneFormAct act) B k x u v a₀ a₁ d₀ d₁) (i : Fin 2) :
    ForceFieldBound act B k x (fun y => u y i) (fun y => v y i) a₀ a₁ d₀ d₁ := by
  have hBound {p q : OneFormVal 𝔤} {a d : ℝ} (h : PairNormBound p q a d) :
      PairNormBound (p i) (q i) a d :=
    ⟨(PiLp.norm_apply_le p i).trans h.1, (PiLp.norm_apply_le q i).trans h.2.1,
      (PiLp.norm_apply_le (p - q) i).trans h.2.2⟩
  refine ⟨(contDiff_piLp 2).1 hu.left i, (contDiff_piLp 2).1 hu.right i, hBound hu.value, ?_⟩
  rw [← covD_oneFormAct_component act B hu.left, ← covD_oneFormAct_component act B hu.right]
  exact hBound hu.deriv

omit [FiniteDimensional ℝ 𝔤] in
private theorem forceFieldBound_oneForm {act : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] 𝔤}
    {B u v : Torus2 → OneFormVal 𝔤} {k : Fin 2} {x : Torus2} {a₀ a₁ d₀ d₁ : ℝ}
    (hu : ∀ i : Fin 2, ForceFieldBound act B k x (fun y => u y i) (fun y => v y i)
      a₀ a₁ d₀ d₁) :
    ForceFieldBound (oneFormAct act) B k x u v (a₀ + a₀) (a₁ + a₁) (d₀ + d₀) (d₁ + d₁) := by
  have hBound {p q : OneFormVal 𝔤} {a d : ℝ} (h : ∀ i, PairNormBound (p i) (q i) a d) :
      PairNormBound p q (a + a) (d + d) :=
    ⟨(norm_oneFormVal_le p).trans (add_le_add (h 0).1 (h 1).1),
      (norm_oneFormVal_le q).trans (add_le_add (h 0).2.1 (h 1).2.1),
      (norm_oneFormVal_le (p - q)).trans (add_le_add (h 0).2.2 (h 1).2.2)⟩
  have hu₁ := (contDiff_piLp 2).2 fun i => (hu i).left
  have hv₁ := (contDiff_piLp 2).2 fun i => (hu i).right
  refine ⟨hu₁, hv₁, hBound (fun i => (hu i).value), hBound fun i => ?_⟩
  rw [covD_oneFormAct_component act B hu₁, covD_oneFormAct_component act B hv₁]
  exact (hu i).deriv

omit [FiniteDimensional ℝ 𝔤] in
private theorem forceJetSize_bounds {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : Torus2 → OneFormVal 𝔤}
    {u v : Torus2 → E} {x : Torus2} {a₀ a₁ d₀ d₁ : ℝ}
    (h : ∀ k : Fin 2, ForceFieldBound act B k x u v a₀ a₁ d₀ d₁) :
    (deterministicForceJetSize act B u x 0 ≤ a₀ ∧
      deterministicForceJetSize act B u x 1 ≤ a₁ + a₁) ∧
    (deterministicForceJetSize act B (u - v) x 0 ≤ d₀ ∧
      deterministicForceJetSize act B (u - v) x 1 ≤ d₁ + d₁) := by
  simp only [forceJetSize_zero, forceJetSize_one]
  rw [covD_sub_of_contDiff act B (h 0).left (h 0).right 0,
    covD_sub_of_contDiff act B (h 0).left (h 0).right 1]
  exact ⟨⟨(h 0).value.1, add_le_add (h 0).deriv.1 (h 1).deriv.1⟩,
    ⟨(h 0).value.2.2, add_le_add (h 0).deriv.2.2 (h 1).deriv.2.2⟩⟩

omit [FiniteDimensional ℝ 𝔤] in
private theorem forceJetSize_nonneg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : Torus2 → OneFormVal 𝔤) (u : Torus2 → E)
    (x : Torus2) (m : ℕ) : 0 ≤ deterministicForceJetSize act B u x m := by
  apply List.sum_nonneg
  intro a ha
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
  exact norm_nonneg _

-- Common envelopes allow the same product expansions to prove both estimates.
private theorem exists_deterministicForces_jetBounds (S : YMHSetting n 𝔤 V) :
    ∃ K : ℝ, 0 < K ∧
    ∀ {B C C' : Torus2 → OneFormVal 𝔤} {H H' : Torus2 → V} (x : Torus2) (b h : ℕ → ℝ),
      ContDiff ℝ 1 (B ∘ torusProj) → ContDiff ℝ 2 (C ∘ torusProj) →
      ContDiff ℝ 2 (C' ∘ torusProj) → ContDiff ℝ 2 (H ∘ torusProj) →
      ContDiff ℝ 2 (H' ∘ torusProj) →
      let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
      let conn := fun U => deterministicForceJetSize (oneFormAct S.bracket) B U x
      let higgs := fun U => deterministicForceJetSize act B U x
      (∀ j, conn C j ≤ b j ∧ conn C' j ≤ b j) →
      (∀ j, higgs H j ≤ h j ∧ higgs H' j ≤ h j) →
      let db := conn (C - C')
      let dh := higgs (H - H')
      let G := deterministicConnectionForce S B C H
      let G' := deterministicConnectionForce S B C' H'
      let F := deterministicHiggsForce S B C H
      let F' := deterministicHiggsForce S B C' H'
      let g₀ := b 0 * b 1 + b 0 ^ 3 + h 0 * h 1 + b 0 * h 0 ^ 2
      let g₁ := b 1 ^ 2 + b 0 * b 2 + b 0 ^ 2 * b 1 +
        h 1 ^ 2 + h 0 * h 2 + b 1 * h 0 ^ 2 + b 0 * h 0 * h 1
      let f₀ := b 0 * h 1 + b 0 ^ 2 * h 0 + h 0 ^ 3
      let f₁ := b 1 * h 1 + b 0 * h 2 + b 0 * b 1 * h 0 + b 0 ^ 2 * h 1 + h 0 ^ 2 * h 1
      let dg₀ := db 0 * (b 1 + b 0 ^ 2 + h 0 ^ 2) + b 0 * db 1 +
        dh 0 * (h 1 + b 0 * h 0) + h 0 * dh 1
      let dg₁ := db 0 * (b 2 + b 0 * b 1 + h 0 * h 1) +
        db 1 * (b 1 + b 0 ^ 2 + h 0 ^ 2) + b 0 * db 2 +
        dh 0 * (h 2 + b 1 * h 0 + b 0 * h 1) + dh 1 * (h 1 + b 0 * h 0) + h 0 * dh 2
      let df₀ := db 0 * (h 1 + b 0 * h 0) + b 0 * dh 1 + dh 0 * (b 0 ^ 2 + h 0 ^ 2)
      let df₁ := db 0 * (h 2 + b 1 * h 0 + b 0 * h 1) +
        db 1 * (h 1 + b 0 * h 0) + b 0 * dh 2 + dh 0 * (b 0 * b 1 + h 0 * h 1) +
        dh 1 * (b 1 + b 0 ^ 2 + h 0 ^ 2)
      (conn G 0 ≤ K * g₀ ∧ conn G 1 ≤ K * g₁ ∧ higgs F 0 ≤ K * f₀ ∧
        higgs F 1 ≤ K * f₁) ∧
      (conn (G - G') 0 ≤ K * dg₀ ∧ conn (G - G') 1 ≤ K * dg₁ ∧
        higgs (F - F') 0 ≤ K * df₀ ∧ higgs (F - F') 1 ≤ K * df₁) := by
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  let bracket := S.bracket.toContinuousBilinearMap
  let rho := act.toContinuousBilinearMap
  let current := ((TensorProduct.mk ℝ V V).compr₂ (bil S)).toContinuousBilinearMap
  let dot : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  let scale : ℝ →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℝ
  let M := 1 + ‖bracket‖ + ‖rho‖ + ‖current‖ + ‖dot‖ + ‖scale‖
  have hM : 0 < M := by dsimp only [M]; positivity
  have hBracket : ‖bracket‖ ≤ M := by apply sub_nonneg.mp; dsimp only [M]; ring_nf; positivity
  have hRho : ‖rho‖ ≤ M := by apply sub_nonneg.mp; dsimp only [M]; ring_nf; positivity
  have hCurrent : ‖current‖ ≤ M := by apply sub_nonneg.mp; dsimp only [M]; ring_nf; positivity
  have hDot : ‖dot‖ ≤ M := by apply sub_nonneg.mp; dsimp only [M]; ring_nf; positivity
  have hScale : ‖scale‖ ≤ M := by apply sub_nonneg.mp; dsimp only [M]; ring_nf; positivity
  have bracket_eq (X u v : 𝔤) :
      S.bracket X (bracket u v) = bracket (S.bracket X u) v + bracket u (S.bracket X v) := by
    exact S.bracket_leibniz X u v
  have rho_eq (X u : 𝔤) (v : V) :
      act X (rho u v) = rho (S.bracket X u) v + rho u (act X v) := by
    change S.ρStar X (S.ρStar u v) = S.ρStar (S.bracket X u) v + S.ρStar u (S.ρStar X v)
    rw [show S.ρStar (S.bracket X u) v =
      S.ρStar X (S.ρStar u v) - S.ρStar u (S.ρStar X v) from S.ρStar_act X u v]
    abel
  have current_eq (X : 𝔤) (u v : V) :
      S.bracket X (current u v) = current (act X u) v + current u (act X v) :=
    bracket_bil_tmul_eq S X u v
  have dot_eq (X : 𝔤) (u v : V) :
      (0 : 𝔤 →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) X (dot u v) = dot (act X u) v + dot u (act X v) := by
    change 0 = inner ℝ (S.ρStar X u) v + inner ℝ u (S.ρStar X v)
    rw [S.inner_rhoStar_left, neg_add_cancel]
  have dot_self (v : V) : dot v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  have scale_eq (X : 𝔤) (r : ℝ) (v : V) :
      act X (scale r v) = scale ((0 : 𝔤 →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) X r) v + scale r (act X v) := by
    simp only [scale, ContinuousLinearMap.lsmul_apply, map_smul, LinearMap.zero_apply,
      zero_smul, zero_add]
  -- This covers the finite sums, the Leibniz terms, and each telescoped factor.
  let K := 64 * (M + M ^ 2)
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro B C C' H H' x b h hB hC hC' hH hH' act' conn higgs hb hh db dh G G' F F'
    g₀ g₁ f₀ f₁ dg₀ dg₁ df₀ df₁
  have hbₙ (j : ℕ) : 0 ≤ b j := (forceJetSize_nonneg (oneFormAct S.bracket) B C x j).trans (hb j).1
  have hhₙ (j : ℕ) : 0 ≤ h j := (forceJetSize_nonneg act B H x j).trans (hh j).1
  have hdbₙ (j : ℕ) : 0 ≤ db j := forceJetSize_nonneg (oneFormAct S.bracket) B (C - C') x j
  have hdhₙ (j : ℕ) : 0 ≤ dh j := forceJetSize_nonneg act B (H - H') x j
  have hb₀ := hbₙ 0
  have hb₁ := hbₙ 1
  have hb₂ := hbₙ 2
  have hh₀ := hhₙ 0
  have hh₁ := hhₙ 1
  have hh₂ := hhₙ 2
  have hdb₀ := hdbₙ 0
  have hdb₁ := hdbₙ 1
  have hdb₂ := hdbₙ 2
  have hdh₀ := hdhₙ 0
  have hdh₁ := hdhₙ 1
  have hdh₂ := hdhₙ 2
  have hC₁ : ContDiff ℝ 1 (C ∘ torusProj) := hC.of_le (by norm_num)
  have hC'₁ : ContDiff ℝ 1 (C' ∘ torusProj) := hC'.of_le (by norm_num)
  have hConnFields (k : Fin 2) :=
    inputForceFieldBounds (oneFormAct S.bracket) hB hC hC' x k (d := db) hb (fun _ => le_rfl)
  have hConn (k i : Fin 2) := (hConnFields k).1.component i
  have hConnD (k j i : Fin 2) :
      ForceFieldBound S.bracket B k x (covD S.bracket B j (fun y => C y i))
        (covD S.bracket B j (fun y => C' y i)) (b 1) (b 2) (db 1) (db 2) := by
    have hD := ((hConnFields k).2 j).component i
    simpa only [covD_oneFormAct_component S.bracket B hC₁,
      covD_oneFormAct_component S.bracket B hC'₁] using hD
  have hHiggs (k : Fin 2) :=
    inputForceFieldBounds act hB hH hH' x k (d := dh) hh (fun _ => le_rfl)
  have hG : conn G 0 ≤ K * g₀ ∧ conn G 1 ≤ K * g₁ ∧
      conn (G - G') 0 ≤ K * dg₀ ∧ conn (G - G') 1 ≤ K * dg₁ := by
    as_aux_lemma =>
      have bound := forceJetSize_bounds (u := G) (v := G') fun k =>
        forceFieldBound_oneForm (act := S.bracket) (B := B) (x := x) (k := k) fun i => by
          have summand (j : Fin 2) :=
            let p := (hConn k j).bilin bracket hBracket bracket_eq (hConnD k j i)
            let q := (hConn k j).bilin bracket hBracket bracket_eq (hConnD k i j)
            let r := (hConn k j).bilin bracket hBracket bracket_eq
              ((hConn k j).bilin bracket hBracket bracket_eq (hConn k i))
            ((p.add p).sub q).add r
          have shifted := ((hHiggs k).2 i).add
            ((hConn k i).bilin rho hRho rho_eq (hHiggs k).1)
          have J := (hHiggs k).1.bilin current hCurrent current_eq shifted
          have total := ((summand 0).add (summand 1)).add J
          convert total using 1 <;> funext y <;>
            simp only [G, G', deterministicConnectionForce, backgroundDeturckForce,
              deterministicHiggsCurrent, PiLp.add_apply, Fin.sum_univ_two, two_smul,
              covD_add_connection, bracket, rho, current, act,
              LinearMap.toContinuousBilinearMap_apply, LinearMap.compr₂_apply,
              TensorProduct.mk_apply, Pi.add_apply, Pi.sub_apply, LinearMap.comp_apply,
              ContinuousLinearMap.coeLM_apply]
      refine ⟨bound.1.1.trans ?_, bound.1.2.trans ?_, bound.2.1.trans ?_, bound.2.2.trans ?_⟩
      all_goals
        apply sub_nonneg.mp
        dsimp only [K, g₀, g₁, dg₀, dg₁]
        clear * - hM hb₀ hb₁ hb₂ hh₀ hh₁ hh₂ hdb₀ hdb₁ hdb₂ hdh₀ hdh₁ hdh₂
        clear_value M db dh
        ring_nf
        positivity
  have hF : higgs F 0 ≤ K * f₀ ∧ higgs F 1 ≤ K * f₁ ∧
      higgs (F - F') 0 ≤ K * df₀ ∧ higgs (F - F') 1 ≤ K * df₁ := by
    as_aux_lemma =>
      have bound := forceJetSize_bounds (act := act) (B := B) (x := x)
        (u := F) (v := F') fun k => by
          have linear (j : Fin 2) :=
            (hConn k j).bilin rho hRho rho_eq ((hHiggs k).2 j)
          have square (j : Fin 2) :=
            (hConn k j).bilin rho hRho rho_eq ((hConn k j).bilin rho hRho rho_eq (hHiggs k).1)
          have normSq := (hHiggs k).1.bilin dot hDot dot_eq (hHiggs k).1
          have cube := normSq.bilin scale hScale scale_eq (hHiggs k).1
          have total := (((linear 0).add (linear 0)).add ((linear 1).add (linear 1))).add
            ((square 0).add (square 1)) |>.sub cube
          convert total using 1 <;> funext y <;>
            simp only [F, F', deterministicHiggsForce, Fin.sum_univ_two, two_smul,
              rho, dot_self, scale, act, LinearMap.toContinuousBilinearMap_apply,
              LinearMap.comp_apply, ContinuousLinearMap.coeLM_apply,
              ContinuousLinearMap.lsmul_apply, Pi.add_apply, Pi.sub_apply] <;> rfl
      refine ⟨bound.1.1.trans ?_, bound.1.2.trans ?_, bound.2.1.trans ?_, bound.2.2.trans ?_⟩
      all_goals
        apply sub_nonneg.mp
        dsimp only [K, f₀, f₁, df₀, df₁]
        clear * - hM hb₀ hb₁ hb₂ hh₀ hh₁ hh₂ hdb₀ hdb₁ hdb₂ hdh₀ hdh₁ hdh₂
        clear_value M db dh
        ring_nf
        positivity
  exact ⟨⟨hG.1, hG.2.1, hF.1, hF.2.1⟩, ⟨hG.2.2.1, hG.2.2.2, hF.2.2.1, hF.2.2.2⟩⟩

/-- Internal (L6856–6872, L6890–6914): pointwise zeroth- and first-order jet bounds of the
deterministic connection and Higgs forces in terms of the jets of `C` and `H`.

Route: expand the shifted current and the Higgs polynomial, then differentiate each product once
with the product rule `covD_bilin_apply` and the infinitesimal equivariance of the current
(`bracket_bil_tmul_eq`). The bilinear factors are bounded by the operator norms of their
continuous bilinear maps. The representation factors are differentiated by `covD_bilin_apply`
together with `S.ρStar_act`, and the squared norm by skewness. `C¹` regularity of `B`
suffices. -/
theorem exists_deterministicForces_jetSize_le (S : YMHSetting n 𝔤 V) :
    ∃ K : ℝ, 0 < K ∧ ∀ {B C : Torus2 → OneFormVal 𝔤} {H : Torus2 → V},
      ContDiff ℝ 1 (B ∘ torusProj) → ContDiff ℝ 2 (C ∘ torusProj) →
      ContDiff ℝ 2 (H ∘ torusProj) → ∀ x : Torus2,
      let b := deterministicForceJetSize (oneFormAct S.bracket) B C x
      let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
      let h := deterministicForceJetSize act B H x
      let G := deterministicForceJetSize (oneFormAct S.bracket) B
        (deterministicConnectionForce S B C H) x
      let F := deterministicForceJetSize act B (deterministicHiggsForce S B C H) x
      G 0 ≤ K * (b 0 * b 1 + b 0 ^ 3 + h 0 * h 1 + b 0 * h 0 ^ 2) ∧
      G 1 ≤ K * (b 1 ^ 2 + b 0 * b 2 + b 0 ^ 2 * b 1 +
        h 1 ^ 2 + h 0 * h 2 + b 1 * h 0 ^ 2 + b 0 * h 0 * h 1) ∧
      F 0 ≤ K * (b 0 * h 1 + b 0 ^ 2 * h 0 + h 0 ^ 3) ∧
      F 1 ≤ K * (b 1 * h 1 + b 0 * h 2 + b 0 * b 1 * h 0 +
        b 0 ^ 2 * h 1 + h 0 ^ 2 * h 1) := by
  obtain ⟨K, hK, hForce⟩ := exists_deterministicForces_jetBounds S
  refine ⟨K, hK, ?_⟩
  intro B C H hB hC hH x
  let b := deterministicForceJetSize (oneFormAct S.bracket) B C x
  let h := deterministicForceJetSize ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B H x
  exact (hForce (B := B) (C := C) (C' := C) (H := H) (H' := H) x b h
    hB hC hC hH hH (fun _ => ⟨le_rfl, le_rfl⟩) (fun _ => ⟨le_rfl, le_rfl⟩)).1

/-- Internal (L6856–6872, L6890–6914): the difference bounds for the two forcing polynomials on
a fixed background `B`.

Route: telescope one factor at a time in the product expansions used for
`exists_deterministicForces_jetSize_le`; each term contains exactly one difference jet. The cubic
Higgs difference is bounded by `(a² + ab + b²) |H − H'|`. The sums `b`, `h` of both jet families
dominate every telescope factor. -/
theorem exists_deterministicForces_sub_jetSize_le (S : YMHSetting n 𝔤 V) :
    ∃ K : ℝ, 0 < K ∧ ∀ {B C C' : Torus2 → OneFormVal 𝔤} {H H' : Torus2 → V},
      ContDiff ℝ 1 (B ∘ torusProj) → ContDiff ℝ 2 (C ∘ torusProj) →
      ContDiff ℝ 2 (C' ∘ torusProj) → ContDiff ℝ 2 (H ∘ torusProj) →
      ContDiff ℝ 2 (H' ∘ torusProj) → ∀ x : Torus2,
      let conn := fun U => deterministicForceJetSize (oneFormAct S.bracket) B U x
      let higgs := fun U =>
        deterministicForceJetSize ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B U x
      let b := fun j => conn C j + conn C' j
      let h := fun j => higgs H j + higgs H' j
      let db := conn (C - C')
      let dh := higgs (H - H')
      let G := conn (deterministicConnectionForce S B C H - deterministicConnectionForce S B C' H')
      let F := higgs (deterministicHiggsForce S B C H - deterministicHiggsForce S B C' H')
      G 0 ≤ K * (db 0 * (b 1 + b 0 ^ 2 + h 0 ^ 2) + b 0 * db 1 +
        dh 0 * (h 1 + b 0 * h 0) + h 0 * dh 1) ∧
      G 1 ≤ K * (db 0 * (b 2 + b 0 * b 1 + h 0 * h 1) +
        db 1 * (b 1 + b 0 ^ 2 + h 0 ^ 2) + b 0 * db 2 +
        dh 0 * (h 2 + b 1 * h 0 + b 0 * h 1) +
        dh 1 * (h 1 + b 0 * h 0) + h 0 * dh 2) ∧
      F 0 ≤ K * (db 0 * (h 1 + b 0 * h 0) + b 0 * dh 1 +
        dh 0 * (b 0 ^ 2 + h 0 ^ 2)) ∧
      F 1 ≤ K * (db 0 * (h 2 + b 1 * h 0 + b 0 * h 1) +
        db 1 * (h 1 + b 0 * h 0) + b 0 * dh 2 +
        dh 0 * (b 0 * b 1 + h 0 * h 1) +
        dh 1 * (b 1 + b 0 ^ 2 + h 0 ^ 2)) := by
  obtain ⟨K, hK, hForce⟩ := exists_deterministicForces_jetBounds S
  refine ⟨K, hK, ?_⟩
  intro B C C' H H' hB hC hC' hH hH' x
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  let conn := fun U => deterministicForceJetSize (oneFormAct S.bracket) B U x
  let higgs := fun U => deterministicForceJetSize act B U x
  have hc (U : Torus2 → OneFormVal 𝔤) (j : ℕ) : 0 ≤ conn U j :=
    forceJetSize_nonneg (oneFormAct S.bracket) B U x j
  have hh (U : Torus2 → V) (j : ℕ) : 0 ≤ higgs U j :=
    forceJetSize_nonneg act B U x j
  exact (hForce (B := B) (C := C) (C' := C') (H := H) (H' := H') x
    (fun j => conn C j + conn C' j) (fun j => higgs H j + higgs H' j)
    hB hC hC' hH hH'
    (fun j => ⟨le_add_of_nonneg_right (hc C' j), le_add_of_nonneg_left (hc C j)⟩)
    (fun j => ⟨le_add_of_nonneg_right (hh H' j), le_add_of_nonneg_left (hh H j)⟩)).2

section ConnectionEnergy

open scoped Interval

private theorem energyJ2_intervalIntegrable_of_nonneg_le {T : ℝ} (hT : 0 ≤ T)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Ioo 0 T)) (hf₀ : ∀ s, 0 ≤ f s)
    (hg : IntervalIntegrable g volume 0 T) (hle : ∀ s ∈ Ioo 0 T, f s ≤ g s) :
    IntervalIntegrable f volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT] at hg ⊢
  refine hg.mono' (hf.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
  simpa only [Real.norm_of_nonneg (hf₀ s)] using hle s hs

private theorem energyJ2_potential_integrable (S : YMHSetting n 𝔤 V)
    {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hF : twoFormL1LinfNorm (fun s => curvature S (B s)) 0 T ≠ ⊤) :
    IntervalIntegrable
      (fun s => ⨆ x : Torus2, ‖Proofs.curvatureHeatPotential S S.bracket (B s) x‖)
      volume 0 T := by
  let P (s : ℝ) (x : Torus2) := Proofs.curvatureHeatPotential S S.bracket (B s) x
  have hP : ContinuousOn (fun s => ⨆ x, ‖P s x‖) (Ioo 0 T) := by
    intro s hs
    let a := s / 2
    have ha : 0 < a := half_pos hs.1
    have has : a < s := half_lt_self hs.1
    have hBs := hB.1.mono (prod_mono
      (show Icc a T ⊆ Ioc 0 T from fun _ hr => ⟨ha.trans_le hr.1, hr.2⟩) Subset.rfl)
    have hcurv : Continuous (fun q : Icc a T × Torus2 => curvature S (B q.1) q.2) :=
      continuous_pi fun i => continuous_pi fun j =>
        continuous_torusLift_slab (f := fun r x => curvature S (B r) x i j)
          (Proofs.contDiffOn_curvature_torusLift S (has.trans hs.2) (m := 0)
            (hBs.of_le (by simp)) i j).continuousOn
    have hPs : Continuous (fun q : Icc a T × Torus2 => P q.1 q.2) :=
      ((Proofs.curvatureHeatAction S.bracket).continuous.comp hcurv).const_smul (2 : ℝ)
    exact ((continuousOn_iSup_norm_of_torusSlab (F := P) hPs s ⟨has.le, hs.2.le⟩).continuousAt
      (Filter.mem_of_superset (Ioo_mem_nhds has hs.2) Ioo_subset_Icc_self)).continuousWithinAt
  let A (s : ℝ) (x : Torus2) := curvature S (B s) x 0 1
  let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
  have hL : 0 ≤ L := mul_nonneg zero_le_two (ContinuousLinearMap.opNorm_nonneg _)
  have hA := intervalIntegrable_iSup_curvature01_of_twoFormL1LinfNorm_ne_top S
    hT.le le_rfl hB (fun _ _ => rfl) hF
  refine energyJ2_intervalIntegrable_of_nonneg_le hT.le hP
    (fun s => Real.iSup_nonneg fun x => norm_nonneg (P s x)) (hA.const_mul L) ?_
  intro s hs
  have hAc : Continuous (A s) := by
    apply continuous_of_continuous_comp_torusProj
    have hs' : s ∈ Ioc 0 T := Ioo_subset_Ioc_self hs
    have hB₁ : ContDiff ℝ 1 (B s ∘ torusProj) :=
      (contDiff_torusLift_slice hB.1 hs').of_le (by simp)
    exact (contDiff_curvature S (m := 0) hB₁ 0 1).continuous
  have hAb : BddAbove (range fun x => ‖A s x‖) := by
    rw [← image_univ]
    exact isCompact_univ.bddAbove_image hAc.norm.continuousOn
  exact ciSup_le fun x =>
    (Proofs.norm_curvatureHeatPotential_bracket_le S (B s) x).trans
      (mul_le_mul_of_nonneg_left (le_ciSup hAb x) hL)

private theorem energyJ2_force_continuousOn (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B C : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hC : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => C q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) =>
      backgroundDeturckForce S (B q.1) (C q.1) (torusProj q.2)) (Ioc 0 T ×ˢ univ) := by
  apply continuousOn_of_locally_continuousOn
  intro q hq
  let a := q.1 / 2
  have ha : 0 < a := half_pos hq.1.1
  have haq : a < q.1 := half_lt_self hq.1.1
  let A := Icc a T ×ˢ (univ : Set (Fin 2 → ℝ))
  have hsub : A ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (fun _ hr => ⟨ha.trans_le hr.1, hr.2⟩) Subset.rfl
  let u (i : Fin 2) (p : ℝ × (Fin 2 → ℝ)) := C p.1 (torusProj p.2) i
  let d (i j : Fin 2) (p : ℝ × (Fin 2 → ℝ)) :=
    covD S.bracket (B p.1) i (fun x => C p.1 x j) (torusProj p.2)
  have hu (i : Fin 2) : ContDiffOn ℝ 1 (u i) A :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn
      ((hC.mono hsub).of_le (by simp))
  have hd (i j : Fin 2) : ContinuousOn (d i j) A :=
    (Proofs.contDiffOn_covD_torusLift S.bracket (haq.trans_le hq.1.2) (m := 0)
      (u := fun s x => C s x j) ((hB.1.mono hsub).of_le (by simp))
      (by simpa only [zero_add] using hu j) i).continuousOn
  have hb (i : Fin 2) {f : (ℝ × (Fin 2 → ℝ)) → 𝔤} (hf : ContinuousOn f A) :
      ContinuousOn (fun p => S.bracket (u i p) (f p)) A :=
    (S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn (hu i).continuousOn)
      |>.clm_apply hf
  have hforce : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      backgroundDeturckForce S (B p.1) (C p.1) (torusProj p.2)) A := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => 𝔤)).comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    exact continuousOn_finsetSum _ fun j _ =>
      (((hb j (hd j i)).const_smul (2 : ℝ)).sub (hb j (hd i j))).add
        (hb j (hb j (hu i).continuousOn))
  exact ⟨Ioi a ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨haq, mem_univ _⟩,
    hforce.mono (fun _ hp => ⟨⟨hp.2.1.le, hp.1.1.2⟩, hp.1.2⟩)⟩

private theorem energyJ2_lpNorm_two {E : Type*} [NormedAddCommGroup E]
    {f : Torus2 → E} (hf : Continuous f) :
    lpNorm f 2 volume = Real.sqrt (∫ x, ‖f x‖ ^ 2) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable,
    Real.sqrt_eq_rpow]
  norm_num [Real.rpow_two]

private theorem energyJ2_sqrt_integral_norm_sq_add_le {E : Type*} [NormedAddCommGroup E]
    {f g u : Torus2 → E} (hf : Continuous f) (hg : Continuous g) (hu : Continuous u)
    {a : ℝ} (ha : 0 ≤ a) (hbound : ∀ x, ‖f x‖ ≤ a * ‖u x‖) :
    Real.sqrt (∫ x, ‖f x + g x‖ ^ 2) ≤
      Real.sqrt (∫ x, ‖g x‖ ^ 2) + a * Real.sqrt (∫ x, ‖u x‖ ^ 2) := by
  have hw : MemLp (fun x => a * ‖u x‖) 2 volume :=
    (continuous_const.mul hu.norm).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hmon := lpNorm_mono_real hw hbound
  have hscale : lpNorm (fun x => a * ‖u x‖) 2 volume = a * lpNorm u 2 volume := by
    simpa only [Pi.smul_def, smul_eq_mul, coe_nnnorm, Real.norm_of_nonneg ha,
      lpNorm_norm hu.aestronglyMeasurable] using
      lpNorm_const_smul (p := 2) a (fun x => ‖u x‖) volume
  rw [hscale] at hmon
  have htriangle := lpNorm_add_le (g := g)
    (hf.memLp_of_hasCompactSupport (μ := volume) (.of_compactSpace _)) (p := 2) (by norm_num)
  rw [energyJ2_lpNorm_two (hf.add hg), energyJ2_lpNorm_two hg] at htriangle
  rw [energyJ2_lpNorm_two hu] at hmon
  exact htriangle.trans ((add_le_add hmon le_rfl).trans_eq (add_comm _ _))

/-- Internal (L6967–6978): the conditional zeroth-order energy bound for the connection
correction `C`, with absorption of the running size under a smallness condition.

Route: bound the exact DeTurck self-force by `norm_backgroundDeturckForce_le` (with
`‖∇C‖ ≤ M / √s`), so its `L¹_t L²_x` integral is at most the running `L²` size times
`√T M + T M²`. Apply `sqrt_integral_norm_sq_add_dissipation_le_of_forced` to the full forcing
`G = self-force + J`; this gives `sup U + √(∫ D) ≤ 4 E ∫ ‖G‖`, and `E ≤ Gr` by the transfer in
`ofReal_sqrt_integral_norm_sq_le_gronwallFactor_of_forced`. The curvature `L¹ L^∞` finiteness
gives the integrability of the curvature potential and makes `Gr` a finite real. Absorb the
running size using the smallness condition (`le_two_mul_of_le_mul_add`), then evaluate the
dissipation at `t = T`. The hypothesis
`twoFormL1LinfNorm … ≠ ⊤` keeps `Gr.toReal` from being the junk value `0`. -/
theorem exists_deterministicConnectionEnergy_le_of_small (S : YMHSetting n 𝔤 V) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ}, 0 < T →
      ∀ {B C J : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
      twoFormL1LinfNorm (fun s => curvature S (B s)) 0 T ≠ ⊤ →
      ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => J q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ) →
      IsClassicalSolOn (fun s f x =>
        covLapCurv S S.bracket (B s) f x + (backgroundDeturckForce S (B s) (C s) x + J s x))
        (Ioc 0 T) C →
      ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => C q.1 (torusProj q.2)) (Icc 0 T ×ˢ univ) →
      (∀ x, C 0 x = 0) →
      IntervalIntegrable (fun s => Real.sqrt (∫ x, ‖J s x‖ ^ 2)) volume 0 T →
      ∀ {M : ℝ}, 0 ≤ M →
      (∀ s ∈ Ioc 0 T, ∀ x, ‖C s x‖ ≤ M ∧
        ∀ i j : Fin 2, Real.sqrt s * ‖covD S.bracket (B s) i (fun y => C s y j) x‖ ≤ M) →
      let Gr := (gronwallFactor (2 * ‖S.bracket.toContinuousBilinearMap‖)
        (fun s => curvature S (B s)) 0 T).toReal
      K * Gr * (Real.sqrt T * M + T * M ^ 2) ≤ 1 / 2 →
      let U (s : ℝ) := Real.sqrt (∫ x, ‖C s x‖ ^ 2)
      let D (s : ℝ) := ∫ x, ∑ i : Fin 2, ∑ j : Fin 2,
        ‖covD S.bracket (B s) i (fun y => C s y j) x‖ ^ 2
      IntervalIntegrable D volume 0 T ∧
        ((⨆ t : Icc (0 : ℝ) T, U t) + Real.sqrt (∫ s in 0..T, D s)) ≤
          4 * K * Gr * (∫ s in 0..T, Real.sqrt (∫ x, ‖J s x‖ ^ 2)) := by
  let L := ‖S.bracket.toContinuousBilinearMap‖
  let c := max (12 * L) (2 * L ^ 2)
  let K := max (4 * c) 2
  have hL : 0 ≤ L := ContinuousLinearMap.opNorm_nonneg _
  have hc : 0 ≤ c := (by positivity : 0 ≤ 2 * L ^ 2).trans (le_max_right _ _)
  have hK : 2 ≤ K := le_max_right _ _
  refine ⟨K, zero_lt_two.trans_le hK, ?_⟩
  intro T hT B C J hB hF hJ hsol hC h0 hJi M hM hsize Gr hsmall U D
  let F (s : ℝ) (x : Torus2) := backgroundDeturckForce S (B s) (C s) x
  let G (s : ℝ) (x : Torus2) := F s x + J s x
  let W (s : ℝ) := Real.sqrt (∫ x, ‖J s x‖ ^ 2)
  let H (s : ℝ) := Real.sqrt (∫ x, ‖G s x‖ ^ 2)
  let P (s : ℝ) := ⨆ z : Torus2, ‖Proofs.curvatureHeatPotential S S.bracket (B s) z‖
  let E := Real.exp (∫ s in 0..T, P s)
  let X := ⨆ t : Icc (0 : ℝ) T, U t
  let a (s : ℝ) := 6 * L * M * s ^ (-(1 / 2 : ℝ)) + 2 * L ^ 2 * M ^ 2
  let q := Real.sqrt T * M + T * M ^ 2
  have hX₀ : 0 ≤ X := Real.iSup_nonneg fun _ => Real.sqrt_nonneg _
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hFc := energyJ2_force_continuousOn S hB hsol.1
  have hGc : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => G p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ) := hFc.add hJ
  have hUc : ContinuousOn U (Icc 0 T) := Real.continuous_sqrt.comp_continuousOn
    (continuousOn_torus_integral ((continuous_torus_slab_of_continuousOn_lift hC).norm.pow 2))
  have hXb : BddAbove (range fun t : Icc (0 : ℝ) T => U t) := by
    rw [← image_univ]
    exact isCompact_univ.bddAbove_image
      (continuousOn_iff_continuous_domRestrict.mp hUc).continuousOn
  have hHc : ContinuousOn H (Ioc 0 T) := Real.continuous_sqrt.comp_continuousOn
    (continuousOn_torus_integral ((continuous_torus_slab_of_continuousOn_lift hGc).norm.pow 2))
  have hpoint (s : ℝ) (hs : s ∈ Ioo 0 T) : H s ≤ W s + a s * X := by
    have hs' : s ∈ Ioc 0 T := Ioo_subset_Ioc_self hs
    have hsl {f : ℝ → Torus2 → OneFormVal 𝔤}
        (hf : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
          (Ioc 0 T ×ˢ univ)) : Continuous (f s) := by
      let t : Ioc (0 : ℝ) T := ⟨s, hs'⟩
      change Continuous ((fun p : Ioc (0 : ℝ) T × Torus2 => f p.1 p.2) ∘ fun x => (t, x))
      exact (continuous_torus_slab_of_continuousOn_lift hf).comp
        (continuous_const.prodMk continuous_id)
    have ha : 0 ≤ a s :=
      add_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL) hM) (Real.rpow_nonneg hs.1.le _))
        (by positivity)
    refine (energyJ2_sqrt_integral_norm_sq_add_le (hsl hFc) (hsl hJ)
      (hsl hsol.1.continuousOn) ha ?_).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_ciSup hXb ⟨s, hs.1.le, hs.2.le⟩) ha))
    intro x
    have hd (i j : Fin 2) (y : Torus2) :
        ‖covD S.bracket (B s) j (fun z => C s z i) y‖ ≤ M / Real.sqrt s :=
      (le_div_iff₀ (Real.sqrt_pos.2 hs.1)).mpr (by
        simpa only [mul_comm] using (hsize s hs' y).2 j i)
    have h := norm_backgroundDeturckForce_le S hd (fun y => (hsize s hs' y).1) x
    refine h.trans_eq ?_
    change L * (6 * (M / Real.sqrt s) + 2 * L * M ^ 2) * ‖C s x‖ = a s * ‖C s x‖
    congr 1
    dsimp only [a]
    rw [Real.rpow_neg hs.1.le, ← Real.sqrt_eq_rpow]
    ring
  have hpow : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hai : IntervalIntegrable a volume 0 T :=
    (hpow.const_mul (6 * L * M)).add intervalIntegrable_const
  have hWi : IntervalIntegrable W volume 0 T := hJi
  have hmajor : IntervalIntegrable (fun s => W s + a s * X) volume 0 T :=
    hWi.add (hai.mul_const X)
  have hHi : IntervalIntegrable H volume 0 T :=
    energyJ2_intervalIntegrable_of_nonneg_le hT.le (hHc.mono Ioo_subset_Ioc_self)
      (fun _ => Real.sqrt_nonneg _) hmajor hpoint
  have hpower : (∫ s in 0..T, s ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt T := by
    rw [integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ))), Real.sqrt_eq_rpow]
    norm_num [Real.zero_rpow (show (1 / 2 : ℝ) ≠ 0 by norm_num)]
    ring
  have hint_a : (∫ s in 0..T, a s) ≤ c * q := by
    calc
      _ = (12 * L) * (Real.sqrt T * M) + (2 * L ^ 2) * (T * M ^ 2) := by
        simp only [a, intervalIntegral.integral_add (hpow.const_mul (6 * L * M))
          intervalIntegrable_const, intervalIntegral.integral_const_mul, hpower,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        ring
      _ ≤ c * q := by
        change _ ≤ c * (Real.sqrt T * M + T * M ^ 2)
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hHle : (∫ s in 0..T, H s) ≤ (∫ s in 0..T, W s) + c * q * X := by
    refine (intervalIntegral.integral_mono_on_of_le_Ioo hT.le hHi hmajor hpoint).trans ?_
    rw [intervalIntegral.integral_add hWi (hai.mul_const X), intervalIntegral.integral_mul_const]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hint_a hX₀)
  have hPi := energyJ2_potential_integrable S hT hB hF
  have hGrtop : gronwallFactor (2 * L) (fun s => curvature S (B s)) 0 T ≠ ⊤ := by
    rw [gronwallFactor, ennrealExpMul_of_ne_top _ hF]
    exact ENNReal.ofReal_ne_top
  have hEGr : E ≤ Gr := by
    have h := ofReal_exp_curvatureHeatPotential_le_gronwallFactor S B (c := 1) zero_le_one hT.le
    rw [one_mul, one_mul] at h
    have h' := ENNReal.toReal_mono hGrtop h
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h'
    exact h'
  have hGr : 0 ≤ Gr := ENNReal.toReal_nonneg
  have hDswap (s : ℝ) :
      (∫ x, ∑ i : Fin 2, ∑ j : Fin 2, ‖covD S.bracket (B s) j (fun y => C s y i) x‖ ^ 2)
        = D s := by
    unfold D
    congr 1
    funext x
    exact Finset.sum_comm
  have henergy (t : ℝ) (ht : t ∈ Icc 0 T) :
      IntervalIntegrable D volume 0 t ∧
        U t + Real.sqrt (2 * ∫ s in 0..t, D s) ≤ 2 * (E * ∫ s in 0..t, H s) := by
    simpa only [hDswap, U, E, P, H] using
      sqrt_integral_norm_sq_add_dissipation_le_of_forced S hT hB hGc hsol hC h0 hHi hPi ht
  obtain ⟨hDi, hterminal⟩ := henergy T (right_mem_Icc.mpr hT.le)
  refine ⟨hDi, ?_⟩
  have hXle : X ≤ 2 * (E * ∫ s in 0..T, H s) := by
    have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, left_mem_Icc.mpr hT.le⟩⟩
    refine ciSup_le fun t => (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
      ((henergy t t.2).2.trans ?_)
    have hmono := intervalIntegral.integral_mono_interval le_rfl t.2.1 t.2.2
      (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _) hHi
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (Real.exp_nonneg _))
      zero_le_two
  let Y := Real.sqrt (∫ s in 0..T, D s)
  have hY₀ : 0 ≤ Y := Real.sqrt_nonneg _
  have hYle : Y ≤ 2 * (E * ∫ s in 0..T, H s) := by
    have hD₀ : 0 ≤ ∫ s in 0..T, D s :=
      intervalIntegral.integral_nonneg_of_forall hT.le
        (fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact (Real.sqrt_le_sqrt (le_mul_of_one_le_left hD₀ one_le_two)).trans
      ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hterminal)
  have hW₀ : 0 ≤ ∫ s in 0..T, W s :=
    intervalIntegral.integral_nonneg_of_forall hT.le (fun _ => Real.sqrt_nonneg _)
  have hH₀ : 0 ≤ ∫ s in 0..T, H s :=
    intervalIntegral.integral_nonneg_of_forall hT.le (fun _ => Real.sqrt_nonneg _)
  have hcoeff : 4 * Gr * (c * q) ≤ 1 / 2 := by
    calc
      _ = (4 * c) * (Gr * q) := by ring
      _ ≤ K * (Gr * q) := mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hGr hq)
      _ = K * Gr * q := by rw [mul_assoc]
      _ ≤ _ := hsmall
  have hXY : X + Y ≤ (4 * Gr) * ((∫ s in 0..T, W s) + (c * q) * (X + Y)) := by
    calc
      _ ≤ 4 * (E * ∫ s in 0..T, H s) := by linarith only [hXle, hYle]
      _ ≤ (4 * Gr) * (∫ s in 0..T, H s) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEGr hH₀) (by norm_num)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hHle.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hY₀) (mul_nonneg hc hq)))
  calc
    X + Y ≤ 2 * (4 * Gr) * (∫ s in 0..T, W s) :=
      le_two_mul_of_le_mul_add (by positivity) hW₀ hcoeff hXY
    _ = (2 * 4) * Gr * (∫ s in 0..T, W s) := by rw [mul_assoc 2 4 Gr]
    _ ≤ 4 * K * Gr * (∫ s in 0..T, W s) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (by linarith only [hK] : 2 * 4 ≤ 4 * K) hGr) hW₀


/-- Internal (L6981–6985): integration by parts for the covariant divergence of a family of
one-forms, `∫ ⟨u, Σᵢ ∇_{B,i} Qᵢ⟩ = -∫ Σᵢⱼ ⟨∇_{B,i} uⱼ, Qᵢⱼ⟩`.

Route: expand the `PiLp` inner product and apply `integral_inner_covD_eq_neg` for each pair
`(i, j)`. The `C¹` lifts give
integrable pairings on the compact torus. -/
theorem integral_inner_deterministicCovariantDivergence_eq_neg (S : YMHSetting n 𝔤 V)
    {B u : Torus2 → OneFormVal 𝔤} {Q : Fin 2 → Torus2 → OneFormVal 𝔤}
    (hB : ContDiff ℝ 1 (B ∘ torusProj)) (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (hQ : ∀ i, ContDiff ℝ 1 (Q i ∘ torusProj)) :
    let divQ (x : Torus2) : OneFormVal 𝔤 := WithLp.toLp 2 (fun j : Fin 2 =>
      ∑ i : Fin 2, covD S.bracket B i (fun y => Q i y j) x)
    (∫ x, inner ℝ (u x) (divQ x)) =
      -(∫ x, ∑ i : Fin 2, ∑ j : Fin 2,
        inner ℝ (covD S.bracket B i (fun y => u y j) x) (Q i x j)) := by
  intro divQ
  have hcomponent {f : Torus2 → OneFormVal 𝔤} (hf : ContDiff ℝ 1 (f ∘ torusProj))
      (j : Fin 2) : ContDiff ℝ 1 ((fun x => f x j) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hf
  let l (i j : Fin 2) (x : Torus2) :=
    inner ℝ (u x j) (covD S.bracket B i (fun y => Q i y j) x)
  let r (i j : Fin 2) (x : Torus2) :=
    inner ℝ (covD S.bracket B i (fun y => u y j) x) (Q i x j)
  have hl (i j : Fin 2) : Integrable (l i j) :=
    ((continuous_of_continuous_comp_torusProj (hcomponent hu j).continuous).inner
      (continuous_covD_bracket S hB (hcomponent (hQ i) j) i)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hr (i j : Fin 2) : Integrable (r i j) :=
    ((continuous_covD_bracket S hB (hcomponent hu j) i).inner
      (continuous_of_continuous_comp_torusProj (hcomponent (hQ i) j).continuous))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hdiv (x : Torus2) : inner ℝ (u x) (divQ x) = ∑ i : Fin 2, ∑ j : Fin 2, l i j x := by
    simp only [divQ, PiLp.inner_apply, inner_sum, l]
    exact Finset.sum_comm
  have hsum {f : Fin 2 → Fin 2 → Torus2 → ℝ} (hf : ∀ i j, Integrable (f i j)) :
      (∫ x, ∑ i : Fin 2, ∑ j : Fin 2, f i j x) =
        ∑ i : Fin 2, ∑ j : Fin 2, ∫ x, f i j x := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hf i j)]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hf i j
  simp_rw [hdiv]
  change (∫ x, ∑ i : Fin 2, ∑ j : Fin 2, l i j x) = -(∫ x, ∑ i, ∑ j, r i j x)
  rw [hsum hl, hsum hr, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (∫ x, l i j x) = -(∫ x, r i j x)
  rw [show (∫ x, r i j x) = -(∫ x, l i j x) from
    integral_inner_covD_eq_neg S hB (hcomponent hu j) (hcomponent (hQ i) j) i, neg_neg]

end ConnectionEnergy

section TerminalBounds

open Filter Proofs
open scoped ContDiff Interval Topology

/-- Internal, TeX L7140–7146. Expand the shifted scalar Laplacian and use the
equivariant product rule on the term with one derivative on the Higgs field. -/
theorem deterministicHiggsForce_eq_covariantDivergence_form (S : YMHSetting n 𝔤 V)
    {B C : Torus2 → OneFormVal 𝔤} {h : Torus2 → V}
    (hC : ContDiff ℝ 1 (C ∘ torusProj)) (hh : ContDiff ℝ 1 (h ∘ torusProj))
    (x : Torus2) :
    let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
    deterministicHiggsForce S B C h x =
      (∑ j : Fin 2, (2 : ℝ) • covD act B j (fun y => S.ρStar (C y j) (h y)) x) -
        (2 : ℝ) • S.ρStar (backgroundCovDivergence S B C x) (h x) +
        (∑ j : Fin 2, S.ρStar (C x j) (S.ρStar (C x j) (h x))) -
        ‖h x‖ ^ 2 • h x := by
  intro act
  let ρ := act.toContinuousBilinearMap
  have hρ (X u : 𝔤) (v : V) :
      act X (ρ u v) = ρ (S.bracket X u) v + ρ u (act X v) := by
    change S.ρStar X (S.ρStar u v) = S.ρStar (S.bracket X u) v + S.ρStar u (S.ρStar X v)
    rw [show S.ρStar (S.bracket X u) v =
      S.ρStar X (S.ρStar u v) - S.ρStar u (S.ρStar X v) from S.ρStar_act X u v]
    abel
  have hprod (j : Fin 2) :
      covD act B j (fun y => S.ρStar (C y j) (h y)) x =
        S.ρStar (covD S.bracket B j (fun y => C y j) x) (h x) +
          S.ρStar (C x j) (covD act B j h x) := by
    have hj := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hC
    exact covD_bilin_apply S.bracket act act ρ hρ B
      (hj.differentiable one_ne_zero) (hh.differentiable one_ne_zero) j x
  simp only [deterministicHiggsForce, hprod, backgroundCovDivergence, Fin.sum_univ_two,
    map_add, add_apply, smul_add]
  abel

/-- Internal, TeX L6864–6874 and L6906–6915. Apply the landed connection and Higgs
jet bounds to the time profiles and integrate the resulting monomials. -/
theorem exists_deterministicTerminalForces_le (S : YMHSetting n 𝔤 V) {κ : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a b M P : ℝ}, 0 ≤ a → a < b → 0 ≤ M → 0 ≤ P →
      ∀ {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V},
      (∀ t ∈ Ioo a b, ContDiff ℝ 1 (B t ∘ torusProj) ∧
        ContDiff ℝ 2 (C t ∘ torusProj) ∧ ContDiff ℝ 2 (H t ∘ torusProj)) →
      let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
      (∀ j : ℕ, j ≤ 2 → ∀ t ∈ Ioo a b, ∀ x,
        deterministicForceJetSize (oneFormAct S.bracket) (B t) (C t) x j ≤
            M * t ^ (-(j : ℝ) / 2) ∧
          deterministicForceJetSize act (B t) (H t) x j ≤
            P * t ^ (-((j : ℝ) + κ) / 2)) →
      terminalForcingNorm (oneFormAct S.bracket) B
        (fun t => deterministicConnectionForce S (B t) (C t) (H t)) a b 2 ≤
          ENNReal.ofReal (K * (b ^ (1 / 2 : ℝ) * M ^ 2 + b * M ^ 3 +
            b ^ (1 / 2 - κ) * P ^ 2 + b ^ (1 - κ) * M * P ^ 2)) ∧
        terminalForcingNorm act B
          (fun t => deterministicHiggsForce S (B t) (C t) (H t)) a b 2 ≤
          ENNReal.ofReal (K * (b ^ ((1 - κ) / 2) * M * P +
            b ^ (1 - κ / 2) * M ^ 2 * P + b ^ (1 - 3 * κ / 2) * P ^ 3)) := by
  let q := κ / 2
  let βG : Fin 4 → ℝ := ![1 / 2, 0, 1 / 2 + q + q, q + q]
  let βH : Fin 3 → ℝ := ![1 / 2 + q, q, q + q + q]
  have hβG : ∀ i ∈ Finset.univ, βG i < 1 := by
    intro i _
    fin_cases i <;> norm_num [βG, q] <;> linarith
  have hβH : ∀ i ∈ Finset.univ, βH i < 1 := by
    intro i _
    fin_cases i <;> norm_num [βH, q] <;> linarith
  obtain ⟨KG, hKG, hG⟩ := exists_terminalForcingNorm_le_monomial_sum
    (𝔤 := 𝔤) (E := OneFormVal 𝔤) Finset.univ βG hβG
  obtain ⟨KH, hKH, hH⟩ := exists_terminalForcingNorm_le_monomial_sum
    (𝔤 := 𝔤) (E := V) Finset.univ βH hβH
  obtain ⟨L, hL, hJet⟩ := exists_deterministicForces_jetSize_le S
  let K := max KG KH * (2 * L)
  refine ⟨K, mul_pos (hKG.trans_le (le_max_left _ _)) (by positivity), ?_⟩
  intro a b M P ha hab hM hP B C H hs act hEnv
  let G (t : ℝ) := deterministicConnectionForce S (B t) (C t) (H t)
  let F (t : ℝ) := deterministicHiggsForce S (B t) (C t) (H t)
  let AG : Fin 4 → ℝ := ![M ^ 2, M ^ 3, P ^ 2, M * P ^ 2]
  let AH : Fin 3 → ℝ := ![M * P, M ^ 2 * P, P ^ 3]
  have hAG : ∀ i ∈ Finset.univ, 0 ≤ (2 * L) * AG i := by
    intro i _
    fin_cases i <;> simp only [AG, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;> positivity
  have hAH : ∀ i ∈ Finset.univ, 0 ≤ (2 * L) * AH i := by
    intro i _
    fin_cases i <;> simp only [AH, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;> positivity
  have hTime (t : ℝ) (ht : t ∈ Ioo a b) (x : Torus2) :
      ∀ j ≤ 1,
        deterministicForceJetSize (oneFormAct S.bracket) (B t) (G t) x j ≤
          ∑ i, (2 * L) * AG i * t ^ (-(βG i + (j : ℝ) / 2)) ∧
        deterministicForceJetSize act (B t) (F t) x j ≤
          ∑ i, (2 * L) * AH i * t ^ (-(βH i + (j : ℝ) / 2)) := by
    have ht₀ := ha.trans_lt ht.1
    let d := t ^ (-(1 / 2 : ℝ))
    let z := t ^ (-q)
    let U j := deterministicForceJetSize (oneFormAct S.bracket) (B t) (C t) x j
    let Z j := deterministicForceJetSize act (B t) (H t) x j
    have hU (j : ℕ) : 0 ≤ U j := forceJetSize_nonneg _ _ _ _ _
    have hZ (j : ℕ) : 0 ≤ Z j := forceJetSize_nonneg _ _ _ _ _
    have hPow (j : ℕ) : t ^ (-(j : ℝ) / 2) = d ^ j := by
      rw [← Real.rpow_mul_natCast ht₀.le]
      congr 1
      ring
    have hUZ (j : ℕ) (hj : j ≤ 2) : U j ≤ M * d ^ j ∧ Z j ≤ P * (d ^ j * z) := by
      have h := hEnv j hj t ht x
      change U j ≤ _ ∧ Z j ≤ _ at h
      rw [show -((j : ℝ) + κ) / 2 = -(j : ℝ) / 2 + -q by dsimp [q]; ring,
        Real.rpow_add ht₀, hPow j] at h
      exact h
    obtain ⟨hU₀, hZ₀⟩ := hUZ 0 (by decide)
    obtain ⟨hU₁, hZ₁⟩ := hUZ 1 (by decide)
    obtain ⟨hU₂, hZ₂⟩ := hUZ 2 (by decide)
    simp only [pow_zero, pow_one, mul_one, one_mul] at hU₀ hZ₀ hU₁ hZ₁
    obtain ⟨hBt, hCt, hHt⟩ := hs t ht
    have h := hJet hBt hCt hHt x
    dsimp only at h
    have hd : 0 ≤ d := Real.rpow_nonneg ht₀.le _
    have hz : 0 ≤ z := Real.rpow_nonneg ht₀.le _
    have hSums (j : ℕ) (hj : j ≤ 1) :
        ∑ i, (2 * L) * AG i * t ^ (-(βG i + (j : ℝ) / 2)) =
          2 * L * (M ^ 2 * d + M ^ 3 + P ^ 2 * d * z ^ 2 + M * P ^ 2 * z ^ 2) * d ^ j ∧
        ∑ i, (2 * L) * AH i * t ^ (-(βH i + (j : ℝ) / 2)) =
          2 * L * (M * P * d * z + M ^ 2 * P * z + P ^ 3 * z ^ 3) * d ^ j := by
      interval_cases j <;> constructor <;>
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, βG, AG, βH, AH, Matrix.cons_val_zero,
          Matrix.cons_val_succ, Nat.cast_zero, zero_div, add_zero, neg_add,
          Real.rpow_add ht₀, neg_zero, Real.rpow_zero, pow_zero, pow_one] <;>
        dsimp only [d, z] <;> ring_nf
    intro j hj
    rw [(hSums j hj).1, (hSums j hj).2]
    interval_cases j
    · refine ⟨h.1.trans ?_, h.2.2.1.trans ?_⟩
      · calc
          _ ≤ L * (M * (M * d) + M ^ 3 + (P * z) * (P * (d * z)) + M * (P * z) ^ 2) := by
            gcongr <;> first | apply hU | apply hZ
          _ = L * (M ^ 2 * d + M ^ 3 + P ^ 2 * d * z ^ 2 + M * P ^ 2 * z ^ 2) := by ring
          _ ≤ _ := by simp only [pow_zero, mul_one]; gcongr; linarith
      · calc
          _ ≤ L * (M * (P * (d * z)) + M ^ 2 * (P * z) + (P * z) ^ 3) := by
            gcongr <;> first | apply hU | apply hZ
          _ = L * (M * P * d * z + M ^ 2 * P * z + P ^ 3 * z ^ 3) := by ring
          _ ≤ _ := by simp only [pow_zero, mul_one]; gcongr; linarith
    · refine ⟨h.2.1.trans ?_, h.2.2.2.trans ?_⟩
      · calc
          _ ≤ L * ((M * d) ^ 2 + M * (M * d ^ 2) + M ^ 2 * (M * d) +
              (P * (d * z)) ^ 2 + (P * z) * (P * (d ^ 2 * z)) +
                (M * d) * (P * z) ^ 2 + M * (P * z) * (P * (d * z))) := by
            gcongr <;> first | apply hU | apply hZ
          _ ≤ _ := by
            simp only [pow_one]
            have h₁ : 0 ≤ L * M ^ 3 * d := by positivity
            ring_nf at h₁ ⊢
            linarith only [h₁]
      · calc
          _ ≤ L * ((M * d) * (P * (d * z)) + M * (P * (d ^ 2 * z)) +
              M * (M * d) * (P * z) + M ^ 2 * (P * (d * z)) +
                (P * z) ^ 2 * (P * (d * z))) := by
            gcongr <;> first | apply hU | apply hZ
          _ ≤ _ := by
            simp only [pow_one]
            have h₁ : 0 ≤ L * P ^ 3 * z ^ 3 * d := by positivity
            ring_nf at h₁ ⊢
            linarith only [h₁]
  have hG' := hG (oneFormAct S.bracket) ha hab (B := B) (G := G) _ hAG
    (fun j hj w hw t ht x =>
      (norm_word_le_forceJetSize _ _ _ _ hw).trans (hTime t ht x j hj).1) 2 (by decide)
  have hH' := hH act ha hab (B := B) (G := F) _ hAH
    (fun j hj w hw t ht x =>
      (norm_word_le_forceJetSize _ _ _ _ hw).trans (hTime t ht x j hj).2) 2 (by decide)
  refine ⟨hG'.trans (ENNReal.ofReal_le_ofReal ?_), hH'.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have hb := ha.trans_lt hab
    simp only [βG, AG, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, sub_zero, Real.rpow_one,
      show 1 - (1 / 2 + q + q) = 1 / 2 - κ by dsimp [q]; ring,
      show 1 - (q + q) = 1 - κ by dsimp [q]; ring,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    calc
      _ = (KG * (2 * L)) * (b ^ (1 / 2 : ℝ) * M ^ 2 + b * M ^ 3 +
          b ^ (1 / 2 - κ) * P ^ 2 + b ^ (1 - κ) * M * P ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
  · have hb := ha.trans_lt hab
    simp only [βH, AH, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ,
      show 1 - (1 / 2 + q) = (1 - κ) / 2 by dsimp [q]; ring,
      show 1 - (q + q + q) = 1 - 3 * κ / 2 by dsimp [q]; ring, q]
    calc
      _ = (KH * (2 * L)) * (b ^ ((1 - κ) / 2) * M * P +
          b ^ (1 - κ / 2) * M ^ 2 * P + b ^ (1 - 3 * κ / 2) * P ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)

private theorem connectionJets_selfForce_contDiffOn (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B C : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hC : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => C p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ)) :
    ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) =>
      backgroundDeturckForce S (B p.1) (C p.1) (torusProj p.2)) (Ioc 0 T ×ˢ univ) := by
  apply contDiffOn_of_locally_contDiffOn
  intro p hp
  let a := p.1 / 2
  have ha := half_lt_self hp.1.1
  have hsub : Icc a T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (fun _ hs => ⟨(half_pos hp.1.1).trans_le hs.1, hs.2⟩) Subset.rfl
  refine ⟨Ioi a ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨ha, mem_univ _⟩, ?_⟩
  refine ContDiffOn.mono (s := Icc a T ×ˢ univ) ?_
    (fun _ hs => ⟨⟨hs.2.1.le, hs.1.1.2⟩, hs.1.2⟩)
  apply contDiffOn_piLp'
  intro i
  have hU (j : Fin 2) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn (hC.mono hsub)
  have hC₁ (j : Fin 2) : ContDiffOn ℝ 1 (fun p => C p.1 (torusProj p.2) j) (Icc a T ×ˢ univ) :=
    (hU j).of_le (by simp)
  have hD (j k : Fin 2) : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) =>
      covD S.bracket (B p.1) j (fun x => C p.1 x k) (torusProj p.2)) (Icc a T ×ˢ univ) :=
    contDiffOn_covD_torusLift S.bracket (ha.trans_le hp.1.2) (m := 1) (u := fun t x => C t x k)
      ((hB.1.mono hsub).of_le (by simp)) ((hU k).of_le (by simp)) j
  have hbr {f g : ℝ × (Fin 2 → ℝ) → 𝔤}
      (hf : ContDiffOn ℝ 1 f (Icc a T ×ˢ univ)) (hg : ContDiffOn ℝ 1 g (Icc a T ×ˢ univ)) :
      ContDiffOn ℝ 1 (fun p => S.bracket (f p) (g p)) (Icc a T ×ˢ univ) :=
    (S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn hf).clm_apply hg
  exact ContDiffOn.sum (s := Finset.univ) fun j _ =>
    (((hbr (hC₁ j) (hD j i)).const_smul (2 : ℝ)).sub (hbr (hC₁ j) (hD i j))).add
      (hbr (hC₁ j) (hbr (hC₁ j) (hC₁ i)))

private theorem connectionJets_eLpNorm_two {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ofReal_norm,
    ENNReal.ofReal_pow (norm_nonneg _)]

/-- Internal, TeX L6979–6991. Combine zeroth-order energy with the landed rough-start
gradient estimate and bound the weighted potential and self-force separately. -/
theorem eventually_exists_deterministicConnection_weightedL2_le_of_small
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ}, 0 < T →
      ∀ {B C J : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B →
      curvNorm S B (fun s => curvature S (B s)) 0 T 0 < ⊤ →
      IsClassicalSolOn (fun s f x =>
        covLapCurv S S.bracket (B s) f x + (backgroundDeturckForce S (B s) (C s) x + J s x))
        (Ioc 0 T) C →
      ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => J q.1 (torusProj q.2))
        (Ioc 0 T ×ˢ univ) →
      ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => C q.1 (torusProj q.2)) (Icc 0 T ×ˢ univ) →
      C 0 = 0 →
      ∀ {M : ℝ}, 0 ≤ M →
      (∀ s ∈ Ioc 0 T, ∀ x, ‖C s x‖ ≤ M ∧
        ∀ i j : Fin 2, Real.sqrt s * ‖covD S.bracket (B s) i (fun y => C s y j) x‖ ≤ M) →
      let F := fun s => curvature S (B s)
      let Gr := gronwallFactor C₀ F 0 T
      ENNReal.ofReal (K * (Real.sqrt T * M + T * M ^ 2)) * Gr ≤ 1 / 2 →
      let A := eLpNorm (fun s => eLpNorm (J s) 2 volume) 1 (volume.restrict (Ioc 0 T))
      let D := eLpNorm (fun s => eLpNorm (fun x => Real.sqrt s • J s x) 2 volume)
        2 (volume.restrict (Ioc 0 T))
      A < ⊤ → D < ⊤ →
      ∀ t ∈ Ioc 0 T,
        eLpNorm (C t) 2 volume +
          eLpNorm (fun x => Real.sqrt t • covariantGradientOneForm S.bracket (B t) (C t) x)
            2 volume ≤ ENNReal.ofReal K * Gr * (1 + curvNorm S B F 0 T 0) * (A + D) := by
  let L := ‖S.bracket.toContinuousBilinearMap‖
  have hL : 0 ≤ L := ContinuousLinearMap.opNorm_nonneg _
  obtain ⟨KE, hKE, hEnergy⟩ := exists_deterministicConnectionEnergy_le_of_small S
  obtain ⟨KG, hKG, hGradient⟩ :=
    exists_rough_start_weighted_gradient_energy_internal S S.bracket
      S.bracket_act S.inner_bracket_left
  let c := 1 + 8 * L + 2 * L ^ 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let R := 4 * KE
  let K := max (max 1 KE) ((1 + KG * (1 + c)) * R + KG)
  have hK₁ : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  filter_upwards [eventually_ge_atTop (2 * L)] with C₀ hC₀
  refine ⟨K, zero_lt_one.trans_le hK₁, ?_⟩
  intro T hT B C J hB hF hsol hJ hC hzero M hM hsize F Gr hsmall A D hA _hD t ht
  let Q := curvNorm S B F 0 T 0
  let q := Real.sqrt T * M + T * M ^ 2
  have hq : 0 ≤ q := by positivity
  let Gr₀ := gronwallFactor (2 * L) F 0 T
  have hF₁ := ((twoFormL1LinfNorm_le_curvNorm S B F 0 T 0).trans_lt hF).ne
  have hGr₀ : Gr₀ ≠ ⊤ := by
    change gronwallFactor (2 * L) F 0 T ≠ ⊤
    rw [gronwallFactor, ennrealExpMul_of_ne_top _ hF₁]
    exact ENNReal.ofReal_ne_top
  have hGr := gronwallFactor_mono_const hC₀ F 0 T
  have hGr₁ : 1 ≤ Gr := one_le_gronwallFactor ((by positivity : 0 ≤ 2 * L).trans hC₀) F 0 T
  have hsmall₀ : KE * Gr₀.toReal * q ≤ 1 / 2 := by
    have h : ENNReal.ofReal (KE * q) * Gr₀ ≤ ENNReal.ofReal (K * q) * Gr :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right ((le_max_right 1 KE).trans (le_max_left _ _)) hq)) hGr
    rw [← ENNReal.ofReal_toReal hGr₀, ← ENNReal.ofReal_mul (mul_nonneg hKE.le hq),
      mul_right_comm KE q] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
      (h.trans (by simpa using hsmall))
  have hq₁ : q ≤ 1 := by
    apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
    rw [ENNReal.ofReal_one]
    exact (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hq hK₁)).trans
      ((le_mul_of_one_le_right' hGr₁).trans (hsmall.trans (by norm_num)))
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  have hAE {P : ℝ → Prop} (h : ∀ s ∈ Ioc 0 T, P s) : ∀ᵐ s ∂μ, P s :=
    ae_restrict_of_forall_mem measurableSet_Ioc h
  have hSlice {f : ℝ → Torus2 → OneFormVal 𝔤}
      (hf : Continuous (fun p : Ioc 0 T × Torus2 => f p.1 p.2)) {s : ℝ} (hs : s ∈ Ioc 0 T) :
      Continuous (f s) := hf.comp (continuous_const (y := (⟨s, hs⟩ : Ioc 0 T)) |>.prodMk
        continuous_id)
  have hNorm {f : Torus2 → OneFormVal 𝔤} (hf : Continuous f) :
      eLpNorm f 2 volume = ENNReal.ofReal (Real.sqrt (∫ x, ‖f x‖ ^ 2)) := by
    rw [← energyJ2_lpNorm_two hf, ofReal_lpNorm
      (hf.memLp_of_hasCompactSupport (.of_compactSpace _))]
  have hJc := continuous_torus_slab_of_continuousOn_lift hJ.continuousOn
  let N (s : ℝ) := Real.sqrt (∫ x, ‖J s x‖ ^ 2)
  have hNc : ContinuousOn N (Ioc 0 T) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_torus_integral (hJc.norm.pow 2))
  have hNm : AEStronglyMeasurable N μ := hNc.aestronglyMeasurable measurableSet_Ioc
  have hAeq : A = ∫⁻ s, ENNReal.ofReal (N s) ∂μ := by
    change eLpNorm _ 1 μ = _
    rw [eLpNorm_congr_ae (hAE fun s hs => hNorm (hSlice hJc hs)),
      eLpNorm_one_eq_lintegral_enorm (ENNReal.continuous_ofReal.comp_aestronglyMeasurable hNm),
      show (fun s => ‖ENNReal.ofReal (N s)‖ₑ) = (fun s => ENNReal.ofReal (N s)) from rfl]
  have hNi : IntervalIntegrable N volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
    refine ⟨hNm, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [show ∀ s, ‖N s‖ = N s from fun s => Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hAeq ▸ hA
  have hAreal : ENNReal.ofReal (∫ s in 0..T, N s) = A := by
    rw [intervalIntegral.integral_of_le hT.le,
      ofReal_integral_eq_lintegral_ofReal hNi.1 (Filter.Eventually.of_forall
        fun _ => Real.sqrt_nonneg _), hAeq]
  let U (s : ℝ) := Real.sqrt (∫ x, ‖C s x‖ ^ 2)
  let X := ⨆ s : Icc (0 : ℝ) T, U s
  let W (s : ℝ) := covariantGradientOneForm S.bracket (B s) (C s)
  let E (s : ℝ) := ∫ x, ‖W s x‖ ^ 2
  have hWsq (s : ℝ) (x : Torus2) : ‖W s x‖ ^ 2 = ∑ i : Fin 2, ∑ j : Fin 2,
      ‖covD S.bracket (B s) i (fun y => C s y j) x‖ ^ 2 := by
    simp_rw [W, PiLp.norm_sq_eq_of_L2]
    rw [Finset.sum_comm]
    rfl
  have hEn := hEnergy hT hB hF₁ hJ.continuousOn hsol hC (fun x => congrFun hzero x)
    hNi hM hsize hsmall₀
  have hEi : IntervalIntegrable E volume 0 T := by simpa only [E, hWsq] using hEn.1
  have hEbound : X + Real.sqrt (∫ s in 0..T, E s) ≤ R * Gr₀.toReal * ∫ s in 0..T, N s := by
    simpa only [X, U, E, hWsq, R, Gr₀, N, L] using hEn.2
  have hUc : ContinuousOn U (Icc 0 T) := Real.continuous_sqrt.comp_continuousOn
    (continuousOn_torus_integral ((continuous_torus_slab_of_continuousOn_lift hC).norm.pow 2))
  have hXb : BddAbove (range fun s : Icc (0 : ℝ) T => U s) := by
    rw [← image_univ]
    exact isCompact_univ.bddAbove_image
      (continuousOn_iff_continuous_domRestrict.mp hUc).continuousOn
  have hX₀ : 0 ≤ X := Real.iSup_nonneg fun _ => Real.sqrt_nonneg _
  have hBound {r : ℝ} (hr : r ≤ X + Real.sqrt (∫ s in 0..T, E s)) :
      ENNReal.ofReal r ≤ ENNReal.ofReal R * Gr * A := by
    have h := ENNReal.ofReal_le_ofReal (hr.trans hEbound)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hGr₀, hAreal] at h
    exact h.trans (by gcongr)
  have hXbound := hBound (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hCs := continuous_torus_slab_of_continuousOn_lift hsol.1.continuousOn
  have hU (s : ℝ) (hs : s ∈ Ioc 0 T) : eLpNorm (C s) 2 volume ≤ ENNReal.ofReal X :=
    (hNorm (hSlice hCs hs)).trans_le (ENNReal.ofReal_le_ofReal
      (le_ciSup hXb ⟨s, hs.1.le, hs.2⟩))
  let F₀ (s : ℝ) (x : Torus2) := F s x 0 1
  have hCurv (s : ℝ) (hs : s ∈ Ioc 0 T) :
      Continuous (fun p : Icc (s / 2) T × Torus2 => F₀ p.1 p.2) := by
    have hsub : Icc (s / 2) T ⊆ Ioc 0 T := fun _ hr => ⟨(half_pos hs.1).trans_le hr.1, hr.2⟩
    exact continuous_torusLift_slab (f := F₀) ((contDiffOn_curvature_torusLift S
      ((half_lt_self hs.1).trans_le hs.2) (m := 0)
      ((hB.1.mono (prod_mono hsub Subset.rfl)).of_le (by simp)) 0 1).continuousOn)
  let P (s : ℝ) := ⨆ x, ‖F₀ s x‖
  have hPc : ContinuousOn P (Ioc 0 T) := by
    apply continuousOn_of_locally_continuousOn
    intro s hs
    refine ⟨Ioi (s / 2), isOpen_Ioi, half_lt_self hs.1, ?_⟩
    exact (continuousOn_iSup_norm_of_torusSlab (hCurv s hs)).mono (fun _ hr => ⟨hr.2.le, hr.1.2⟩)
  have hW (s : ℝ) (hs : s ∈ Ioc 0 T) : Continuous (W s) := by
    apply (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_))
    have hC₁ : ContDiff ℝ 1 (C s ∘ torusProj) :=
      (contDiff_torusLift_slice hsol.1 hs).of_le (by simp)
    exact continuous_covD_bracket S ((contDiff_torusLift_slice hB.1 hs).of_le (by simp))
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp hC₁) j
  have hEeq (s : ℝ) (hs : s ∈ Ioc 0 T) :
      ENNReal.ofReal (E s) = ∫⁻ x, ENNReal.ofReal (‖W s x‖ ^ 2) :=
    ofReal_integral_eq_lintegral_ofReal
      (((hW s hs).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have hEr : (∫⁻ s in Ioc 0 T, ∫⁻ x, ENNReal.ofReal (‖W s x‖ ^ 2)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal R * Gr * A := by
    have hn : 0 ≤ ∫ s in 0..T, E s := intervalIntegral.integral_nonneg_of_forall hT.le
      (fun _ => integral_nonneg fun _ => sq_nonneg _)
    rw [← setLIntegral_congr_fun measurableSet_Ioc hEeq,
      ← ofReal_integral_eq_lintegral_ofReal hEi.1 (Filter.Eventually.of_forall
        fun _ => integral_nonneg fun _ => sq_nonneg _), ← intervalIntegral.integral_of_le hT.le,
      ENNReal.ofReal_rpow_of_nonneg hn (show (0 : ℝ) ≤ 1 / 2 by norm_num), ← Real.sqrt_eq_rpow]
    exact hBound (le_add_of_nonneg_left hX₀)
  let G (s : ℝ) := backgroundDeturckForce S (B s) (C s) + J s
  let Z (s : ℝ) (x : Torus2) := curvatureHeatPotential S S.bracket (B s) x (C s x) + G s x
  have hGc := (connectionJets_selfForce_contDiffOn S hB hsol.1).add hJ
  let p (s : ℝ) := ENNReal.ofReal (Real.sqrt s * P s)
  let j (s : ℝ) := eLpNorm (fun x => Real.sqrt s • J s x) 2 volume
  let d : ℝ → ℝ≥0∞ := fun _ => ENNReal.ofReal ((Real.sqrt T)⁻¹)
  let f (s : ℝ) := (ENNReal.ofReal c * ENNReal.ofReal X) * (d + p) s
  have hpm : AEStronglyMeasurable p μ := (ENNReal.continuous_ofReal.comp_continuousOn
    (Real.continuous_sqrt.continuousOn.mul hPc)).aestronglyMeasurable measurableSet_Ioc
  have hjm : AEStronglyMeasurable j μ := by
    apply ((ENNReal.continuous_ofReal.comp_continuousOn
      (Real.continuous_sqrt.continuousOn.mul hNc)).aestronglyMeasurable measurableSet_Ioc).congr
    apply hAE
    intro s hs
    change ENNReal.ofReal (Real.sqrt s * N s) = eLpNorm (Real.sqrt s • J s) 2 volume
    rw [eLpNorm_const_smul, hNorm (hSlice hJc hs), Real.enorm_of_nonneg (Real.sqrt_nonneg _),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hpLp : eLpNorm p 2 μ ≤ Q := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hpm]
    simp only [ENNReal.toReal_ofNat, enorm_eq_self]
    refine (ENNReal.rpow_le_rpow
      ((lintegral_mono_set Ioc_subset_Icc_self).trans (setLIntegral_mono' measurableSet_Icc
        (g := fun s => weightedTwoFormSup S B F [] (1 / 2) 0 s ^ (2 : ℝ)) ?_))
      (by norm_num)).trans ?_
    · intro s hs
      dsimp only [p]
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]
      exact ENNReal.rpow_le_rpow (mul_le_mul' (by simp)
        (ofReal_iSup_norm_curvature01_le_iSup_twoFormNorm S (B s))) (by norm_num)
    · simp only [Q, curvNorm, Finset.sum_range_one, covariantDerivativeWords, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_zero, zero_add]
      exact le_self_add
  have hForce (s : ℝ) (hs : s ∈ Ioc 0 T) :
      (ENNReal.ofReal s * ∫⁻ x, ENNReal.ofReal (‖Z s x‖ ^ 2)) ^ (1 / 2 : ℝ) ≤
        (f + j) s := by
    let a := c * ((Real.sqrt T)⁻¹ + Real.sqrt s * P s)
    have hP₀ : 0 ≤ P s := Real.iSup_nonneg fun _ => norm_nonneg _
    have ha : 0 ≤ a := by positivity
    let u (x : Torus2) := ‖C s x‖
    let v (x : Torus2) := ‖Real.sqrt s • J s x‖
    have hCu := (hSlice hCs hs).aestronglyMeasurable (μ := volume)
    have hJv := ((hSlice hJc hs).const_smul (Real.sqrt s)).aestronglyMeasurable (μ := volume)
    have hpoint (x : Torus2) : Real.sqrt s * ‖Z s x‖ ≤ (a • u + v) x := by
      have hFc : Continuous (F₀ s) := (hCurv s hs).comp
        (continuous_const (y := (⟨s, (half_lt_self hs.1).le, hs.2⟩ : Icc (s / 2) T))
          |>.prodMk continuous_id)
      have hBdd : BddAbove (range fun y => ‖F₀ s y‖) := by
        rw [← image_univ]
        exact isCompact_univ.bddAbove_image hFc.norm.continuousOn
      have hDet := norm_backgroundDeturckForce_le S (D := M / Real.sqrt s)
        (fun i j y => (le_div_iff₀ (Real.sqrt_pos.2 hs.1)).mpr (by
          simpa only [mul_comm] using (hsize s hs y).2 j i)) (fun y => (hsize s hs y).1) x
      have hpot := ((curvatureHeatPotential S S.bracket (B s) x).le_opNorm (C s x)).trans
        (mul_le_mul_of_nonneg_right ((norm_curvatureHeatPotential_bracket_le S (B s) x).trans
          (mul_le_mul_of_nonneg_left (le_ciSup hBdd x) (by positivity))) (norm_nonneg _))
      have hb : L * (6 * M + 2 * L * M ^ 2 * Real.sqrt s) ≤ c / Real.sqrt T := by
        apply (le_div_iff₀ (Real.sqrt_pos.2 hT)).mpr
        have hsT := Real.sqrt_le_sqrt hs.2
        calc
          _ ≤ L * (6 * M + 2 * L * M ^ 2 * Real.sqrt T) * Real.sqrt T := by gcongr
          _ = 6 * L * (Real.sqrt T * M) + 2 * L ^ 2 * (T * M ^ 2) := by
            conv_rhs => arg 2; arg 2; arg 1; rw [← Real.sq_sqrt hT.le]
            ring
          _ ≤ c * q := by
            dsimp only [q]
            rw [mul_add]
            gcongr <;> dsimp [c] <;> nlinarith
          _ ≤ c := mul_le_of_le_one_right hc hq₁
      have hs₀ : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hs.1).ne'
      have hdet := mul_le_mul_of_nonneg_left hDet (Real.sqrt_nonneg s)
      rw [show Real.sqrt s * (L * (6 * (M / Real.sqrt s) + 2 * L * M ^ 2) * ‖C s x‖) =
        (L * (6 * M + 2 * L * M ^ 2 * Real.sqrt s)) * ‖C s x‖ by field_simp] at hdet
      simp only [Z, G, v, u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg s)]
      rw [← add_assoc]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg s)).trans ?_
      rw [mul_add]
      refine add_le_add ((mul_le_mul_of_nonneg_left (norm_add_le _ _)
        (Real.sqrt_nonneg s)).trans ?_) le_rfl
      rw [mul_add]
      have hLc : 2 * L ≤ c := by dsimp [c]; nlinarith
      rw [show a * ‖C s x‖ = Real.sqrt s * (c * P s * ‖C s x‖) +
        c / Real.sqrt T * ‖C s x‖ by dsimp [a]; rw [div_eq_mul_inv]; ring]
      exact add_le_add (mul_le_mul_of_nonneg_left (hpot.trans (by gcongr)) (Real.sqrt_nonneg s))
        (hdet.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
    have hmaj : ENNReal.ofReal s * (∫⁻ x, ENNReal.ofReal (‖Z s x‖ ^ 2)) ≤
        ∫⁻ x, ENNReal.ofReal (‖(a • u + v) x‖ ^ 2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro x
      change ENNReal.ofReal s * ENNReal.ofReal (‖Z s x‖ ^ 2) ≤ _
      have hsq : s * ‖Z s x‖ ^ 2 = (Real.sqrt s * ‖Z s x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hs.1.le]
      rw [← ENNReal.ofReal_mul hs.1.le, hsq]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
        ((hpoint x).trans (le_abs_self _)) 2)
    calc
      _ ≤ eLpNorm (a • u + v) 2 volume := by
        rw [connectionJets_eLpNorm_two
          (show AEStronglyMeasurable (a • u + v) volume from (hCu.norm.const_smul a).add hJv.norm)]
        exact ENNReal.rpow_le_rpow hmaj (by norm_num)
      _ ≤ ENNReal.ofReal a * ENNReal.ofReal X + j s := by
        refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ (eLpNorm_norm _ hJv).le)
        change eLpNorm (a • fun x => ‖C s x‖) 2 volume ≤ _
        rw [eLpNorm_const_smul, Real.enorm_of_nonneg ha, eLpNorm_norm _ hCu]
        exact mul_le_mul_right (hU s hs) _
      _ = _ := by
        simp only [a, f, d, p, Pi.add_apply, ENNReal.ofReal_mul hc,
          ENNReal.ofReal_add (inv_nonneg.mpr (Real.sqrt_nonneg _))
            (mul_nonneg (Real.sqrt_nonneg _) hP₀)]
        ring
  have hGforce : (∫⁻ s in Ioc 0 T, ENNReal.ofReal s * ∫⁻ x, ENNReal.ofReal (‖Z s x‖ ^ 2)) ^
      (1 / 2 : ℝ) ≤ ENNReal.ofReal c * ENNReal.ofReal X * (1 + Q) + D := by
    have hdm : AEStronglyMeasurable d μ := aestronglyMeasurable_const
    have hfm : AEStronglyMeasurable f μ :=
      (aemeasurable_const.mul (hdm.add hpm).aemeasurable).aestronglyMeasurable
    have hPow (z : ℝ≥0∞) : (z ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = z := by
      rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    have hm : (∫⁻ s in Ioc 0 T, ENNReal.ofReal s * ∫⁻ x, ENNReal.ofReal (‖Z s x‖ ^ 2)) ≤
        ∫⁻ s, ((f + j) s) ^ (2 : ℝ) ∂μ := lintegral_mono_ae (hAE fun s hs =>
      (hPow _).ge.trans (ENNReal.rpow_le_rpow (hForce s hs) (by norm_num)))
    refine (ENNReal.rpow_le_rpow hm (show (0 : ℝ) ≤ 1 / 2 by norm_num)).trans ?_
    have hEq : eLpNorm (f + j) 2 μ = (∫⁻ s, ((f + j) s) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (hfm.add hjm)]
      simp only [ENNReal.toReal_ofNat, enorm_eq_self]
    rw [← hEq]
    refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ le_rfl)
    rw [show eLpNorm f 2 μ = _ from eLpNorm_const_mul_ennreal (hdm.add hpm)]
    refine mul_le_mul_right ((eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ hpLp)) _
    rw [show eLpNorm d 2 μ = 1 by
      rw [eLpNorm_const' _ (by norm_num) (by simp)]
      simp only [enorm_eq_self, ENNReal.toReal_ofNat, μ, Measure.restrict_apply_univ,
        Real.volume_Ioc, sub_zero,
        ENNReal.ofReal_rpow_of_nonneg hT.le (show (0 : ℝ) ≤ 1 / 2 by norm_num),
        ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        inv_mul_cancel₀ (Real.sqrt_pos.2 hT).ne', ENNReal.ofReal_one]
      ]
  have hGrad := hGradient hT hB hsol hGc t ht
  have hWt : eLpNorm (fun x => Real.sqrt t • W t x) 2 volume =
      (ENNReal.ofReal t * ∫⁻ x, ENNReal.ofReal (‖W t x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
    rw [show (fun x => Real.sqrt t • W t x) = Real.sqrt t • W t from rfl,
      eLpNorm_const_smul, connectionJets_eLpNorm_two (hW t ht).aestronglyMeasurable,
      ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 1 / 2 by norm_num),
      Real.enorm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ENNReal.ofReal_rpow_of_nonneg ht.1.le (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  rw [hWt]
  let Y := Gr * (1 + Q) * (A + D)
  have hD' : D ≤ Y := by
    simpa only [one_mul] using mul_le_mul' (mul_le_mul' hGr₁ (le_self_add : 1 ≤ 1 + Q))
      (le_add_self : D ≤ A + D)
  have hE' : (1 + Q) * (ENNReal.ofReal R * Gr * A) ≤ ENNReal.ofReal R * Y := by
    calc
      _ = ENNReal.ofReal R * (Gr * (1 + Q) * A) := by ring
      _ ≤ _ := mul_le_mul_right (mul_le_mul_right le_self_add _) _
  have h0 : ENNReal.ofReal X ≤ ENNReal.ofReal R * Y :=
    hXbound.trans ((le_mul_of_one_le_left' (le_self_add : 1 ≤ 1 + Q)).trans hE')
  have h1 : ENNReal.ofReal c * ENNReal.ofReal X * (1 + Q) + D ≤
      ENNReal.ofReal c * (ENNReal.ofReal R * Y) + Y := by
    refine add_le_add ?_ hD'
    rw [mul_assoc, mul_comm (ENNReal.ofReal X)]
    exact mul_le_mul_right ((mul_le_mul_right hXbound _).trans hE') _
  calc
    _ ≤ ENNReal.ofReal R * Y + ENNReal.ofReal KG *
        (ENNReal.ofReal R * Y + (ENNReal.ofReal c * (ENNReal.ofReal R * Y) + Y)) :=
      add_le_add ((hU t ht).trans h0) ((le_add_of_nonneg_right zero_le).trans
        (hGrad.trans (mul_le_mul_right (add_le_add ((mul_le_mul_right hEr _).trans hE')
          (hGforce.trans h1)) _)))
    _ = ENNReal.ofReal ((1 + KG * (1 + c)) * R + KG) * Y := by
      have h₁ : 0 ≤ 1 + c := by positivity
      have h₂ : 0 ≤ 1 + KG * (1 + c) := by positivity
      rw [ENNReal.ofReal_add (mul_nonneg h₂ (by positivity)) hKG.le,
        ENNReal.ofReal_mul h₂, ENNReal.ofReal_add zero_le_one (mul_nonneg hKG.le h₁),
        ENNReal.ofReal_mul hKG.le, ENNReal.ofReal_add zero_le_one hc, ENNReal.ofReal_one]
      ring
    _ ≤ ENNReal.ofReal K * Gr * (1 + Q) * (A + D) := by
      exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) Y).trans_eq (by
        dsimp only [Y]; ring)

end TerminalBounds

end YangMillsGlobal
