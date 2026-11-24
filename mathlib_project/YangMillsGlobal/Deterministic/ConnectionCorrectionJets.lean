module

public import YangMillsGlobal.Deterministic.ConnectionCorrection
public import YangMillsGlobal.Frozen.CurvNorm.CovariantDerivativeWord
public import YangMillsGlobal.Frozen.CurvNorm.CovariantDerivativeWords
public import YangMillsGlobal.Frozen.Local.OneFormAct

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.SYMHEps.CoefficientGrowth
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundRemainderRunningHessian
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Jet bounds of the deterministic forces

Pointwise bounds for the two force polynomials and their differences on a fixed background,
from `Yang-Mills_Global.tex` L6856–6872 and L6890–6914.
This file also proves the conditional zeroth-order energy bound for the connection correction
and integration by parts for the covariant divergence (`Yang-Mills_Global.tex` L6967–6985).
-/

@[expose] public section

open MeasureTheory Set
open scoped TensorProduct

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

end YangMillsGlobal
