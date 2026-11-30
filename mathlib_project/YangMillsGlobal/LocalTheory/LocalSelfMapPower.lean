/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import YangMillsGlobal.Frozen.Section8.EnhancedDataSize
public import YangMillsGlobal.Frozen.Section8.MakeEnhancedData
public import YangMillsGlobal.LocalTheory.LocalMap

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import YangMillsGlobal.LocalTheory.NonlinearCounterterm
import YangMillsGlobal.LocalTheory.NonlinearEstimates
import YangMillsGlobal.LocalTheory.NonlinearPower
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.YMFlow.Bracket

/-!
# Power and linear counterterm rows of the local self-map

The fixed-point power and counterterm groups of `Yang-Mills_Global.tex`,
L8152–8189 and L10611–10625.
-/

public section

open Filter Set
open scoped ENNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₃" => (Y ⊗[ℝ] Y) ⊗[ℝ] Y

private noncomputable def localPowerLieIn : (Fin 2 → 𝔤) →ₗ[ℝ] Y :=
  (yInl : OneFormVal 𝔤 →L[ℝ] Y).toLinearMap.comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 → 𝔤)).symm.toLinearMap

private noncomputable def localPowerLieSlot (a : Fin 2) : Y →ₗ[ℝ] 𝔤 :=
  (PiLp.projₗ 2 (fun _ => 𝔤) a).comp (WithLp.fstL 2 ℝ (OneFormVal 𝔤) V).toLinearMap

private noncomputable def localPowerHiggsSlot : Y →ₗ[ℝ] V :=
  (WithLp.sndL 2 ℝ (OneFormVal 𝔤) V).toLinearMap

private noncomputable def localPowerCountertermMap (S : YMHSetting n 𝔤 V) : Y →ₗ[ℝ] Y :=
  let slots : Y →ₗ[ℝ] (Fin 2 → 𝔤) := LinearMap.pi fun a =>
    (-(1 / (8 * Real.pi)) : ℝ) •
      (casimirGV S (stdOrthonormalBasis ℝ V)).comp (localPowerLieSlot a)
  let higgs := (yInr : V →L[ℝ] Y).toLinearMap.comp
    ((-S.mass.toLinearMap).comp localPowerHiggsSlot)
  localPowerLieIn.comp slots + higgs

private theorem localPower_counterterm_eq (S : YMHSetting n 𝔤 V) (v : ℝ → Torus2 → Y) :
    countertermRowForcing S v = fun t x => localPowerCountertermMap S (v t x) := rfl

private theorem localPower_solNorm_blockDuhamel_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ)
    (f : ℝ → Torus2 → Y) :
    solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (blockDuhamel K χ f) ≤
      nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ) f := by
  let α := -1 + reg2Of ϰ
  let η := -lambdaOf ϰ
  rw [show 1 + reg2Of ϰ = α + 2 by dsimp [α]; ring]
  refine (solNorm_le_iff _ _ _).2 fun j hj => ?_
  refine le_trans ?_ ((nlNorm_le_iff K χ α η f).1 le_rfl j hj)
  by_cases h : nlBlockNorm (yAct S) B K χ T α η ((2 : ℝ) ^ j) f = ⊤
  · rw [h]
    exact le_top
  · rw [nlBlockNorm_eq_of_integrableOn K χ α η _ (integrableOn_of_nlBlockNorm_ne_top h)]
    rfl

private theorem localPower_solNorm_pair_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η : ℝ)
    (f : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (g : ℕ → ℝ → Torus2 → V) :
    solNorm (yAct S) B T α η (fun j t x => yInl (f j t x) + yInr (g j t x)) ≤
      solNorm (oneFormAct S.bracket) B T α η f + solNorm (higgsAct S) B T α η g := by
  refine (solNorm_le_iff _ _ _).2 fun j hj => ?_
  refine (solBlockNorm_add_le α η _ _ _).trans ?_
  rw [solBlockNorm_yInl, solBlockNorm_yInr]
  exact add_le_add ((solNorm_le_iff α η f).1 le_rfl j hj)
    ((solNorm_le_iff α η g).1 le_rfl j hj)

private theorem localPower_det_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V) :
    solNorm (yAct S) B T (5 * kappaOf ϰ) (-lambdaOf ϰ) (localDetY Sd hd) ≤
      detBlockSize S B T ϰ Sd hd := by
  refine (localPower_solNorm_pair_le S B T _ _ Sd hd).trans ?_
  unfold detBlockSize
  apply List.le_sum_of_mem
  simp

private theorem localPower_rem_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (D : EnhancedData 𝔤 V)
    (u : LocalUnknowns 𝔤 V) :
    solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) (localRemY D u) ≤
      remainderNorm S B T ϰ D u :=
  localPower_solNorm_pair_le S B T _ _ _ _

private theorem localPower_time_le {T ϰ : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1) :
    ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) ≤
      ENNReal.ofReal (T ^ ((1 / 2 : ℝ) - lambda1Of ϰ)) := by
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_exponent_ge hT hT₁
  have hLambda : 0 ≤ lambda1Of ϰ := sq_nonneg ϰ
  linarith

/-- Internal (G9, L8160 and L8189). The linear counterterms contribute term five of the
local self-map estimate, L10611–10625. -/
theorem localMap_selfMapY_counterterm_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧ ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {ρ : ℝ → ℝ} (m : ℕ)
          (input : EnhancedAnsatz 𝔤 V)
          (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
          (u : LocalUnknowns 𝔤 V),
          ρ ∈ mollifierClass →
          0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel (oneFormAct S.bracket) T B p' →
          IsCovHeatKernel (higgsAct S) T B p →
          VanishesEarly T (1 / 16) input.linearConn →
          VanishesEarly T (1 / 16) input.linearHiggs →
          VanishesEarly T (1 / 16) input.quadraticConn →
          VanishesEarly T (1 / 16) input.quadraticHiggsCurrent →
          VanishesEarly T (1 / 16) input.quadraticMixed →
          VanishesEarly T (1 / 16) Sd → VanishesEarly T (1 / 16) hd →
          IsLocalBlockSupported T (1 / 16) u.xWhite →
          IsLocalBlockSupported T (1 / 16) u.xBlack →
          IsLocalBlockSupported T (1 / 16) u.xHiggs →
          IsLocalBlockSupported T (1 / 16) u.yConn →
          IsLocalBlockSupported T (1 / 16) u.yHiggs →
          let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
          let K := yKernel q p
          let J := m + 1
          let g := D.ansatz.linear
          let W := localW Sd hd D u
          let uFun : ℝ → Torus2 → Y := fun t x => linSum T J g t x + blockSum T W t x
          let a := ENNReal.ofReal (T ^ ((1 / 2 : ℝ) - lambda1Of ϰ))
          let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
          let ξ := enhancedDataSize S B ϰ T D
          let h := detBlockSize S B T ϰ Sd hd
          let R := remainderNorm S B T ϰ D u
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
              (blockDuhamel K χ (countertermRowForcing S uFun)) ≤
            ENNReal.ofReal C * (a * (h + ξ + r * R)) := by
  filter_upwards [nlCounterterm_linear_le S] with C₀ hP
  filter_upwards [hP] with ϰ hP
  intro χ hχ
  obtain ⟨C, hC, bound⟩ := hP (localPowerCountertermMap S) χ hχ
  refine ⟨1 / 128, by norm_num, le_rfl, C, hC, ?_⟩
  intro T A₀ B q p' p ρ m input Sd hd u _ hT hTmax hFlow hLoss hq _ hp
    _ _ _ _ _ _ _ _ _ _ _ _ D K J g W uFun a r ξ h R
  have hu : modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) g ≤ ξ := by
    dsimp only [ξ, enhancedDataSize, g]
    repeat' (first | exact le_rfl | apply le_add_right)
  have hWd := localPower_det_le S B T ϰ Sd hd
  have hWr := localPower_rem_le S B T ϰ D u
  have hTime := localPower_time_le (ϰ := ϰ) hT (hTmax.trans (by norm_num))
  refine (localPower_solNorm_blockDuhamel_le S B T ϰ K χ _).trans ?_
  rw [localPower_counterterm_eq]
  refine (bound (U := g) (Wd := localDetY Sd hd) (Wr := localRemY D u)
    J hT hTmax hFlow hLoss hp (Or.inl hq)).trans ?_
  rw [mul_assoc, add_comm h ξ]
  exact mul_le_mul_right
    (mul_le_mul' hTime (add_le_add (add_le_add hu hWd) (mul_le_mul_right hWr r))) _

private noncomputable def localPowerMonomial (S : YMHSetting n 𝔤 V) (i : Fin 4)
    (u v w : Y) : Y :=
  ![localPowerLieIn (fun a =>
      ∑ j : Fin 2, S.bracket (localPowerLieSlot j u)
        (S.bracket (localPowerLieSlot j v) (localPowerLieSlot a w))),
    localPowerLieIn (fun a =>
      bil S (localPowerHiggsSlot u ⊗ₜ[ℝ]
        S.ρStar (localPowerLieSlot a v) (localPowerHiggsSlot w))),
    yInr (∑ j : Fin 2, S.ρStar (localPowerLieSlot j u)
      (S.ρStar (localPowerLieSlot j v) (localPowerHiggsSlot w))),
    yInr (-(inner ℝ (localPowerHiggsSlot u) (localPowerHiggsSlot v) •
      localPowerHiggsSlot w))] i

/-- Internal (G8, L8155–8158 and L8186–8188). The four trilinear maps on the joint
noise space, in source order, extended linearly to the triple tensor product. -/
noncomputable def localPowerTensorMap (S : YMHSetting n 𝔤 V) (i : Fin 4) :
    Y₃ →ₗ[ℝ] Y :=
  TensorProduct.lift (TensorProduct.lift (LinearMap.mk₂ ℝ
    (fun u v => {
      toFun := localPowerMonomial S i u v
      map_add' := by
        intro x y
        fin_cases i <;>
          simp only [localPowerMonomial, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_two,
            TensorProduct.tmul_add, map_add, smul_add, neg_add_rev, map_neg, map_smul]
        · rw [← map_add]
          congr 1
          funext a
          simp only [Pi.add_apply]
          abel
        · rw [← map_add]
          congr 1
        · abel
        · abel
      map_smul' := by
        intro r x
        fin_cases i <;>
          simp only [localPowerMonomial, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_two,
            TensorProduct.tmul_smul, map_smul, map_add, ← smul_add, ← mul_smul, mul_comm,
            map_neg, RingHom.id_apply, smul_neg] <;>
          (rw [← map_smul]; congr 1) })
    (by
      intro x y z
      apply LinearMap.ext
      intro w
      change localPowerMonomial S i (x + y) z w =
        localPowerMonomial S i x z w + localPowerMonomial S i y z w
      fin_cases i <;>
        simp only [localPowerMonomial, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_two,
          TensorProduct.add_tmul, map_add, LinearMap.add_apply, add_apply, inner_add_left,
          add_smul, neg_add_rev, map_neg, map_smul]
      · rw [← map_add]
        congr 1
        funext a
        simp only [Pi.add_apply]
        abel
      · rw [← map_add]
        congr 1
      · abel
      · abel)
    (by
      intro r x y
      apply LinearMap.ext
      intro w
      change localPowerMonomial S i (r • x) y w = r • localPowerMonomial S i x y w
      fin_cases i <;>
        simp only [localPowerMonomial, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_two,
          TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply,
          smul_apply, ← smul_add, map_add, real_inner_smul_left, mul_smul, map_neg, smul_neg] <;>
        (rw [← map_smul]; congr 1))
    (by
      intro x y z
      apply LinearMap.ext
      intro w
      change localPowerMonomial S i x (y + z) w =
        localPowerMonomial S i x y w + localPowerMonomial S i x z w
      fin_cases i <;>
        simp only [localPowerMonomial, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_two,
          TensorProduct.tmul_add, map_add, LinearMap.add_apply, add_apply, inner_add_right,
          add_smul, neg_add_rev, map_neg, map_smul]
      · rw [← map_add]
        congr 1
        funext a
        simp only [Pi.add_apply]
        abel
      · rw [← map_add]
        congr 1
      · abel
      · abel)
    (by
      intro r x y
      apply LinearMap.ext
      intro w
      change localPowerMonomial S i x (r • y) w = r • localPowerMonomial S i x y w
      fin_cases i <;>
        simp only [localPowerMonomial, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_two,
          TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply, smul_apply, ← smul_add,
          map_add, real_inner_smul_right, mul_smul, map_neg, smul_neg] <;>
        (rw [← map_smul]; congr 1))))

private theorem localPowerTensorMap_tmul (S : YMHSetting n 𝔤 V) (i : Fin 4) (u v w : Y) :
    localPowerTensorMap S i ((u ⊗ₜ[ℝ] v) ⊗ₜ[ℝ] w) = localPowerMonomial S i u v w := by
  simp only [localPowerTensorMap, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  rfl

private noncomputable def localPowerBasis :
    OrthonormalBasis
      (((_ : Fin 2) × Fin (Module.finrank ℝ 𝔤)) ⊕ Fin (Module.finrank ℝ V)) ℝ Y :=
  (Pi.orthonormalBasis (fun _ : Fin 2 => stdOrthonormalBasis ℝ 𝔤)).prod
    (stdOrthonormalBasis ℝ V)

private noncomputable def localPowerContraction {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ Y) (u : Y) : Y₃ :=
  ∑ b, ((e b ⊗ₜ[ℝ] e b) ⊗ₜ[ℝ] u + (e b ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] e b +
    (u ⊗ₜ[ℝ] e b) ⊗ₜ[ℝ] e b)

private theorem localPower_contraction_basis {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ Y) (u : Y) :
    let z := InnerProductSpace.canonicalCovariantTensor Y ⊗ₜ[ℝ] u
    localPowerContraction e u =
      z + TensorProduct.rightComm ℝ Y Y Y z +
        (TensorProduct.assoc ℝ Y Y Y).symm (TensorProduct.comm ℝ (Y ⊗[ℝ] Y) Y z) := by
  dsimp only
  rw [InnerProductSpace.canonicalCovariantTensor_eq_sum Y e]
  simp only [localPowerContraction, TensorProduct.sum_tmul, map_sum,
    TensorProduct.rightComm_tmul, TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul,
    Finset.sum_add_distrib]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem localPower_ext {u v : Y}
    (hLie : ∀ a, localPowerLieSlot a u = localPowerLieSlot a v)
    (hHiggs : localPowerHiggsSlot u = localPowerHiggsSlot v) : u = v := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V).injective
  exact Prod.ext (PiLp.ext hLie) hHiggs

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem localPower_lie_lieIn (a : Fin 2) (f : Fin 2 → 𝔤) :
    localPowerLieSlot (V := V) a (localPowerLieIn f) = f a := rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem localPower_lie_inr (a : Fin 2) (v : V) :
    localPowerLieSlot (𝔤 := 𝔤) a (yInr v) = 0 := rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem localPower_higgs_lieIn (f : Fin 2 → 𝔤) :
    localPowerHiggsSlot (V := V) (localPowerLieIn f) = 0 := rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem localPower_higgs_inr (v : V) :
    localPowerHiggsSlot (𝔤 := 𝔤) (yInr v) = v := rfl

private theorem localPower_lie_basisConn (a j : Fin 2) (b : Fin (Module.finrank ℝ 𝔤)) :
    localPowerLieSlot (V := V) a (localPowerBasis (Sum.inl ⟨j, b⟩)) =
      if a = j then stdOrthonormalBasis ℝ 𝔤 b else 0 := by
  rw [localPowerBasis, OrthonormalBasis.prod_apply, Sum.elim_inl, Function.comp_apply,
    Function.comp_apply, Pi.orthonormalBasis_apply]
  exact PiLp.single_apply 2 𝔤 j _ a

private theorem localPower_lie_basisHiggs (a : Fin 2) (b : Fin (Module.finrank ℝ V)) :
    localPowerLieSlot (𝔤 := 𝔤) a (localPowerBasis (Sum.inr b)) = 0 := by
  rw [localPowerBasis, OrthonormalBasis.prod_apply]
  rfl

private theorem localPower_higgs_basisConn (j : Fin 2) (b : Fin (Module.finrank ℝ 𝔤)) :
    localPowerHiggsSlot (V := V) (localPowerBasis (Sum.inl ⟨j, b⟩)) = 0 := by
  rw [localPowerBasis, OrthonormalBasis.prod_apply]
  rfl

private theorem localPower_higgs_basisHiggs (b : Fin (Module.finrank ℝ V)) :
    localPowerHiggsSlot (𝔤 := 𝔤) (localPowerBasis (Sum.inr b)) =
      stdOrthonormalBasis ℝ V b := by
  rw [localPowerBasis, OrthonormalBasis.prod_apply]
  rfl

private theorem localPower_contraction_eq (S : YMHSetting n 𝔤 V) (u : Y) :
    (∑ i, localPowerTensorMap S i (localPowerContraction (stdOrthonormalBasis ℝ Y) u)) =
      localPowerLieIn (fun a =>
        casimirGG S (stdOrthonormalBasis ℝ 𝔤) (localPowerLieSlot a u) +
        casimirGV S (stdOrthonormalBasis ℝ V) (localPowerLieSlot a u)) +
      yInr ((2 : ℝ) • casimirVG S (stdOrthonormalBasis ℝ 𝔤) (localPowerHiggsSlot u) -
        ((Module.finrank ℝ V : ℝ) + 2) • localPowerHiggsSlot u) := by
  rw [show localPowerContraction (stdOrthonormalBasis ℝ Y) u =
      localPowerContraction localPowerBasis u from
    (localPower_contraction_basis _ u).trans (localPower_contraction_basis _ u).symm]
  apply localPower_ext
  · intro a
    have hgg := sum_bracket_wick_contractions_eq_casimirGG S (stdOrthonormalBasis ℝ 𝔤) u.fst a
    have hslot (j : Fin 2) : localPowerLieSlot j u = u.fst j := rfl
    simp only [← hslot] at hgg
    rw [map_add, localPower_lie_lieIn, localPower_lie_inr, add_zero, ← hgg]
    fin_cases a <;>
      simp [Fin.sum_univ_four, localPowerContraction, localPowerTensorMap_tmul, localPowerMonomial,
        Fintype.sum_sum_type, Fintype.sum_sigma, map_sum, localPower_lie_lieIn, localPower_lie_inr,
        localPower_lie_basisConn, localPower_lie_basisHiggs, localPower_higgs_basisConn,
        localPower_higgs_basisHiggs, casimirGV, TensorProduct.mk_apply, S.bracket_self]
  · simp only [map_add, localPower_higgs_lieIn, localPower_higgs_inr, zero_add]
    let e := stdOrthonormalBasis ℝ V
    let v := localPowerHiggsSlot u
    have hv : (∑ b, (-v + -(inner ℝ (e b) v • e b) + -(inner ℝ v (e b) • e b))) =
        -(((Module.finrank ℝ V : ℝ) + 2) • v) := by
      rw [← sum_inner_wick_contractions_eq_finrank_add_two_smul e v, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp
      abel
    simpa [Fin.sum_univ_four, localPowerContraction, localPowerTensorMap_tmul, localPowerMonomial,
      Fintype.sum_sum_type, Fintype.sum_sigma, map_sum, localPower_higgs_lieIn,
      localPower_higgs_inr, localPower_lie_basisConn, localPower_lie_basisHiggs,
      localPower_higgs_basisConn, localPower_higgs_basisHiggs, casimirVG, two_smul, sub_eq_add_neg,
      e, v] using hv

/-- Internal (G8, L8155–8158 and L8186–8188). The power forcing is the sum of four images of
the Wick cube of the full field, with the deterministic cube subtracted in each image. -/
theorem localPowerRow_eq_wickCubic (S : YMHSetting n 𝔤 V) (σ : ℝ)
    (u s : ℝ → Torus2 → Y) :
    let e := stdOrthonormalBasis ℝ Y
    let wick3 : Y → Y₃ := fun v =>
      (v ⊗ₜ[ℝ] v) ⊗ₜ[ℝ] v -
        σ • ∑ b, ((e b ⊗ₜ[ℝ] e b) ⊗ₜ[ℝ] v + (e b ⊗ₜ[ℝ] v) ⊗ₜ[ℝ] e b +
          (v ⊗ₜ[ℝ] e b) ⊗ₜ[ℝ] e b)
    powerRowForcing S σ u s = fun t x =>
      ∑ i : Fin 4, (localPowerTensorMap S i (wick3 (u t x)) -
        localPowerTensorMap S i ((s t x ⊗ₜ[ℝ] s t x) ⊗ₜ[ℝ] s t x)) := by
  dsimp only
  funext t x
  let v := u t x
  let w := s t x
  change _ = ∑ i : Fin 4, (localPowerTensorMap S i ((v ⊗ₜ[ℝ] v) ⊗ₜ[ℝ] v -
    σ • localPowerContraction (stdOrthonormalBasis ℝ Y) v) -
    localPowerTensorMap S i ((w ⊗ₜ[ℝ] w) ⊗ₜ[ℝ] w))
  simp only [map_sub, map_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
    localPower_contraction_eq, localPowerTensorMap_tmul]
  have hIn (f : Fin 2 → 𝔤) : yInl (WithLp.toLp 2 f : OneFormVal 𝔤) =
      (localPowerLieIn f : Y) := rfl
  have hLie (a : Fin 2) (z : Y) : localPowerLieSlot a z = z.fst a := rfl
  have hHiggs (z : Y) : localPowerHiggsSlot z = z.snd := rfl
  apply localPower_ext
  · intro a
    simp [powerRowForcing, ← show v = u t x from rfl, ← show w = s t x from rfl, hIn,
      Fin.sum_univ_four, localPowerMonomial, localPower_lie_lieIn, localPower_lie_inr,
      smul_add]
    simp only [hLie, hHiggs]
    abel
  · simp [powerRowForcing, ← show v = u t x from rfl, ← show w = s t x from rfl, hIn,
      Fin.sum_univ_four, localPowerMonomial, localPower_higgs_lieIn, localPower_higgs_inr,
      higgsCube, smul_sub, ← mul_smul, mul_comm σ 2,
      mul_comm σ ((Module.finrank ℝ V : ℝ) + 2)]
    simp only [hLie, hHiggs]
    abel

/-- Internal (G8, L8155–8158 and L8186–8188). The cubic rows contribute term four of the
local self-map estimate, L10611–10625. -/
theorem localMap_selfMapY_power_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧ ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {ρ : ℝ → ℝ} (m : ℕ)
          (input : EnhancedAnsatz 𝔤 V)
          (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
          (u : LocalUnknowns 𝔤 V),
          ρ ∈ mollifierClass →
          0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel (oneFormAct S.bracket) T B p' →
          IsCovHeatKernel (higgsAct S) T B p →
          VanishesEarly T (1 / 16) input.linearConn →
          VanishesEarly T (1 / 16) input.linearHiggs →
          VanishesEarly T (1 / 16) input.quadraticConn →
          VanishesEarly T (1 / 16) input.quadraticHiggsCurrent →
          VanishesEarly T (1 / 16) input.quadraticMixed →
          VanishesEarly T (1 / 16) Sd → VanishesEarly T (1 / 16) hd →
          IsLocalBlockSupported T (1 / 16) u.xWhite →
          IsLocalBlockSupported T (1 / 16) u.xBlack →
          IsLocalBlockSupported T (1 / 16) u.xHiggs →
          IsLocalBlockSupported T (1 / 16) u.yConn →
          IsLocalBlockSupported T (1 / 16) u.yHiggs →
          let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
          let ε : ℝ := ((2 : ℝ) ^ m)⁻¹
          let σ := sigmaSq ρ ε
          let K := yKernel q p
          let J := m + 1
          let g := D.ansatz.linear
          let W := localW Sd hd D u
          let Wd := localDetY Sd hd
          let uFun : ℝ → Torus2 → Y := fun t x => linSum T J g t x + blockSum T W t x
          let sFun : ℝ → Torus2 → Y := blockSum T Wd
          let a := ENNReal.ofReal (T ^ ((1 / 2 : ℝ) - lambda1Of ϰ))
          let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
          let ξ := enhancedDataSize S B ϰ T D
          let h := detBlockSize S B T ϰ Sd hd
          let R := remainderNorm S B T ϰ D u
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
              (blockDuhamel K χ (powerRowForcing S σ uFun sFun)) ≤
            ENNReal.ofReal C * (a * (ξ + r * R) * (h + ξ + r * R) ^ 2) := by
  filter_upwards [nlPower_trilinear_le S] with C₀ hP
  filter_upwards [hP] with ϰ hP
  intro χ hχ
  let L : Y₃ →ₗ[ℝ] Y := ∑ i : Fin 4, localPowerTensorMap S i
  obtain ⟨C, hC, bound⟩ := hP L χ hχ (1 / 16) (by norm_num)
  refine ⟨1 / 128, by norm_num, le_rfl, C, hC, ?_⟩
  intro T A₀ B q p' p ρ m input Sd hd u _ hT hTmax hFlow hLoss hq _ hp
    _ _ hQc hQh hQm hSd hhd hxw hxb hxh hyc hyh
    D ε σ K J g W Wd uFun sFun a r ξ h R
  let Wr := localRemY D u
  have hWd : VanishesEarly T (1 / 16) Wd := by
    intro j hj t ht he
    funext x
    simp [Wd, localDetY, hSd j hj t ht he, hhd j hj t ht he]
  have hWr : VanishesEarly T (1 / 16) Wr := by
    intro j hj t ht he
    have hu : ¬ lowDyadicScale T ≤ (2 : ℝ) ^ j ∨
        t ≤ (1 / 16) / ((2 : ℝ) ^ j) ^ 2 ∨ T < t := Or.inr (Or.inl he.le)
    funext x
    simp [Wr, localRemY, D, makeEnhancedData, hQc j hj t ht he, hQh j hj t ht he,
      hQm j hj t ht he, hxw j t hu, hxb j t hu, hxh j t hu, hyc j t hu, hyh j t hu]
  let X := modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) g +
    timeRegLrENorm T (-kappaOf ϰ) (ENNReal.ofReal (rOf ϰ)) D.powerTwo ^ (1 / 2 : ℝ) +
    timeRegLrENorm T (-3 * kappaOf ϰ / 2) (ENNReal.ofReal (rOf ϰ)) D.powerThree ^ (1 / 3 : ℝ)
  let dN := solNorm (yAct S) B T (5 * kappaOf ϰ) (-lambdaOf ϰ) Wd
  let rN := solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) Wr
  have hX : X ≤ ξ := by
    dsimp only [X, ξ, enhancedDataSize, g]
    refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    repeat' (first | exact le_rfl | apply le_add_right)
  have hdN : dN ≤ h := localPower_det_le S B T ϰ Sd hd
  have hrN : rN ≤ R := localPower_rem_le S B T ϰ D u
  let e := stdOrthonormalBasis ℝ Y
  let wick3 : Y → Y₃ := fun v =>
    (v ⊗ₜ[ℝ] v) ⊗ₜ[ℝ] v -
      σ • ∑ b, ((e b ⊗ₜ[ℝ] e b) ⊗ₜ[ℝ] v + (e b ⊗ₜ[ℝ] v) ⊗ₜ[ℝ] e b +
        (v ⊗ₜ[ℝ] e b) ⊗ₜ[ℝ] e b)
  have hForce : powerRowForcing S σ uFun sFun = fun t x =>
      L (wick3 (uFun t x)) - L ((sFun t x ⊗ₜ[ℝ] sFun t x) ⊗ₜ[ℝ] sFun t x) := by
    rw [localPowerRow_eq_wickCubic]
    funext t x
    simp only [L, wick3, e, LinearMap.sum_apply, Finset.sum_sub_distrib]
  have hbound :
      nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
          (powerRowForcing S σ uFun sFun) ≤
        ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
          (X + r * rN) * (X + (dN + r * rN)) ^ 2 := by
    rw [hForce]
    exact bound (U := g) (Wd := Wd) (Wr := Wr) σ J hT hTmax hFlow hLoss hp (Or.inl hq) hWd hWr
  have hTime := localPower_time_le (ϰ := ϰ) hT (hTmax.trans (by norm_num))
  refine (localPower_solNorm_blockDuhamel_le S B T ϰ K χ _).trans (hbound.trans ?_)
  have hRem : r * rN ≤ r * R := mul_le_mul_right hrN r
  have hSum : X + (dN + r * rN) ≤ h + ξ + r * R := by
    rw [← add_assoc, add_comm h ξ]
    exact add_le_add (add_le_add hX hdN) hRem
  simp only [mul_assoc]
  exact mul_le_mul_right
    (mul_le_mul' hTime (mul_le_mul' (add_le_add hX hRem) (pow_le_pow_left' hSum 2))) _

end YangMillsGlobal.Proofs

end
