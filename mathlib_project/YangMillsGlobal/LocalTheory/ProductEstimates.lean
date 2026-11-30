/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.IsYEquivariant
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Params.ThetaOf
public import YangMillsGlobal.LocalTheory.SolutionNorms

import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.ProductEstimatePairs
import YangMillsGlobal.LocalTheory.ProductEstimateTemporalPairs
import YangMillsGlobal.LocalTheory.SchauderAndParaproduct
import YangMillsGlobal.LocalTheory.SolutionNormSeries
import YangMillsGlobal.LocalTheory.WeightedSchauder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Product and paraproduct estimates

The seven estimates of `Yang-Mills_Global.tex` §7.3 (L8842–9180).
At each output scale, the pointwise series of pairwise Duhamel blocks is controlled
in the solution-block norm. Finite right-hand sides also give the per-pair
integrability guard and absolute summability on the positive-time cylinder.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)

private theorem productAssembly_one_le_floor {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 128) :
    1 ≤ lowDyadicScale T :=
  (by norm_num : (1 : ℝ) ≤ 2).trans
    (isGreatest_dyadic_lowScale_bounds hT hT' (isGreatest_lowDyadicScale hT hT')).1

private theorem productAssembly_floor {T a b D : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 128)
    (ha : a ≤ 0) (hb : b ≤ -a / 2) (hD : 0 < D) :
    ENNReal.ofReal (D * lowDyadicScale T ^ a) ≤
      ENNReal.ofReal (D * (128 : ℝ) ^ (-a / 2) * T ^ b) := by
  apply ENNReal.ofReal_le_ofReal
  have h := rpow_neg_le_of_isGreatest_lowScale_le hT (isGreatest_lowDyadicScale hT hT')
    (neg_nonneg.mpr ha) (N := lowDyadicScale T) le_rfl
  rw [neg_neg, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 128) hT.le] at h
  have hTb := Real.rpow_le_rpow_of_exponent_ge hT (by linarith : T ≤ 1) hb
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left hTb (by positivity))) hD.le

private theorem productAssembly_theta :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), 0 < thetaOf ϰ ∧ thetaOf ϰ < 1 := by
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ϰ hϰ
  exact ⟨pow_pos hϰ.1 _, pow_lt_one₀ hϰ.1.le hϰ.2 (by decide)⟩

private theorem productAssembly_sol_zero (S : YMHSetting n 𝔤 V)
    {B : SchauderCylinderField (OneFormVal 𝔤)} {T α η : ℝ} {U : ℕ → SchauderCylinderField Y}
    (hU : solNorm (yAct S) B T α η U = 0) {j : ℕ} (hj : lowDyadicScale T ≤ d j)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) :
    U j t = 0 ∧ ∀ i : Fin 2, covD (yAct S) (B t) i (U j t) = 0 := by
  have hblock := (solNorm_le_iff α η U).1 hU.le j hj
  exact eq_zero_on_Ioc_of_solBlockNorm_eq_zero S B (by positivity) (U j)
    (nonpos_iff_eq_zero.mp hblock) t ht

private theorem productAssembly_mod_zero (S : YMHSetting n 𝔤 V)
    {B : SchauderCylinderField (OneFormVal 𝔤)} {ϰ T α : ℝ} {U : ℕ → SchauderCylinderField Y}
    (hU : modSolNorm (yAct S) B ϰ T α U = 0) {j : ℕ} (hj : lowDyadicScale T ≤ d j)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) :
    U j t = 0 ∧ ∀ i : Fin 2, covD (yAct S) (B t) i (U j t) = 0 := by
  have hblock := (modSolNorm_le_iff ϰ α U).1 hU.le j hj
  exact eq_zero_on_Ioc_of_solBlockNorm_eq_zero S B (by positivity) (U j)
    (nonpos_iff_eq_zero.mp (le_self_add.trans hblock)) t ht

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem productAssembly_bilinear_zero (Q : SchauderBilinear 𝔤 V) {u w : Torus2 → Y}
    (h : u = 0 ∨ w = 0) : (fun x => Q (u x) (w x)) = 0 := by
  funext x
  rcases h with rfl | rfl <;> simp

private theorem productAssembly_covD_bilinear_zero (S : YMHSetting n 𝔤 V)
    (Q : SchauderBilinear 𝔤 V) (A : Torus2 → OneFormVal 𝔤) (i : Fin 2)
    {u w : Torus2 → Y} (h : u = 0 ∨ w = 0) :
    covD (yAct S) A i (fun x => Q (u x) (w x)) = 0 := by
  rw [productAssembly_bilinear_zero Q h]
  funext x
  simp [covD, torusPartial]

private theorem productAssembly_loss_ne_zero (S : YMHSetting n 𝔤 V) {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (ϰ T : ℝ) (B : SchauderCylinderField (OneFormVal 𝔤)) :
    lossFactor S C₀ ϰ T B ≠ 0 :=
  ne_of_gt (zero_lt_one.trans_le (one_le_lossFactor S hC₀ ϰ T B))

-- A bound on the entire series is useful only when all its pair norms are genuine.
private theorem productAssembly (S : YMHSetting n 𝔤 V) {ι : Type*}
    {B : SchauderCylinderField (OneFormVal 𝔤)} {K : OperatorKernel Y} {χ : ℝ → ℝ}
    {T γ ν C D b : ℝ} {Λ X Z R : ℝ≥0∞}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hT : 0 < T)
    (hC : 0 < C) (hD : 0 < D) (hΛ : Λ ≠ 0)
    (F : ι → SchauderCylinderField Y) (weight : ℕ → ι → ℝ)
    (hSum : ∀ k : ℕ, lowDyadicScale T ≤ d k →
      (∑' v : ι, ENNReal.ofReal (weight k v)) ≤ ENNReal.ofReal (D * T ^ b))
    (hPair : Λ < ⊤ → X < ⊤ → Z < ⊤ → ∀ k : ℕ, lowDyadicScale T ≤ d k →
      ∀ v : ι, nlBlockNorm (yAct S) B K χ T γ ν (d k) (F v) ≤
        ENNReal.ofReal C * Λ * ENNReal.ofReal (weight k v) * X * Z)
    (hZero : X = 0 ∨ Z = 0 → ∀ v : ι, ∀ t ∈ Ioc (0 : ℝ) T, F v t = 0)
    (hR : ENNReal.ofReal (C * D) * Λ * ENNReal.ofReal (T ^ b) * X * Z ≤ R) :
    solNorm (yAct S) B T (γ + 2) ν
        (fun k t x => ∑' v : ι, dyadicDuhamel K χ (d k) (F v) t x) ≤ R ∧
      (R ≠ ⊤ → ∀ k : ℕ, lowDyadicScale T ≤ d k →
        (∀ v : ι, nlBlockNorm (yAct S) B K χ T γ ν (d k) (F v) ≠ ⊤) ∧
        (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
          Summable fun v : ι => ‖dyadicDuhamel K χ (d k) (F v) t x‖)) := by
  let blockConclusion (k : ℕ) : Prop :=
      solBlockNorm (yAct S) B T (γ + 2) ν (d k)
          (fun t x => ∑' v : ι, dyadicDuhamel K χ (d k) (F v) t x) ≤ R ∧
        (∀ v : ι, nlBlockNorm (yAct S) B K χ T γ ν (d k) (F v) ≠ ⊤) ∧
        (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
          Summable fun v : ι => ‖dyadicDuhamel K χ (d k) (F v) t x‖)
  have perScale (hRfin : R ≠ ⊤) (k : ℕ) (hk : lowDyadicScale T ≤ d k) :
      blockConclusion k := by
    have finish (majorant : ι → ℝ≥0∞)
        (hMajorant : ∀ v, nlBlockNorm (yAct S) B K χ T γ ν (d k) (F v) ≤ majorant v)
        (hTotal : (∑' v, majorant v) ≤ R) : blockConclusion k := by
      obtain ⟨hGuard, hNorm, _, hSeries⟩ :=
        hasSum_tsum_dyadicDuhamel_and_solBlockNorm_le (yAct S) B K χ
          (by positivity : 0 < d k) hB.exists_bound F majorant hMajorant
          (ne_top_of_le_ne_top hRfin hTotal)
      exact ⟨hNorm.trans hTotal, hGuard, fun t ht x => (hSeries [] (by decide) t ht x).1⟩
    by_cases hz : X = 0 ∨ Z = 0
    · refine finish (fun _ => 0) (fun v => ?_) (by simp)
      have ht : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), t ∈ Ioc (0 : ℝ) T :=
        ae_restrict_mem measurableSet_Ioc
      have hF : Function.uncurry (F v) =ᵐ[schauderCylinder T]
          Function.uncurry (0 : SchauderCylinderField Y) := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht] with z hz'
        exact congrFun (hZero hz v z.1 hz') z.2
      rw [nlBlockNorm_congr_ae_cylinder _ _ K χ γ ν (d k) hF, nlBlockNorm_zero]
    have hX : X ≠ 0 := fun h => hz (Or.inl h)
    have hZ : Z ≠ 0 := fun h => hz (Or.inr h)
    have hCD : ENNReal.ofReal (C * D) ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hC hD)).ne'
    have hTime : ENNReal.ofReal (T ^ b) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _)).ne'
    have hCoeff : ENNReal.ofReal (C * D) * Λ * ENNReal.ofReal (T ^ b) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hCD hΛ) hTime
    have hFinite := ne_top_of_le_ne_top hRfin hR
    have hΛfin : Λ < ⊤ := lt_top_iff_ne_top.mpr fun h =>
      hFinite (by rw [h, ENNReal.mul_top hCD, ENNReal.top_mul hTime,
        ENNReal.top_mul hX, ENNReal.top_mul hZ])
    have hXfin : X < ⊤ := lt_top_iff_ne_top.mpr fun h =>
      hFinite (by rw [h, ENNReal.mul_top hCoeff, ENNReal.top_mul hZ])
    have hZfin : Z < ⊤ := lt_top_iff_ne_top.mpr fun h =>
      hFinite (by rw [h, ENNReal.mul_top (mul_ne_zero hCoeff hX)])
    refine finish _ (hPair hΛfin hXfin hZfin k hk) ?_
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    calc
      _ ≤ ENNReal.ofReal C * Λ * ENNReal.ofReal (D * T ^ b) * X * Z := by
        gcongr
        exact hSum k hk
      _ = ENNReal.ofReal (C * D) * Λ * ENNReal.ofReal (T ^ b) * X * Z := by
        rw [ENNReal.ofReal_mul hD.le, ENNReal.ofReal_mul hC.le]
        ac_rfl
      _ ≤ R := hR
  refine ⟨?_, fun h k hk => (perScale h k hk).2⟩
  by_cases h : R = ⊤
  · rw [h]
    exact le_top
  · exact (solNorm_le_iff _ _ _).2 fun k hk => (perScale h k hk).1

private theorem productAssembly_add (S : YMHSetting n 𝔤 V) {ι : Type*}
    {B : SchauderCylinderField (OneFormVal 𝔤)} {K : OperatorKernel Y} {χ : ℝ → ℝ}
    {T γ ν C D b : ℝ} {Λ X Z R : ℝ≥0∞}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hT : 0 < T)
    (hC : 0 < C) (hD : 0 < D) (hΛ : Λ ≠ 0)
    (Fleft Fright : ι → SchauderCylinderField Y) (weight : ℕ → ι → ℝ)
    (hSum : ∀ k : ℕ, lowDyadicScale T ≤ d k →
      (∑' v : ι, ENNReal.ofReal (weight k v)) ≤ ENNReal.ofReal (D * T ^ b))
    (hPair : Λ < ⊤ → X < ⊤ → Z < ⊤ → ∀ k : ℕ, lowDyadicScale T ≤ d k →
      ∀ v : ι, nlBlockNorm (yAct S) B K χ T γ ν (d k) (Fright v) +
          nlBlockNorm (yAct S) B K χ T γ ν (d k) (Fleft v) ≤
        ENNReal.ofReal C * Λ * ENNReal.ofReal (weight k v) * X * Z)
    (hZeroLeft : X = 0 ∨ Z = 0 → ∀ v : ι, ∀ t ∈ Ioc (0 : ℝ) T, Fleft v t = 0)
    (hZeroRight : X = 0 ∨ Z = 0 → ∀ v : ι, ∀ t ∈ Ioc (0 : ℝ) T, Fright v t = 0)
    (hR : let half := ENNReal.ofReal (C * D) * Λ * ENNReal.ofReal (T ^ b) * X * Z
      half + half ≤ R) :
    solNorm (yAct S) B T (γ + 2) ν
        (fun k t x => ∑' v : ι, dyadicDuhamel K χ (d k) (Fright v) t x) +
      solNorm (yAct S) B T (γ + 2) ν
        (fun k t x => ∑' v : ι, dyadicDuhamel K χ (d k) (Fleft v) t x) ≤ R ∧
    (R ≠ ⊤ → ∀ k : ℕ, lowDyadicScale T ≤ d k →
      (∀ v : ι, nlBlockNorm (yAct S) B K χ T γ ν (d k) (Fleft v) ≠ ⊤) ∧
      (∀ v : ι, nlBlockNorm (yAct S) B K χ T γ ν (d k) (Fright v) ≠ ⊤) ∧
      (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
        Summable fun v : ι => ‖dyadicDuhamel K χ (d k) (Fleft v) t x‖) ∧
      (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
        Summable fun v : ι => ‖dyadicDuhamel K χ (d k) (Fright v) t x‖)) := by
  let half := ENNReal.ofReal (C * D) * Λ * ENNReal.ofReal (T ^ b) * X * Z
  have left := productAssembly S (K := K) (χ := χ) (γ := γ) (ν := ν)
    hB hT hC hD hΛ Fleft weight hSum
    (fun hΛ hX hZ k hk v => le_add_self.trans (hPair hΛ hX hZ k hk v)) hZeroLeft (le_refl half)
  have right := productAssembly S (K := K) (χ := χ) (γ := γ) (ν := ν)
    hB hT hC hD hΛ Fright weight hSum
    (fun hΛ hX hZ k hk v => le_self_add.trans (hPair hΛ hX hZ k hk v)) hZeroRight (le_refl half)
  refine ⟨(add_le_add right.1 left.1).trans hR, ?_⟩
  intro hRfin k hk
  have hHalf : half ≠ ⊤ := ne_top_of_le_ne_top hRfin (le_add_self.trans hR)
  obtain ⟨hLeftGuard, hLeftSummable⟩ := left.2 hHalf k hk
  obtain ⟨hRightGuard, hRightSummable⟩ := right.2 hHalf k hk
  exact ⟨hLeftGuard, hRightGuard, hLeftSummable, hRightSummable⟩


/-- Candidate for `local:lem-product-estimate` (L8858–8872). -/
theorem product_estimate (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ α β γ η₁ η₂ ν c : ℝ, 0 < α → α < 1 → 0 < β → β < 1 → 1 < α + β →
      -1 < η₁ → η₁ ≤ 0 → -1 < η₂ → η₂ ≤ ν → ν ≤ 0 →
      γ + ν - η₁ - η₂ < β - 1 → 0 < c →
      ∀ (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y), IsYEquivariant S Q →
      ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {U W : ℕ → ℝ → Torus2 → Y},
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        IsCovHeatKernelCurv S S.bracket T B q →
        (∀ j : ℕ, lowDyadicScale T ≤ d j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / (d j) ^ 2 → U j t = 0) →
        (∀ j : ℕ, lowDyadicScale T ≤ d j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / (d j) ^ 2 → W j t = 0) →
        ∀ i : Fin 2,
          let K := yKernel q p
          let Pairs := {v : ℕ × ℕ //
            lowDyadicScale T ≤ d v.1 ∧ lowDyadicScale T ≤ d v.2}
          let F := fun (v : Pairs) t x =>
            Q (U v.1.1 t x) (covD (yAct S) (B t) i (W v.1.2 t) x)
          let X := solNorm (yAct S) B T α η₁ U
          let Z := solNorm (yAct S) B T β η₂ W
          let R := ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
            ENNReal.ofReal (T ^ ((α + β - γ - ν + η₁ + η₂ - 1) / 2)) * X * Z
          solNorm (yAct S) B T (γ + 2) ν
              (fun k t x => ∑' v : Pairs, dyadicDuhamel K χ (d k) (F v) t x) ≤ R ∧
          (R ≠ ⊤ → ∀ k : ℕ, lowDyadicScale T ≤ d k →
            (∀ v : Pairs, nlBlockNorm (yAct S) B K χ T γ ν (d k) (F v) ≠ ⊤) ∧
            (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
              Summable fun v : Pairs => ‖dyadicDuhamel K χ (d k) (F v) t x‖)) := by
  filter_upwards [nlBlockNorm_bilinear_covD_right_le_min S,
    eventually_ge_atTop (0 : ℝ)] with C₀ hPair hC₀
  filter_upwards [hPair] with ϰ hPair
  intro α β γ η₁ η₂ ν c hα _ hβ hβ' hαβ hη₁ hη₁₀ hη₂ hην hν hγ hc Q hQ χ hχ
  obtain ⟨C, hC, hPair⟩ :=
    hPair α β γ η₁ η₂ ν c hη₁ hη₁₀ hη₂ (hην.trans hν) hην hν hc Q hQ χ hχ
  obtain ⟨D, hD, hSum⟩ :=
    sum_dyadic_product_estimate_le_tsum (γ := γ) (ν := ν) (η := η₁ + η₂)
      hα hβ hβ' hαβ (by linarith only [hγ])
  let a := 1 + γ + ν - (η₁ + η₂) - α - β
  have ha : a ≤ 0 := by dsimp [a]; linarith
  let D' := D * (128 : ℝ) ^ (-a / 2)
  have hD' : 0 < D' := by dsimp [D']; positivity
  refine ⟨C * D', mul_pos hC hD', ?_⟩
  intro T A₀ B p q U W hT hT' hB hp hq hU _ i K Pairs F X Z R
  have hK : SchauderKernelChoice S T B p K := Or.inl ⟨q, hq, rfl⟩
  refine productAssembly S hB.2.1 hT hC hD'
    (productAssembly_loss_ne_zero S hC₀ ϰ T B) F
    (fun k v => min (d v.1.2) (max (d k) (d v.1.1)) * d k ^ (γ + ν - (η₁ + η₂)) *
      d v.1.1 ^ (-α) * d v.1.2 ^ (-β))
    (b := (α + β - γ - ν + η₁ + η₂ - 1) / 2) ?_ ?_ ?_ (le_refl R)
  · intro k hk
    exact (hSum _ (productAssembly_one_le_floor hT hT') _ hk).trans
      (productAssembly_floor hT hT' ha (by linarith) hD)
  · intro hΛ hX hZ k hk v
    have hUfin := ((solNorm_le_iff α η₁ U).1 le_rfl _ v.2.1).trans_lt hX
    have hWfin := ((solNorm_le_iff β η₂ W).1 le_rfl _ v.2.2).trans_lt hZ
    have h := hPair hT hT' hB hp hK hk v.2.1 v.2.2 (hU _ v.2.1) hΛ hUfin hWfin i
    rw [show γ + ν - η₁ - η₂ = γ + ν - (η₁ + η₂) by ring] at h
    exact h.trans (by
      gcongr
      · exact (solNorm_le_iff α η₁ U).1 le_rfl _ v.2.1
      · exact (solNorm_le_iff β η₂ W).1 le_rfl _ v.2.2)
  · intro hz v t ht
    exact productAssembly_bilinear_zero Q (hz.imp
      (fun h => (productAssembly_sol_zero S h v.2.1 ht).1)
      (fun h => (productAssembly_sol_zero S h v.2.2 ht).2 i))

/-- Candidate for `local:lem-product-negative-regularity` (L8922–8934). -/
theorem product_estimate_negative_regularity (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ α β γ η ν c ε : ℝ, -1 < α → α < 0 → -1 < α + η → α + η < 0 →
      0 < β → 0 < α + β → -1 < η → η ≤ ν → ν ≤ 0 →
      γ + ν - η < -1 + α - 2 / rOf ϰ → 0 < c → 0 < ε →
      ∀ (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y), IsYEquivariant S Q →
      ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {U W : ℕ → ℝ → Torus2 → Y},
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        IsCovHeatKernelCurv S S.bracket T B q →
        (∀ j : ℕ, lowDyadicScale T ≤ d j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / (d j) ^ 2 → U j t = 0) →
        (∀ j : ℕ, lowDyadicScale T ≤ d j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / (d j) ^ 2 → W j t = 0) →
        ∀ i : Fin 2,
          let K := yKernel q p
          let θ := thetaOf ϰ
          ∀ sector : Set (ℕ × ℕ),
            (sector = univ ∨
              sector = {v | d v.1 ≤ (d v.2) ^ (1 - θ)} ∨
              sector = {v | ¬ (d v.1 ≤ (d v.2) ^ (1 - θ)) ∧
                ¬ (d v.2 ≤ (d v.1) ^ (1 - θ))} ∨
              sector = {v | d v.2 ≤ (d v.1) ^ (1 - θ)}) →
            let Pairs := {v : ℕ × ℕ //
              lowDyadicScale T ≤ d v.1 ∧ lowDyadicScale T ≤ d v.2 ∧ v ∈ sector}
            let F := fun (v : Pairs) t =>
              covD (yAct S) (B t) i (fun x => Q (U v.1.1 t x) (W v.1.2 t x))
            let X := modSolNorm (yAct S) B ϰ T α U
            let Z := solNorm (yAct S) B T β η W
            let R := ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
              ENNReal.ofReal (T ^ ((2 * α + β - γ - ν + η - 1) / 2)) *
              ENNReal.ofReal (T ^ (-(1 / rOf ϰ) - ε)) * X * Z
            solNorm (yAct S) B T (γ + 2) ν
                (fun k t x => ∑' v : Pairs, dyadicDuhamel K χ (d k) (F v) t x) ≤ R ∧
            (R ≠ ⊤ → ∀ k : ℕ, lowDyadicScale T ≤ d k →
              (∀ v : Pairs, nlBlockNorm (yAct S) B K χ T γ ν (d k) (F v) ≠ ⊤) ∧
              (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
                Summable fun v : Pairs => ‖dyadicDuhamel K χ (d k) (F v) t x‖)) := by
  filter_upwards [nlBlockNorm_covD_bilinear_le_of_modSolBlockNorm S,
    eventually_ge_atTop (0 : ℝ)] with C₀ hPair hC₀
  filter_upwards [hPair] with ϰ hPair
  intro α β γ η ν c ε hα₁ hα hαη _ _ hαβ _ hην hν hγ hc hε Q hQ χ hχ
  let a₀ := -2 * α - β + γ + ν - η + 1 + 2 / rOf ϰ
  have ha₀ : a₀ < 0 := by dsimp [a₀]; linarith only [hγ, hαβ]
  let cap := min ε (min (1 + α + η) (min (1 + α) (min ((2 + α) / 2) (-a₀ / 2))))
  have hcap : 0 < cap := by
    dsimp only [cap]
    exact lt_min hε (lt_min (by linarith) (lt_min (by linarith)
      (lt_min (by linarith) (by linarith))))
  have hSmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 cap := Ioo_mem_nhdsGT hcap
  obtain ⟨δ, hδ, D, hD, hSum⟩ := (hSmall.and
    (eventually_sum_dyadic_product_negative_le_tsum hαβ hγ)).exists
  have hSlack := hδ.2
  simp only [cap, lt_min_iff] at hSlack
  obtain ⟨hδε, hδη, hδα, hδb, hδa⟩ := hSlack
  obtain ⟨C, hC, hPair⟩ := hPair α β γ η ν c δ hα (by linarith only [hδη]) hην hν
    (by linarith only [hδα]) (by linarith only [hδb]) hc hδ.1 Q hQ χ hχ
  let a := a₀ + 2 * δ
  let b₁ := (2 * α + β - γ - ν + η - 1) / 2
  let b₂ := -(1 / rOf ϰ) - ε
  have ha : a ≤ 0 := by dsimp [a]; linarith only [hδa]
  have hab : b₁ + b₂ ≤ -a / 2 := by
    rw [show b₁ + b₂ = -a / 2 + (δ - ε) by dsimp [b₁, b₂, a, a₀]; ring]
    linarith only [hδε]
  let D' := D * (128 : ℝ) ^ (-a / 2)
  have hD' : 0 < D' := by dsimp [D']; positivity
  refine ⟨C * D', mul_pos hC hD', ?_⟩
  intro T A₀ B p q U W hT hT' hB hp hq _ hW i K θ sector _ Pairs F X Z R
  have hK : SchauderKernelChoice S T B p K := Or.inl ⟨q, hq, rfl⟩
  let Rectangle := {v : ℕ × ℕ // lowDyadicScale T ≤ d v.1 ∧ lowDyadicScale T ≤ d v.2}
  let embed (v : Pairs) : Rectangle := ⟨v.1, v.2.1, v.2.2.1⟩
  have hEmbed : Function.Injective embed := fun _ _ h =>
    Subtype.ext (congrArg (fun v : Rectangle => v.1) h)
  let weight (k : ℕ) (v : ℕ × ℕ) :=
    d k ^ (γ + ν - η + 1 - α + 2 / rOf ϰ + δ) * d v.1 ^ (-δ) * d v.2 ^ (-α - β + 2 * δ)
  refine productAssembly S (K := K) (χ := χ) (γ := γ) (ν := ν) (X := X) (Z := Z) (R := R)
    hB.2.1 hT hC hD' (productAssembly_loss_ne_zero S hC₀ ϰ T B) F
    (fun k v => weight k v.1) (b := b₁ + b₂) ?_ ?_ ?_ ?_
  · intro k hk
    refine (tsum_comp_le_tsum_of_injective hEmbed
      (fun v => ENNReal.ofReal (weight k v.1))).trans ?_
    exact (hSum _ (productAssembly_one_le_floor hT hT') _ hk).trans
      (productAssembly_floor hT hT' ha hab hD)
  · intro hΛ hX hZ k hk v
    have hUle := (modSolNorm_le_iff (act := yAct S) (B := B) (T := T) ϰ α U).1 le_rfl _ v.2.1
    have hWle := (solNorm_le_iff (act := yAct S) (B := B) (T := T) β η W).1 le_rfl _ v.2.2.1
    have h := hPair hT hT' hB hp hK hk v.2.1 v.2.2.1 (hW _ v.2.2.1) hΛ
      (hUle.trans_lt hX) (hWle.trans_lt hZ) i
    exact h.trans (by gcongr)
  · intro hz v t ht
    exact productAssembly_covD_bilinear_zero S Q (B t) i (hz.imp
      (fun h => (productAssembly_mod_zero S h v.2.1 ht).1)
      (fun h => (productAssembly_sol_zero S h v.2.2.1 ht).1))
  · rw [Real.rpow_add hT, ENNReal.ofReal_mul (Real.rpow_nonneg hT.le b₁), ← mul_assoc]


/-- Candidate for `local:lem-low-high`, display `local:eq-low-high-e1` (L8959–8970). -/
theorem low_high_estimate_one (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      let θ := thetaOf ϰ
      ∀ α β γ η ν c : ℝ, α < 0 → 0 < β → β < 1 → γ + ν - η < 0 →
      -2 < η → η ≤ ν → ν ≤ 0 → 1 - θ < (1 - θ) * α + β → 0 < c →
      ∀ (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y), IsYEquivariant S Q →
      ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {U W : ℕ → ℝ → Torus2 → Y},
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        IsCovHeatKernelCurv S S.bracket T B q →
        (∀ j : ℕ, lowDyadicScale T ≤ d j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / (d j) ^ 2 → U j t = 0) →
        (∀ j : ℕ, lowDyadicScale T ≤ d j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / (d j) ^ 2 → W j t = 0) →
        ∀ i : Fin 2,
          let K := yKernel q p
          let Pairs := {v : ℕ × ℕ //
            lowDyadicScale T ≤ d v.1 ∧ lowDyadicScale T ≤ d v.2 ∧ d v.1 ≤ (d v.2) ^ (1 - θ)}
          let F := fun (v : Pairs) t x =>
            Q (covD (yAct S) (B t) i (U v.1.1 t) x) (W v.1.2 t x)
          let X := solNorm (yAct S) B T α 0 U
          let Z := solNorm (yAct S) B T β η W
          let R := ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
            ENNReal.ofReal (T ^ (((1 - θ) * α + β - γ - ν + η + θ - 1) / 2)) * X * Z
          solNorm (yAct S) B T (γ + 2) ν
              (fun k t x => ∑' v : Pairs, dyadicDuhamel K χ (d k) (F v) t x) ≤ R ∧
          (R ≠ ⊤ → ∀ k : ℕ, lowDyadicScale T ≤ d k →
            (∀ v : Pairs, nlBlockNorm (yAct S) B K χ T γ ν (d k) (F v) ≠ ⊤) ∧
            (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
              Summable fun v : Pairs => ‖dyadicDuhamel K χ (d k) (F v) t x‖)) := by
  filter_upwards [nlBlockNorm_bilinear_covD_left_le S,
    eventually_ge_atTop (0 : ℝ)] with C₀ hPair hC₀
  filter_upwards [hPair, productAssembly_theta] with ϰ hPair hθ
  intro θ α β γ η ν c hα _ _ hγ hη hην hν hCond _ Q hQ χ hχ
  obtain ⟨C, hC, hPair⟩ := hPair α β γ η ν hη hην hν Q hQ χ hχ
  obtain ⟨D, hD, hSum⟩ := sum_dyadic_low_high_deriv_low_le_tsum hθ.2 hα hγ hCond
  let a := γ + ν - η + (1 - θ) * (1 - α) - β
  let b := ((1 - θ) * α + β - γ - ν + η + θ - 1) / 2
  have ha : a ≤ 0 := by dsimp [a]; linarith only [hγ, hCond]
  have hab : b ≤ -a / 2 := by dsimp [b, a]; linarith
  let D' := D * (128 : ℝ) ^ (-a / 2)
  have hD' : 0 < D' := by dsimp [D']; positivity
  refine ⟨C * D', mul_pos hC hD', ?_⟩
  intro T A₀ B p q U W hT hT' hB hp hq _ _ i K Pairs F X Z R
  have hK : SchauderKernelChoice S T B p K := Or.inl ⟨q, hq, rfl⟩
  refine productAssembly S hB.2.1 hT hC hD' (productAssembly_loss_ne_zero S hC₀ ϰ T B) F
    (fun k v => d k ^ (γ + ν - η) * d v.1.1 ^ (1 - α) * d v.1.2 ^ (-β))
    (b := b) ?_ ?_ ?_ (le_refl R)
  · intro k hk
    exact (hSum _ (productAssembly_one_le_floor hT hT') _ hk).trans
      (productAssembly_floor hT hT' ha hab hD)
  · intro hΛ hX hZ k hk v
    have hUle := (solNorm_le_iff (act := yAct S) (B := B) (T := T) α 0 U).1 le_rfl _ v.2.1
    have hWle := (solNorm_le_iff (act := yAct S) (B := B) (T := T) β η W).1 le_rfl _ v.2.2.1
    have h := hPair hT hT' hB hp hK hk v.2.1 v.2.2.1 hΛ
      (hUle.trans_lt hX) (hWle.trans_lt hZ) i
    exact h.trans (by gcongr)
  · intro hz v t ht
    exact productAssembly_bilinear_zero Q (hz.imp
      (fun h => (productAssembly_sol_zero S h v.2.1 ht).2 i)
      (fun h => (productAssembly_sol_zero S h v.2.2.1 ht).1))

/-- Candidate for `local:lem-low-high`, display `local:eq-low-high-e2` (L8959–8982, conditions
L8962–8975). -/
theorem low_high_estimate_two (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      let θ := thetaOf ϰ
      ∀ α β γ η ν c : ℝ, α < 0 → 0 < β → β < 1 → γ + ν - η < 0 →
      -2 < η → η ≤ ν → ν ≤ 0 → 1 - θ < (1 - θ) * α + β →
      -1 < η → 1 + γ + ν - η < (1 - θ) * α + β → 0 < c →
      ∀ (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y), IsYEquivariant S Q →
      ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {U W : ℕ → ℝ → Torus2 → Y},
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        IsCovHeatKernelCurv S S.bracket T B q →
        (∀ j : ℕ, lowDyadicScale T ≤ d j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / (d j) ^ 2 → U j t = 0) →
        (∀ j : ℕ, lowDyadicScale T ≤ d j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / (d j) ^ 2 → W j t = 0) →
        ∀ i : Fin 2,
          let K := yKernel q p
          let Pairs := {v : ℕ × ℕ //
            lowDyadicScale T ≤ d v.1 ∧ lowDyadicScale T ≤ d v.2 ∧ d v.1 ≤ (d v.2) ^ (1 - θ)}
          let F := fun (v : Pairs) t x =>
            Q (U v.1.1 t x) (covD (yAct S) (B t) i (W v.1.2 t) x)
          let X := solNorm (yAct S) B T α 0 U
          let Z := solNorm (yAct S) B T β η W
          let R := ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
            ENNReal.ofReal (T ^ (((1 - θ) * α + β - γ - ν + η - 1) / 2)) * X * Z
          solNorm (yAct S) B T (γ + 2) ν
              (fun k t x => ∑' v : Pairs, dyadicDuhamel K χ (d k) (F v) t x) ≤ R ∧
          (R ≠ ⊤ → ∀ k : ℕ, lowDyadicScale T ≤ d k →
            (∀ v : Pairs, nlBlockNorm (yAct S) B K χ T γ ν (d k) (F v) ≠ ⊤) ∧
            (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
              Summable fun v : Pairs => ‖dyadicDuhamel K χ (d k) (F v) t x‖)) := by
  filter_upwards [nlBlockNorm_bilinear_covD_right_le_min S,
    eventually_ge_atTop (0 : ℝ)] with C₀ hPair hC₀
  filter_upwards [hPair, productAssembly_theta] with ϰ hPair hθ
  intro θ α β γ η ν c hα _ hβ' hγ _ hην hν hCond hη hCond' hc Q hQ χ hχ
  obtain ⟨C, hC, hPair⟩ := hPair α β γ 0 η ν c (by norm_num) le_rfl
    hη (hην.trans hν) hην hν hc Q hQ χ hχ
  obtain ⟨D, hD, hSum⟩ := sum_dyadic_low_high_le_tsum hθ.1 hθ.2 hα hβ' hγ hCond hCond'
  let a := 1 + γ + ν - η - (1 - θ) * α - β
  let b := ((1 - θ) * α + β - γ - ν + η - 1) / 2
  have ha : a ≤ 0 := by dsimp [a]; linarith only [hCond']
  have hab : b ≤ -a / 2 := by dsimp [b, a]; linarith
  let D' := D * (128 : ℝ) ^ (-a / 2)
  have hD' : 0 < D' := by dsimp [D']; positivity
  refine ⟨C * D', mul_pos hC hD', ?_⟩
  intro T A₀ B p q U W hT hT' hB hp hq hU _ i K Pairs F X Z R
  have hK : SchauderKernelChoice S T B p K := Or.inl ⟨q, hq, rfl⟩
  refine productAssembly S hB.2.1 hT hC hD' (productAssembly_loss_ne_zero S hC₀ ϰ T B) F
    (fun k v => min (max (d k) (d v.1.1)) (d v.1.2) * d k ^ (γ + ν - η) *
      d v.1.1 ^ (-α) * d v.1.2 ^ (-β)) (b := b) ?_ ?_ ?_ (le_refl R)
  · intro k hk
    exact (hSum _ (productAssembly_one_le_floor hT hT') _ hk).trans
      (productAssembly_floor hT hT' ha hab hD)
  · intro hΛ hX hZ k hk v
    have hUle := (solNorm_le_iff (act := yAct S) (B := B) (T := T) α 0 U).1 le_rfl _ v.2.1
    have hWle := (solNorm_le_iff (act := yAct S) (B := B) (T := T) β η W).1 le_rfl _ v.2.2.1
    have h := hPair hT hT' hB hp hK hk v.2.1 v.2.2.1 (hU _ v.2.1) hΛ
      (hUle.trans_lt hX) (hWle.trans_lt hZ) i
    dsimp only at h
    rw [sub_zero, min_comm (d v.1.2)] at h
    exact h.trans (by gcongr)
  · intro hz v t ht
    exact productAssembly_bilinear_zero Q (hz.imp
      (fun h => (productAssembly_sol_zero S h v.2.1 ht).1)
      (fun h => (productAssembly_sol_zero S h v.2.2.1 ht).2 i))

/-- Candidate for `local:lem-high-high`, display `local:eq-high-high-e1` (L9020–9034). -/
theorem high_high_estimate_one (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      let θ := thetaOf ϰ
      ∀ α β γ η ν c : ℝ, η ≤ 0 → ν ≤ 0 →
      α < 0 → 0 < β → γ + ν - η < 0 → -2 < η → -1 < ν → η ≤ ν →
      1 + γ + ν - η < α + (1 - θ) * β → 0 < α + (1 - θ) * (β - 1) → 0 < c →
      ∀ (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y), IsYEquivariant S Q →
      ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {U W : ℕ → ℝ → Torus2 → Y},
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        IsCovHeatKernelCurv S S.bracket T B q →
        (∀ j : ℕ, lowDyadicScale T ≤ d j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / (d j) ^ 2 → U j t = 0) →
        (∀ j : ℕ, lowDyadicScale T ≤ d j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / (d j) ^ 2 → W j t = 0) →
        ∀ i : Fin 2,
          let K := yKernel q p
          let Pairs := {v : ℕ × ℕ //
            lowDyadicScale T ≤ d v.1 ∧ lowDyadicScale T ≤ d v.2 ∧
            ¬ (d v.1 ≤ (d v.2) ^ (1 - θ)) ∧ ¬ (d v.2 ≤ (d v.1) ^ (1 - θ))}
          let Fleft := fun (v : Pairs) t x =>
            Q (covD (yAct S) (B t) i (U v.1.1 t) x) (W v.1.2 t x)
          let Fright := fun (v : Pairs) t x =>
            Q (U v.1.1 t x) (covD (yAct S) (B t) i (W v.1.2 t) x)
          let X := solNorm (yAct S) B T α 0 U
          let Z := solNorm (yAct S) B T β η W
          let R := ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
            ENNReal.ofReal (T ^ ((α + (1 - θ) * β - γ - ν + η - 1) / 2)) * X * Z
          solNorm (yAct S) B T (γ + 2) ν
              (fun k t x => ∑' v : Pairs, dyadicDuhamel K χ (d k) (Fright v) t x) +
            solNorm (yAct S) B T (γ + 2) ν
              (fun k t x => ∑' v : Pairs, dyadicDuhamel K χ (d k) (Fleft v) t x) ≤ R ∧
          (R ≠ ⊤ → ∀ k : ℕ, lowDyadicScale T ≤ d k →
            (∀ v : Pairs, nlBlockNorm (yAct S) B K χ T γ ν (d k) (Fleft v) ≠ ⊤) ∧
            (∀ v : Pairs, nlBlockNorm (yAct S) B K χ T γ ν (d k) (Fright v) ≠ ⊤) ∧
            (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
              Summable fun v : Pairs => ‖dyadicDuhamel K χ (d k) (Fleft v) t x‖) ∧
            (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
              Summable fun v : Pairs => ‖dyadicDuhamel K χ (d k) (Fright v) t x‖)) := by
  filter_upwards [nlBlockNorm_bilinear_resonant_input_derivatives_le S,
    eventually_ge_atTop (0 : ℝ)] with C₀ hPair hC₀
  filter_upwards [hPair, productAssembly_theta] with ϰ hPair hθ
  intro θ α β γ η ν c _ hν hα _ hγ hη hν' hην hCond hCond' hc Q hQ χ hχ
  obtain ⟨C, hC, hPair⟩ := hPair α β γ η ν c hη hην hν' hν hc Q hQ χ hχ
  obtain ⟨D, hD, hSum⟩ :=
    sum_dyadic_high_high_deriv_le_tsum hθ.1 hθ.2 hα hγ hCond hCond'
  let a := 1 + γ + ν - η - α - (1 - θ) * β
  let b := (α + (1 - θ) * β - γ - ν + η - 1) / 2
  have ha : a ≤ 0 := by dsimp [a]; linarith only [hCond]
  have hab : b ≤ -a / 2 := by dsimp [b, a]; linarith
  let D' := D * (128 : ℝ) ^ (-a / 2)
  have hD' : 0 < D' := by dsimp [D']; positivity
  have hCD' := mul_pos hC hD'
  refine ⟨C * D' + C * D', add_pos hCD' hCD', ?_⟩
  intro T A₀ B p q U W hT hT' hB hp hq _ hW i K Pairs Fleft Fright X Z R
  have hK : SchauderKernelChoice S T B p K := Or.inl ⟨q, hq, rfl⟩
  let Λ := lossFactor S C₀ ϰ T B
  let weight (k : ℕ) (v : Pairs) :=
    min (d k) (d v.1.1) * d k ^ (γ + ν - η) * d v.1.1 ^ (-α) * d v.1.2 ^ (-β) +
      d k ^ (γ + ν - η) * d v.1.1 ^ (-α) * d v.1.2 ^ (1 - β)
  have hTotal (k : ℕ) (hk : lowDyadicScale T ≤ d k) :
      (∑' v, ENNReal.ofReal (weight k v)) ≤ ENNReal.ofReal (D' * T ^ b) :=
    (hSum _ (productAssembly_one_le_floor hT hT') _ hk).trans
      (productAssembly_floor hT hT' ha hab hD)
  have hBoth (hΛ : Λ < ⊤) (hX : X < ⊤) (hZ : Z < ⊤)
      (k : ℕ) (hk : lowDyadicScale T ≤ d k) (v : Pairs) :
      nlBlockNorm (yAct S) B K χ T γ ν (d k) (Fright v) +
          nlBlockNorm (yAct S) B K χ T γ ν (d k) (Fleft v) ≤
        ENNReal.ofReal C * Λ * ENNReal.ofReal (weight k v) * X * Z := by
    have hUle := (solNorm_le_iff (act := yAct S) (B := B) (T := T) α 0 U).1 le_rfl _ v.2.1
    have hWle := (solNorm_le_iff (act := yAct S) (B := B) (T := T) β η W).1 le_rfl _ v.2.2.1
    have h := hPair hT hT' hB hp hK hk v.2.1 v.2.2.1 (hW _ v.2.2.1) hΛ
      (hUle.trans_lt hX) (hWle.trans_lt hZ) i
    dsimp only at h
    have hWeight : d k ^ (γ + ν - η) * d v.1.1 ^ (-α) * d v.1.2 ^ (-β) *
        (min (d k) (d v.1.1) + d v.1.2) = weight k v := by
      dsimp only [weight]
      rw [show 1 - β = -β + 1 by ring, Real.rpow_add (by positivity), Real.rpow_one]
      ring
    rw [hWeight] at h
    exact h.trans (by gcongr)
  refine productAssembly_add S (K := K) (χ := χ) (γ := γ) (ν := ν)
    (X := X) (Z := Z) (R := R) (b := b) hB.2.1 hT hC hD'
    (productAssembly_loss_ne_zero S hC₀ ϰ T B) Fleft Fright weight hTotal hBoth ?_ ?_ ?_
  · intro hz v t ht
    exact productAssembly_bilinear_zero Q (hz.imp
      (fun h => (productAssembly_sol_zero S h v.2.1 ht).2 i)
      (fun h => (productAssembly_sol_zero S h v.2.2.1 ht).1))
  · intro hz v t ht
    exact productAssembly_bilinear_zero Q (hz.imp
      (fun h => (productAssembly_sol_zero S h v.2.1 ht).1)
      (fun h => (productAssembly_sol_zero S h v.2.2.1 ht).2 i))
  · dsimp only [R]
    rw [ENNReal.ofReal_add hCD'.le hCD'.le]
    simp only [add_mul]
    exact le_rfl

/-- Candidate for `local:lem-high-high`, display `local:eq-high-high-e2` (L9020–9042, conditions
L9035–9038). -/
theorem high_high_estimate_two (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      let θ := thetaOf ϰ
      ∀ α β γ η ν c : ℝ, η ≤ 0 → ν ≤ 0 →
      α < 0 → 0 < β → β < 1 → -1 < η → η ≤ ν →
      max 0 (γ + ν - η + 1) < α + (1 - θ) * β → 0 < c →
      ∀ (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y), IsYEquivariant S Q →
      ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {U W : ℕ → ℝ → Torus2 → Y},
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        IsCovHeatKernelCurv S S.bracket T B q →
        (∀ j : ℕ, lowDyadicScale T ≤ d j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / (d j) ^ 2 → U j t = 0) →
        (∀ j : ℕ, lowDyadicScale T ≤ d j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / (d j) ^ 2 → W j t = 0) →
        ∀ i : Fin 2,
          let K := yKernel q p
          let Pairs := {v : ℕ × ℕ //
            lowDyadicScale T ≤ d v.1 ∧ lowDyadicScale T ≤ d v.2 ∧
            ¬ (d v.1 ≤ (d v.2) ^ (1 - θ)) ∧ ¬ (d v.2 ≤ (d v.1) ^ (1 - θ))}
          let F := fun (v : Pairs) t =>
            covD (yAct S) (B t) i (fun x => Q (U v.1.1 t x) (W v.1.2 t x))
          let X := solNorm (yAct S) B T α 0 U
          let Z := solNorm (yAct S) B T β η W
          let R := ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
            ENNReal.ofReal (T ^ ((α + (1 - θ) * β - γ - ν + η - 1) / 2)) * X * Z
          solNorm (yAct S) B T (γ + 2) ν
              (fun k t x => ∑' v : Pairs, dyadicDuhamel K χ (d k) (F v) t x) ≤ R ∧
          (R ≠ ⊤ → ∀ k : ℕ, lowDyadicScale T ≤ d k →
            (∀ v : Pairs, nlBlockNorm (yAct S) B K χ T γ ν (d k) (F v) ≠ ⊤) ∧
            (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
              Summable fun v : Pairs => ‖dyadicDuhamel K χ (d k) (F v) t x‖)) := by
  filter_upwards [nlBlockNorm_covD_bilinear_le_min S,
    eventually_ge_atTop (0 : ℝ)] with C₀ hPair hC₀
  filter_upwards [hPair, productAssembly_theta] with ϰ hPair hθ
  intro θ α β γ η ν c _ hν hα hβ hβ' hη hην hCond _ Q hQ χ hχ
  obtain ⟨C, hC, hPair⟩ := hPair α β γ η ν hη hην hν Q hQ χ hχ
  obtain ⟨D, hD, hSum⟩ := sum_dyadic_high_high_le_tsum hθ.1 hθ.2 hα hβ hβ' hCond
  let a := 1 + γ + ν - η - α - (1 - θ) * β
  let b := (α + (1 - θ) * β - γ - ν + η - 1) / 2
  have ha : a ≤ 0 := by
    have h := (le_max_right 0 (γ + ν - η + 1)).trans_lt hCond
    dsimp [a]
    linarith only [h]
  have hab : b ≤ -a / 2 := by dsimp [b, a]; linarith
  let D' := D * (128 : ℝ) ^ (-a / 2)
  have hD' : 0 < D' := by dsimp [D']; positivity
  refine ⟨C * D', mul_pos hC hD', ?_⟩
  intro T A₀ B p q U W hT hT' hB hp hq _ _ i K Pairs F X Z R
  have hK : SchauderKernelChoice S T B p K := Or.inl ⟨q, hq, rfl⟩
  refine productAssembly S hB.2.1 hT hC hD' (productAssembly_loss_ne_zero S hC₀ ϰ T B) F
    (fun k v => min (d k) (max (d v.1.1) (d v.1.2)) * d k ^ (γ + ν - η) *
      d v.1.1 ^ (-α) * d v.1.2 ^ (-β)) (b := b) ?_ ?_ ?_ (le_refl R)
  · intro k hk
    exact (hSum _ (productAssembly_one_le_floor hT hT') _ hk).trans
      (productAssembly_floor hT hT' ha hab hD)
  · intro hΛ hX hZ k hk v
    have hUle := (solNorm_le_iff (act := yAct S) (B := B) (T := T) α 0 U).1 le_rfl _ v.2.1
    have hWle := (solNorm_le_iff (act := yAct S) (B := B) (T := T) β η W).1 le_rfl _ v.2.2.1
    have h := hPair hT hT' hB hp hK hk v.2.1 v.2.2.1 hΛ
      (hUle.trans_lt hX) (hWle.trans_lt hZ) i
    exact h.trans (by gcongr)
  · intro hz v t ht
    exact productAssembly_covD_bilinear_zero S Q (B t) i (hz.imp
      (fun h => (productAssembly_sol_zero S h v.2.1 ht).1)
      (fun h => (productAssembly_sol_zero S h v.2.2.1 ht).1))

/-- Candidate for `local:lem-high-low` (L9131–9143). -/
theorem high_low_estimate (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      let θ := thetaOf ϰ
      ∀ α β γ η ν c ε : ℝ, -1 - η < α → α < 0 → 0 < β → β < 1 →
      -1 < η → η ≤ ν → ν ≤ 0 → (1 - θ) * (1 - α - β) < θ * (1 + α) →
      γ + ν - η < α - (1 - θ) / θ * (1 - α - β) - 2 / rOf ϰ → 0 < c → 0 < ε →
      ∀ (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y), IsYEquivariant S Q →
      ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {U W : ℕ → ℝ → Torus2 → Y},
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        IsCovHeatKernelCurv S S.bracket T B q →
        (∀ j : ℕ, lowDyadicScale T ≤ d j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / (d j) ^ 2 → U j t = 0) →
        (∀ j : ℕ, lowDyadicScale T ≤ d j → ∀ t ∈ Icc (0 : ℝ) T,
          t < c / (d j) ^ 2 → W j t = 0) →
        ∀ i : Fin 2,
          let K := yKernel q p
          let Pairs := {v : ℕ × ℕ //
            lowDyadicScale T ≤ d v.1 ∧ lowDyadicScale T ≤ d v.2 ∧ d v.2 ≤ (d v.1) ^ (1 - θ)}
          let F := fun (v : Pairs) t x =>
            Q (U v.1.1 t x) (covD (yAct S) (B t) i (W v.1.2 t) x)
          let X := modSolNorm (yAct S) B ϰ T α U
          let Z := solNorm (yAct S) B T β η W
          let R := ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
            ENNReal.ofReal (T ^ ((-γ - ν + η + α) / 2 -
              (1 - θ) / (2 * θ) * (1 - α - β))) * ENNReal.ofReal (T ^ (-(1 / rOf ϰ) - ε)) * X * Z
          solNorm (yAct S) B T (γ + 2) ν
              (fun k t x => ∑' v : Pairs, dyadicDuhamel K χ (d k) (F v) t x) ≤ R ∧
          (R ≠ ⊤ → ∀ k : ℕ, lowDyadicScale T ≤ d k →
            (∀ v : Pairs, nlBlockNorm (yAct S) B K χ T γ ν (d k) (F v) ≠ ⊤) ∧
            (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
              Summable fun v : Pairs => ‖dyadicDuhamel K χ (d k) (F v) t x‖)) := by
  filter_upwards [nlBlockNorm_bilinear_covD_right_le_of_modSolBlockNorm S,
    eventually_ge_atTop (0 : ℝ)] with C₀ hPair hC₀
  filter_upwards [hPair, productAssembly_theta] with ϰ hPair hθ
  intro θ α β γ η ν c ε hαη hα _ hβ' hη hην hν hCond hγ hc hε Q hQ χ hχ
  let a₀ := γ + ν - η - α + 2 / rOf ϰ + (1 - θ) / θ * (1 - α - β)
  have ha₀ : a₀ < 0 := by dsimp [a₀]; linarith only [hγ]
  have hθ' : 0 < 1 - θ := sub_pos.mpr hθ.2
  let cap := min ε (min ((1 - θ) / θ) (-a₀ / 2))
  have hcap : 0 < cap := lt_min hε (lt_min (div_pos hθ' hθ.1) (by linarith))
  have hSmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 cap := Ioo_mem_nhdsGT hcap
  obtain ⟨δ, hδ, D, hD, hSum⟩ := (hSmall.and
    (eventually_sum_dyadic_high_low_le_tsum hθ.1 hθ.2 hα hβ' hCond hγ)).exists
  have hSlack := hδ.2
  simp only [cap, lt_min_iff] at hSlack
  obtain ⟨hδε, hδθ, hδa⟩ := hSlack
  let δ' := θ * δ / (1 - θ)
  have hδ' : 0 < δ' := div_pos (mul_pos hθ.1 hδ.1) hθ'
  have hδ'₁ : δ' ≤ 1 := by
    apply (div_le_iff₀ hθ').2
    rw [one_mul, mul_comm θ δ]
    exact ((lt_div_iff₀ hθ.1).mp hδθ).le
  have hα₁ : -1 ≤ α := by linarith only [hαη, hην, hν]
  obtain ⟨C, hC, hPair⟩ :=
    hPair α β γ η ν c δ' hα₁ hα hη hην hν hc hδ' hδ'₁ Q hQ χ hχ
  let a := a₀ + 2 * δ
  let b₁ := (-γ - ν + η + α) / 2 - (1 - θ) / (2 * θ) * (1 - α - β)
  let b₂ := -(1 / rOf ϰ) - ε
  have ha : a ≤ 0 := by dsimp [a]; linarith only [hδa]
  have hab : b₁ + b₂ ≤ -a / 2 := by
    rw [show b₁ + b₂ = -a / 2 + (δ - ε) by
      dsimp [b₁, b₂, a, a₀]
      rw [mul_comm (2 : ℝ) θ, ← div_div]
      ring]
    linarith only [hδε]
  let D' := D * (128 : ℝ) ^ (-a / 2)
  have hD' : 0 < D' := by dsimp [D']; positivity
  refine ⟨C * D', mul_pos hC hD', ?_⟩
  intro T A₀ B p q U W hT hT' hB hp hq _ hW i K Pairs F X Z R
  have hK : SchauderKernelChoice S T B p K := Or.inl ⟨q, hq, rfl⟩
  refine productAssembly S (K := K) (χ := χ) (γ := γ) (ν := ν) (X := X) (Z := Z) (R := R)
    hB.2.1 hT hC hD' (productAssembly_loss_ne_zero S hC₀ ϰ T B) F
    (fun k v => min (d k ^ (γ + ν - η + 1 + 2 / rOf ϰ) * d v.1.1 ^ (-1 - α) *
      d v.1.2 ^ (2 - β + δ')) (d k ^ (γ + ν - η - α + 2 / rOf ϰ) *
      d v.1.2 ^ (1 - α - β + δ'))) (b := b₁ + b₂) ?_ ?_ ?_ ?_
  · intro k hk
    exact (hSum _ (productAssembly_one_le_floor hT hT') _ hk).trans
      (productAssembly_floor hT hT' ha hab hD)
  · intro hΛ hX hZ k hk v
    have hUle := (modSolNorm_le_iff (act := yAct S) (B := B) (T := T) ϰ α U).1 le_rfl _ v.2.1
    have hWle := (solNorm_le_iff (act := yAct S) (B := B) (T := T) β η W).1 le_rfl _ v.2.2.1
    have h := hPair hT hT' hB hp hK hk v.2.1 v.2.2.1 (hW _ v.2.2.1) hΛ
      (hUle.trans_lt hX) (hWle.trans_lt hZ) i
    exact h.trans (by gcongr)
  · intro hz v t ht
    exact productAssembly_bilinear_zero Q (hz.imp
      (fun h => (productAssembly_mod_zero S h v.2.1 ht).1)
      (fun h => (productAssembly_sol_zero S h v.2.2.1 ht).2 i))
  · rw [Real.rpow_add hT, ENNReal.ofReal_mul (Real.rpow_nonneg hT.le b₁), ← mul_assoc]

end YangMillsGlobal.Proofs
