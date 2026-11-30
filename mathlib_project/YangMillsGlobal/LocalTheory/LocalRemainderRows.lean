/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.LocalTheory.LocalContraction
public import YangMillsGlobal.LocalTheory.LocalDataDifference
public import YangMillsGlobal.LocalTheory.LocalSelfMap

import Mathlib.Tactic.Positivity
import YangMillsGlobal.Frozen.Section7.SolDifferentRegularitiesWeights
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.LocalMapRows
import YangMillsGlobal.LocalTheory.NonlinearRemainders
import YangMillsGlobal.LocalTheory.NonlinearRemainderTerms
import YangMillsGlobal.LocalTheory.ProductEstimateInputs
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# Remainder rows of the local map

The blockwise Duhamel estimates for the quadratic remainder forcings (G7),
`Yang-Mills_Global.tex` L8152, L8184, L9830–9895 and L10610–10643.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Blocks" => ℕ → ℝ → Torus2 → Y
local notation "Kernel" => ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem remainderRows_detEarly {T : ℝ}
    {Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤} {hd : ℕ → ℝ → Torus2 → V}
    (hSd : VanishesEarly T (1 / 16) Sd) (hhd : VanishesEarly T (1 / 16) hd) :
    VanishesEarly T (1 / 16) (localDetY Sd hd) := by
  intro j hj t ht he
  funext x
  simp [localDetY, hSd j hj t ht he, hhd j hj t ht he]

private theorem remainderRows_remEarly (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (χ ρ : ℝ → ℝ) (m : ℕ)
    (K : Kernel) (input : EnhancedAnsatz 𝔤 V) (u : LocalUnknowns 𝔤 V)
    (hQuad : VanishesEarly T (1 / 16) input.quadraticConn)
    (hCurrent : VanishesEarly T (1 / 16) input.quadraticHiggsCurrent)
    (hMixed : VanishesEarly T (1 / 16) input.quadraticMixed)
    (hWhite : IsLocalBlockSupported T (1 / 16) u.xWhite)
    (hBlack : IsLocalBlockSupported T (1 / 16) u.xBlack)
    (hHiggs : IsLocalBlockSupported T (1 / 16) u.xHiggs)
    (hYConn : IsLocalBlockSupported T (1 / 16) u.yConn)
    (hYHiggs : IsLocalBlockSupported T (1 / 16) u.yHiggs) :
    VanishesEarly T (1 / 16) (localRemY (makeEnhancedData S B ϰ T K χ ρ m input) u) := by
  intro j hj t ht he
  have hout : ¬ lowDyadicScale T ≤ (2 : ℝ) ^ j ∨
      t ≤ (1 / 16 : ℝ) / ((2 : ℝ) ^ j) ^ 2 ∨ T < t := Or.inr (Or.inl he.le)
  funext x
  simp [localRemY, makeEnhancedData, hQuad j hj t ht he, hCurrent j hj t ht he,
    hMixed j hj t ht he, hWhite j t hout, hBlack j t hout, hHiggs j t hout,
    hYConn j t hout, hYHiggs j t hout]

private theorem remainderRows_pairNorm_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η : ℝ)
    (v : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (w : ℕ → ℝ → Torus2 → V) :
    solNorm (yAct S) B T α η (localDetY v w) ≤
      solNorm (oneFormAct S.bracket) B T α η v + solNorm (higgsAct S) B T α η w := by
  refine (solNorm_le_iff _ _ _).2 fun j hj => ?_
  refine (solBlockNorm_add_le α η ((2 : ℝ) ^ j)
    (fun t x => yInl (v j t x)) (fun t x => yInr (w j t x))).trans ?_
  rw [solBlockNorm_yInl, solBlockNorm_yInr]
  exact add_le_add ((solNorm_le_iff α η v).1 le_rfl j hj)
    ((solNorm_le_iff α η w).1 le_rfl j hj)

private theorem remainderRows_detNorm_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ α η : ℝ)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (hpair : (α, η) = (1 - reg1Of ϰ, -1 + reg1Of ϰ - kappaOf ϰ) ∨
      (α, η) = (reg1Of ϰ + kappaOf ϰ, -reg1Of ϰ - 2 * kappaOf ϰ)) :
    solNorm (yAct S) B T α η (localDetY Sd hd) ≤ detBlockSize S B T ϰ Sd hd := by
  refine (remainderRows_pairNorm_le S B T α η Sd hd).trans ?_
  unfold detBlockSize
  apply List.le_sum_of_mem
  apply List.mem_map.mpr
  refine ⟨(α, η), ?_, rfl⟩
  rcases hpair with hpair | hpair <;> rw [hpair] <;> simp

private theorem remainderRows_gain_le {T ϰ : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1) :
    ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) ≤
      ENNReal.ofReal (T ^ (1 / 2 - lambda1Of ϰ)) := by
  have hlam : 0 ≤ lambda1Of ϰ := sq_nonneg ϰ
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith))

private def remainderRowsGuard {ι : Type*} (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (K : Kernel) (χ : ℝ → ℝ)
    (F : ι → ℝ → Torus2 → Y) : Prop :=
  ∀ k : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ k →
    (∀ v, nlBlockNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
      ((2 : ℝ) ^ k) (F v) ≠ ⊤) ∧
    (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      Summable fun v => ‖dyadicDuhamel K χ ((2 : ℝ) ^ k) (F v) t x‖)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem remainderRows_pair_congr {ι : Type*} (K : Kernel) (χ : ℝ → ℝ) {T : ℝ}
    {F G : ι → ℝ → Torus2 → Y} (h : ∀ v t, t ∈ Ioc (0 : ℝ) T → F v t = G v t)
    (k : ℕ) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) :
    pairDuhamel K χ F k t = pairDuhamel K χ G k t := by
  funext x
  apply tsum_congr
  intro v
  exact dyadicDuhamel_congr_Ioo K χ ((2 : ℝ) ^ k)
    (fun s hs => h v s ⟨hs.1, hs.2.le.trans ht.2⟩) x

private theorem remainderRows_split_le {ι A : Type*} [Fintype A] (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (K : Kernel) (χ : ℝ → ℝ)
    {G : ι → ℝ → Torus2 → Y} (F : A → ι → ℝ → Torus2 → Y)
    (hEq : ∀ v t, t ∈ Ioc (0 : ℝ) T → G v t = (∑ i, F i v) t)
    (hGuard : ∀ i, remainderRowsGuard S B T ϰ K χ (F i)) :
    solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (pairDuhamel K χ G) ≤
      ∑ i, solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (pairDuhamel K χ (F i)) := by
  have hCongr := remainderRows_pair_congr K χ hEq
  refine (solNorm_le_iff _ _ _).2 fun k hk => ?_
  rw [solBlockNorm_congr_Ioc _ _ _ (hCongr k)]
  exact (solNorm_le_iff _ _ _).1
    (solNorm_pairDuhamel_finset_sum_le S B K χ Finset.univ F _ _ _ _
      (fun k hk i _ => (hGuard i k hk).1) (fun k hk i _ => (hGuard i k hk).2)) k hk

local notation "remainderMap[" S "," i "]" =>
  (specificWhite S i + specificBlack S i + specificPhi S i)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private noncomputable def remainderRows_term (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T : ℝ} (U V' : Blocks) (i : Fin 2)
    (v : AdmissiblePairs T) (t : ℝ) (x : Torus2) : Y :=
  remainderMap[S, i] (U v.1.1 t x) (covD (yAct S) (B t) i (V' v.1.2 t) x)

/-- Internal. The joint remainder-pair row satisfies the self-map bound. -/
theorem localMapRemainderRowBound_holds (S : YMHSetting n 𝔤 V) :
    localMapRemainderRowBound S := by
  classical
  filter_upwards [nlRemainders_bilinear_le S] with C₀ hP
  filter_upwards [hP] with ϰ hP
  intro χ hχ
  choose C hC hEst using fun i =>
    hP remainderMap[S, i] (nonresonantPairMap_equivariant S i) χ hχ (1 / 16) (by norm_num)
  have hCsum := add_pos (hC 0) (hC 1)
  have hCpos := mul_pos (by norm_num : (0 : ℝ) < 2) hCsum
  refine ⟨1 / 128, by norm_num, le_rfl, 2 * (C 0 + C 1), hCpos, ?_⟩
  intro T A₀ B q p' p ρ m input Sd hd u _ hT hTmax hFlow hLoss hq _ hp
    _ _ hQuad hCurrent hMixed hSd hhd hWhite hBlack hHiggs hYConn hYHiggs D K W Wd a r h R
  let Wr := localRemY D u
  let Z := solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) Wr
  let Z₁ := solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ) Wd
  let Z₂ := solNorm (yAct S) B T (reg1Of ϰ + kappaOf ϰ) (-reg1Of ϰ - 2 * kappaOf ϰ) Wd
  let τ := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  let F (i : Fin 2) (v : AdmissiblePairs T) :=
    remainderRows_term S B W W i v - remainderRows_term S B Wd Wd i v
  let G (v : AdmissiblePairs T) := remainderPairForcing S B W Wd v.1.1 v.1.2
  let size := a * R * (h + r * R)
  have hSize : τ * Z * (Z₁ + Z₂ + r * Z) ≤ 2 * size := by
    have h₁ : Z₁ ≤ h := remainderRows_detNorm_le S B T ϰ _ _ Sd hd (Or.inl rfl)
    have h₂ : Z₂ ≤ h := remainderRows_detNorm_le S B T ϰ _ _ Sd hd (Or.inr rfl)
    have hZ : Z ≤ R := remainderRows_pairNorm_le S B T _ _ _ _
    calc
      _ ≤ a * R * (h + h + r * R) := mul_le_mul'
        (mul_le_mul' (remainderRows_gain_le hT (hTmax.trans (by norm_num))) hZ)
        (add_le_add (add_le_add h₁ h₂) (mul_le_mul_right hZ r))
      _ ≤ a * R * ((h + r * R) + (h + r * R)) := by
        apply mul_le_mul_right _ (a * R)
        rw [show h + r * R + (h + r * R) = h + h + r * R + r * R by ac_rfl]
        exact le_self_add
      _ = _ := by dsimp only [size]; ring
  change _ ≤ ENNReal.ofReal (2 * (C 0 + C 1)) * size
  by_cases htop : size = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hCpos)]
    exact le_top
  have hWd := remainderRows_detEarly hSd hhd
  have hWr := remainderRows_remEarly S B T ϰ χ ρ m (yKernel p' p) input u
    hQuad hCurrent hMixed hWhite hBlack hHiggs hYConn hYHiggs
  have hEst' (i : Fin 2) := hEst i hT hTmax hFlow hLoss hp hq hWd hWr i
  have hRow (i : Fin 2) : ENNReal.ofReal (C i) * τ * Z * (Z₁ + Z₂ + r * Z) ≤
      ENNReal.ofReal (C i) * (2 * size) := by
    simpa only [mul_assoc] using mul_le_mul_right hSize (ENNReal.ofReal (C i))
  have hGuard (i : Fin 2) : remainderRowsGuard S B T ϰ K χ (F i) := by
    apply (hEst' i).2
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by norm_num) htop)) (hRow i)
  refine (remainderRows_split_le S B T ϰ K χ (G := G) F (fun v t ht => ?_) hGuard).trans ?_
  · funext x
    simpa only [F, G, Finset.sum_apply, Pi.sub_apply, remainderRows_term] using
      remainderPairForcing_eq_sum S B W Wd v.1.1 v.1.2 t ht x
  calc
    _ ≤ ∑ i, ENNReal.ofReal (C i) * (2 * size) :=
      Finset.sum_le_sum fun i _ => (hEst' i).1.trans (hRow i)
    _ = _ := by
      rw [Fin.sum_univ_two, ← add_mul, ← ENNReal.ofReal_add (hC 0).le (hC 1).le,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      ring

omit [FiniteDimensional ℝ 𝔤] in
private theorem remainderRows_solNorm_sub_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ} (α η : ℝ) (f g : ℕ → ℝ → Torus2 → E) :
    solNorm act B T α η (f - g) ≤ solNorm act B T α η f + solNorm act B T α η g := by
  refine (solNorm_le_iff α η (f - g)).2 fun j hj => ?_
  exact (solBlockNorm_sub_le α η ((2 : ℝ) ^ j) (f j) (g j)).trans
    (add_le_add ((solNorm_le_iff α η f).1 le_rfl j hj) ((solNorm_le_iff α η g).1 le_rfl j hj))

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem remainderRows_early_add_sub {T : ℝ} {F G : Blocks}
    (hF : VanishesEarly T (1 / 16) F) (hG : VanishesEarly T (1 / 16) G) :
    VanishesEarly T (1 / 16) (F + G) ∧ VanishesEarly T (1 / 16) (F - G) := by
  constructor <;> intro j hj t ht he <;>
    simp [hF j hj t ht he, hG j hj t ht he]

private theorem remainderRows_weight_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T α η η' : ℝ}
    (hT : 0 < T) (hη : η ≤ η') (f : Blocks) :
    solNorm (yAct S) B T α η f ≤
      ENNReal.ofReal (T ^ ((η' - η) / 2)) * solNorm (yAct S) B T α η' f := by
  let L := ENNReal.ofReal (T ^ ((η' - η) / 2))
  have hL : L ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hT _)
  refine (solNorm_le_iff α η f).2 fun j hj => ?_
  refine le_trans ?_ (mul_le_mul_right ((solNorm_le_iff α η' f).1 le_rfl j hj) L)
  by_cases hf : IsParabolicC10On (yAct S) B T (f j)
  · simp only [solBlockNorm, ite_eq_left hf, ENNReal.mul_iSup]
    refine iSup_mono fun m => ?_
    rw [mul_left_comm]
    apply mul_le_mul_right _ _
    rw [weightedSpaceTimeSup, weightedSpaceTimeSup, ← List.sum_map_mul_left]
    refine List.sum_le_sum fun w _ => ?_
    simp only [weightedWordSup, ENNReal.mul_iSup, ← mul_assoc]
    refine iSup_mono fun t => iSup_mono fun ht => iSup_mono fun x => ?_
    apply mul_le_mul_left _ _
    dsimp only [L]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)]
    apply ENNReal.ofReal_le_ofReal
    rw [show -η / 2 = (η' - η) / 2 + -η' / 2 by ring, Real.rpow_add ht.1]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ht.1.le ht.2 (by linarith)) (Real.rpow_nonneg ht.1.le _)
  · simp only [solBlockNorm, ite_eq_right hf, ENNReal.mul_top hL, le_refl]

private theorem remainderRows_parameters {ϰ : ℝ} (hϰ : ϰ ∈ Ioo (0 : ℝ) (1 / 4)) :
    reg1Of ϰ + 2 * kappaOf ϰ ≤ lambdaOf ϰ ∧
      lambdaOf ϰ ≤ 1 - reg1Of ϰ + kappaOf ϰ ∧
      reg1Of ϰ + lambdaOf ϰ - kappaOf ϰ ≤ lambda1Of ϰ ∧
      2 * kappaOf ϰ ≤ reg1Of ϰ := by
  have hquarter : ϰ ≤ 1 / 4 := hϰ.2.le
  have hone : ϰ ≤ 1 := hquarter.trans (by norm_num)
  have hp {k : ℕ} (hk : 2 ≤ k) : ϰ ^ k ≤ 1 / 16 :=
    (pow_le_pow_of_le_one hϰ.1.le hone hk).trans
      ((pow_le_pow_left₀ hϰ.1.le hquarter 2).trans_eq (by norm_num))
  have hsmall (k : ℕ) (hk : 2 ≤ k) (l : ℕ) : ϰ ^ (l + k) ≤ ϰ ^ l / 16 := by
    rw [pow_add, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hp hk) (pow_nonneg hϰ.1.le _)
  have hreg : ϰ ^ (32 : ℕ) ≤ ϰ ^ (4 : ℕ) / 16 := hsmall 28 (by decide) 4
  have hκ : ϰ ^ (64 : ℕ) ≤ ϰ ^ (32 : ℕ) / 16 := hsmall 32 (by decide) 32
  have hlam : ϰ ^ (4 : ℕ) ≤ ϰ ^ (2 : ℕ) / 16 := hsmall 2 (by decide) 2
  simp only [reg1Of, lambdaOf, kappaOf, lambda1Of]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    linarith only [hreg, hκ, hlam, hp (k := 4) (by decide),
      pow_nonneg hϰ.1.le 32, pow_nonneg hϰ.1.le 64]

private theorem remainderRows_difference_zero (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (K : Kernel) (χ : ℝ → ℝ)
    (Wd Wr Wr' : Blocks)
    (hz : solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) (Wr - Wr') = 0) :
    let G (w : Blocks) (v : AdmissiblePairs T) :=
      remainderPairForcing S B (Wd + w) Wd v.1.1 v.1.2
    solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
      (pairDuhamel K χ (G Wr) - pairDuhamel K χ (G Wr')) = 0 := by
  intro G
  have hSlice (j : ℕ) (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) (t : ℝ) (ht : t ∈ Ioc 0 T) :
      Wr j t = Wr' j t := by
    have hBlock := (solNorm_le_iff _ _ (Wr - Wr')).1 hz.le j hj
    exact sub_eq_zero.mp ((eq_zero_on_Ioc_of_solBlockNorm_eq_zero S B (by positivity) _
      (le_antisymm hBlock bot_le) t ht).1)
  have hEq (v : AdmissiblePairs T) (t : ℝ) (ht : t ∈ Ioc 0 T) : G Wr v t = G Wr' v t := by
    funext x
    simp only [G, remainderPairForcing, remainderPairProduct, Pi.add_apply,
      hSlice v.1.1 v.2.1 t ht, hSlice v.1.2 v.2.2 t ht]
  refine le_antisymm ((solNorm_le_iff _ _ _).2 fun k _ => ?_) bot_le
  rw [solBlockNorm_congr_Ioc _ _ _ (ψ := 0) (fun t ht => ?_), solBlockNorm_zero]
  exact sub_eq_zero.mpr (remainderRows_pair_congr K χ hEq k t ht)

private theorem remainderRows_split_difference_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (K : Kernel) (χ : ℝ → ℝ)
    {ι : Type*} {G G' : ι → ℝ → Torus2 → Y} (F F' : Fin 2 → ι → ℝ → Torus2 → Y)
    (H : Fin 2 → Fin 2 → ι → ℝ → Torus2 → Y)
    (hG : ∀ v t, t ∈ Ioc (0 : ℝ) T → G v t = (∑ i, F i v) t)
    (hG' : ∀ v t, t ∈ Ioc (0 : ℝ) T → G' v t = (∑ i, F' i v) t)
    (hSub : ∀ i v t, t ∈ Ioc (0 : ℝ) T → (F i v - F' i v) t = (∑ j, H i j v) t)
    (hF : ∀ i, remainderRowsGuard S B T ϰ K χ (F i))
    (hF' : ∀ i, remainderRowsGuard S B T ϰ K χ (F' i))
    (hH : ∀ i j, remainderRowsGuard S B T ϰ K χ (H i j)) :
    let Z := solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
    Z (pairDuhamel K χ G - pairDuhamel K χ G') ≤ ∑ i, ∑ j, Z (pairDuhamel K χ (H i j)) := by
  intro Z
  let α := 1 + reg2Of ϰ
  let η := -lambdaOf ϰ
  let γ := -1 + reg2Of ϰ
  refine (solNorm_le_iff α η _).2 fun k hk => ?_
  have split (P : ι → ℝ → Torus2 → Y) (A : Fin 2 → ι → ℝ → Torus2 → Y)
      (hEq : ∀ v t, t ∈ Ioc 0 T → P v t = (∑ i, A i v) t)
      (hA : ∀ i, remainderRowsGuard S B T ϰ K χ (A i))
      (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      pairDuhamel K χ P k t x = ∑ i, pairDuhamel K χ (A i) k t x :=
    (congrFun (remainderRows_pair_congr K χ hEq k t ht) x).trans
      (pairDuhamel_finset_sum S B K χ Finset.univ A γ η k
        (fun i _ => (hA i k hk).1) (fun i _ => (hA i k hk).2) t ht x)
  have hEq (t : ℝ) (ht : t ∈ Ioc 0 T) :
      (pairDuhamel K χ G - pairDuhamel K χ G') k t =
        (∑ i, ∑ j, pairDuhamel K χ (H i j) k) t := by
    funext x
    simp only [Pi.sub_apply, Finset.sum_apply]
    rw [split G F hG hF t ht x, split G' F' hG' hF' t ht x, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨hf, hsf⟩ := hF i k hk
    obtain ⟨hf', hsf'⟩ := hF' i k hk
    refine Eq.trans ?_ (split (fun v => F i v - F' i v) (H i) (hSub i) (hH i) t ht x)
    unfold pairDuhamel
    rw [← ((hsf t ht x).of_norm).tsum_sub (hsf' t ht x).of_norm]
    refine tsum_congr fun v => ?_
    simp only [dyadicDuhamel, Pi.sub_apply, map_sub]
    exact (integral_sub (integrableOn_of_nlBlockNorm_ne_top (hf v) t ht x)
      (integrableOn_of_nlBlockNorm_ne_top (hf' v) t ht x)).symm
  rw [solBlockNorm_congr_Ioc α η _ hEq]
  refine (solBlockNorm_sum_le α η _ Finset.univ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (solBlockNorm_sum_le α η _ Finset.univ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact (solNorm_le_iff _ _ _).1 (le_rfl : Z (pairDuhamel K χ (H i j)) ≤ _) k hk

private theorem remainderRows_covD_sub (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    {f g : Torus2 → Y} (hf : Differentiable ℝ (f ∘ torusProj))
    (hg : Differentiable ℝ (g ∘ torusProj)) (i : Fin 2) (x : Torus2) :
    covD (yAct S) A i (f - g) x = covD (yAct S) A i f x - covD (yAct S) A i g x := by
  have hfg : Differentiable ℝ ((f - g) ∘ torusProj) := hf.sub hg
  have h := covD_add_of_differentiable (yAct S) A hfg hg i x
  change covD (yAct S) A i ((f - g) + g) x = _ at h
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private theorem remainderRows_difference_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {Wd Wr Wr' : Blocks} {h : ℝ≥0∞},
          0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q → IsCovHeatKernel (higgsAct S) T B p →
          VanishesEarly T (1 / 16) Wd → VanishesEarly T (1 / 16) Wr →
          VanishesEarly T (1 / 16) Wr' → h ≠ ⊤ →
          solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ) Wd ≤ h →
          solNorm (yAct S) B T (reg1Of ϰ + kappaOf ϰ) (-reg1Of ϰ - 2 * kappaOf ϰ) Wd ≤ h →
          let Z := solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ)
          Z Wr ≠ ⊤ → Z Wr' ≠ ⊤ →
          let G (w : Blocks) (v : AdmissiblePairs T) :=
            remainderPairForcing S B (Wd + w) Wd v.1.1 v.1.2
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
              (pairDuhamel (yKernel q p) χ (G Wr) - pairDuhamel (yKernel q p) χ (G Wr')) ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ (1 / 2 - lambda1Of ϰ)) *
              (h + ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * (Z Wr + Z Wr')) * Z (Wr - Wr') := by
  classical
  filter_upwards [nlRemainders_bilinear_le S, nlRemainderTerms_bilinear_le S] with C₀ hB hA
  filter_upwards [hB, hA, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ϰ hB hA hϰ
  obtain ⟨hη₂, hη₁, hGain, _⟩ := remainderRows_parameters hϰ
  let β := 1 - reg1Of ϰ
  let ν := -lambdaOf ϰ
  let η₁ := -1 + reg1Of ϰ - kappaOf ϰ
  let η₂ := -reg1Of ϰ - 2 * kappaOf ϰ
  let α₂ := reg1Of ϰ + kappaOf ϰ
  let e := (1 - reg1Of ϰ + kappaOf ϰ - lambdaOf ϰ) / 2
  have hν : ν ≤ 0 := neg_nonpos.mpr (pow_nonneg hϰ.1.le _)
  have hν₂ : ν ≤ η₂ := by dsimp only [ν, η₂]; linarith
  have hν₁ : η₁ ≤ ν := by dsimp only [ν, η₁]; linarith
  have hη₂nonpos : η₂ ≤ 0 := by
    dsimp only [η₂]
    exact sub_nonpos.mpr (le_trans (neg_nonpos.mpr (pow_nonneg hϰ.1.le _))
      (mul_nonneg (by norm_num) (pow_nonneg hϰ.1.le _)))
  have hscale : α₂ + η₂ ≤ β + ν := by dsimp only [α₂, η₂, β, ν]; linarith
  have he₂ : (β + ν - (α₂ + η₂)) / 2 = e := by dsimp only [β, ν, α₂, η₂, e]; ring
  obtain ⟨M, hM⟩ := Section7Draft.sol_different_regularities_weights
    (𝔤 := 𝔤) (E := Y) (c := 1 / 16) hη₂nonpos hν hscale hν₂ (by norm_num)
  have he₁ : (ν - η₁) / 2 = e := by dsimp only [ν, η₁, e]; ring
  intro χ hχ
  choose C hC hTerms using fun i =>
    hA remainderMap[S, i] (nonresonantPairMap_equivariant S i) χ hχ (1 / 16) (by norm_num)
  choose D hD hRemainder using fun i =>
    hB remainderMap[S, i] (nonresonantPairMap_equivariant S i) χ hχ (1 / 16) (by norm_num)
  let M' := max 1 M
  have hM' : 0 < M' := zero_lt_one.trans_le (le_max_left _ _)
  let Csum := C 0 + C 1
  have hCsum : 0 < Csum := add_pos (hC 0) (hC 1)
  refine ⟨2 * Csum * (M' + 2), by positivity, ?_⟩
  intro T A₀ B q p Wd Wr Wr' h hT hTmax hFlow hLoss hq hp hd hr hr' hh hd₁ hd₂ Z hz hz' G
  let K := yKernel q p
  let W := Wd + Wr
  let W' := Wd + Wr'
  let Δ := Wr - Wr'
  let z := Z Wr + Z Wr'
  let Z₁ := solNorm (yAct S) B T β η₁
  let Z₂ := solNorm (yAct S) B T α₂ η₂
  let a := ENNReal.ofReal (T ^ (1 / 2 - lambda1Of ϰ))
  let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
  let τ := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  let δ := ENNReal.ofReal (T ^ e)
  have hT₁ : T ≤ 1 := hTmax.trans (by norm_num)
  have hτ : τ ≤ a := remainderRows_gain_le hT hT₁
  have hδ : τ * δ ≤ a * r := by
    dsimp only [τ, δ, a, r]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by
      dsimp only [e]; linarith))
  have hzfin : z ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hz, hz'⟩
  have hDelta : Z Δ ≤ z := remainderRows_solNorm_sub_le _ _ _ _
  have hDeltaFin : Z Δ ≠ ⊤ := ne_top_of_le_ne_top hzfin hDelta
  have hDEarly := (remainderRows_early_add_sub hr hr').2
  have hshift (f : Blocks) (hf : VanishesEarly T (1 / 16) f) :
      Z₁ f ≤ δ * Z f ∧ Z₂ f ≤ ENNReal.ofReal M' * δ * Z f := by
    refine ⟨?_, (solNorm_le_iff α₂ η₂ f).2 fun j hj => ?_⟩
    · simpa only [he₁] using remainderRows_weight_le S B hT hν₁ f
    · have hBlock := hM (yAct S) B T j (f j) hT hTmax hj
        (fun t ht he => hf j hj t (Ioc_subset_Icc_self ht) he)
      rw [he₂] at hBlock
      exact hBlock.trans (mul_le_mul' (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (le_max_right _ _)) δ) ((solNorm_le_iff β ν f).1 le_rfl j hj))
  have hBase (w : Blocks) (hw : VanishesEarly T (1 / 16) w) (hwz : Z w ≤ z) :
      τ * (Z₁ (Wd + w) + Z₂ (Wd + w) + r * Z Δ) ≤
        ENNReal.ofReal (M' + 2) * a * (h + r * z) := by
    obtain ⟨hw₁, hw₂⟩ := hshift w hw
    have h₁ : Z₁ (Wd + w) ≤ h + δ * z := (solNorm_add_le _ _ _ _).trans
      (add_le_add hd₁ (hw₁.trans (mul_le_mul_right hwz _)))
    have h₂ : Z₂ (Wd + w) ≤ h + ENNReal.ofReal M' * δ * z :=
      (solNorm_add_le _ _ _ _).trans (add_le_add hd₂ (hw₂.trans (mul_le_mul_right hwz _)))
    calc
      _ ≤ τ * ((h + δ * z) + (h + ENNReal.ofReal M' * δ * z) + r * z) :=
        mul_le_mul_right (add_le_add (add_le_add h₁ h₂) (mul_le_mul_right hDelta _)) _
      _ = τ * h + τ * h + (τ * δ) * z + ENNReal.ofReal M' * (τ * δ) * z + (τ * r) * z := by
        ring
      _ ≤ a * h + a * h + (a * r) * z + ENNReal.ofReal M' * (a * r) * z + (a * r) * z := by
        exact add_le_add (add_le_add (add_le_add (add_le_add
          (mul_le_mul_left hτ h) (mul_le_mul_left hτ h)) (mul_le_mul_left hδ z))
          (mul_le_mul_left (mul_le_mul_right hδ _) z))
          (mul_le_mul_left (mul_le_mul_left hτ r) z)
      _ ≤ _ := by
        rw [ENNReal.ofReal_add hM'.le (by norm_num), ENNReal.ofReal_ofNat]
        calc
          _ = 2 * a * h + (ENNReal.ofReal M' + 2) * a * (r * z) := by ring
          _ ≤ (ENNReal.ofReal M' + 2) * a * h + (ENNReal.ofReal M' + 2) * a * (r * z) :=
            add_le_add (mul_le_mul_left (mul_le_mul_left le_add_self a) h) le_rfl
          _ = _ := by ring
  let F (w : Blocks) (i : Fin 2) (v : AdmissiblePairs T) :=
    remainderRows_term S B (Wd + w) (Wd + w) i v - remainderRows_term S B Wd Wd i v
  have hGuards (w : Blocks) (hw : VanishesEarly T (1 / 16) w) (hwz : Z w ≠ ⊤) (i : Fin 2) :
      remainderRowsGuard S B T ϰ K χ (F w i) := by
    apply (hRemainder i hT hTmax hFlow hLoss hp hq hd hw i).2
    change ENNReal.ofReal (D i) * τ * Z w * (Z₁ Wd + Z₂ Wd + r * Z w) ≠ ⊤
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hwz) (ENNReal.add_ne_top.mpr
        ⟨ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top hh hd₁, ne_top_of_le_ne_top hh hd₂⟩,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hwz⟩)
  let Zout := solNorm (yAct S) B T (1 + reg2Of ϰ) ν
  let H (i j : Fin 2) (v : AdmissiblePairs T) : ℝ → Torus2 → Y :=
    if j = 0 then remainderRows_term S B Δ W i v else remainderRows_term S B W' Δ i v
  let bound (i : Fin 2) := ENNReal.ofReal (C i * (M' + 2)) * a * (h + r * z) * Z Δ
  have hTerms' (w : Blocks) (hw : VanishesEarly T (1 / 16) w) (hwz : Z w ≤ z) (i : Fin 2) :
      let L := remainderRows_term S B Δ (Wd + w) i (T := T)
      let R := remainderRows_term S B (Wd + w) Δ i (T := T)
      (Zout (pairDuhamel K χ L) ≤ bound i ∧ remainderRowsGuard S B T ϰ K χ L) ∧
      (Zout (pairDuhamel K χ R) ≤ bound i ∧ remainderRowsGuard S B T ϰ K χ R) := by
    intro L R
    have hE := hTerms i hT hTmax hFlow hLoss hp hq (remainderRows_early_add_sub hd hw).1 hDEarly i
    let rhs := ENNReal.ofReal (C i) * τ * Z Δ * (Z₁ (Wd + w) + Z₂ (Wd + w) + r * Z Δ)
    have hRhs : rhs ≤ bound i := by
      calc
        _ = (ENNReal.ofReal (C i) * Z Δ) * (τ * (Z₁ (Wd + w) + Z₂ (Wd + w) + r * Z Δ)) := by
          dsimp only [rhs]; ac_rfl
        _ ≤ (ENNReal.ofReal (C i) * Z Δ) * (ENNReal.ofReal (M' + 2) * a * (h + r * z)) :=
          mul_le_mul_right (hBase w hw hwz) _
        _ = _ := by dsimp only [bound]; rw [ENNReal.ofReal_mul (hC i).le]; ac_rfl
    have hBoundFin : bound i ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.add_ne_top.mpr ⟨hh, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hzfin⟩)) hDeltaFin
    have hguard k hk := hE.2 (ne_top_of_le_ne_top hBoundFin hRhs) k hk
    refine ⟨⟨?_, fun k hk => ⟨(hguard k hk).1, (hguard k hk).2.2.2.1⟩⟩,
      ⟨?_, fun k hk => ⟨(hguard k hk).2.1, (hguard k hk).2.2.2.2.1⟩⟩⟩
    · exact le_self_add.trans (le_self_add.trans (hE.1.trans hRhs))
    · exact le_add_self.trans (le_self_add.trans (hE.1.trans hRhs))
  have hH (i j : Fin 2) :
      Zout (pairDuhamel K χ (H i j)) ≤ bound i ∧ remainderRowsGuard S B T ϰ K χ (H i j) := by
    by_cases hj : j = 0
    · simpa only [H, ite_eq_left hj] using (hTerms' Wr hr le_self_add i).1
    · simpa only [H, ite_eq_right hj] using (hTerms' Wr' hr' le_add_self i).2
  have hG (w : Blocks) (v : AdmissiblePairs T) (t : ℝ) (ht : t ∈ Ioc 0 T) :
      G w v t = (∑ i, F w i v) t := by
    funext x
    simpa only [F, G, Finset.sum_apply, Pi.sub_apply, remainderRows_term] using
      remainderPairForcing_eq_sum S B (Wd + w) Wd v.1.1 v.1.2 t ht x
  have hSub (i : Fin 2) (v : AdmissiblePairs T) (t : ℝ) (ht : t ∈ Ioc 0 T) :
      (F Wr i v - F Wr' i v) t = (∑ j, H i j v) t := by
    have hDiff (f : Blocks) (α η : ℝ) (hf : solNorm (yAct S) B T α η f ≠ ⊤) :
        Differentiable ℝ (f v.1.2 t ∘ torusProj) :=
      (schauderSliceC1_of_solBlockNorm_lt_top S hFlow.2.1
        (((solNorm_le_iff α η f).1 le_rfl v.1.2 v.2.2).trans_lt hf.lt_top) t ht).differentiable
          one_ne_zero
    have hw : Differentiable ℝ (W v.1.2 t ∘ torusProj) :=
      (hDiff Wd β η₁ (ne_top_of_le_ne_top hh hd₁)).add (hDiff Wr β ν hz)
    have hw' : Differentiable ℝ (W' v.1.2 t ∘ torusProj) :=
      (hDiff Wd β η₁ (ne_top_of_le_ne_top hh hd₁)).add (hDiff Wr' β ν hz')
    have hs : W - W' = Δ := by dsimp only [W, W', Δ]; abel
    have hdsub (x : Torus2) :
        covD (yAct S) (B t) i (Δ v.1.2 t) x =
          covD (yAct S) (B t) i (W v.1.2 t) x - covD (yAct S) (B t) i (W' v.1.2 t) x := by
      rw [← hs]
      exact remainderRows_covD_sub S (B t) hw hw' i x
    funext x
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.sum_univ_two, Pi.add_apply, H, ite_eq_right h10]
    change (remainderRows_term S B W W i v t x - remainderRows_term S B Wd Wd i v t x) -
      (remainderRows_term S B W' W' i v t x - remainderRows_term S B Wd Wd i v t x) =
        remainderRows_term S B Δ W i v t x + remainderRows_term S B W' Δ i v t x
    have hval : Δ v.1.1 t x = W v.1.1 t x - W' v.1.1 t x := by rw [← hs]; rfl
    simp only [remainderRows_term, hval, hdsub x, map_sub, LinearMap.sub_apply]
    abel
  refine (remainderRows_split_difference_le S B T ϰ K χ (F Wr) (F Wr') H
    (hG Wr) (hG Wr') hSub (hGuards Wr hr hz) (hGuards Wr' hr' hz')
    (fun i j => (hH i j).2)).trans ?_
  calc
    _ ≤ ∑ i, ∑ j : Fin 2, bound i := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => (hH i j).1
    _ = _ := by
      simp only [Fin.sum_univ_two, bound]
      rw [ENNReal.ofReal_mul (hC 0).le, ENNReal.ofReal_mul (hC 1).le,
        ENNReal.ofReal_mul (mul_nonneg (by norm_num) hCsum.le),
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat]
      dsimp only [Csum]
      rw [ENNReal.ofReal_add (hC 0).le (hC 1).le]
      ring

omit [FiniteDimensional ℝ 𝔤] in
private theorem remainderRows_solNorm_mono {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T α α' η η' : ℝ}
    (hT : T ≤ 1) (ha : α ≤ α') (he : η ≤ η') (f : ℕ → ℝ → Torus2 → E) :
    solNorm act B T α η f ≤ solNorm act B T α' η' f := by
  refine (solNorm_le_iff α η f).2 fun j hj => ?_
  refine (solBlockNorm_mono_eta α _ _ he hT).trans ?_
  refine (solBlockNorm_mono_alpha η' _ _ ha (one_le_pow₀ (by norm_num))).trans ?_
  exact (solNorm_le_iff α' η' f).1 le_rfl j hj

private theorem remainderRows_unknownSub_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T ϰ : ℝ} (hT : T ≤ 1) (hϰ : 0 ≤ ϰ)
    (D : EnhancedData 𝔤 V) (u u' : LocalUnknowns 𝔤 V) :
    solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) (localRemY D u - localRemY D u') ≤
      5 * localUnknownsDist S B T ϰ u u' := by
  let dist := localUnknownsDist S B T ϰ u u'
  let β := 1 - reg1Of ϰ
  let η := -lambdaOf ϰ
  have hdist : localUnknownsDist S B T ϰ u u' ≤ dist := le_rfl
  simp only [localUnknownsDist, max_le_iff, and_assoc] at hdist
  obtain ⟨hw, hb, hx, hy, hh⟩ := hdist
  have hη : η ≤ 0 := neg_nonpos.mpr (pow_nonneg hϰ _)
  have hreg₁ : 0 ≤ reg1Of ϰ := pow_nonneg hϰ _
  have hreg₂ : 0 ≤ reg2Of ϰ := pow_nonneg hϰ _
  have hβ : β ≤ 1 + reg2Of ϰ := by dsimp only [β]; linarith
  have hw' := (remainderRows_solNorm_mono hT (le_refl β) hη _).trans hw
  have hb' := (remainderRows_solNorm_mono hT (le_refl β) hη _).trans hb
  have hx' := (remainderRows_solNorm_mono hT (le_refl β) hη _).trans hx
  have hy' := (remainderRows_solNorm_mono hT hβ (le_refl η) _).trans hy
  have hh' := (remainderRows_solNorm_mono hT hβ (le_refl η) _).trans hh
  have heq : localRemY D u - localRemY D u' =
      localDetY ((u.xWhite - u'.xWhite) + (u.xBlack - u'.xBlack) + (u.yConn - u'.yConn))
        ((u.xHiggs - u'.xHiggs) + (u.yHiggs - u'.yHiggs)) := by
    funext j t x
    simp only [localRemY, localDetY, Pi.add_apply, Pi.sub_apply, map_sub, map_add]
    abel
  rw [heq]
  refine (remainderRows_pairNorm_le S B T _ _ _ _).trans ?_
  refine le_trans ?_ (show (dist + dist + dist) + (dist + dist) ≤ 5 * dist by
    apply le_of_eq
    ring)
  exact add_le_add ((solNorm_add_le _ _ _ _).trans
    (add_le_add ((solNorm_add_le _ _ _ _).trans (add_le_add hw' hb')) hy'))
    ((solNorm_add_le _ _ _ _).trans (add_le_add hx' hh'))

/-- Internal. The joint remainder-pair row satisfies the contraction bound. -/
theorem localMapRemainderRowContraction_holds (S : YMHSetting n 𝔤 V) :
    localMapRemainderRowContraction S := by
  filter_upwards [remainderRows_difference_le S] with C₀ hDiff
  filter_upwards [hDiff, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ϰ hDiff hϰ
  intro χ hχ
  obtain ⟨C, hC, hEst⟩ := hDiff χ hχ
  have hC' : 0 < C * 5 := mul_pos hC (by norm_num)
  refine ⟨1 / 128, by norm_num, le_rfl, C * 5, hC', ?_⟩
  intro T A₀ B q p' p ρ m input Sd hd u u' R _ _ hT hTmax hFlow hLoss hq _ hp
    _ _ hQuad hCurrent hMixed hSd hhd hu hu' D K W Wd ξ h R₁ R₂ G7
  let Z := solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ)
  let Wr := localRemY D u
  let Wr' := localRemY D u'
  let dist := localUnknownsDist S B T ϰ u u'
  let factor := contractionFactor T ϰ ξ h R₁ R₂
  let a := ENNReal.ofReal (T ^ (1 / 2 - lambda1Of ϰ))
  let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
  have hΔ : Z (Wr - Wr') ≤ 5 * dist :=
    remainderRows_unknownSub_le S B (hTmax.trans (by norm_num)) hϰ.1.le D u u'
  by_cases hzero : dist = 0
  · have hz : Z (Wr - Wr') = 0 := by simpa only [hzero, mul_zero, le_zero_iff] using hΔ
    exact (remainderRows_difference_zero S B T ϰ K χ Wd Wr Wr' hz).le.trans bot_le
  change _ ≤ ENNReal.ofReal (C * 5) * factor * dist
  by_cases htop : factor = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hC'), ENNReal.top_mul hzero]
    exact le_top
  have hFactor : a * (h + r * (R₁ + R₂)) ≤ factor := by
    unfold factor contractionFactor
    exact le_add_right (le_add_right (le_add_right le_add_self))
  have hfinite := ne_top_of_le_ne_top htop hFactor
  have ha : a ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hT _)
  have hr : r ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hT _)
  have hfin : h + r * (R₁ + R₂) ≠ ⊤ := by
    intro htop'
    exact hfinite (htop' ▸ ENNReal.mul_top ha)
  obtain ⟨hh, hrs⟩ := ENNReal.add_ne_top.mp hfin
  have hs : R₁ + R₂ ≠ ⊤ := by
    intro htop'
    exact hrs (htop' ▸ ENNReal.mul_top hr)
  obtain ⟨hR₁, hR₂⟩ := ENNReal.add_ne_top.mp hs
  have hZ₁ : Z Wr ≤ R₁ := remainderRows_pairNorm_le S B T _ _ _ _
  have hZ₂ : Z Wr' ≤ R₂ := remainderRows_pairNorm_le S B T _ _ _ _
  have early (v : LocalUnknowns 𝔤 V) (hv : v ∈ localBall S B T ϰ R (1 / 16)) :
      VanishesEarly T (1 / 16) (localRemY D v) := by
    obtain ⟨_, hWhite, hBlack, hHiggs, hYConn, hYHiggs⟩ := hv
    exact remainderRows_remEarly S B T ϰ χ ρ m (yKernel p' p) input v
      hQuad hCurrent hMixed hWhite hBlack hHiggs hYConn hYHiggs
  refine (hEst hT hTmax hFlow hLoss hq hp (remainderRows_detEarly hSd hhd) (early u hu)
    (early u' hu') hh (remainderRows_detNorm_le S B T ϰ _ _ Sd hd (Or.inl rfl))
    (remainderRows_detNorm_le S B T ϰ _ _ Sd hd (Or.inr rfl))
    (ne_top_of_le_ne_top hR₁ hZ₁) (ne_top_of_le_ne_top hR₂ hZ₂)).trans ?_
  calc
    _ ≤ ENNReal.ofReal C * (a * (h + r * (R₁ + R₂))) * (5 * dist) := by
      rw [mul_assoc (ENNReal.ofReal C)]
      exact mul_le_mul' (mul_le_mul_right (mul_le_mul_right
        (add_le_add le_rfl (mul_le_mul_right (add_le_add hZ₁ hZ₂) r)) a) _) hΔ
    _ ≤ ENNReal.ofReal C * factor * (5 * dist) :=
      mul_le_mul_left (mul_le_mul_right hFactor _) _
    _ = _ := by rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_ofNat]; ac_rfl

private theorem remainderRows_quadratic_roots (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T : ℝ) (D : EnhancedData 𝔤 V) :
    let α := 1 - 2 * kappaOf ϰ
    let ξ := enhancedDataSize S B ϰ T D
    solNorm (oneFormAct S.bracket) B T α 0 D.ansatz.quadraticConn ^ (1 / 2 : ℝ) ≤ ξ ∧
    solNorm (oneFormAct S.bracket) B T α 0 D.ansatz.quadraticHiggsCurrent ^ (1 / 2 : ℝ) ≤ ξ ∧
    solNorm (higgsAct S) B T α 0 D.ansatz.quadraticMixed ^ (1 / 2 : ℝ) ≤ ξ := by
  dsimp only [enhancedDataSize]
  exact ⟨le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
      (le_self_add.trans (le_self_add.trans le_self_add))))),
    le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
      (le_self_add.trans le_self_add)))),
    le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))⟩

private theorem remainderRows_square_le {x a : ℝ≥0∞} (hx : x ^ (1 / 2 : ℝ) ≤ a) :
    x ≤ a ^ 2 := by
  have hs := ENNReal.rpow_le_rpow hx (by norm_num : (0 : ℝ) ≤ 2)
  rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.rpow_two] at hs

private theorem remainderRows_root_bound {x a b dist : ℝ≥0∞}
    (hx : x ≤ a ^ 2 + b ^ 2) (hd : x ^ (1 / 2 : ℝ) ≤ dist) : x ≤ (a + b) * dist := by
  have hs : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
    simp only [pow_two, add_mul, mul_add]
    exact add_le_add le_self_add le_add_self
  have hroot := ENNReal.rpow_le_rpow (hx.trans hs) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one] at hroot
  calc
    x = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by
      rw [← pow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    _ ≤ (a + b) * dist := mul_le_mul' hroot hd

private theorem remainderRows_dataSub_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {ϰ T : ℝ} (hT : T ≤ 1)
    (hϰ : ϰ ∈ Ioo (0 : ℝ) (1 / 4)) (D D' : EnhancedData 𝔤 V) (u : LocalUnknowns 𝔤 V) :
    solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) (localRemY D u - localRemY D' u) ≤
      3 * ((enhancedDataSize S B ϰ T D + enhancedDataSize S B ϰ T D') *
        enhancedDataDistance S B ϰ T D D') := by
  let a := enhancedDataSize S B ϰ T D
  let b := enhancedDataSize S B ϰ T D'
  let dist := enhancedDataDistance S B ϰ T D D'
  let α := 1 - 2 * kappaOf ϰ
  let β := 1 - reg1Of ϰ
  let η := -lambdaOf ϰ
  let A := oneFormAct S.bracket
  let H := higgsAct S
  have ha : β ≤ α := by dsimp only [β, α]; linarith [(remainderRows_parameters hϰ).2.2.2]
  have he : η ≤ 0 := neg_nonpos.mpr (pow_nonneg hϰ.1.le _)
  obtain ⟨hc, hh, hm⟩ := remainderRows_quadratic_roots S B ϰ T D
  obtain ⟨hc', hh', hm'⟩ := remainderRows_quadratic_roots S B ϰ T D'
  let DΔ : EnhancedData 𝔤 V :=
    { ansatz :=
        { linearConn := D.ansatz.linearConn - D'.ansatz.linearConn
          linearHiggs := D.ansatz.linearHiggs - D'.ansatz.linearHiggs
          quadraticConn := D.ansatz.quadraticConn - D'.ansatz.quadraticConn
          quadraticHiggsCurrent := D.ansatz.quadraticHiggsCurrent - D'.ansatz.quadraticHiggsCurrent
          quadraticMixed := D.ansatz.quadraticMixed - D'.ansatz.quadraticMixed }
      derivative :=
        { connBracket := D.derivative.connBracket - D'.derivative.connBracket
          higgsCurrentBracket :=
            D.derivative.higgsCurrentBracket - D'.derivative.higgsCurrentBracket
          mixedCurrent := D.derivative.mixedCurrent - D'.derivative.mixedCurrent
          connHiggs := D.derivative.connHiggs - D'.derivative.connHiggs
          higgsCurrentHiggs := D.derivative.higgsCurrentHiggs - D'.derivative.higgsCurrentHiggs
          divConnMixed := D.derivative.divConnMixed - D'.derivative.divConnMixed }
      paracontrolled := D.paracontrolled - D'.paracontrolled
      powerTwo := D.powerTwo - D'.powerTwo
      powerThree := D.powerThree - D'.powerThree }
  have hroots :
      solNorm A B T α 0 (D.ansatz.quadraticConn - D'.ansatz.quadraticConn) ^
        (1 / 2 : ℝ) ≤ dist ∧
      solNorm A B T α 0 (D.ansatz.quadraticHiggsCurrent - D'.ansatz.quadraticHiggsCurrent) ^
        (1 / 2 : ℝ) ≤ dist ∧
      solNorm H B T α 0 (D.ansatz.quadraticMixed - D'.ansatz.quadraticMixed) ^
        (1 / 2 : ℝ) ≤ dist := by
    exact remainderRows_quadratic_roots S B ϰ T DΔ
  obtain ⟨hcd, hhd, hmd⟩ := hroots
  have hConn := remainderRows_root_bound ((remainderRows_solNorm_sub_le α 0 _ _).trans
    (add_le_add (remainderRows_square_le hc) (remainderRows_square_le hc'))) hcd
  have hCurrent := remainderRows_root_bound ((remainderRows_solNorm_sub_le α 0 _ _).trans
    (add_le_add (remainderRows_square_le hh) (remainderRows_square_le hh'))) hhd
  have hMixed := remainderRows_root_bound ((remainderRows_solNorm_sub_le α 0 _ _).trans
    (add_le_add (remainderRows_square_le hm) (remainderRows_square_le hm'))) hmd
  have hEq : localRemY D u - localRemY D' u =
      localDetY ((D.ansatz.quadraticConn - D'.ansatz.quadraticConn) +
        (D.ansatz.quadraticHiggsCurrent - D'.ansatz.quadraticHiggsCurrent))
        (D.ansatz.quadraticMixed - D'.ansatz.quadraticMixed) := by
    funext j t x
    simp only [localRemY, localDetY, Pi.add_apply, Pi.sub_apply, map_sub, map_add]
    abel
  rw [hEq]
  refine (remainderRows_pairNorm_le S B T _ _ _ _).trans ?_
  refine (add_le_add ((solNorm_add_le _ _ _ _).trans (add_le_add
    ((remainderRows_solNorm_mono hT ha he _).trans hConn)
    ((remainderRows_solNorm_mono hT ha he _).trans hCurrent)))
    ((remainderRows_solNorm_mono hT ha he _).trans hMixed)).trans_eq ?_
  change (a + b) * dist + (a + b) * dist + (a + b) * dist = 3 * ((a + b) * dist)
  ring

private theorem remainderRows_dataRem_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {ϰ T : ℝ} (hT : T ≤ 1)
    (hϰ : ϰ ∈ Ioo (0 : ℝ) (1 / 4)) (D : EnhancedData 𝔤 V)
    (u : LocalUnknowns 𝔤 V) {R : ℝ≥0∞} (hu : u ∈ localBall S B T ϰ R (1 / 16)) :
    solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) (localRemY D u) ≤
      3 * enhancedDataSize S B ϰ T D ^ 2 + 5 * R := by
  let β := 1 - reg1Of ϰ
  let η := -lambdaOf ϰ
  let ξ := enhancedDataSize S B ϰ T D
  let α := 1 - 2 * kappaOf ϰ
  have he : η ≤ 0 := neg_nonpos.mpr (pow_nonneg hϰ.1.le _)
  have ha : β ≤ α := by dsimp only [β, α]; linarith [(remainderRows_parameters hϰ).2.2.2]
  have hreg₁ : 0 ≤ reg1Of ϰ := pow_nonneg hϰ.1.le _
  have hreg₂ : 0 ≤ reg2Of ϰ := pow_nonneg hϰ.1.le _
  have hβ : β ≤ 1 + reg2Of ϰ := by dsimp only [β]; linarith
  obtain ⟨hc, hh, hm⟩ := remainderRows_quadratic_roots S B ϰ T D
  have hball := hu.1
  simp only [localUnknownsDist, LocalUnknowns.zero, sub_zero, max_le_iff, and_assoc] at hball
  obtain ⟨hw, hb, hx, hy, hz⟩ := hball
  have hw' := (remainderRows_solNorm_mono hT (le_refl β) he _).trans hw
  have hb' := (remainderRows_solNorm_mono hT (le_refl β) he _).trans hb
  have hx' := (remainderRows_solNorm_mono hT (le_refl β) he _).trans hx
  have hy' := (remainderRows_solNorm_mono hT hβ (le_refl η) _).trans hy
  have hz' := (remainderRows_solNorm_mono hT hβ (le_refl η) _).trans hz
  refine (remainderRows_pairNorm_le S B T _ _ _ _).trans ?_
  refine le_trans ?_ (show (ξ ^ 2 + ξ ^ 2 + R + R + R) + (ξ ^ 2 + R + R) ≤ _ from ?_)
  · apply add_le_add
    · refine (solNorm_add_le _ _ _ _).trans (add_le_add ?_ hy')
      refine (solNorm_add_le _ _ _ _).trans (add_le_add ?_ hb')
      refine (solNorm_add_le _ _ _ _).trans (add_le_add ?_ hw')
      exact (solNorm_add_le _ _ _ _).trans (add_le_add
        ((remainderRows_solNorm_mono hT ha he _).trans (remainderRows_square_le hc))
        ((remainderRows_solNorm_mono hT ha he _).trans (remainderRows_square_le hh)))
    · refine (solNorm_add_le _ _ _ _).trans (add_le_add ?_ hz')
      exact (solNorm_add_le _ _ _ _).trans (add_le_add
        ((remainderRows_solNorm_mono hT ha he _).trans (remainderRows_square_le hm)) hx')
  · apply le_of_eq
    change (ξ ^ 2 + ξ ^ 2 + R + R + R) + (ξ ^ 2 + R + R) = 3 * ξ ^ 2 + 5 * R
    ring

/-- Internal. The joint remainder-pair row is Lipschitz in the whole enhanced data entries. -/
theorem localMapRemainderRowDataDifference_holds (S : YMHSetting n 𝔤 V) :
    localMapRemainderRowDataDifference S := by
  filter_upwards [remainderRows_difference_le S] with C₀ hDiff
  filter_upwards [hDiff, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ϰ hDiff hϰ
  intro χ hχ
  obtain ⟨C, hC, hEst⟩ := hDiff χ hχ
  have hC' : 0 < C * 51 := mul_pos hC (by norm_num)
  refine ⟨1 / 128, by norm_num, le_rfl, C * 51, hC', ?_⟩
  intro T A₀ B q p' p ρ m m' input input' Sd hd u R _ hT hTmax hFlow hLoss hq _ hp
    _ _ hQc hQh hQm _ _ hQc' hQh' hQm' hSd hhd hu D D' _ _ ξ ξ' h K W Wd G7
  let Z := solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ)
  let Wr := localRemY D u
  let Wr' := localRemY D' u
  let dist := enhancedDataDistance S B ϰ T D D'
  let M := 1 + ξ + ξ' + h + R
  let a := ENNReal.ofReal (T ^ (1 / 2 - lambda1Of ϰ))
  let b := ENNReal.ofReal (T ^ (-lambda1Of ϰ))
  let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
  have hT₁ : T ≤ 1 := hTmax.trans (by norm_num)
  have hDelta : Z (Wr - Wr') ≤ 3 * ((ξ + ξ') * dist) :=
    remainderRows_dataSub_le S B hT₁ hϰ D D' u
  by_cases hzero : dist = 0
  · have hz : Z (Wr - Wr') = 0 := by simpa only [hzero, mul_zero, le_zero_iff] using hDelta
    exact (remainderRows_difference_zero S B T ϰ K χ Wd Wr Wr' hz).le.trans bot_le
  change _ ≤ ENNReal.ofReal (C * 51) * b * M ^ 3 * dist
  by_cases htop : M = ⊤
  · have hb : b ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hT _)
    simp only [htop, ENNReal.top_pow (by decide : (3 : ℕ) ≠ 0),
      ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hC') hb),
      ENNReal.top_mul hzero, le_top]
  have hξ : ξ ≤ M := le_add_right (le_add_right (le_add_right le_add_self))
  have hξ' : ξ' ≤ M := le_add_right (le_add_right le_add_self)
  have hh : h ≤ M := le_add_right le_add_self
  have hR : R ≤ M := le_add_self
  have hξsum : ξ + ξ' ≤ M := by
    change ξ + ξ' ≤ 1 + ξ + ξ' + h + R
    rw [add_assoc (1 : ℝ≥0∞)]
    exact le_add_right (le_add_right le_add_self)
  have hM : 1 ≤ M := le_add_right (le_add_right (le_add_right (le_add_right le_rfl)))
  have hM₂ : M ≤ M ^ 2 := by rw [pow_two]; simpa using mul_le_mul_left hM M
  have hbnd (v : Blocks) (z : ℝ≥0∞) (hz : z ≤ M) (hv : Z v ≤ 3 * z ^ 2 + 5 * R) :
      Z v ≤ 8 * M ^ 2 := by
    refine hv.trans (le_trans (add_le_add (mul_le_mul_right (pow_le_pow_left' hz 2) _)
      (mul_le_mul_right (hR.trans hM₂) _)) ?_)
    ring_nf
    exact le_rfl
  have hrw := hbnd Wr ξ hξ (remainderRows_dataRem_le S B hT₁ hϰ D u hu)
  have hrw' := hbnd Wr' ξ' hξ' (remainderRows_dataRem_le S B hT₁ hϰ D' u hu)
  have hzfin : 8 * M ^ 2 ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top htop)
  obtain ⟨_, hWhite, hBlack, hHiggs, hYConn, hYHiggs⟩ := hu
  have hr := remainderRows_remEarly S B T ϰ χ ρ m (yKernel p' p) input u
    hQc hQh hQm hWhite hBlack hHiggs hYConn hYHiggs
  have hr' := remainderRows_remEarly S B T ϰ χ ρ m' (yKernel p' p) input' u
    hQc' hQh' hQm' hWhite hBlack hHiggs hYConn hYHiggs
  have hr₁ : r ≤ 1 := by
    dsimp only [r]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one hT.le hT₁ (by norm_num))
  have ha : a ≤ b := ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith))
  have hSize : h + r * (Z Wr + Z Wr') ≤ 17 * M ^ 2 := calc
    _ ≤ M ^ 2 + 1 * (8 * M ^ 2 + 8 * M ^ 2) :=
      add_le_add (hh.trans hM₂) (mul_le_mul' hr₁ (add_le_add hrw hrw'))
    _ = _ := by ring
  refine (hEst hT hTmax hFlow hLoss hq hp (remainderRows_detEarly hSd hhd) hr hr'
    (ne_top_of_le_ne_top htop hh)
    (remainderRows_detNorm_le S B T ϰ _ _ Sd hd (Or.inl rfl))
    (remainderRows_detNorm_le S B T ϰ _ _ Sd hd (Or.inr rfl))
    (ne_top_of_le_ne_top hzfin hrw) (ne_top_of_le_ne_top hzfin hrw')).trans ?_
  calc
    _ ≤ ENNReal.ofReal C * b * (17 * M ^ 2) * (3 * (M * dist)) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul_right ha _) hSize)
        (hDelta.trans (mul_le_mul_right (mul_le_mul_left hξsum _) _))
    _ = _ := by rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_ofNat]; ring

end YangMillsGlobal.Proofs

end
