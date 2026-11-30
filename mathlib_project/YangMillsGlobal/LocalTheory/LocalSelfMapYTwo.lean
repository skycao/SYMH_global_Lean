/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section8.EnhancedDataSize
public import YangMillsGlobal.Frozen.Section8.MakeEnhancedData
public import YangMillsGlobal.LocalTheory.LocalMap

import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.LocalMapRows
import YangMillsGlobal.LocalTheory.NonlinearNonresonant
import YangMillsGlobal.LocalTheory.NonlinearStochasticLow
import YangMillsGlobal.LocalTheory.NonlinearTotalDerivative
import YangMillsGlobal.LocalTheory.ProductEstimateInputs
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# The resonant derivative and separated Y rows of the local self-map

The G4, G5, and G6 pair sums are controlled by the second term of the self-map bound.
Source `Yang-Mills_Global.tex`, L8136–8189 and L10611–10625.
-/

public section

open Filter Set
open scoped ENNReal Topology TensorProduct

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

private theorem localYTwo_early (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T ϰ : ℝ) (χ ρ : ℝ → ℝ) (m : ℕ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (input : EnhancedAnsatz 𝔤 V)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (u : LocalUnknowns 𝔤 V)
    (hgConn : VanishesEarly T (1 / 16) input.linearConn)
    (hgHiggs : VanishesEarly T (1 / 16) input.linearHiggs)
    (hQuad : VanishesEarly T (1 / 16) input.quadraticConn)
    (hCurrent : VanishesEarly T (1 / 16) input.quadraticHiggsCurrent)
    (hMixed : VanishesEarly T (1 / 16) input.quadraticMixed)
    (hSd : VanishesEarly T (1 / 16) Sd) (hhd : VanishesEarly T (1 / 16) hd)
    (hWhite : IsLocalBlockSupported T (1 / 16) u.xWhite)
    (hBlack : IsLocalBlockSupported T (1 / 16) u.xBlack)
    (hHiggs : IsLocalBlockSupported T (1 / 16) u.xHiggs)
    (hYConn : IsLocalBlockSupported T (1 / 16) u.yConn)
    (hYHiggs : IsLocalBlockSupported T (1 / 16) u.yHiggs) :
    let D := makeEnhancedData S B ϰ T K χ ρ m input
    VanishesEarly T (1 / 16) D.ansatz.linear ∧
      VanishesEarly T (1 / 16) (localDetY Sd hd) ∧
      VanishesEarly T (1 / 16) (localRemY D u) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro j hj t ht he
    by_cases hcap : j ≤ m + 1
    · funext x
      simp [makeEnhancedData, EnhancedAnsatz.linear, hcap,
        hgConn j hj t ht he, hgHiggs j hj t ht he]
    · funext x
      simp [makeEnhancedData, EnhancedAnsatz.linear, hcap]
  · intro j hj t ht he
    funext x
    simp [localDetY, hSd j hj t ht he, hhd j hj t ht he]
  · intro j hj t ht he
    have he' : ¬ lowDyadicScale T ≤ (2 : ℝ) ^ j ∨
        t ≤ (1 / 16 : ℝ) / ((2 : ℝ) ^ j) ^ 2 ∨ T < t :=
      Or.inr (Or.inl he.le)
    funext x
    simp [localRemY, makeEnhancedData, hQuad j hj t ht he, hCurrent j hj t ht he,
      hMixed j hj t ht he, hWhite j t he', hBlack j t he', hHiggs j t he',
      hYConn j t he', hYHiggs j t he']

private theorem localYTwo_solNorm_pair_le (S : YMHSetting n 𝔤 V)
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

private theorem localYTwo_detNorm_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ α η : ℝ)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (hpair : (α, η) = (lambdaOf ϰ - kappaOf ϰ, -lambdaOf ϰ) ∨
      (α, η) = (1 - reg1Of ϰ, -1 + reg1Of ϰ - kappaOf ϰ)) :
    solNorm (yAct S) B T α η (localDetY Sd hd) ≤ detBlockSize S B T ϰ Sd hd := by
  refine (localYTwo_solNorm_pair_le S B T α η Sd hd).trans ?_
  unfold detBlockSize
  apply List.le_sum_of_mem
  apply List.mem_map.mpr
  refine ⟨(α, η), ?_, rfl⟩
  rcases hpair with hpair | hpair <;> rw [hpair] <;> simp

private theorem localYTwo_linearNorm_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (D : EnhancedData 𝔤 V) :
    solNorm (yAct S) B T (-kappaOf ϰ) 0 D.ansatz.linear ≤
      modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) D.ansatz.linear ∧
    modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) D.ansatz.linear ≤
      enhancedDataSize S B ϰ T D := by
  refine ⟨?_, ?_⟩
  · exact (solNorm_le_iff _ _ _).2 fun j hj =>
      (le_self_add : _ ≤ modSolBlockNorm (yAct S) B ϰ T _ ((2 : ℝ) ^ j)
        (D.ansatz.linear j)).trans
        ((modSolNorm_le_iff ϰ _ D.ansatz.linear).1 le_rfl j hj)
  · unfold enhancedDataSize
    exact le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
      (le_self_add.trans (le_self_add.trans le_self_add)))))

private theorem localYTwo_timeWeight_le {T : ℝ} (ϰ : ℝ) (hT : 0 < T) (hT₁ : T ≤ 1)
    (ξ h R Yn : ℝ≥0∞) :
    let b := ENNReal.ofReal (T ^ (-lambda1Of ϰ))
    let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
    let τ := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
    ξ * (h + τ * R) ≤ b * ξ * (h + r * R + r * Yn) := by
  intro b r τ
  have hLambda : 0 ≤ lambda1Of ϰ := sq_nonneg _
  have hb : 1 ≤ b := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      ((Real.rpow_zero T).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith)))
  have hτ : τ ≤ b * r := by
    change _ ≤ ENNReal.ofReal (T ^ (-lambda1Of ϰ)) * ENNReal.ofReal (T ^ (1 / 2 : ℝ))
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith))
  calc
    _ ≤ ξ * (b * h + (b * r) * R) :=
      mul_le_mul_right (add_le_add (le_mul_of_one_le_left' hb) (mul_le_mul_left hτ _)) _
    _ = b * ξ * (h + r * R) := by
      rw [mul_assoc b r R, ← mul_add, ← mul_assoc, mul_comm ξ b]
    _ ≤ _ := mul_le_mul_right le_self_add _

private theorem localYTwo_pair_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ) (T ϰ : ℝ)
    {ι : Type*} (G : ι → ℝ → Torus2 → Y) (F : Fin 2 → ι → ℝ → Torus2 → Y)
    (C : Fin 2 → ℝ) (hC : ∀ i, 0 < C i) (size : ℝ≥0∞)
    (hEq : size ≠ ⊤ → ∀ v t, t ∈ Ioc (0 : ℝ) T → ∀ x,
      G v t x = ∑ i, F i v t x)
    (hEst : ∀ i,
      solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (pairDuhamel K χ (F i)) ≤
        ENNReal.ofReal (C i) * size ∧
      (ENNReal.ofReal (C i) * size ≠ ⊤ →
        ∀ k : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ k →
          (∀ v, nlBlockNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
            ((2 : ℝ) ^ k) (F i v) ≠ ⊤) ∧
          (∀ t ∈ Ioc (0 : ℝ) T, ∀ x,
            Summable fun v => ‖dyadicDuhamel K χ ((2 : ℝ) ^ k) (F i v) t x‖))) :
    solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (pairDuhamel K χ G) ≤
      ENNReal.ofReal (C 0 + C 1) * size := by
  by_cases htop : size = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (add_pos (hC 0) (hC 1)))]
    exact le_top
  have hGuard i k hk := (hEst i).2 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) k hk
  let A := 1 + reg2Of ϰ
  let η := -lambdaOf ϰ
  have hSplit : solNorm (yAct S) B T A η (pairDuhamel K χ G) ≤
      solNorm (yAct S) B T A η (pairDuhamel K χ (fun v => ∑ i, F i v)) := by
    refine (solNorm_le_iff _ _ _).2 fun k hk => ?_
    have hD t (ht : t ∈ Ioc (0 : ℝ) T) :
        pairDuhamel K χ G k t = pairDuhamel K χ (fun v => ∑ i, F i v) k t := by
      funext x
      apply tsum_congr
      intro v
      apply dyadicDuhamel_congr_Ioo
      intro s hs
      funext y
      simpa only [Finset.sum_apply] using hEq htop v s ⟨hs.1, hs.2.le.trans ht.2⟩ y
    rw [solBlockNorm_congr_Ioc A η _ hD]
    exact (solNorm_le_iff _ _ _).1 le_rfl k hk
  refine hSplit.trans ((solNorm_pairDuhamel_finset_sum_le S B K χ Finset.univ F A
    (-1 + reg2Of ϰ) η η (fun k hk i _ => (hGuard i k hk).1)
    (fun k hk i _ => (hGuard i k hk).2)).trans ?_)
  rw [Fin.sum_univ_two, ENNReal.ofReal_add (hC 0).le (hC 1).le, add_mul]
  exact add_le_add (hEst 0).1 (hEst 1).1

/-- Internal. The stochastic-low Y pair sum satisfies the second self-map bound. -/
theorem localMap_stochasticLowRows_le (S : YMHSetting n 𝔤 V) :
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
          let b := ENNReal.ofReal (T ^ (-lambda1Of ϰ))
          let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
          let ξ := enhancedDataSize S B ϰ T D
          let h := detBlockSize S B T ϰ Sd hd
          let R := remainderNorm S B T ϰ D u
          let Yn := smoothNorm S B T ϰ u
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
              (pairDuhamel (yKernel q p) χ (fun v : LowHighPairs T (thetaOf ϰ) =>
                stochasticLowPairForcing S B D.ansatz.linear (localW Sd hd D u) v.1.1 v.1.2)) ≤
            ENNReal.ofReal C * (b * ξ * (h + r * R + r * Yn)) := by
  classical
  filter_upwards [nlStochasticLow_bilinear_le S] with C₀ hP
  filter_upwards [hP] with ϰ hP
  intro χ hχ
  let Q (i : Fin 2) := (specificWhite S i + specificBlack S i + specificPhi S i).flip
  choose C hC hEst using fun i =>
    hP (Q i) (stochasticLowPairMap_equivariant S i) χ hχ (1 / 16) (by norm_num)
  refine ⟨1 / 128, by norm_num, le_rfl, C 0 + C 1, add_pos (hC 0) (hC 1), ?_⟩
  intro T A₀ B q p' p ρ m input Sd hd u _ hT hTmax hFlow hLoss hq _ hp
    hgConn hgHiggs hQuad hCurrent hMixed hSd hhd hWhite hBlack hHiggs hYConn hYHiggs
    D b r ξ h R Yn
  obtain ⟨hg, hWd, hWr⟩ := localYTwo_early S B T ϰ χ ρ m (yKernel p' p) input Sd hd u
    hgConn hgHiggs hQuad hCurrent hMixed hSd hhd hWhite hBlack hHiggs hYConn hYHiggs
  let g := D.ansatz.linear
  let W := localW Sd hd D u
  let β := 1 - reg1Of ϰ
  let η := -lambdaOf ϰ
  let τ := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  let X := solNorm (yAct S) B T (-kappaOf ϰ) 0 g
  let Zd := solNorm (yAct S) B T β (-1 + reg1Of ϰ - kappaOf ϰ) (localDetY Sd hd)
  let Zr := solNorm (yAct S) B T β η (localRemY D u)
  let F (i : Fin 2) (v : LowHighPairs T (thetaOf ϰ)) (t : ℝ) (x : Torus2) :=
    Q i (covD (yAct S) (B t) i (g v.1.1 t) x) (W v.1.2 t x)
  have hRows := localYTwo_pair_le S B (yKernel q p) χ T ϰ _ F C hC (X * (Zd + τ * Zr))
    (fun _ v => stochasticLowPairForcing_eq_sum S B g W v.1.1 v.1.2)
    (fun i => by
      have hi := hEst i hT hTmax hFlow hLoss hp hq hg hWd hWr i
      dsimp only at hi
      simp only [mul_assoc] at hi
      exact hi)
  refine hRows.trans (mul_le_mul_right ?_ _)
  obtain ⟨hX, hξ⟩ := localYTwo_linearNorm_le S B T ϰ D
  have hZd : Zd ≤ h := localYTwo_detNorm_le S B T ϰ β _ Sd hd (Or.inr rfl)
  have hZr : Zr ≤ R := localYTwo_solNorm_pair_le S B T β η _ _
  exact (mul_le_mul' (hX.trans hξ) (add_le_add hZd (mul_le_mul_right hZr τ))).trans
    (localYTwo_timeWeight_le ϰ hT (hTmax.trans (by norm_num)) ξ h R Yn)

/-- Internal. The nonresonant Y pair sum satisfies the second self-map bound. -/
theorem localMap_nonresonantRows_le (S : YMHSetting n 𝔤 V) :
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
          let b := ENNReal.ofReal (T ^ (-lambda1Of ϰ))
          let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
          let ξ := enhancedDataSize S B ϰ T D
          let h := detBlockSize S B T ϰ Sd hd
          let R := remainderNorm S B T ϰ D u
          let Yn := smoothNorm S B T ϰ u
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
              (pairDuhamel (yKernel q p) χ (fun v : NonresonantPairs T (thetaOf ϰ) =>
                nonresonantPairForcing S B D.ansatz.linear (localW Sd hd D u) v.1.1 v.1.2)) ≤
            ENNReal.ofReal C * (b * ξ * (h + r * R + r * Yn)) := by
  classical
  filter_upwards [nlNonres_bilinear_le S] with C₀ hP
  filter_upwards [hP] with ϰ hP
  intro χ hχ
  let Q (i : Fin 2) := (specificWhite S i + specificBlack S i + specificPhi S i)
  choose C hC hEst using fun i =>
    hP (Q i) (nonresonantPairMap_equivariant S i) χ hχ (1 / 16) (by norm_num)
  refine ⟨1 / 128, by norm_num, le_rfl, C 0 + C 1, add_pos (hC 0) (hC 1), ?_⟩
  intro T A₀ B q p' p ρ m input Sd hd u _ hT hTmax hFlow hLoss hq _ hp
    hgConn hgHiggs hQuad hCurrent hMixed hSd hhd hWhite hBlack hHiggs hYConn hYHiggs
    D b r ξ h R Yn
  obtain ⟨hg, hWd, hWr⟩ := localYTwo_early S B T ϰ χ ρ m (yKernel p' p) input Sd hd u
    hgConn hgHiggs hQuad hCurrent hMixed hSd hhd hWhite hBlack hHiggs hYConn hYHiggs
  let g := D.ansatz.linear
  let W := localW Sd hd D u
  let β := 1 - reg1Of ϰ
  let η := -lambdaOf ϰ
  let τ := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  let X := modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) g
  let Zd := solNorm (yAct S) B T β (-1 + reg1Of ϰ - kappaOf ϰ) (localDetY Sd hd)
  let Zr := solNorm (yAct S) B T β η (localRemY D u)
  let F (i : Fin 2) (v : NonresonantPairs T (thetaOf ϰ)) (t : ℝ) (x : Torus2) :=
    Q i (g v.1.1 t x) (covD (yAct S) (B t) i (W v.1.2 t) x)
  have hRows := localYTwo_pair_le S B (yKernel q p) χ T ϰ _ F C hC (X * (Zd + τ * Zr))
    (fun _ v => nonresonantPairForcing_eq_sum S B g W v.1.1 v.1.2)
    (fun i => by
      have hi := hEst i hT hTmax hFlow hLoss hp hq hg hWd hWr i
      dsimp only at hi
      simp only [mul_assoc] at hi
      exact hi)
  refine hRows.trans (mul_le_mul_right ?_ _)
  obtain ⟨_, hξ⟩ := localYTwo_linearNorm_le S B T ϰ D
  have hZd : Zd ≤ h := localYTwo_detNorm_le S B T ϰ β _ Sd hd (Or.inr rfl)
  have hZr : Zr ≤ R := localYTwo_solNorm_pair_le S B T β η _ _
  exact (mul_le_mul' hξ (add_le_add hZd (mul_le_mul_right hZr τ))).trans
    (localYTwo_timeWeight_le ϰ hT (hTmax.trans (by norm_num)) ξ h R Yn)

private theorem localYTwo_totalDerivative_eq_sum_of_zero
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (g W : ℕ → ℝ → Torus2 → Y) (M N : ℕ) (t : ℝ) (x : Torus2)
    (h : g M t = 0 ∨ W N t = 0) :
    totalDerivativePairForcing S B g W M N t x =
      ∑ i : Fin 2, covD (yAct S) (B t) i
        (fun y => totalDerivativeMap S i (g M t y) (W N t y)) x := by
  have hZero : (WithLp.toLp 2 (fun _ : Fin 2 => (0 : 𝔤)) : OneFormVal 𝔤) = 0 := rfl
  rcases h with hg | hW
  · simp [totalDerivativePairForcing, hg, covD, torusPartial, hZero]
  · simp [totalDerivativePairForcing, hW, covD, torusPartial, hZero]

/-- Internal. The resonant total-derivative Y pair sum satisfies the second self-map bound. -/
theorem localMap_totalDerivativeRows_le (S : YMHSetting n 𝔤 V) :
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
          let b := ENNReal.ofReal (T ^ (-lambda1Of ϰ))
          let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
          let ξ := enhancedDataSize S B ϰ T D
          let h := detBlockSize S B T ϰ Sd hd
          let R := remainderNorm S B T ϰ D u
          let Yn := smoothNorm S B T ϰ u
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
              (pairDuhamel (yKernel q p) χ (fun v : ResonantPairs T (thetaOf ϰ) =>
                totalDerivativePairForcing S B D.ansatz.linear (localW Sd hd D u) v.1.1 v.1.2)) ≤
            ENNReal.ofReal C * (b * ξ * (h + r * R + r * Yn)) := by
  classical
  filter_upwards [nlTotalDerivative_bilinear_le S] with C₀ hP
  filter_upwards [hP] with ϰ hP
  intro χ hχ
  choose C hC hEst using fun i =>
    hP (totalDerivativeMap S i) (totalDerivativeMap_equivariant S i) χ hχ (1 / 16) (by norm_num)
  refine ⟨1 / 128, by norm_num, le_rfl, C 0 + C 1, add_pos (hC 0) (hC 1), ?_⟩
  intro T A₀ B q p' p ρ m input Sd hd u _ hT hTmax hFlow hLoss hq _ hp
    hgConn hgHiggs hQuad hCurrent hMixed hSd hhd hWhite hBlack hHiggs hYConn hYHiggs
    D b r ξ h R Yn
  obtain ⟨hg, hWd, hWr⟩ := localYTwo_early S B T ϰ χ ρ m (yKernel p' p) input Sd hd u
    hgConn hgHiggs hQuad hCurrent hMixed hSd hhd hWhite hBlack hHiggs hYConn hYHiggs
  let g := D.ansatz.linear
  let Wd := localDetY Sd hd
  let Wr := localRemY D u
  let W := localW Sd hd D u
  let α := -kappaOf ϰ
  let β := lambdaOf ϰ - kappaOf ϰ
  let βr := 1 - reg1Of ϰ
  let η := -lambdaOf ϰ
  let τ := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  let X := solNorm (yAct S) B T α 0 g
  let Zd := solNorm (yAct S) B T β η Wd
  let Zr := solNorm (yAct S) B T βr η Wr
  let Z := Zd + τ * Zr
  let F (i : Fin 2) (v : ResonantPairs T (thetaOf ϰ)) (t : ℝ) :=
    covD (yAct S) (B t) i (fun x => totalDerivativeMap S i (g v.1.1 t x) (W v.1.2 t x))
  have hRowEq (hfin : X * Z ≠ ⊤) (v : ResonantPairs T (thetaOf ϰ)) :
      ∀ t ∈ Ioc (0 : ℝ) T, ∀ x,
        totalDerivativePairForcing S B g W v.1.1 v.1.2 t x = ∑ i, F i v t x := by
    have hτ : τ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hT _)
    have hgBlock : solBlockNorm (yAct S) B T α 0 ((2 : ℝ) ^ v.1.1) (g v.1.1) ≤ X :=
      (solNorm_le_iff α 0 g).1 le_rfl _ v.2.1
    have hdBlock : solBlockNorm (yAct S) B T β η ((2 : ℝ) ^ v.1.2) (Wd v.1.2) ≤ Zd :=
      (solNorm_le_iff β η Wd).1 le_rfl _ v.2.2.1
    have hrBlock : solBlockNorm (yAct S) B T βr η ((2 : ℝ) ^ v.1.2) (Wr v.1.2) ≤ Zr :=
      (solNorm_le_iff βr η Wr).1 le_rfl _ v.2.2.1
    by_cases hXzero : X = 0
    · intro t ht x
      have hgZero := (eq_zero_on_Ioc_of_solBlockNorm_eq_zero S B (by positivity) _
        (le_antisymm (hgBlock.trans_eq hXzero) bot_le) t ht).1
      exact localYTwo_totalDerivative_eq_sum_of_zero S B g W _ _ t x (Or.inl hgZero)
    by_cases hZzero : Z = 0
    · have hzero : Zd = 0 ∧ Zr = 0 := by
        simpa only [Z, add_eq_zero, mul_eq_zero, hτ, false_or] using hZzero
      intro t ht x
      have hdZero := (eq_zero_on_Ioc_of_solBlockNorm_eq_zero S B (by positivity) _
        (le_antisymm (hdBlock.trans_eq hzero.1) bot_le) t ht).1
      have hrZero := (eq_zero_on_Ioc_of_solBlockNorm_eq_zero S B (by positivity) _
        (le_antisymm (hrBlock.trans_eq hzero.2) bot_le) t ht).1
      have hWZero : W v.1.2 t = 0 := by
        change Wd v.1.2 t + Wr v.1.2 t = 0
        rw [hdZero, hrZero, add_zero]
      exact localYTwo_totalDerivative_eq_sum_of_zero S B g W _ _ t x (Or.inr hWZero)
    have hXfin : X < ⊤ := lt_top_iff_ne_top.mpr fun htop =>
      hfin (by rw [htop, ENNReal.top_mul hZzero])
    have hZfin : Z ≠ ⊤ := fun htop => hfin (by rw [htop, ENNReal.mul_top hXzero])
    obtain ⟨hDfin, hτRfin⟩ := ENNReal.add_ne_top.mp hZfin
    have hRfin : Zr ≠ ⊤ := fun htop => hτRfin (by rw [htop, ENNReal.mul_top hτ])
    have hgC1 := schauderSliceC1_of_solBlockNorm_lt_top S hFlow.2.1 (hgBlock.trans_lt hXfin)
    have hdC1 := schauderSliceC1_of_solBlockNorm_lt_top S hFlow.2.1
      (hdBlock.trans_lt (lt_top_iff_ne_top.mpr hDfin))
    have hrC1 := schauderSliceC1_of_solBlockNorm_lt_top S hFlow.2.1
      (hrBlock.trans_lt (lt_top_iff_ne_top.mpr hRfin))
    have hWC1 : schauderSliceC1 T (W v.1.2) := fun t ht => (hdC1 t ht).add (hrC1 t ht)
    exact totalDerivativePairForcing_eq_sum S B g W _ _ hgC1 hWC1
  have hRows := localYTwo_pair_le S B (yKernel q p) χ T ϰ _ F C hC (X * Z) hRowEq
    (fun i => by
      have hi := hEst i hT hTmax hFlow hLoss hp hq hg hWd hWr i
      dsimp only at hi
      simp only [mul_assoc] at hi
      exact hi)
  refine hRows.trans (mul_le_mul_right ?_ _)
  obtain ⟨hX, hξ⟩ := localYTwo_linearNorm_le S B T ϰ D
  have hZd : Zd ≤ h := localYTwo_detNorm_le S B T ϰ β η Sd hd (Or.inl rfl)
  have hZr : Zr ≤ R := localYTwo_solNorm_pair_le S B T βr η _ _
  exact (mul_le_mul' (hX.trans hξ) (add_le_add hZd (mul_le_mul_right hZr τ))).trans
    (localYTwo_timeWeight_le ϰ hT (hTmax.trans (by norm_num)) ξ h R Yn)

end YangMillsGlobal.Proofs
