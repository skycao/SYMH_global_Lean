module

public import YangMillsGlobal.LocalTheory.LocalMainBlockwise
public import YangMillsGlobal.Frozen.Local.NlNorm

import YangMillsGlobal.LocalTheory.DeterministicConnectionBlocks
import YangMillsGlobal.LocalTheory.DeterministicHiggsBlocks
import YangMillsGlobal.LocalTheory.DeterministicLinearBlock
import YangMillsGlobal.LocalTheory.FixedPoint
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.LocalFixedPoint
import YangMillsGlobal.LocalTheory.LocalMapRows
import YangMillsGlobal.LocalTheory.LocalSelfMapPower
import YangMillsGlobal.LocalTheory.NonlinearCounterterm
import YangMillsGlobal.LocalTheory.NonlinearDataRows
import YangMillsGlobal.LocalTheory.NonlinearNonresonant
import YangMillsGlobal.LocalTheory.NonlinearPower
import YangMillsGlobal.LocalTheory.NonlinearRemainders
import YangMillsGlobal.LocalTheory.NonlinearStochasticLow
import YangMillsGlobal.LocalTheory.NonlinearTotalDerivative
import YangMillsGlobal.LocalTheory.NonlinearXTerms
import YangMillsGlobal.LocalTheory.NonlinearYHighHigh
import YangMillsGlobal.LocalTheory.ParacontrolledSpecific
import YangMillsGlobal.LocalTheory.ParacontrolledStructure
import YangMillsGlobal.LocalTheory.ParacontrolledTensors
import YangMillsGlobal.LocalTheory.ProductEstimateInputs
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# Guards for the blockwise local map

The integrability and summability guards prepare AQ6 for `Yang-Mills_Global.tex`, L8124–8189
and L9218–9235. The convergence conclusion supplies the cutoff sequence for AQ4(b).
These are internal results for the blockwise map and are never reported as the source result.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology TensorProduct

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Blocks" => ℕ → ℝ → Torus2 → Y
local notation "Kernel" => ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y
local notation "Forcing" => ℝ → Torus2 → Y

/-- Internal. The per-pair Duhamel integrability and absolute summability guards of R-039
on the positive cylinder at every admissible output scale. -/
@[expose] def localMapPairGuards {ι : Type*} (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (K : Kernel) (χ : ℝ → ℝ)
    (F : ι → Forcing) : Prop :=
  ∀ k : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ k →
    (∀ v, nlBlockNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
      ((2 : ℝ) ^ k) (F v) ≠ ⊤) ∧
    (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      Summable fun v => ‖dyadicDuhamel K χ ((2 : ℝ) ^ k) (F v) t x‖)

/-- Internal (AQ6). The ten function-level Duhamel calls in the map have finite nonlinear
norms, which include integrability of the respective kernel-weighted integrands.
The five post-Duhamel sums, the four capped resonant sums inside the paracontrolled forcings,
and both reconstructions used in the function-level rows are absolutely summable. -/
@[expose] def localMapGuards (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T ϰ : ℝ) (χ : ℝ → ℝ)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V) (ρ : ℝ → ℝ) (m : ℕ) (D : EnhancedData 𝔤 V)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (u : LocalUnknowns 𝔤 V) : Prop :=
  let θ := thetaOf ϰ
  let ε : ℝ := ((2 : ℝ) ^ m)⁻¹
  let σ := sigmaSq ρ ε
  let cst := σ + cRho ρ ε
  let K := yKernel q p
  let J := m + 1
  let g := D.ansatz.linear
  let W := localW Sd hd D u
  let Wd := localDetY Sd hd
  let Ws := localDetSmoothY Sd hd u
  let uFun : Forcing := fun t x => linSum T J g t x + blockSum T W t x
  let sFun : Forcing := blockSum T Wd
  let XNorm := nlNorm (yAct S) B K χ T (-1 - reg1Of ϰ) 0
  let YNorm := nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
  XNorm (xWhiteForcing S B T θ J g W) ≠ ⊤ ∧
  XNorm (xBlackForcing S B T θ J g W) ≠ ⊤ ∧
  XNorm (xHiggsForcing S B T θ J g W) ≠ ⊤ ∧
  YNorm (dataRowForcing D) ≠ ⊤ ∧
  YNorm (paraRowOne S B T θ J g W K χ cst) ≠ ⊤ ∧
  YNorm (paraRowTwo S B T θ J g W K χ cst) ≠ ⊤ ∧
  YNorm (paraRowThree S B T θ J g W K χ cst) ≠ ⊤ ∧
  YNorm (paraRowFour S B T θ J g W K χ) ≠ ⊤ ∧
  YNorm (powerRowForcing S σ uFun sFun) ≠ ⊤ ∧
  YNorm (countertermRowForcing S uFun) ≠ ⊤ ∧
  localMapPairGuards S B T ϰ K χ
    (fun v : ResonantPairs T θ => highHighPairForcing S B g Ws v.1.1 v.1.2) ∧
  localMapPairGuards S B T ϰ K χ
    (fun v : ResonantPairs T θ => totalDerivativePairForcing S B g W v.1.1 v.1.2) ∧
  localMapPairGuards S B T ϰ K χ
    (fun v : LowHighPairs T θ => stochasticLowPairForcing S B g W v.1.1 v.1.2) ∧
  localMapPairGuards S B T ϰ K χ
    (fun v : NonresonantPairs T θ => nonresonantPairForcing S B g W v.1.1 v.1.2) ∧
  localMapPairGuards S B T ϰ K χ
    (fun v : AdmissiblePairs T => remainderPairForcing S B W Wd v.1.1 v.1.2) ∧
  ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
    Summable (fun j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} => ‖W j t x‖) ∧
    Summable (fun j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} => ‖Wd j t x‖) ∧
    (∀ i : Fin 2, Summable fun v : ResonantPairs T θ => ‖∑ j : Fin 2,
      ((2 : ℝ) • S.bracket ((xOp S B T θ J g W K χ v.1.1 t x).fst j)
          ((linDeriv S B g j v.1.2 t x).fst i - (linDeriv S B g i v.1.2 t x).fst j) +
        (2 : ℝ) • S.bracket ((xOp S B T θ J g W K χ v.1.1 t x).fst i)
          ((linDeriv S B g j v.1.2 t x).fst j))‖) ∧
    (∀ k : Fin 2, Summable fun v : ResonantPairs T θ =>
      ‖bil S ((xHiggsOp S B T θ J g W K χ v.1.1 t x).snd ⊗ₜ[ℝ]
        (linDeriv S B g k v.1.2 t x).snd)‖) ∧
    (Summable fun v : ResonantPairs T θ => ‖∑ j : Fin 2,
      S.ρStar ((xOp S B T θ J g W K χ v.1.1 t x).fst j) (linDeriv S B g j v.1.2 t x).snd‖) ∧
    (Summable fun v : ResonantPairs T θ => ‖∑ j : Fin 2,
      S.ρStar ((linDeriv S B g j v.1.2 t x).fst j) (xHiggsOp S B T θ J g W K χ v.1.1 t x).snd‖)

private theorem localGuards_pairNorm_le (S : YMHSetting n 𝔤 V)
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

private noncomputable def localGuards_pairs (ϰ : ℝ) : List (ℝ × ℝ) :=
  let κ := kappaOf ϰ
  [(2 * κ, -3 * κ), (1 - 3 * κ, -1 + 2 * κ), (1 + 2 * κ, -1 - 3 * κ),
    (lambdaOf ϰ - κ, -lambdaOf ϰ), (1 - reg1Of ϰ, -1 + reg1Of ϰ - κ),
    (reg1Of ϰ + κ, -reg1Of ϰ - 2 * κ), (5 * κ, -lambdaOf ϰ)]

private theorem localGuards_detNorm_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ α η : ℝ)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (h : (α, η) ∈ localGuards_pairs ϰ) :
    solNorm (yAct S) B T α η (localDetY Sd hd) ≤ detBlockSize S B T ϰ Sd hd := by
  refine (localGuards_pairNorm_le S B T α η Sd hd).trans ?_
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨(α, η), h, rfl⟩)

private theorem localGuards_solNorm_le_mod (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ α : ℝ) (g : Blocks) :
    solNorm (yAct S) B T α 0 g ≤ modSolNorm (yAct S) B ϰ T α g := by
  refine (solNorm_le_iff _ _ _).2 fun j hj => ?_
  exact le_self_add.trans ((modSolNorm_le_iff ϰ α g).1 le_rfl j hj)

private theorem localGuards_pair_sum {ι : Type*} (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (K : Kernel) (χ : ℝ → ℝ)
    {G : ι → Forcing} (F : Fin 2 → ι → Forcing)
    (hEq : ∀ v t, t ∈ Ioc (0 : ℝ) T → ∀ x, G v t x = ∑ i, F i v t x)
    (hF : ∀ i, localMapPairGuards S B T ϰ K χ (F i)) :
    localMapPairGuards S B T ϰ K χ G := by
  intro k hk
  have he (v : ι) : EqOn (G v) (F 0 v + F 1 v) (Ioc 0 T) := by
    intro t ht
    funext x
    simpa only [Fin.sum_univ_two, Pi.add_apply] using hEq v t ht x
  refine ⟨fun v => ?_, fun t ht x => ?_⟩
  · rw [nlBlockNorm_congr_Ioc K χ _ _ _ (he v)]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨(hF 0 k hk).1 v, (hF 1 k hk).1 v⟩)
      (nlBlockNorm_add_le K χ _ _ _ _ _)
  · have hf (i : Fin 2) := (hF i k hk).2 t ht x
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_) ((hf 0).add (hf 1))
    rw [dyadicDuhamel_congr_Ioo K χ _ (fun s hs => he v ⟨hs.1, hs.2.le.trans ht.2⟩)]
    unfold dyadicDuhamel
    simp only [Pi.add_apply, map_add]
    rw [integral_add (integrableOn_of_nlBlockNorm_ne_top ((hF 0 k hk).1 v) t ht x)
      (integrableOn_of_nlBlockNorm_ne_top ((hF 1 k hk).1 v) t ht x)]
    exact norm_add_le _ _

local notation "Bilin" => Y →ₗ[ℝ] Y →ₗ[ℝ] Y

private theorem localGuards_pair_range {ϰ : ℝ} (hϰ : 0 < ϰ) (hϰ' : ϰ < 1 / 64)
    {z : ℝ × ℝ} (hz : z ∈ localGuards_pairs ϰ) :
    z.1 ∈ Icc (0 : ℝ) 2 ∧ z.2 ≤ 0 ∧ z.1 + z.2 ≤ -kappaOf ϰ := by
  have hϰ₁ : ϰ ≤ 1 := by linarith
  have hκ : 0 ≤ kappaOf ϰ := pow_nonneg hϰ.le _
  have hκ' : kappaOf ϰ ≤ ϰ := pow_le_of_le_one hϰ.le hϰ₁ (by decide)
  have hr : 0 ≤ reg1Of ϰ := pow_nonneg hϰ.le _
  have hr' : reg1Of ϰ ≤ ϰ := pow_le_of_le_one hϰ.le hϰ₁ (by decide)
  have hl : 0 ≤ lambdaOf ϰ := pow_nonneg hϰ.le _
  have hl' : lambdaOf ϰ ≤ ϰ := pow_le_of_le_one hϰ.le hϰ₁ (by decide)
  have hKappaLambda : 6 * kappaOf ϰ ≤ lambdaOf ϰ := by
    have h := pow_le_pow_of_le_one hϰ.le hϰ₁ (m := 5) (n := 64) (by decide)
    calc
      6 * kappaOf ϰ ≤ 6 * ϰ ^ (5 : ℕ) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = (6 * ϰ) * lambdaOf ϰ := by rw [lambdaOf]; ring
      _ ≤ _ := mul_le_of_le_one_left hl (by linarith)
  simp only [localGuards_pairs, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private theorem localGuards_early (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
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

private noncomputable def localGuards_X_directionForcing (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T θ : ℝ) (J : ℕ)
    (g W : ℕ → ℝ → Torus2 → Y) (Q : Fin 2 → Bilin) (i : Fin 2) : ℝ → Torus2 → Y :=
  fun t x => ∑ k ∈ cappedScales T J, ∑ l ∈ lowScales T θ k,
    Q i (W l t x) (linDeriv S B g i k t x)

private theorem localGuards_X_forcings_eq_sum (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T θ : ℝ) (J : ℕ)
    (g W : ℕ → ℝ → Torus2 → Y) :
    let F := localGuards_X_directionForcing S B T θ J g W
    xWhiteForcing S B T θ J g W = (∑ i, F (specificWhite S) i) ∧
    xBlackForcing S B T θ J g W = (∑ i, F (specificBlack S) i) ∧
    xHiggsForcing S B T θ J g W = (∑ i, F (specificPhi S) i) := by
  classical
  have hsplit (Q : Fin 2 → Bilin) (t : ℝ) (x : Torus2) :
      (∑ i, localGuards_X_directionForcing S B T θ J g W Q i) t x =
        ∑ k ∈ cappedScales T J, ∑ l ∈ lowScales T θ k,
          ∑ i, Q i (W l t x) (linDeriv S B g i k t x) := by
    simp only [Finset.sum_apply, localGuards_X_directionForcing]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hslot (w : Y) (v : Fin 2 → Y) (a : Fin 2)
      (f : Y →ₗ[ℝ] Y →ₗ[ℝ] 𝔤) :
      (∑ i : Fin 2, ((if a = i then f else 0) w) (v i)) = f w (v a) := by
    have h (i : Fin 2) : ((if a = i then f else 0) w) (v i) =
        if i = a then f w (v a) else 0 := by
      by_cases hi : i = a
      · subst i
        simp
      · simp [hi, Ne.symm hi]
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hExt {u v : Y} (hLie : ∀ i, specificLieSlot i u = specificLieSlot i v)
      (hHiggs : specificHiggsSlot u = specificHiggsSlot v) : u = v := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V).injective
    exact Prod.ext (PiLp.ext hLie) hHiggs
  refine ⟨?_, ?_, ?_⟩
  · funext t x
    rw [hsplit]
    unfold xWhiteForcing
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    let w := W l t x
    let v := fun i => linDeriv S B g i k t x
    apply hExt
    · intro a
      change _ = specificLieSlot a (∑ i, specificWhite S i w (v i))
      simp only [map_sum, specificWhite, specificOneForm_apply,
        show ∀ z : OneFormVal 𝔤, specificLieSlot (V := V) a (yInl z) = z a from fun _ => rfl,
        LinearMap.sub_apply, LinearMap.smul_apply, specificBracket_apply, Finset.sum_sub_distrib]
      rw [hslot]
      simp only [LinearMap.sum_apply, specificBracket_apply]
      rfl
    · change _ = specificHiggsSlot (∑ i, specificWhite S i w (v i))
      simp only [map_sum, specificWhite, specificOneForm_apply,
        show ∀ z : OneFormVal 𝔤, specificHiggsSlot (V := V) (yInl z) = 0 from fun _ => rfl,
        Finset.sum_const_zero]
  · funext t x
    rw [hsplit]
    unfold xBlackForcing
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    let w := W l t x
    let v := fun i => linDeriv S B g i k t x
    apply hExt
    · intro a
      change _ = specificLieSlot a (∑ i, specificBlack S i w (v i))
      simp only [map_sum, specificBlack, specificOneForm_apply,
        show ∀ z : OneFormVal 𝔤, specificLieSlot (V := V) a (yInl z) = z a from fun _ => rfl]
      rw [hslot, specificBil_apply]
    · change _ = specificHiggsSlot (∑ i, specificBlack S i w (v i))
      simp only [map_sum, specificBlack, specificOneForm_apply,
        show ∀ z : OneFormVal 𝔤, specificHiggsSlot (V := V) (yInl z) = 0 from fun _ => rfl,
        Finset.sum_const_zero]
  · funext t x
    rw [hsplit]
    unfold xHiggsForcing
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [specificPhi, specificHiggs_apply, LinearMap.smul_apply, specificRho_apply]
    rw [← map_sum, ← Finset.smul_sum]

private theorem guardsData_continuousOn_closed {E : Type*} [NormedAddCommGroup E]
    {T c : ℝ} {f : ℝ × Torus2 → E} (hc : 0 < c)
    (hf : ContinuousOn f (Ioc (0 : ℝ) T ×ˢ univ))
    (hzero : ∀ z ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Torus2), z.1 < c → f z = 0) :
    ContinuousOn f (Icc (0 : ℝ) T ×ˢ univ) := by
  intro z hz
  by_cases hpos : 0 < z.1
  · apply (hf z ⟨⟨hpos, hz.1.2⟩, hz.2⟩).mono_of_mem_nhdsWithin
    have ho : IsOpen {w : ℝ × Torus2 | 0 < w.1} := isOpen_lt continuous_const continuous_fst
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hpos)] with w hw hwpos
    exact ⟨⟨hwpos, hw.1.2⟩, hw.2⟩
  · have hlt : z.1 < c := (le_of_not_gt hpos).trans_lt hc
    apply (continuousWithinAt_const (b := (0 : E))).congr_of_eventuallyEq_of_mem _ hz
    have ho : IsOpen {w : ℝ × Torus2 | w.1 < c} := isOpen_lt continuous_fst continuous_const
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hlt)] with w hw hwlt
    exact hzero w hw hwlt

omit [FiniteDimensional ℝ 𝔤] in
private theorem guardsData_continuousOn_block {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤} {T α c M : ℝ}
    {f : ℝ → Torus2 → E} (hc : 0 < c)
    (hf : solBlockNorm act B T α 0 M f ≠ ⊤)
    (hz : ∀ t ∈ Icc (0 : ℝ) T, t < c → f t = 0) :
    ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) T ×ˢ univ) ∧
      ∀ i : Fin 2, ContinuousOn (fun z : ℝ × Torus2 => covD act (B z.1) i (f z.1) z.2)
        (Icc (0 : ℝ) T ×ˢ univ) := by
  have hclass := isParabolicC10On_of_solBlockNorm_ne_top hf
  refine ⟨guardsData_continuousOn_closed hc (hclass [] (by decide)).1 ?_, fun i =>
    guardsData_continuousOn_closed hc (hclass [some i] (by change 1 ≤ 10; decide)).1 ?_⟩
  · intro z hmem hlt
    change f z.1 z.2 = 0
    rw [hz z.1 hmem.1 hlt]
    rfl
  · intro z hmem hlt
    simp [hz z.1 hmem.1 hlt, covD, torusPartial]

private theorem guardsData_continuousOn_resonant {E : Type*} [NormedAddCommGroup E]
    {T θ : ℝ} {J : ℕ} {s : Set (ℝ × Torus2)}
    {f : ResonantPairs T θ → ℝ × Torus2 → E} (hθ : θ ≤ 1 / 2)
    (hf : ∀ v, ContinuousOn (f v) s) (hz : ∀ v, J < v.1.1 → J < v.1.2 → f v = 0) :
    ContinuousOn (fun z => ∑' v, f v z) s := by
  classical
  let L := ((Finset.range (2 * J + 1)) ×ˢ (Finset.range (2 * J + 1))).preimage
    (Subtype.val : ResonantPairs T θ → ℕ × ℕ) Subtype.val_injective.injOn
  have hcap (v : ResonantPairs T θ) (hv : v ∉ L) : J < v.1.1 ∧ J < v.1.2 := by
    have H := paracontrolled_resonant_cap (J := J) hθ v
    constructor
    · by_contra! hv₁
      exact hv (by simp [L, Nat.lt_succ_of_le (by omega : v.1.1 ≤ 2 * J),
        Nat.lt_succ_of_le (H.2 hv₁)])
    · by_contra! hv₂
      exact hv (by simp [L, Nat.lt_succ_of_le (H.1 hv₂),
        Nat.lt_succ_of_le (by omega : v.1.2 ≤ 2 * J)])
  apply (continuousOn_finsetSum L (fun v _ => hf v)).congr
  intro z _
  exact tsum_eq_sum (fun v hv => by rw [hz v (hcap v hv).1 (hcap v hv).2]; rfl)

private theorem guardsData_continuousOn_bilinear {X E F G : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Q : E →ₗ[ℝ] F →ₗ[ℝ] G) {s : Set X} {f : X → E} {g : X → F}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun z => Q (f z) (g z)) s :=
  Q.toContinuousBilinearMap.continuous₂.comp_continuousOn (hf.prodMk hg)

omit [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤] in
private theorem guardsData_continuousOn_oneForm {X : Type*} [TopologicalSpace X]
    {s : Set X} {f : Fin 2 → X → 𝔤} (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun z => (WithLp.toLp 2 (fun i => f i z) : OneFormVal 𝔤)) s :=
  (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 hf)

private theorem guardsData_continuousOn_entries (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (K₀ : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ ρ : ℝ → ℝ) (m : ℕ)
    (input : EnhancedAnsatz 𝔤 V) (hθ : thetaOf ϰ ≤ 1 / 2) :
    let D := makeEnhancedData S B ϰ T K₀ χ ρ m input
    let A := D.ansatz
    let s := Icc (0 : ℝ) T ×ˢ (univ : Set Torus2)
    (∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      ContinuousOn (Function.uncurry (A.linearConn j)) s ∧
      (∀ i, ContinuousOn (fun z : ℝ × Torus2 =>
        covD (oneFormAct S.bracket) (B z.1) i (A.linearConn j z.1) z.2) s)) →
    (∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      ContinuousOn (Function.uncurry (A.linearHiggs j)) s ∧
      (∀ i, ContinuousOn (fun z : ℝ × Torus2 =>
        covD (higgsAct S) (B z.1) i (A.linearHiggs j z.1) z.2) s)) →
    (∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      ContinuousOn (Function.uncurry (A.quadraticConn j)) s) →
    (∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      ContinuousOn (Function.uncurry (A.quadraticHiggsCurrent j)) s) →
    (∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      ContinuousOn (Function.uncurry (A.quadraticMixed j)) s) →
    ContinuousOn (Function.uncurry (D.derivative.connBracket)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.higgsCurrentBracket)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.mixedCurrent)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.connHiggs)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.higgsCurrentHiggs)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.divConnMixed)) s := by
  intro D A s hc hh hqc hqh hqm
  let J := m + 1
  let Res := ResonantPairs T (thetaOf ϰ)
  let I := cappedScales T J
  let dc i k (z : ℝ × Torus2) := covD (oneFormAct S.bracket) (B z.1) i (A.linearConn k z.1) z.2
  let dh i k (z : ℝ × Torus2) := covD (higgsAct S) (B z.1) i (A.linearHiggs k z.1) z.2
  let bracket := S.bracket
  let ρlin := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  let current := (TensorProduct.mk ℝ V V).compr₂ (bil S)
  have hdc_zero (i : Fin 2) (k : ℕ) (hk : J < k) (z : ℝ × Torus2) : dc i k z = 0 := by
    simp [dc, A, D, makeEnhancedData, J, not_le_of_gt hk, covD, torusPartial]
  have hdh_zero (i : Fin 2) (k : ℕ) (hk : J < k) (z : ℝ × Torus2) : dh i k z = 0 := by
    simp [dh, A, D, makeEnhancedData, J, not_le_of_gt hk, covD, torusPartial]
  have hform {f : ℝ × Torus2 → OneFormVal 𝔤} (hf : ContinuousOn f s) (i : Fin 2) :
      ContinuousOn (fun z => f z i) s :=
    (PiLp.continuous_apply 2 _ i).comp_continuousOn hf
  have hlb (q : ℕ → ℝ → Torus2 → OneFormVal 𝔤)
      (hq : ∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j → ContinuousOn (Function.uncurry (q j)) s) :
      ContinuousOn (fun z : ℝ × Torus2 => (WithLp.toLp 2 (fun i : Fin 2 =>
        (2 : ℝ) • ∑ j : Fin 2, ∑' v : Res, (
          bracket (q v.1.1 z.1 z.2 j) ((dc j v.1.2 z i) - (dc i v.1.2 z j)) +
            bracket (q v.1.1 z.1 z.2 i) (dc j v.1.2 z j))) : OneFormVal 𝔤)) s := by
    apply guardsData_continuousOn_oneForm
    intro i
    apply ContinuousOn.const_smul _ (2 : ℝ)
    refine continuousOn_finsetSum _ fun j _ => guardsData_continuousOn_resonant (J := J) hθ ?_ ?_
    · intro v
      have hqv := hq v.1.1 v.property.1
      have hdv := (hc v.1.2 v.property.2.1).2
      exact (guardsData_continuousOn_bilinear bracket (hform hqv j)
        ((hform (hdv j) i).sub (hform (hdv i) j))).add
          (guardsData_continuousOn_bilinear bracket (hform hqv i) (hform (hdv j) j))
    · intro v _ hv
      funext z
      simp [bracket, hdc_zero _ _ hv]
  have hda (q : ℕ → ℝ → Torus2 → OneFormVal 𝔤)
      (hq : ∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j → ContinuousOn (Function.uncurry (q j)) s) :
      ContinuousOn (fun z : ℝ × Torus2 => ∑ i : Fin 2, ∑' v : Res,
        ρlin (q v.1.1 z.1 z.2 i) (dh i v.1.2 z)) s := by
    refine continuousOn_finsetSum _ fun i _ => guardsData_continuousOn_resonant (J := J) hθ ?_ ?_
    · intro v
      exact guardsData_continuousOn_bilinear ρlin (hform (hq v.1.1 v.property.1) i)
        ((hh v.1.2 v.property.2.1).2 i)
    · intro v _ hv
      funext z
      simp [hdh_zero _ _ hv]
  have hdiv : ContinuousOn (fun z : ℝ × Torus2 => ∑ i : Fin 2, ∑' v : Res,
      ρlin (dc i v.1.1 z i) (A.quadraticMixed v.1.2 z.1 z.2)) s := by
    refine continuousOn_finsetSum _ fun i _ => guardsData_continuousOn_resonant (J := J) hθ ?_ ?_
    · intro v
      exact guardsData_continuousOn_bilinear ρlin (hform ((hc v.1.1 v.property.1).2 i) i)
        (hqm v.1.2 v.property.2.1)
    · intro v hv _
      funext z
      simp [hdc_zero _ _ hv, LinearMap.zero_apply]
  have hmix (i : Fin 2) : ContinuousOn (fun z : ℝ × Torus2 => ∑' v : Res,
      current (A.quadraticMixed v.1.1 z.1 z.2) (dh i v.1.2 z)) s := by
    refine guardsData_continuousOn_resonant (J := J) hθ ?_ ?_
    · intro v
      exact guardsData_continuousOn_bilinear current (hqm v.1.1 v.property.1)
        ((hh v.1.2 v.property.2.1).2 i)
    · intro v _ hv
      funext z
      simp [hdh_zero _ _ hv]
  have hScale (j : ℕ) (hj : j ∈ I) : lowDyadicScale T ≤ (2 : ℝ) ^ j :=
    (Finset.mem_filter.mp hj).2
  have hConnSum (i : Fin 2) : ContinuousOn (fun z : ℝ × Torus2 =>
      ∑ k ∈ I, A.linearConn k z.1 z.2 i) s :=
    continuousOn_finsetSum _ fun k hk => hform (hc k (hScale k hk)).1 i
  have hHiggsSum : ContinuousOn (fun z : ℝ × Torus2 =>
      ∑ k ∈ I, A.linearHiggs k z.1 z.2) s :=
    continuousOn_finsetSum _ fun k hk => (hh k (hScale k hk)).1
  let b := sigmaSq ρ (((2 : ℝ) ^ m)⁻¹) + cRho ρ (((2 : ℝ) ^ m)⁻¹)
  have hGG := guardsData_continuousOn_oneForm fun i =>
    (casimirGG S (stdOrthonormalBasis ℝ 𝔤)).toContinuousLinearMap.continuous.comp_continuousOn
      (hConnSum i)
  have hGV := guardsData_continuousOn_oneForm fun i => (hmix i).add
    (((casimirGV S (stdOrthonormalBasis ℝ V)).toContinuousLinearMap.continuous.comp_continuousOn
      (hConnSum i)).const_smul (b / 2))
  have hVG := ((casimirVG S (stdOrthonormalBasis ℝ 𝔤)).toContinuousLinearMap.continuous
    |>.comp_continuousOn hHiggsSum).const_smul (b / 2)
  exact ⟨(hlb A.quadraticConn hqc).add (hGG.const_smul b), hlb A.quadraticHiggsCurrent hqh,
    hGV, hda A.quadraticConn hqc, (hda A.quadraticHiggsCurrent hqh).add hVG, hdiv⟩

private theorem guardsData_continuousOn_of_size (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (K₀ : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ ρ : ℝ → ℝ) (m : ℕ)
    (input : EnhancedAnsatz 𝔤 V) (hθ : thetaOf ϰ ≤ 1 / 2)
    (hLc : VanishesEarly T (1 / 16) input.linearConn)
    (hLh : VanishesEarly T (1 / 16) input.linearHiggs)
    (hQc : VanishesEarly T (1 / 16) input.quadraticConn)
    (hQh : VanishesEarly T (1 / 16) input.quadraticHiggsCurrent)
    (hQm : VanishesEarly T (1 / 16) input.quadraticMixed) :
    let D := makeEnhancedData S B ϰ T K₀ χ ρ m input
    let s := Icc (0 : ℝ) T ×ˢ (univ : Set Torus2)
    enhancedDataSize S B ϰ T D < ⊤ →
    ContinuousOn (Function.uncurry (D.derivative.connBracket)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.higgsCurrentBracket)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.mixedCurrent)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.connHiggs)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.higgsCurrentHiggs)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.divConnMixed)) s := by
  intro D s hξ
  let A := D.ansatz
  let α := 1 - 2 * kappaOf ϰ
  let αlin := -kappaOf ϰ
  let qc := solNorm (oneFormAct S.bracket) B T α 0 A.quadraticConn
  let qh := solNorm (oneFormAct S.bracket) B T α 0 A.quadraticHiggsCurrent
  let qm := solNorm (higgsAct S) B T α 0 A.quadraticMixed
  have hlin : modSolNorm (yAct S) B ϰ T αlin A.linear < ⊤ :=
    (enhancedDataSize_linear_and_para_le S B ϰ T D 0 0).1.trans_lt hξ
  obtain ⟨hq₁, hq₂, hq₃⟩ := localFixedPoint_quadratic_le S B T ϰ D
  have hξ₂ : enhancedDataSize S B ϰ T D ^ 2 < ⊤ := by
    exact ENNReal.pow_lt_top_iff.mpr (Or.inl hξ)
  have hQcFin : qc < ⊤ := hq₁.trans_lt hξ₂
  have hQhFin : qh < ⊤ := hq₂.trans_lt hξ₂
  have hQmFin : qm < ⊤ := hq₃.trans_lt hξ₂
  have hC (j : ℕ) : 0 < (1 / 16 : ℝ) / ((2 : ℝ) ^ j) ^ 2 := by positivity
  have hLinBlock (j : ℕ) (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) :=
    ((solNorm_le_iff αlin 0 A.linear).1 (localGuards_solNorm_le_mod S B T ϰ αlin A.linear) j hj)
      |>.trans_lt hlin
  have hFst (j : ℕ) : (fun t x => (A.linear j t x).fst) = A.linearConn j := by
    funext t x
    simp [EnhancedAnsatz.linear, yInl, yInr]
  have hSnd (j : ℕ) : (fun t x => (A.linear j t x).snd) = A.linearHiggs j := by
    funext t x
    simp [EnhancedAnsatz.linear, yInl, yInr]
  apply guardsData_continuousOn_entries S B T ϰ K₀ χ ρ m input hθ
  · intro j hj
    change ContinuousOn (Function.uncurry (A.linearConn j)) s ∧ _
    have hf := (solBlockNorm_y_fst_le S B T αlin 0 ((2 : ℝ) ^ j) (A.linear j)).trans_lt
      (hLinBlock j hj)
    rw [hFst] at hf
    refine guardsData_continuousOn_block (hC j) hf.ne fun t ht he => ?_
    change A.linearConn j t = 0
    by_cases hjm : j ≤ m + 1 <;> simp [A, D, makeEnhancedData, hjm, hLc j hj t ht he]
  · intro j hj
    change ContinuousOn (Function.uncurry (A.linearHiggs j)) s ∧ _
    have hf := (solBlockNorm_y_snd_le S B T αlin 0 ((2 : ℝ) ^ j) (A.linear j)).trans_lt
      (hLinBlock j hj)
    rw [hSnd] at hf
    refine guardsData_continuousOn_block (hC j) hf.ne fun t ht he => ?_
    by_cases hjm : j ≤ m + 1 <;> simp [A, D, makeEnhancedData, hjm, hLh j hj t ht he]
  · intro j hj
    have hf := ((solNorm_le_iff α 0 A.quadraticConn).1 le_rfl j hj).trans_lt hQcFin
    exact (guardsData_continuousOn_block (hC j) hf.ne (hQc j hj)).1
  · intro j hj
    have hf := ((solNorm_le_iff α 0 A.quadraticHiggsCurrent).1 le_rfl j hj).trans_lt hQhFin
    exact (guardsData_continuousOn_block (hC j) hf.ne (hQh j hj)).1
  · intro j hj
    have hf := ((solNorm_le_iff α 0 A.quadraticMixed).1 le_rfl j hj).trans_lt hQmFin
    exact (guardsData_continuousOn_block (hC j) hf.ne (hQm j hj)).1

private theorem guardsData_integrable_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) T ×ˢ univ)) :
    Integrable (Function.uncurry f) ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) := by
  have h := hf.integrableOn_compact (μ := (volume : Measure ℝ).prod (volume : Measure Torus2))
    (isCompact_Icc.prod isCompact_univ)
  have h' := h.mono_set (prod_mono Ioc_subset_Icc_self (Subset.refl (univ : Set Torus2)))
  simpa only [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] using h'

private theorem guardsData_timeRegLrENorm_clm_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (hL : ∀ v, ‖L v‖ₑ ≤ ‖v‖ₑ) {T a : ℝ} {r : ℝ≥0∞}
    {f : ℝ → Torus2 → E} (ha : a < 0)
    (hf : Integrable (Function.uncurry f) ((volume.restrict (Ioc (0 : ℝ) T)).prod volume)) :
    timeRegLrENorm T a r (fun t x => L (f t x)) ≤ timeRegLrENorm T a r f := by
  have hLf : Integrable (Function.uncurry (fun t x => L (f t x)))
      ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) := L.integrable_comp hf
  rw [timeRegLrENorm, ite_eq_left ha, ite_eq_left ⟨hLf.aestronglyMeasurable, hLf.prod_left_ae⟩,
    timeRegLrENorm, ite_eq_left ha, ite_eq_left ⟨hf.aestronglyMeasurable, hf.prod_left_ae⟩]
  let G (t : ℝ) (x : Torus2) := ∫ s in (0 : ℝ)..t, f s x
  let H (t : ℝ) (x : Torus2) := ∫ s in (0 : ℝ)..t, L (f s x)
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : H t =ᵐ[volume] fun x => L (G t x) := by
    filter_upwards [hf.prod_left_ae] with x hx
    have hx' : IntegrableOn (fun s => f s x) (Ioc 0 T) := hx
    exact L.intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (hx'.mono_set (Ioc_subset_Ioc_right ht.2)))
  have hLp (g : Torus2 → E) : eLpNorm (fun x => L (g x)) r volume ≤ eLpNorm g r volume := by
    by_cases hg : AEStronglyMeasurable g volume
    · exact eLpNorm_mono_enorm_ae (L.continuous.comp_aestronglyMeasurable hg)
        (Eventually.of_forall fun x => hL (g x))
    · rw [eLpNorm_of_not_aestronglyMeasurable hg]
      exact le_top
  change timeHolderLrENorm T (1 + a) r H ≤ timeHolderLrENorm T (1 + a) r G
  unfold timeHolderLrENorm
  refine add_le_add (iSup₂_le fun t ht => ?_) (iSup₂_le fun s hs => iSup₂_le fun t ht => ?_)
  · rw [eLpNorm_congr_ae (heq t ht)]
    exact le_iSup₂_of_le t ht (hLp (G t))
  · have ht' : t ∈ Icc (0 : ℝ) T := ⟨hs.1.trans ht.1.le, ht.2⟩
    have hdiff : H t - H s =ᵐ[volume] fun x => L ((G t - G s) x) := by
      filter_upwards [heq t ht', heq s hs] with x htx hsx
      simp only [Pi.sub_apply, map_sub, htx, hsx]
    rw [eLpNorm_congr_ae hdiff]
    refine le_iSup₂_of_le s hs (le_iSup₂_of_le t ht ?_)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (hLp (G t - G s)) le_rfl

private theorem guardsData_forcing_finite (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (K₀ : Kernel) (χ ρ : ℝ → ℝ) (m : ℕ) (input : EnhancedAnsatz 𝔤 V)
    (hθ : 0 < thetaOf ϰ) (hθmax : thetaOf ϰ ≤ 1 / 2) (hr : 1 ≤ ENNReal.ofReal (rOf ϰ))
    (hLc : VanishesEarly T (1 / 16) input.linearConn)
    (hLh : VanishesEarly T (1 / 16) input.linearHiggs)
    (hQc : VanishesEarly T (1 / 16) input.quadraticConn)
    (hQh : VanishesEarly T (1 / 16) input.quadraticHiggsCurrent)
    (hQm : VanishesEarly T (1 / 16) input.quadraticMixed)
    (hD : enhancedDataSize S B ϰ T (makeEnhancedData S B ϰ T K₀ χ ρ m input) < ⊤) :
    let D := makeEnhancedData S B ϰ T K₀ χ ρ m input
    Integrable (Function.uncurry (dataRowForcing D))
      ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) ∧
    timeRegLrENorm T (-thetaOf ϰ) (ENNReal.ofReal (rOf ϰ)) (dataRowForcing D) ≠ ⊤ := by
  intro D
  let s := Icc (0 : ℝ) T ×ˢ (univ : Set Torus2)
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    guardsData_continuousOn_of_size S B T ϰ K₀ χ ρ m input hθmax hLc hLh hQc hQh hQm hD
  let A := D.derivative
  let f₁ := fun t x => yInl (V := V) (A.connBracket t x)
  let f₂ := fun t x => yInl (V := V) (A.higgsCurrentBracket t x)
  let f₃ := fun t x => yInl (V := V) (A.mixedCurrent t x)
  let f₄ := fun t x => yInr (𝔤 := 𝔤) (A.connHiggs t x)
  let f₅ := fun t x => yInr (𝔤 := 𝔤) (A.higgsCurrentHiggs t x)
  let f₆ := fun t x => yInr (𝔤 := 𝔤) (A.divConnMixed t x)
  have hEq : dataRowForcing D = f₁ + f₂ + (2 : ℝ) • f₃ +
      ((2 : ℝ) • f₄ + (2 : ℝ) • f₅ + (-2 : ℝ) • f₆) := by
    funext t x
    simp [dataRowForcing, A, f₁, f₂, f₃, f₄, f₅, f₆, sub_eq_add_neg]
  rw [hEq]
  constructor
  · have hc₁ := (yInl (𝔤 := 𝔤) (V := V)).continuous.comp_continuousOn h₁
    have hc₂ := (yInl (𝔤 := 𝔤) (V := V)).continuous.comp_continuousOn h₂
    have hc₃ := (yInl (𝔤 := 𝔤) (V := V)).continuous.comp_continuousOn h₃
    have hc₄ := (yInr (𝔤 := 𝔤) (V := V)).continuous.comp_continuousOn h₄
    have hc₅ := (yInr (𝔤 := 𝔤) (V := V)).continuous.comp_continuousOn h₅
    have hc₆ := (yInr (𝔤 := 𝔤) (V := V)).continuous.comp_continuousOn h₆
    exact guardsData_integrable_of_continuousOn
      (((hc₁.add hc₂).add (hc₃.const_smul (2 : ℝ))).add
        (((hc₄.const_smul (2 : ℝ)).add (hc₅.const_smul (2 : ℝ))).add (hc₆.const_smul (-2 : ℝ))))
  let a := -thetaOf ϰ
  let r := ENNReal.ofReal (rOf ϰ)
  let N := timeRegLrENorm (E := Y) T a r
  let Nc := timeRegLrENorm (E := OneFormVal 𝔤) T a r
  let Nh := timeRegLrENorm (E := V) T a r
  have hl (u : OneFormVal 𝔤) : ‖yInl (V := V) u‖ₑ ≤ ‖u‖ₑ := by
    change ‖WithLp.toLp 2 (u, (0 : V))‖ₑ ≤ _
    simp only [enorm_eq_nnnorm, WithLp.nnnorm_toLp_inl, le_refl]
  have hh (v : V) : ‖yInr (𝔤 := 𝔤) v‖ₑ ≤ ‖v‖ₑ := by
    change ‖WithLp.toLp 2 ((0 : OneFormVal 𝔤), v)‖ₑ ≤ _
    simp only [enorm_eq_nnnorm, WithLp.nnnorm_toLp_inr, le_refl]
  have hNc {f : ℝ → Torus2 → OneFormVal 𝔤} (hf : ContinuousOn (Function.uncurry f) s) :
      N (fun t x => yInl (V := V) (f t x)) ≤ Nc f :=
    guardsData_timeRegLrENorm_clm_le _ hl (neg_neg_of_pos hθ)
      (guardsData_integrable_of_continuousOn hf)
  have hNh {f : ℝ → Torus2 → V} (hf : ContinuousOn (Function.uncurry f) s) :
      N (fun t x => yInr (𝔤 := 𝔤) (f t x)) ≤ Nh f :=
    guardsData_timeRegLrENorm_clm_le _ hh (neg_neg_of_pos hθ)
      (guardsData_integrable_of_continuousOn hf)
  have hAdd {f g} (hf : N f ≠ ⊤) (hg : N g ≠ ⊤) : N (f + g) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf, hg⟩) (timeRegLrENorm_add_le T a hr f g)
  have hSmul (c : ℝ) {f} (hf : N f ≠ ⊤) : N (c • f) ≠ ⊤ := by
    dsimp only [N]
    rw [timeRegLrENorm_smul]
    exact ENNReal.mul_ne_top (by simp [enorm_eq_nnnorm]) hf
  let M := Nc A.connBracket + Nc A.higgsCurrentBracket + Nc A.mixedCurrent +
    Nh A.connHiggs + Nh A.higgsCurrentHiggs + Nh A.divConnMixed
  have hM : M ^ (1 / 3 : ℝ) ≤ enhancedDataSize S B ϰ T D :=
    (le_add_left le_rfl).trans (le_self_add.trans (le_self_add.trans le_self_add))
  have hm := ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num : 0 < (1 / 3 : ℝ))).1
    (hM.trans_lt hD)).ne
  dsimp only [M] at hm
  simp only [ENNReal.add_ne_top] at hm
  obtain ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩ := hm
  exact hAdd (hAdd (hAdd (ne_top_of_le_ne_top ha (hNc h₁)) (ne_top_of_le_ne_top hb (hNc h₂)))
      (hSmul _ (ne_top_of_le_ne_top hc (hNc h₃))))
    (hAdd (hAdd (hSmul _ (ne_top_of_le_ne_top hd (hNh h₄)))
      (hSmul _ (ne_top_of_le_ne_top he (hNh h₅)))) (hSmul _ (ne_top_of_le_ne_top hf (hNh h₆))))

private noncomputable def localGuards_countertermMap (S : YMHSetting n 𝔤 V) : Y →ₗ[ℝ] Y :=
  let fst := (WithLp.fstL 2 ℝ (OneFormVal 𝔤) V).toLinearMap
  let snd := (WithLp.sndL 2 ℝ (OneFormVal 𝔤) V).toLinearMap
  let slots : Y →ₗ[ℝ] (Fin 2 → 𝔤) := LinearMap.pi fun a =>
    (-(1 / (8 * Real.pi)) : ℝ) •
      (casimirGV S (stdOrthonormalBasis ℝ V)).comp ((PiLp.projₗ 2 (fun _ => 𝔤) a).comp fst)
  (yInl : OneFormVal 𝔤 →L[ℝ] Y).toLinearMap.comp
      ((WithLp.linearEquiv 2 ℝ (Fin 2 → 𝔤)).symm.toLinearMap.comp slots) +
    (yInr : V →L[ℝ] Y).toLinearMap.comp ((-S.mass.toLinearMap).comp snd)

private theorem localGuards_resonant_summable {E : Type*} [NormedAddCommGroup E]
    {T θ : ℝ} {J : ℕ} (hθ : θ ≤ 1 / 2) (f : ResonantPairs T θ → E)
    (hz : ∀ v, J < v.1.2 → f v = 0) :
    Summable (fun v => ‖f v‖) := by
  classical
  let s := ((Finset.range (2 * J + 1)) ×ˢ (Finset.range (J + 1))).preimage
    (Subtype.val : ResonantPairs T θ → ℕ × ℕ) Subtype.val_injective.injOn
  refine summable_of_ne_finset_zero (s := s) fun v hv => ?_
  have hc : J < v.1.2 := by
    by_contra! h
    have h' := (paracontrolled_resonant_cap hθ v).1 h
    exact hv (by simp [s, Nat.lt_succ_of_le h, Nat.lt_succ_of_le h'])
  rw [hz v hc, norm_zero]

private theorem localGuards_tailRows (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
        {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {g Wd Wr : Blocks},
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
        IsCovHeatKernelCurv S S.bracket T B q → IsCovHeatKernel (higgsAct S) T B p →
        VanishesEarly T (1 / 16) g → VanishesEarly T (1 / 16) Wd →
        VanishesEarly T (1 / 16) Wr →
        modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) g ≠ ⊤ →
        solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ) Wd ≠ ⊤ →
        solNorm (yAct S) B T (reg1Of ϰ + kappaOf ϰ) (-reg1Of ϰ - 2 * kappaOf ϰ) Wd ≠ ⊤ →
        solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) Wr ≠ ⊤ →
        let θ := thetaOf ϰ
        let K := yKernel q p
        let W := fun j t x => Wd j t x + Wr j t x
        localMapPairGuards S B T ϰ K χ
          (fun v : LowHighPairs T θ => stochasticLowPairForcing S B g W v.1.1 v.1.2) ∧
        localMapPairGuards S B T ϰ K χ
          (fun v : NonresonantPairs T θ => nonresonantPairForcing S B g W v.1.1 v.1.2) ∧
        localMapPairGuards S B T ϰ K χ
          (fun v : AdmissiblePairs T => remainderPairForcing S B W Wd v.1.1 v.1.2) := by
  filter_upwards [nlStochasticLow_bilinear_le S, nlNonres_bilinear_le S,
    nlRemainders_bilinear_le S] with C₀ hSL hNR hRem
  filter_upwards [hSL, hNR, hRem] with ϰ estSL estNR estRem
  intro χ hχ T A₀ B q p g Wd Wr hT hTmax hFlow hLoss hq hp hg hWd hWr hmod hd₄ hd₅ hRemFin θ K W
  have hc : (0 : ℝ) < 1 / 16 := by norm_num
  have hlin := ne_top_of_le_ne_top hmod (localGuards_solNorm_le_mod S B T ϰ (-kappaOf ϰ) g)
  refine ⟨?_, ?_, ?_⟩
  · apply localGuards_pair_sum (S := S) (F := fun i (v : LowHighPairs T θ) t x =>
      (specificWhite S i + specificBlack S i + specificPhi S i).flip
        (linDeriv S B g i v.1.1 t x) (W v.1.2 t x))
    · exact fun v => stochasticLowPairForcing_eq_sum S B g W v.1.1 v.1.2
    intro i
    obtain ⟨C, _, h⟩ := estSL _ (stochasticLowPairMap_equivariant S i) χ hχ (1 / 16) hc
    exact (h (U := g) (Wd := Wd) (Wr := Wr) hT hTmax hFlow hLoss hp hq hg hWd hWr i).2
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlin)
        (ENNReal.add_ne_top.mpr ⟨hd₄, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hRemFin⟩))
  · apply localGuards_pair_sum (S := S) (F := fun i (v : NonresonantPairs T θ) t x =>
      (specificWhite S i + specificBlack S i + specificPhi S i)
        (g v.1.1 t x) (linDeriv S B W i v.1.2 t x))
    · exact fun v => nonresonantPairForcing_eq_sum S B g W v.1.1 v.1.2
    intro i
    obtain ⟨C, _, h⟩ := estNR _ (nonresonantPairMap_equivariant S i) χ hχ (1 / 16) hc
    exact (h (U := g) (Wd := Wd) (Wr := Wr) hT hTmax hFlow hLoss hp hq hg hWd hWr i).2
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmod)
        (ENNReal.add_ne_top.mpr ⟨hd₄, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hRemFin⟩))
  · let Q (i : Fin 2) := specificWhite S i + specificBlack S i + specificPhi S i
    apply localGuards_pair_sum (S := S) (F := fun i (v : AdmissiblePairs T) t x =>
      Q i (W v.1.1 t x) (linDeriv S B W i v.1.2 t x) -
        Q i (Wd v.1.1 t x) (linDeriv S B Wd i v.1.2 t x))
    · exact fun v => remainderPairForcing_eq_sum S B W Wd v.1.1 v.1.2
    intro i
    obtain ⟨C, _, h⟩ := estRem _ (nonresonantPairMap_equivariant S i) χ hχ (1 / 16) hc
    exact (h hT hTmax hFlow hLoss hp hq hWd hWr i).2
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          hRemFin) (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hd₄, hd₅⟩,
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top hRemFin⟩))

private theorem localGuards_rows (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128),
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {ρ : ℝ → ℝ} (m : ℕ)
          (input : EnhancedAnsatz 𝔤 V)
          (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
          (u : LocalUnknowns 𝔤 V) {R : ℝ≥0∞},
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
          detBlockSize S B T ϰ Sd hd ≠ ⊤ → R ≠ ⊤ → u ∈ localBall S B T ϰ R (1 / 16) →
          let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
          enhancedDataSize S B ϰ T D ≠ ⊤ →
          localMapGuards S B T ϰ χ q p ρ m D Sd hd u := by
  filter_upwards [nlXterms_bilinear_le S, nlDataRow_le S, paracontrolled_specific_one S,
    paracontrolled_specific_two S, paracontrolled_specific_three S,
    paracontrolled_specific_four S, nlYHighHigh_bilinear_le S, nlTotalDerivative_bilinear_le S,
    localGuards_tailRows S,
    nlPower_trilinear_le S, nlCounterterm_linear_le S]
    with C₀ fX fData fOne fTwo fThree fFour fHH fTD fTail fPow fCt
  filter_upwards [fX, fData, fOne, fTwo, fThree, fFour, fHH, fTD, fTail,
    fPow, fCt, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 64)]
    with ϰ estX estData estOne estTwo estThree estFour estHH estTD estTail estPow estCt hϰ
  clear fX fData fOne fTwo fThree fFour fHH fTD fTail fPow fCt
  intro χ hχ
  obtain ⟨T₁, hT₁, hT₁max, estOne⟩ := estOne χ hχ
  obtain ⟨T₂, hT₂, _, estTwo⟩ := estTwo χ hχ
  obtain ⟨T₃, hT₃, _, estThree⟩ := estThree χ hχ
  obtain ⟨T₄, hT₄, _, estFour⟩ := estFour χ hχ
  let T₀ := min (min T₁ T₂) (min T₃ T₄)
  refine ⟨T₀, ⟨lt_min (lt_min hT₁ hT₂) (lt_min hT₃ hT₄),
    (min_le_left _ _).trans ((min_le_left _ _).trans hT₁max)⟩, ?_⟩
  intro T A₀ B q p' p ρ m input Sd hd u R hρ hT hTT hFlow hLoss hq hp' hp
    hLc hLh hQc hQh hQm hSd hhd hDet hR hu D hD
  obtain ⟨⟨hTT₁, hTT₂⟩, hTT₃, hTT₄⟩ :
      (T ≤ T₁ ∧ T ≤ T₂) ∧ T ≤ T₃ ∧ T ≤ T₄ := by simpa only [T₀, le_min_iff] using hTT
  have hTmax := hTT₁.trans hT₁max
  have hTle : T ≤ 1 := hTmax.trans (by norm_num)
  have hc : (0 : ℝ) < 1 / 16 := by norm_num
  let J := m + 1
  let K := yKernel q p
  let g := D.ansatz.linear
  let Wd := localDetY Sd hd
  let Wr := localRemY D u
  let W := localW Sd hd D u
  let Ys := localSmoothY u
  let Ws := localDetSmoothY Sd hd u
  let β := 1 - reg1Of ϰ
  let η := -lambdaOf ϰ
  let ηd := -1 + reg1Of ϰ - kappaOf ϰ
  let κ := kappaOf ϰ
  let θ := thetaOf ϰ
  have hϰle : ϰ ≤ 1 := by linarith [hϰ.2]
  have hθpos : 0 < θ := pow_pos hϰ.1 _
  have hθ : θ ≤ 1 / 2 := by
    have hp : thetaOf ϰ ≤ ϰ := pow_le_of_le_one hϰ.1.le hϰle (by decide)
    exact hp.trans (by linarith [hϰ.2])
  have hr := ENNReal.one_le_ofReal.mpr (one_le_rOf hϰ.1 hϰle)
  have hηd : ηd ≤ η := by
    have hreg : reg1Of ϰ ≤ ϰ := pow_le_of_le_one hϰ.1.le hϰle (by decide)
    have hlam : lambdaOf ϰ ≤ ϰ := pow_le_of_le_one hϰ.1.le hϰle (by decide)
    have hκ : 0 ≤ κ := pow_nonneg hϰ.1.le _
    dsimp [η, ηd]
    linarith [hϰ.2]
  obtain ⟨hg, hWd, hWr⟩ := localGuards_early S B T ϰ χ ρ m (yKernel p' p) input Sd hd u
    hLc hLh hQc hQh hQm hSd hhd hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2
  have hEarlyY : VanishesEarly T (1 / 16) Ys := by
    intro j _ t _ he
    have hout : ¬ lowDyadicScale T ≤ (2 : ℝ) ^ j ∨
        t ≤ (1 / 16 : ℝ) / ((2 : ℝ) ^ j) ^ 2 ∨ T < t := Or.inr (Or.inl he.le)
    funext x
    simp [Ys, localSmoothY, hu.2.2.2.2.1 j t hout, hu.2.2.2.2.2 j t hout]
  have hEarlyW (j : ℕ) (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) (t : ℝ)
      (ht : t ∈ Ioc (0 : ℝ) T) (he : t < (1 / 16 : ℝ) / ((2 : ℝ) ^ j) ^ 2) :
      W j t = 0 := by
    change localDetY Sd hd j t + localRemY D u j t = 0
    rw [hWd j hj t (Ioc_subset_Icc_self ht) he, hWr j hj t (Ioc_subset_Icc_self ht) he, add_zero]
  have hmod := ne_top_of_le_ne_top hD (enhancedDataSize_linear_and_para_le S B ϰ T D 0 0).1
  have hlin := ne_top_of_le_ne_top hmod (localGuards_solNorm_le_mod S B T ϰ (-κ) g)
  have hdist := ne_top_of_le_ne_top hR hu.1
  obtain ⟨hRem, hSmooth⟩ := localFixedPoint_remainder_smooth_le S B hTle hϰ.1 hϰ.2 D u
  have hrem := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top hD),
      ENNReal.mul_ne_top (by simp) hdist⟩) hRem
  have hsm := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hdist) hSmooth
  have hRemFin : solNorm (yAct S) B T β η Wr ≠ ⊤ :=
    ne_top_of_le_ne_top hrem (localGuards_pairNorm_le S B T β η _ _)
  have hYSFin : solNorm (yAct S) B T (1 + reg2Of ϰ) η Ys ≠ ⊤ :=
    ne_top_of_le_ne_top hsm (localGuards_pairNorm_le S B T _ _ _ _)
  have hdFin (z : ℝ × ℝ) (hz : z ∈ localGuards_pairs ϰ) :
      solNorm (yAct S) B T z.1 z.2 Wd ≠ ⊤ :=
    ne_top_of_le_ne_top hDet (localGuards_detNorm_le S B T ϰ z.1 z.2 Sd hd hz)
  have hd₀ := hdFin (2 * κ, -3 * κ) (by simp [localGuards_pairs, κ])
  have hd₁ := hdFin (1 - 3 * κ, -1 + 2 * κ) (by simp [localGuards_pairs, κ])
  have hd₂ := hdFin (1 + 2 * κ, -1 - 3 * κ) (by simp [localGuards_pairs, κ])
  have hd₃ := hdFin (lambdaOf ϰ - κ, η) (by simp [localGuards_pairs, κ, η])
  have hd₄ := hdFin (β, ηd) (by simp [localGuards_pairs, β, ηd])
  have hd₅ := hdFin (reg1Of ϰ + κ, -reg1Of ϰ - 2 * κ) (by simp [localGuards_pairs, κ])
  have hd₆ := hdFin (5 * κ, η) (by simp [localGuards_pairs, κ, η])
  dsimp only [localMapGuards]
  have hX (Q : Fin 2 → Bilin) (hQ : ∀ i, IsYEquivariant S (Q i)) (i : Fin 2) :
      nlNorm (yAct S) B K χ T (-1 - reg1Of ϰ) 0 (localGuards_X_directionForcing S B T θ J g W Q i)
        ≠ ⊤ := by
    obtain ⟨C, _, h⟩ := estX (Q i) (hQ i) χ hχ (1 / 16) hc
    refine ne_top_of_le_ne_top ?_ (h J hT hTmax hFlow hLoss hp hq hg hWd hWr i)
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmod)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hd₀, hd₁⟩,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hRemFin⟩)
  have hXsum (Q : Fin 2 → Bilin) (hQ : ∀ i, IsYEquivariant S (Q i)) :
      nlNorm (yAct S) B K χ T (-1 - reg1Of ϰ) 0
        (∑ i, localGuards_X_directionForcing S B T θ J g W Q i) ≠ ⊤ := by
    rw [Fin.sum_univ_two]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hX Q hQ 0, hX Q hQ 1⟩)
      (nlNorm_add_le K χ _ _ _ _)
  obtain ⟨eWhite, eBlack, eHiggs⟩ := localGuards_X_forcings_eq_sum S B T θ J g W
  have hWfin : solNorm (yAct S) B T β ηd W ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hd₄, ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hRemFin)
      (solNorm_le_rpow_mul_of_eta_le hT hηd β Wr)⟩) (solNorm_add_le β ηd Wd Wr)
  have hPara (C : ℝ) : ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
      solNorm (yAct S) B T β ηd W * enhancedDataSize S B ϰ T D ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hWfin)
      (ENNReal.pow_ne_top hD)
  obtain ⟨hSL, hNR, hRemPair⟩ := estTail χ hχ (g := g) (Wd := Wd) (Wr := Wr)
    hT hTmax hFlow hLoss hq hp hg hWd hWr hmod hd₄ hd₅ hRemFin
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSL, hNR, hRemPair, ?_⟩
  · rw [eWhite]
    exact hXsum _ (specific_equivariant S).1
  · rw [eBlack]
    exact hXsum _ (specific_equivariant S).2.1
  · rw [eHiggs]
    exact hXsum _ (specific_equivariant S).2.2.1
  · obtain ⟨C, _, h⟩ := estData χ hχ
    obtain ⟨hInt, hn⟩ := guardsData_forcing_finite S B T ϰ (yKernel p' p) χ ρ m input
      hθpos hθ hr hLc hLh hQc hQh hQm hD.lt_top
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hn)
      (h _ hT hTmax hFlow hLoss hp (Or.inl hq) hInt)
  · obtain ⟨C, _, h⟩ := estOne (1 / 16) hc
    exact ne_top_of_le_ne_top (hPara C) (h m input hρ hT hTT₁ hFlow hLoss hq hp' hp hEarlyW)
  · obtain ⟨C, _, h⟩ := estTwo (1 / 16) hc
    exact ne_top_of_le_ne_top (hPara C) (h m input hρ hT hTT₂ hFlow hLoss hq hp' hp hEarlyW)
  · obtain ⟨C, _, h⟩ := estThree (1 / 16) hc
    exact ne_top_of_le_ne_top (hPara C) (h m input hρ hT hTT₃ hFlow hLoss hq hp' hp hEarlyW)
  · obtain ⟨C, _, h⟩ := estFour (1 / 16) hc
    exact ne_top_of_le_ne_top (hPara C) (h m input hρ hT hTT₄ hFlow hLoss hq hp' hp hEarlyW)
  · let L := ∑ i : Fin 4, localPowerTensorMap S i
    obtain ⟨C, _, h⟩ := estPow L χ hχ (1 / 16) hc
    rw [localPowerRow_eq_wickCubic]
    have hh := h (U := g) (Wd := Wd) (Wr := Wr) (sigmaSq ρ (((2 : ℝ) ^ m)⁻¹)) J
      hT hTmax hFlow hLoss hp (Or.inl hq) hWd hWr
    have hXfin :
        modSolNorm (yAct S) B ϰ T (-κ) g +
          timeRegLrENorm T (-κ) (ENNReal.ofReal (rOf ϰ)) D.powerTwo ^ (1 / 2 : ℝ) +
          timeRegLrENorm T (-3 * κ / 2) (ENNReal.ofReal (rOf ϰ)) D.powerThree ^ (1 / 3 : ℝ) ≠ ⊤ :=
      ne_top_of_le_ne_top hD (by
        unfold enhancedDataSize
        refine add_le_add (add_le_add ?_ le_rfl) le_rfl
        repeat' (first | exact le_rfl | apply le_add_right))
    dsimp only [L] at hh
    simp only [LinearMap.sum_apply, ← Finset.sum_sub_distrib] at hh
    refine ne_top_of_le_ne_top ?_ hh
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.add_ne_top.mpr ⟨hXfin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hRemFin⟩))
      (ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr ⟨hXfin,
        ENNReal.add_ne_top.mpr ⟨hd₆, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hRemFin⟩⟩))
  · obtain ⟨C, _, h⟩ := estCt (localGuards_countertermMap S) χ hχ
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hmod, hd₆⟩,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hRemFin⟩))
      (h (U := g) (Wd := Wd) (Wr := Wr) J hT hTmax hFlow hLoss hp (Or.inl hq))
  · apply localGuards_pair_sum (S := S) (F := fun i (v : ResonantPairs T θ) t x =>
      (specificOutputOne S i + specificOutputTwo S i +
        specificOutputThree S i + specificOutputFour S i).flip
          (linDeriv S B g i v.1.1 t x) (Ws v.1.2 t x))
    · exact fun v => highHighPairForcing_eq_sum S B g Ws v.1.1 v.1.2
    intro i k hk
    obtain ⟨C, _, h⟩ := estHH _ (highHighPairMap_equivariant S i) χ hχ (1 / 16) hc
    have hh := h (U := g) (Wd := Wd) (Wr := Ys) hT hTmax hFlow hLoss hp hq hg hWd hEarlyY i
    obtain ⟨hf, _, hs, _⟩ := hh.2
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlin)
        (ENNReal.add_ne_top.mpr ⟨hd₂, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYSFin⟩)) k hk
    exact ⟨hf, hs⟩
  · apply localGuards_pair_sum (S := S) (F := fun i (v : ResonantPairs T θ) t x =>
      covD (yAct S) (B t) i (fun y => totalDerivativeMap S i (g v.1.1 t y) (W v.1.2 t y)) x)
    · intro v
      have hgC := schauderSliceC1_of_solBlockNorm_lt_top S hFlow.2.1
        (lt_of_le_of_lt ((solNorm_le_iff (-κ) 0 g).1 le_rfl _ v.2.1) hlin.lt_top)
      have hdC := schauderSliceC1_of_solBlockNorm_lt_top S hFlow.2.1
        (lt_of_le_of_lt ((solNorm_le_iff (lambdaOf ϰ - κ) η Wd).1 le_rfl _ v.2.2.1) hd₃.lt_top)
      have hrC := schauderSliceC1_of_solBlockNorm_lt_top S hFlow.2.1
        (lt_of_le_of_lt ((solNorm_le_iff β η Wr).1 le_rfl _ v.2.2.1) hRemFin.lt_top)
      exact totalDerivativePairForcing_eq_sum S B g W _ _ hgC fun t ht => (hdC t ht).add (hrC t ht)
    intro i
    obtain ⟨C, _, h⟩ := estTD _ (totalDerivativeMap_equivariant S i) χ hχ (1 / 16) hc
    exact (h (U := g) (Wd := Wd) (Wr := Wr) hT hTmax hFlow hLoss hp hq hg hWd hWr i).2
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlin)
        (ENNReal.add_ne_top.mpr ⟨hd₃, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hRemFin⟩))
  · intro t ht x
    have hβ : 0 < β := sub_pos.mpr (pow_lt_one₀ hϰ.1.le (by linarith [hϰ.2]) (by decide))
    have hG (i : Fin 2) (j : ℕ) (hj : J < j) : linDeriv S B D.ansatz.linear i j t x = 0 := by
      have hgj : D.ansatz.linear j t = 0 := by
        rw [(makeEnhancedData_linear_cap S B ϰ T (yKernel p' p) χ ρ m input).1]
        simp only [xStructureCappedBlocks, ite_eq_right (show ¬ j ≤ m + 1 from hj.not_ge),
          Pi.zero_apply]
      simp [linDeriv, hgj, covD, torusPartial]
    have hWdSum := xStructure_weighted_reconstruction_summable (yAct S) hT hTmax
      (mul_pos (by norm_num : (0 : ℝ) < 5) (pow_pos hϰ.1 _ : 0 < κ)) Wd hd₆.lt_top ht x
    refine ⟨?_, hWdSum, fun i => ?_, fun i => ?_, ?_, ?_⟩
    · have hWrSum := xStructure_weighted_reconstruction_summable (yAct S) hT hTmax
        hβ Wr hRemFin.lt_top ht x
      exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _)
        (hWdSum.add hWrSum)
    all_goals apply localGuards_resonant_summable (J := J) hθ
    all_goals intro v hv
    all_goals simp [fun i => hG i _ hv]

/-- Internal (AQ6). The T6 data and a deterministic solution with the T6 finiteness
properties give the map guards throughout every supported ball of finite radius. -/
theorem localMap_guards_on_ball_blockwise (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128),
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V}
          {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {ρ : ℝ → ℝ}
          {C : ℝ → Torus2 → OneFormVal 𝔤} {H v : ℝ → Torus2 → V} {R : ℝ≥0∞}
          (m : ℕ) (input : EnhancedAnsatz 𝔤 V),
          ρ ∈ mollifierClass →
          0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel (oneFormAct S.bracket) T B p' →
          IsCovHeatKernel (higgsAct S) T B p →
          IsHiggsDataSplit (rOf ϰ) H₀ h₀ Hrough₀ →
          VanishesEarly T (1 / 16) input.linearConn →
          VanishesEarly T (1 / 16) input.linearHiggs →
          VanishesEarly T (1 / 16) input.quadraticConn →
          VanishesEarly T (1 / 16) input.quadraticHiggsCurrent →
          VanishesEarly T (1 / 16) input.quadraticMixed →
          covHolderNorm (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) T B Hrough₀ < ⊤ →
          IsDeterministicSystemSol S T B C H H₀ →
          deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ →
          deterministicContinuityNorm (higgsAct S) B T (kappaOf ϰ) H < ⊤ →
          IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T B H₀ v →
          let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
          let Sd := deterministicConnBlocks S B q χ C H
          let hd := deterministicHiggsBlocks S B p χ C H v
          enhancedDataSize S B ϰ T D ≠ ⊤ →
          R ≠ ⊤ → ∀ u ∈ localBall S B T ϰ R (1 / 16),
            localMapGuards S B T ϰ χ q p ρ m D Sd hd u := by
  filter_upwards [localGuards_rows S, solNorm_cutoff_covHeatPropagation_le S,
    solNorm_dyadicDuhamel_connectionForce_le S, solNorm_dyadicDuhamel_higgsForce_le S] with
    C₀ hRows hLin hConn hHiggs
  filter_upwards [hRows, hLin, hConn, hHiggs, Ioo_mem_nhdsGT
    (by norm_num : (0 : ℝ) < 1 / 64)] with ϰ hRows hLin hConn hHiggs hϰ
  intro χ hχ
  obtain ⟨T₀, hT₀, hRows⟩ := hRows χ hχ
  refine ⟨T₀, hT₀, ?_⟩
  intro T A₀ B H₀ Hrough₀ h₀ q p' p ρ C H v R m input hρ hT hTT hFlow hLoss hq hp' hp hSplit
    hLc hLh hQc hQh hQm hRough hSol hC hH hv D Sd hd hD hR u hu
  have hTmax := hTT.trans hT₀.2
  have hLossFin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLoss
  have hκ : kappaOf ϰ ≤ 1 := pow_le_one₀ hϰ.1.le (by linarith [hϰ.2])
  have hDet : detBlockSize S B T ϰ Sd hd ≠ ⊤ := by
    change ((localGuards_pairs ϰ).map fun z =>
      solNorm (oneFormAct S.bracket) B T z.1 z.2 Sd +
        solNorm (higgsAct S) B T z.1 z.2 hd).sum ≠ ⊤
    have finite_sum (l : List ℝ≥0∞) (hl : ∀ x ∈ l, x ≠ ⊤) : l.sum ≠ ⊤ := by
      induction l with
      | nil => simp
      | cons x l ih =>
        exact ENNReal.add_ne_top.mpr ⟨hl x (by simp), ih fun y hy => hl y (by simp [hy])⟩
    apply finite_sum
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hα, hη, hαη⟩ := localGuards_pair_range hϰ.1 hϰ.2 hz
    obtain ⟨Kl, _, lin⟩ := hLin χ hχ z.1 z.2 hη hαη
    obtain ⟨Kc, _, conn⟩ := hConn χ hχ z.1 z.2 hα hη (by linarith)
    obtain ⟨Kh, _, higgs⟩ := hHiggs χ hχ z.1 z.2 hα hη hαη
    have hc := conn (C := C) (H := H) hT hTmax hFlow hq hp hSol
    have hh := higgs (C := C) (H := H) hT hTmax hFlow hq hp hSol
    have hl := lin (v := v) hT hTmax hFlow hLossFin hSplit hRough hv
    refine ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ?_ hc,
      ne_top_of_le_ne_top ?_ ((solNorm_add_le _ _ _ _).trans (add_le_add hl hh))⟩ <;>
      repeat' first
      | exact ENNReal.ofReal_ne_top
      | exact hLossFin
      | exact hC.ne
      | exact hH.ne
      | exact hRough.ne
      | exact hSplit.1.eLpNorm_lt_top.ne
      | apply ENNReal.add_ne_top.mpr
        constructor
      | apply ENNReal.mul_ne_top
      | apply ENNReal.pow_ne_top
  exact hRows m input Sd hd u hρ hT hTT hFlow hLoss hq hp' hp hLc hLh hQc hQh hQm
    (deterministicConnBlocks_vanishesEarly S B q hχ C H T)
    (deterministicHiggsBlocks_vanishesEarly S B p hχ C H v T) hDet hR hu hD

/-- Internal (T7, AQ6). The blockwise cutoff solutions converge with the uniform
remainder bounds, and every cutoff solution satisfies the map guards. -/
theorem localMap_fixedPoints_tendsto_guarded_blockwise (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ in 𝓝[>] (2 : ℝ), ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ χ ∈ dyadicCutoffClass, ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ K : ℝ, 0 < K ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V}
          {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {ρ : ℝ → ℝ}
          (input : ℕ → EnhancedAnsatz 𝔤 V),
          ρ ∈ mollifierClass →
          0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel (oneFormAct S.bracket) T B p' →
          IsCovHeatKernel (higgsAct S) T B p →
          IsHiggsDataSplit (rOf ϰ) H₀ h₀ Hrough₀ →
          (∀ m, VanishesEarly T (1 / 16) (input m).linearConn) →
          (∀ m, VanishesEarly T (1 / 16) (input m).linearHiggs) →
          (∀ m, VanishesEarly T (1 / 16) (input m).quadraticConn) →
          (∀ m, VanishesEarly T (1 / 16) (input m).quadraticHiggsCurrent) →
          (∀ m, VanishesEarly T (1 / 16) (input m).quadraticMixed) →
          let κ := kappaOf ϰ
          let A := eLpNorm h₀ (ENNReal.ofReal (rOf ϰ)) volume
          let Rr := covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀
          let D := fun m : ℕ => makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m (input m)
          max A Rr ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)) →
          (⨆ m, enhancedDataSize S B ϰ T (D m)) ≤ ENNReal.ofReal (T ^ (-lambda1Of ϰ)) →
          Tendsto (fun mm : ℕ × ℕ => enhancedDataDistance S B ϰ T (D mm.1) (D mm.2))
            atTop (𝓝 0) →
          ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V),
            IsDeterministicSystemSol S T B C H H₀ ∧
            deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
            deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ ∧
            (∃ v : ℝ → Torus2 → V,
              IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T B H₀ v) ∧
            ∀ v : ℝ → Torus2 → V,
              IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T B H₀ v →
              let Sd := deterministicConnBlocks S B q χ C H
              let hd := deterministicHiggsBlocks S B p χ C H v
              let Rad := ENNReal.ofReal (T ^ (-(1 / γ₀) - lambda2Of ϰ))
              ∃ (u : ℕ → LocalUnknowns 𝔤 V) (uLim : LocalUnknowns 𝔤 V),
                (∀ m, u m ∈ localBall S B T ϰ Rad (1 / 16) ∧
                  localMap S B T ϰ χ q p ρ m (D m) Sd hd (u m) = u m ∧
                  localMapGuards S B T ϰ χ q p ρ m (D m) Sd hd (u m)) ∧
                Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0
                  ((u m).xWhite + (u m).xBlack - (uLim.xWhite + uLim.xBlack))) atTop (𝓝 0) ∧
                Tendsto (fun m => solNorm (higgsAct S) B T (1 - reg1Of ϰ) 0
                  ((u m).xHiggs - uLim.xHiggs)) atTop (𝓝 0) ∧
                Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 + reg2Of ϰ)
                  (-lambdaOf ϰ) ((u m).yConn - uLim.yConn)) atTop (𝓝 0) ∧
                Tendsto (fun m => solNorm (higgsAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
                  ((u m).yHiggs - uLim.yHiggs)) atTop (𝓝 0) ∧
                ∀ m,
                  (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
                      ‖∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j},
                        ((D m).ansatz.quadraticConn j t x +
                          (D m).ansatz.quadraticHiggsCurrent j t x + (u m).xWhite j t x +
                          (u m).xBlack j t x + (u m).yConn j t x)‖ₑ) +
                    (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
                      ‖∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j},
                        ((D m).ansatz.quadraticMixed j t x + (u m).xHiggs j t x +
                          (u m).yHiggs j t x)‖ₑ) ≤
                    ENNReal.ofReal K *
                      ENNReal.ofReal (T ^ ((1 - lambdaOf ϰ) / 2 - 1 / γ₀ - lambda2Of ϰ)) ∧
                  solNorm (oneFormAct S.bracket) B T (1 - lambdaOf ϰ) 0
                      ((D m).ansatz.quadraticConn + (D m).ansatz.quadraticHiggsCurrent +
                        (u m).xWhite + (u m).xBlack + (u m).yConn) +
                    solNorm (higgsAct S) B T (1 - lambdaOf ϰ) 0
                      ((D m).ansatz.quadraticMixed + (u m).xHiggs + (u m).yHiggs) ≤
                    ENNReal.ofReal K * ENNReal.ofReal (T ^ (-(1 / γ₀) - lambda2Of ϰ)) := by
  filter_upwards [localMap_fixedPoints_tendsto_blockwise S, localMap_guards_on_ball_blockwise S]
    with C₀ hT7 hGuard
  filter_upwards [hT7] with γ₀ hT7
  filter_upwards [hT7, hGuard] with ϰ hT7 hGuard
  intro χ hχ
  obtain ⟨T₁, hT₁, K, hK, hT7⟩ := hT7 χ hχ
  obtain ⟨T₂, hT₂, hGuard⟩ := hGuard χ hχ
  refine ⟨min T₁ T₂, ⟨lt_min hT₁.1 hT₂.1, (min_le_left _ _).trans hT₁.2⟩, K, hK, ?_⟩
  intro T A₀ B H₀ Hrough₀ h₀ q p' p ρ input hρ hT hTT hFlow hLoss hq hp' hp hSplit
    hLc hLh hQc hQh hQm κ A Rr D hData hSize hCauchy
  obtain ⟨C, H, hSol, hNS, hNh, hProp, h⟩ :=
    hT7 input hρ hT (hTT.trans (min_le_left _ _)) hFlow hLoss hq hp' hp hSplit
      hLc hLh hQc hQh hQm hData hSize hCauchy
  refine ⟨C, H, hSol, hNS, hNh, hProp, ?_⟩
  intro v hv Sd hd Rad
  obtain ⟨u, uLim, hFix, hLim⟩ := h v hv
  refine ⟨u, uLim, fun m => ⟨(hFix m).1, (hFix m).2, ?_⟩, hLim⟩
  have hRr := ((le_max_right A Rr).trans hData).trans_lt ENNReal.ofReal_lt_top
  have hSize' := ((le_iSup (fun m => enhancedDataSize S B ϰ T (D m)) m).trans hSize).trans_lt
    ENNReal.ofReal_lt_top
  exact hGuard m (input m) hρ hT (hTT.trans (min_le_right _ _)) hFlow hLoss hq hp' hp hSplit
    (hLc m) (hLh m) (hQc m) (hQh m) (hQm m) hRr hSol hNS hNh hv hSize'.ne
    ENNReal.ofReal_ne_top (u m) (hFix m).1

end YangMillsGlobal.Proofs
