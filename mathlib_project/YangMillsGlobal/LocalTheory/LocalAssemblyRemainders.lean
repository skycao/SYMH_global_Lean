/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section8.LocalPropMain
public import YangMillsGlobal.LocalTheory.LocalClosedReconstruction

import YangMillsGlobal.Frozen.Section7.SolDifferentRegularitiesWeights
import YangMillsGlobal.LocalTheory.LocalMainGuardsTwo
import YangMillsGlobal.LocalTheory.LocalFixedPoint
import YangMillsGlobal.LocalTheory.SolutionNormSeries
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.WeightedSpaces

/-!
# Closed reconstruction of the local remainders

The connection and Higgs remainder blocks converge in one unweighted solution norm.
Their early support gives continuous reconstructions with zero initial trace.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

private theorem tendsto_zero_of_nonneg_le {ι : Type*} {l : Filter ι} {f g : ι → ℝ≥0∞}
    (hle : ∀ i, f i ≤ g i) (hg : Tendsto g l (𝓝 0)) : Tendsto f l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => bot_le) hle

section Limit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤} {T α η : ℝ}


omit [FiniteDimensional ℝ 𝔤] in
private theorem tendsto_solNorm_add_sub {f g : ℕ → ℕ → ℝ → Torus2 → E}
    {v w : ℕ → ℝ → Torus2 → E}
    (hf : Tendsto (fun m => solNorm act B T α η (f m - v)) atTop (𝓝 0))
    (hg : Tendsto (fun m => solNorm act B T α η (g m - w)) atTop (𝓝 0)) :
    Tendsto (fun m => solNorm act B T α η (f m + g m - (v + w))) atTop (𝓝 0) := by
  refine tendsto_zero_of_nonneg_le (fun m => ?_) (by simpa only [add_zero] using hf.add hg)
  rw [add_sub_add_comm]
  exact solNorm_add_le α η _ _

private theorem tendsto_unweighted_smooth {lam reg c : ℝ} (hlam : 0 ≤ lam) (hreg : 0 ≤ reg)
    (hc : 0 < c) (hT : 0 < T) (hT' : T ≤ 1 / 128)
    {f : ℕ → ℕ → ℝ → Torus2 → E} {v : ℕ → ℝ → Torus2 → E}
    (hs : ∀ m, IsLocalBlockSupported T c (f m))
    (hf : Tendsto (fun m => solNorm act B T (1 + reg) (-lam) (f m - v)) atTop (𝓝 0)) :
    Tendsto (fun m => solNorm act B T (1 - lam) 0 (f m - v)) atTop (𝓝 0) := by
  have hneg : -lam ≤ 0 := neg_nonpos.mpr hlam
  obtain ⟨C, hC⟩ := Section7Draft.sol_different_regularities_weights
    (𝔤 := 𝔤) (E := E) (α₁ := 1 - lam) (α₂ := 1 + reg) (η₁ := 0) (η₂ := -lam)
    le_rfl hneg (by linarith) hneg hc
  let weight := ENNReal.ofReal C *
    ENNReal.ofReal (T ^ ((1 + reg + -lam - (1 - lam + 0)) / 2))
  have hweight : weight ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hEarly (j : ℕ) (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j)
      (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (htc : t < c / ((2 : ℝ) ^ j) ^ 2) :
      v j t = 0 := by
    funext x
    let scale := ENNReal.ofReal (t ^ (-lam / 2)) *
      ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-(1 + reg)))
    have hscale : scale ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hlim : Tendsto (fun _ : ℕ => ‖v j t x‖ₑ) atTop (𝓝 0) := by
      refine tendsto_zero_of_nonneg_le (fun m => ?_)
        (by simpa only [mul_zero] using ENNReal.Tendsto.const_mul hf (Or.inr hscale))
      have hpoint := enorm_spaceTimeDerivativeWord_le_weightedWordSup (act := act) (B := B)
        (-lam) (f m j - v j) [] ht x
      have hword := weightedWordSup_le_scaled_solBlockNorm act B
        (T := T) (α := 1 + reg) (η := -lam) (M := (2 : ℝ) ^ j) (by positivity)
        (f m j - v j) [] (by simp [parabolicOrder])
      calc
        ‖v j t x‖ₑ ≤ ENNReal.ofReal (t ^ (-lam / 2)) *
            weightedWordSup act B T (-lam) (f m j - v j) [] := by
          simpa [spaceTimeDerivativeWord, hs m j t (Or.inr (Or.inl htc.le))] using hpoint
        _ ≤ _ := by
          rw [show scale = _ from rfl, mul_assoc]
          apply mul_le_mul_right
          simpa [parabolicOrder, ← Pi.sub_apply] using hword.trans
            (mul_le_mul_right ((solNorm_le_iff (1 + reg) (-lam) (f m - v)).1 le_rfl j hj) _)
    exact enorm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim)
  refine tendsto_zero_of_nonneg_le (fun m => ?_)
    (by simpa only [mul_zero] using ENNReal.Tendsto.const_mul hf (Or.inr hweight))
  refine (solNorm_le_iff (1 - lam) 0 _).2 fun j hj => ?_
  have hearly (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (htc : t < c / ((2 : ℝ) ^ j) ^ 2) :
      (f m - v) j t = 0 := by
    simp only [Pi.sub_apply, hs m j t (Or.inr (Or.inl htc.le)), hEarly j hj t ht htc, sub_zero]
  exact (hC act B T j ((f m - v) j) hT hT' hj hearly).trans
    (mul_le_mul_right ((solNorm_le_iff (1 + reg) (-lam) _).1 le_rfl j hj) weight)

end Limit

private theorem remainder_regularity_order {ϰ : ℝ} (hϰ : ϰ ∈ Ioo (0 : ℝ) (1 / 64)) :
    1 - lambdaOf ϰ ≤ 1 - 2 * kappaOf ϰ ∧ 1 - lambdaOf ϰ ≤ 1 - reg1Of ϰ := by
  have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  have hregLambda : reg1Of ϰ ≤ lambdaOf ϰ :=
    pow_le_pow_of_le_one hϰ.1.le hϰ₁ (by decide)
  have hκreg : 2 * kappaOf ϰ ≤ reg1Of ϰ := by
    have hreg : reg1Of ϰ ≤ ϰ := pow_le_of_le_one hϰ.1.le hϰ₁ (by decide)
    change 2 * ϰ ^ 64 ≤ ϰ ^ 32
    rw [show ϰ ^ (64 : ℕ) = (ϰ ^ (32 : ℕ)) ^ (2 : ℕ) by rw [← pow_mul]]
    change 2 * (reg1Of ϰ) ^ 2 ≤ reg1Of ϰ
    rw [pow_two, ← mul_assoc]
    exact mul_le_of_le_one_left (pow_nonneg hϰ.1.le _) (by linarith only [hreg, hϰ.2])
  exact ⟨sub_le_sub_left (hκreg.trans hregLambda) 1, sub_le_sub_left hregLambda 1⟩

omit [FiniteDimensional ℝ 𝔤] in
private theorem tendsto_solNorm_weaken {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤} {T α α' : ℝ}
    {f : ℕ → ℕ → ℝ → Torus2 → E} (hT : T ≤ 1) (hα : α ≤ α')
    (hf : Tendsto (fun m => solNorm act B T α' 0 (f m)) atTop (𝓝 0)) :
    Tendsto (fun m => solNorm act B T α 0 (f m)) atTop (𝓝 0) :=
  tendsto_zero_of_nonneg_le (fun _ => localFixedPoint_solNorm_le act B hT hα le_rfl _) hf

private theorem tendsto_local_remainders (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T ϰ : ℝ}
    (hT : 0 < T) (hT' : T ≤ 1 / 128) (hϰ : ϰ ∈ Ioo (0 : ℝ) (1 / 64))
    (D : ℕ → EnhancedData 𝔤 V) (u : ℕ → LocalUnknowns 𝔤 V) (uLim : LocalUnknowns 𝔤 V)
    (qcLim qhLim : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (qmLim : ℕ → ℝ → Torus2 → V)
    (hqcLim : Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 - 2 * kappaOf ϰ) 0
      ((D m).ansatz.quadraticConn - qcLim)) atTop (𝓝 0))
    (hqhLim : Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 - 2 * kappaOf ϰ) 0
      ((D m).ansatz.quadraticHiggsCurrent - qhLim)) atTop (𝓝 0))
    (hqmLim : Tendsto (fun m => solNorm (higgsAct S) B T (1 - 2 * kappaOf ϰ) 0
      ((D m).ansatz.quadraticMixed - qmLim)) atTop (𝓝 0))
    (hx : Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0
      ((u m).xWhite + (u m).xBlack - (uLim.xWhite + uLim.xBlack))) atTop (𝓝 0))
    (hh : Tendsto (fun m => solNorm (higgsAct S) B T (1 - reg1Of ϰ) 0
      ((u m).xHiggs - uLim.xHiggs)) atTop (𝓝 0))
    (hy : Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 + reg2Of ϰ)
      (-lambdaOf ϰ) ((u m).yConn - uLim.yConn)) atTop (𝓝 0))
    (hz : Tendsto (fun m => solNorm (higgsAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
      ((u m).yHiggs - uLim.yHiggs)) atTop (𝓝 0))
    (hys : ∀ m, IsLocalBlockSupported T (1 / 16) (u m).yConn)
    (hzs : ∀ m, IsLocalBlockSupported T (1 / 16) (u m).yHiggs) :
    Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 - lambdaOf ϰ) 0
      ((D m).ansatz.quadraticConn + (D m).ansatz.quadraticHiggsCurrent +
        (u m).xWhite + (u m).xBlack + (u m).yConn -
        (qcLim + qhLim + uLim.xWhite + uLim.xBlack + uLim.yConn))) atTop (𝓝 0) ∧
    Tendsto (fun m => solNorm (higgsAct S) B T (1 - lambdaOf ϰ) 0
      ((D m).ansatz.quadraticMixed + (u m).xHiggs + (u m).yHiggs -
        (qmLim + uLim.xHiggs + uLim.yHiggs))) atTop (𝓝 0) := by
  let Ac := oneFormAct S.bracket
  let Ah := higgsAct S
  let a := 1 - lambdaOf ϰ
  let Qc (m : ℕ) := (D m).ansatz.quadraticConn
  let Qh (m : ℕ) := (D m).ansatz.quadraticHiggsCurrent
  let Qm (m : ℕ) := (D m).ansatz.quadraticMixed
  have hT₁ : T ≤ 1 := hT'.trans (by norm_num)
  obtain ⟨haQ, hax⟩ := remainder_regularity_order hϰ
  have hlam : 0 ≤ lambdaOf ϰ := pow_nonneg hϰ.1.le _
  have hreg : 0 ≤ reg2Of ϰ := pow_nonneg hϰ.1.le _
  let Rc (m : ℕ) := Qc m + Qh m + (u m).xWhite + (u m).xBlack + (u m).yConn
  let Rh (m : ℕ) := Qm m + (u m).xHiggs + (u m).yHiggs
  let RcLim := qcLim + qhLim + uLim.xWhite + uLim.xBlack + uLim.yConn
  let RhLim := qmLim + uLim.xHiggs + uLim.yHiggs
  have hqc := tendsto_solNorm_weaken (act := Ac) (B := B) hT₁ haQ
    (f := fun m => Qc m - qcLim) hqcLim
  have hqh := tendsto_solNorm_weaken (act := Ac) (B := B) hT₁ haQ
    (f := fun m => Qh m - qhLim) hqhLim
  have hqm := tendsto_solNorm_weaken (act := Ah) (B := B) hT₁ haQ
    (f := fun m => Qm m - qmLim) hqmLim
  have hx' := tendsto_solNorm_weaken (act := Ac) (B := B) hT₁ hax
    (f := fun m => (u m).xWhite + (u m).xBlack - (uLim.xWhite + uLim.xBlack)) hx
  have hh' := tendsto_solNorm_weaken (act := Ah) (B := B) hT₁ hax
    (f := fun m => (u m).xHiggs - uLim.xHiggs) hh
  have hy' := tendsto_unweighted_smooth (act := Ac) (B := B) (c := 1 / 16)
    (f := fun m => (u m).yConn) (v := uLim.yConn) hlam hreg (by norm_num) hT hT' hys hy
  have hz' := tendsto_unweighted_smooth (act := Ah) (B := B) (c := 1 / 16)
    (f := fun m => (u m).yHiggs) (v := uLim.yHiggs) hlam hreg (by norm_num) hT hT' hzs hz
  have hq := tendsto_solNorm_add_sub (f := Qc) (v := qcLim) (g := Qh) (w := qhLim) hqc hqh
  have hcLim : Tendsto (fun m => solNorm Ac B T a 0 (Rc m - RcLim)) atTop (𝓝 0) := by
    as_aux_lemma =>
      have hqx := tendsto_solNorm_add_sub (f := fun m => Qc m + Qh m) (v := qcLim + qhLim)
        (g := fun m => (u m).xWhite + (u m).xBlack) (w := uLim.xWhite + uLim.xBlack) hq hx'
      have h := tendsto_solNorm_add_sub
        (f := fun m => Qc m + Qh m + ((u m).xWhite + (u m).xBlack))
        (v := qcLim + qhLim + (uLim.xWhite + uLim.xBlack))
        (g := fun m => (u m).yConn) (w := uLim.yConn) hqx hy'
      simpa only [Rc, RcLim, ← add_assoc] using h
  have hhLim : Tendsto (fun m => solNorm Ah B T a 0 (Rh m - RhLim)) atTop (𝓝 0) := by
    have hqx := tendsto_solNorm_add_sub (f := Qm) (v := qmLim)
      (g := fun m => (u m).xHiggs) (w := uLim.xHiggs) hqm hh'
    exact tendsto_solNorm_add_sub (f := fun m => Qm m + (u m).xHiggs)
      (v := qmLim + uLim.xHiggs) (g := fun m => (u m).yHiggs) (w := uLim.yHiggs) hqx hz'
  exact ⟨hcLim, hhLim⟩

/-- Internal. Reconstruct the cutoff and limiting remainders on the closed cylinder. -/
theorem localAssembly_exists_closedRemainders (S : YMHSetting n 𝔤 V) :
  ∀ {B : ℝ → Torus2 → Conn} {T ϰ : ℝ} {Rad : ℝ≥0∞}
    (D : ℕ → EnhancedData 𝔤 V) (u : ℕ → LocalUnknowns 𝔤 V) (uLim : LocalUnknowns 𝔤 V)
    (qc qh : ℕ → ℝ → Torus2 → Conn) (qm : ℕ → ℝ → Torus2 → V),
    let Ac := oneFormAct S.bracket
    let Ah := higgsAct S
    let α := 1 - lambdaOf ϰ
    let Rc := fun m => (D m).ansatz.quadraticConn + (D m).ansatz.quadraticHiggsCurrent +
      (u m).xWhite + (u m).xBlack + (u m).yConn
    let Rh := fun m => (D m).ansatz.quadraticMixed + (u m).xHiggs + (u m).yHiggs
    let RcLim := qc + qh + uLim.xWhite + uLim.xBlack + uLim.yConn
    let RhLim := qm + uLim.xHiggs + uLim.yHiggs
    0 < T → T ≤ 1 / 128 → ϰ ∈ Ioo (0 : ℝ) (1 / 64) →
    (∀ m, u m ∈ localBall S B T ϰ Rad (1 / 16)) →
    (∀ m, VanishesEarly T (1 / 16) (D m).ansatz.quadraticConn ∧
      VanishesEarly T (1 / 16) (D m).ansatz.quadraticHiggsCurrent ∧
      VanishesEarly T (1 / 16) (D m).ansatz.quadraticMixed) →
    (∀ m, solNorm Ac B T α 0 (Rc m) + solNorm Ah B T α 0 (Rh m) < ⊤) →
    solNorm Ac B T α 0 RcLim + solNorm Ah B T α 0 RhLim < ⊤ →
    Tendsto (fun m => solNorm Ac B T (1 - 2 * kappaOf ϰ) 0
      ((D m).ansatz.quadraticConn - qc)) atTop (𝓝 0) →
    Tendsto (fun m => solNorm Ac B T (1 - 2 * kappaOf ϰ) 0
      ((D m).ansatz.quadraticHiggsCurrent - qh)) atTop (𝓝 0) →
    Tendsto (fun m => solNorm Ah B T (1 - 2 * kappaOf ϰ) 0
      ((D m).ansatz.quadraticMixed - qm)) atTop (𝓝 0) →
    Tendsto (fun m => solNorm Ac B T (1 - reg1Of ϰ) 0
      ((u m).xWhite + (u m).xBlack - (uLim.xWhite + uLim.xBlack))) atTop (𝓝 0) →
    Tendsto (fun m => solNorm Ah B T (1 - reg1Of ϰ) 0
      ((u m).xHiggs - uLim.xHiggs)) atTop (𝓝 0) →
    Tendsto (fun m => solNorm Ac B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
      ((u m).yConn - uLim.yConn)) atTop (𝓝 0) →
    Tendsto (fun m => solNorm Ah B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
      ((u m).yHiggs - uLim.yHiggs)) atTop (𝓝 0) →
    ∃ (RA : ℕ → C(Icc (0 : ℝ) T × Torus2, Conn))
      (RH : ℕ → C(Icc (0 : ℝ) T × Torus2, V))
      (RALim : C(Icc (0 : ℝ) T × Torus2, Conn))
      (RHLim : C(Icc (0 : ℝ) T × Torus2, V)),
      (∀ x (ht : (0 : ℝ) ∈ Icc 0 T),
        (∀ m, RA m (⟨0, ht⟩, x) = 0 ∧ RH m (⟨0, ht⟩, x) = 0) ∧
        RALim (⟨0, ht⟩, x) = 0 ∧ RHLim (⟨0, ht⟩, x) = 0) ∧
      (∀ z : Icc (0 : ℝ) T × Torus2, 0 < (z.1 : ℝ) →
        ∀ m, HasSum (fun j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} =>
          Rc m j z.1 z.2) (RA m z) ∧
          HasSum (fun j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} =>
            Rh m j z.1 z.2) (RH m z)) ∧
      Tendsto RA atTop (𝓝 RALim) ∧ Tendsto RH atTop (𝓝 RHLim) := by
  intro B T ϰ Rad D u uLim qc qh qm Ac Ah α Rc Rh RcLim RhLim
    hT hShort hϰ hu hQuad hFinite hFiniteLim hqc hqh hqm hx hh hy hz
  have hα : 0 < α := by
    change 0 < 1 - ϰ ^ (4 : ℕ)
    exact sub_pos.mpr (pow_lt_one₀ hϰ.1.le (hϰ.2.trans (by norm_num)) (by decide))
  have hc : (0 : ℝ) < 1 / 16 := by norm_num
  have hyc (m : ℕ) := (hu m).2.2.2.2.1
  have hyh (m : ℕ) := (hu m).2.2.2.2.2
  have hRc (m : ℕ) : VanishesEarly T (1 / 16) (Rc m) := by
    intro j hj t ht hearly
    have hs : ¬ lowDyadicScale T ≤ (2 : ℝ) ^ j ∨
        t ≤ (1 / 16) / ((2 : ℝ) ^ j) ^ 2 ∨ T < t := Or.inr (Or.inl hearly.le)
    simp only [Rc, Pi.add_apply, (hQuad m).1 j hj t ht hearly, (hQuad m).2.1 j hj t ht hearly,
      (hu m).2.1 j t hs, (hu m).2.2.1 j t hs, hyc m j t hs, add_zero]
  have hRh (m : ℕ) : VanishesEarly T (1 / 16) (Rh m) := by
    intro j hj t ht hearly
    have hs : ¬ lowDyadicScale T ≤ (2 : ℝ) ^ j ∨
        t ≤ (1 / 16) / ((2 : ℝ) ^ j) ^ 2 ∨ T < t := Or.inr (Or.inl hearly.le)
    simp only [Rh, Pi.add_apply, (hQuad m).2.2 j hj t ht hearly, (hu m).2.2.2.1 j t hs,
      hyh m j t hs, add_zero]
  obtain ⟨hConvA, hConvH⟩ :=
    tendsto_local_remainders S hT hShort hϰ D u uLim qc qh qm hqc hqh hqm hx hh hy hz hyc hyh
  obtain ⟨RA, RALim, hZeroA, hSumA, hLimA⟩ :=
    exists_closedCylinder_blockReconstruction Ac B T α (1 / 16) Rc RcLim hT hShort hα hc hRc
      (fun m => lt_of_le_of_lt le_self_add (hFinite m))
      (lt_of_le_of_lt le_self_add hFiniteLim) hConvA
  obtain ⟨RH, RHLim, hZeroH, hSumH, hLimH⟩ :=
    exists_closedCylinder_blockReconstruction Ah B T α (1 / 16) Rh RhLim hT hShort hα hc hRh
      (fun m => lt_of_le_of_lt le_add_self (hFinite m))
      (lt_of_le_of_lt le_add_self hFiniteLim) hConvH
  exact ⟨RA, RH, RALim, RHLim,
    fun x ht => ⟨fun m => ⟨(hZeroA x ht).1 m, (hZeroH x ht).1 m⟩,
      (hZeroA x ht).2, (hZeroH x ht).2⟩,
    fun z hz m => ⟨(hSumA z hz).1 m, (hSumH z hz).1 m⟩, hLimA, hLimH⟩

end YangMillsGlobal.Proofs

end
