/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Params.Lambda2Of
public import YangMillsGlobal.Frozen.Params.RoughDataWeightOf
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Section5.IsHiggsDataSplit
public import YangMillsGlobal.Frozen.Section8.EnhancedDataDistance
public import YangMillsGlobal.Frozen.Section8.MakeEnhancedData
public import YangMillsGlobal.LocalTheory.LocalMap

import Mathlib.Order.Filter.AtTopBot.Prod
import YangMillsGlobal.Frozen.Section7.SolDifferentRegularitiesWeights
import YangMillsGlobal.LocalTheory.FixedPoint
import YangMillsGlobal.LocalTheory.LocalFixedPoint
import YangMillsGlobal.LocalTheory.LocalMainBlockwise
import YangMillsGlobal.LocalTheory.SolutionNormSeries

/-!
# Remainder estimates at the limit of the blockwise local map

The three quadratic families converge in their solution norms. The two component-sum
remainder bounds of `Yang-Mills_Global.tex` L9218–9235 pass to the limit with the same constant.
This prepares author question AQ4 option (b) for the blockwise map. This internal result
is never reported as the source result.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem tendsto_zero_of_nonneg_le {ι : Type*} {l : Filter ι} {f g : ι → ℝ≥0∞}
    (hle : ∀ i, f i ≤ g i) (hg : Tendsto g l (𝓝 0)) : Tendsto f l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => bot_le) hle

section Limit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤} {T α η : ℝ}

private theorem exists_quadraticLimit [FiniteDimensional ℝ E] {R : ℝ≥0}
    (hB : ∀ t ∈ Ioc (0 : ℝ) T, ∃ C : ℝ, ∀ x : Torus2, ‖B t x‖ ≤ C)
    {f : ℕ → ℕ → ℝ → Torus2 → E}
    (hR : ∀ m, solNorm act B T α 0 (f m) ≤ R)
    (hCauchy : Tendsto (fun mm : ℕ × ℕ => solNorm act B T α 0 (f mm.1 - f mm.2))
      (atTop ×ˢ atTop) (𝓝 0)) :
    ∃ v : ℕ → ℝ → Torus2 → E,
      Tendsto (fun m => solNorm act B T α 0 (f m - v)) atTop (𝓝 0) := by
  obtain ⟨v, _, _, hv⟩ := exists_tendsto_of_cauchy_solNormBall
    (ι := Unit) (E := fun _ => E) (fun _ => act) (fun _ => α) (fun _ => 0)
    (c := 0) hB (u := fun m _ => f m) (fun m _ => hR m)
    (fun _ _ _ _ ht ht' => False.elim ((not_le_of_gt ht.1) (by simpa only [zero_div] using ht')))
    (by simpa only [iSup_unique] using hCauchy)
  exact ⟨v (), by simpa only [iSup_unique] using hv⟩

omit [FiniteDimensional ℝ 𝔤] in
private theorem tendsto_solNorm_add_sub {f g : ℕ → ℕ → ℝ → Torus2 → E}
    {v w : ℕ → ℝ → Torus2 → E}
    (hf : Tendsto (fun m => solNorm act B T α η (f m - v)) atTop (𝓝 0))
    (hg : Tendsto (fun m => solNorm act B T α η (g m - w)) atTop (𝓝 0)) :
    Tendsto (fun m => solNorm act B T α η (f m + g m - (v + w))) atTop (𝓝 0) := by
  refine tendsto_zero_of_nonneg_le (fun m => ?_) (by simpa only [add_zero] using hf.add hg)
  rw [add_sub_add_comm]
  exact solNorm_add_le α η _ _

omit [FiniteDimensional ℝ 𝔤] in
private theorem solNorm_limit_le_add_error (f v : ℕ → ℝ → Torus2 → E) :
    solNorm act B T α η v ≤ solNorm act B T α η f + solNorm act B T α η (f - v) := by
  have hsub : solNorm act B T α η (v - f) = solNorm act B T α η (f - v) := by
    unfold solNorm
    refine iSup_congr fun j => iSup_congr fun _ => ?_
    simpa only [Pi.sub_apply, neg_sub] using
      (solBlockNorm_neg (act := act) (B := B) (T := T) α η ((2 : ℝ) ^ j) (f j - v j))
  simpa only [add_comm f (v - f), sub_add_cancel, hsub] using
    (solNorm_add_le (act := act) (B := B) (T := T) α η f (v - f))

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

private noncomputable def reconstructionSup (T : ℝ)
    (f : ℕ → ℝ → Torus2 → E) : ℝ≥0∞ :=
  ⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
    ‖∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, f j t x‖ₑ

omit [FiniteDimensional ℝ 𝔤] in
private theorem tendsto_reconstructionSup {lam : ℝ} (hlam : lam < 1)
    (hT : 0 < T) (hT' : T ≤ 1 / 128) {f : ℕ → ℕ → ℝ → Torus2 → E}
    (hf : Tendsto (fun m => solNorm act B T (1 - lam) 0 (f m)) atTop (𝓝 0)) :
    Tendsto (fun m => reconstructionSup T (f m)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := iSup_enorm_tsum_le_rpow_mul_solNorm (𝔤 := 𝔤) (E := E) hlam
  let M := ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lam) / 2))
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  exact tendsto_zero_of_nonneg_le (fun m => hC act B T (f m) hT hT')
    (by simpa only [mul_zero] using ENNReal.Tendsto.const_mul hf (Or.inr hM))

omit [FiniteDimensional ℝ 𝔤] in
private theorem reconstructionSup_limit_le_add_error [FiniteDimensional ℝ E]
    {lam : ℝ} (hlam : lam < 1) (hT : 0 < T) (hT' : T ≤ 1 / 128)
    (f v : ℕ → ℝ → Torus2 → E)
    (hf : solNorm act B T (1 - lam) 0 f ≠ ⊤)
    (hv : solNorm act B T (1 - lam) 0 v ≠ ⊤) :
    reconstructionSup T v ≤ reconstructionSup T f + reconstructionSup T (f - v) := by
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  have hfs := (summable_norm_reconstruction_of_solNorm_ne_top hT hT' hlam f hf ht x).of_norm
  have hvs := (summable_norm_reconstruction_of_solNorm_ne_top hT hT' hlam v hv ht x).of_norm
  have htsum :
      (∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, (f - v) j t x) =
        (∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, f j t x) -
        (∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, v j t x) :=
    hfs.tsum_sub hvs
  have hle (w : ℕ → ℝ → Torus2 → E) :
      ‖∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, w j t x‖ₑ ≤
        reconstructionSup T w :=
    le_iSup₂_of_le t ht (le_iSup (fun y => ‖∑' j : {j : ℕ //
      lowDyadicScale T ≤ (2 : ℝ) ^ j}, w j t y‖ₑ) x)
  refine le_trans ?_ (add_le_add (hle f) (hle (f - v)))
  rw [htsum]
  let a := ∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, f j t x
  let b := ∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, v j t x
  simpa only [sub_sub_cancel] using
    (show ‖a - (a - b)‖ₑ ≤ ‖a‖ₑ + ‖a - b‖ₑ from enorm_sub_le)

end Limit

/-- Internal. The size and Cauchy bounds on the enhanced data give all three quadratic limits. -/
theorem enhancedData_quadraticLimits (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T ϰ : ℝ} (D : ℕ → EnhancedData 𝔤 V)
    (hB : ∀ t ∈ Ioc (0 : ℝ) T, ∃ C : ℝ, ∀ x : Torus2, ‖B t x‖ ≤ C)
    (hSize : (⨆ m, enhancedDataSize S B ϰ T (D m)) ≤ ENNReal.ofReal (T ^ (-lambda1Of ϰ)))
    (hCauchy : Tendsto (fun mm : ℕ × ℕ => enhancedDataDistance S B ϰ T (D mm.1) (D mm.2))
      atTop (𝓝 0)) :
    ∃ (qc qh : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (qm : ℕ → ℝ → Torus2 → V),
      Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 - 2 * kappaOf ϰ) 0
        ((D m).ansatz.quadraticConn - qc)) atTop (𝓝 0) ∧
      Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 - 2 * kappaOf ϰ) 0
        ((D m).ansatz.quadraticHiggsCurrent - qh)) atTop (𝓝 0) ∧
      Tendsto (fun m => solNorm (higgsAct S) B T (1 - 2 * kappaOf ϰ) 0
        ((D m).ansatz.quadraticMixed - qm)) atTop (𝓝 0) := by
  let Ac := oneFormAct S.bracket
  let Ah := higgsAct S
  let aQ := 1 - 2 * kappaOf ϰ
  let Qc (m : ℕ) := (D m).ansatz.quadraticConn
  let Qh (m : ℕ) := (D m).ansatz.quadraticHiggsCurrent
  let Qm (m : ℕ) := (D m).ansatz.quadraticMixed
  let r := Real.toNNReal (T ^ (-lambda1Of ϰ)) ^ 2
  have hR (m : ℕ) : enhancedDataSize S B ϰ T (D m) ^ 2 ≤ (r : ℝ≥0∞) := by
    rw [ENNReal.coe_pow]
    exact pow_le_pow_left' ((le_iSup _ m).trans hSize) _
  have hBound (m : ℕ) := localFixedPoint_quadratic_le S B T ϰ (D m)
  have hCauchySq : Tendsto
      (fun mm : ℕ × ℕ => enhancedDataDistance S B ϰ T (D mm.1) (D mm.2) ^ 2)
      (atTop ×ˢ atTop) (𝓝 0) := by
    rw [prod_atTop_atTop_eq]
    simpa only [pow_two, mul_zero] using
      ENNReal.Tendsto.mul hCauchy (Or.inr ENNReal.zero_ne_top)
        hCauchy (Or.inr ENNReal.zero_ne_top)
  have hDiff (mm : ℕ × ℕ) :
      solNorm Ac B T aQ 0 (Qc mm.1 - Qc mm.2) ≤
        enhancedDataDistance S B ϰ T (D mm.1) (D mm.2) ^ 2 ∧
      solNorm Ac B T aQ 0 (Qh mm.1 - Qh mm.2) ≤
        enhancedDataDistance S B ϰ T (D mm.1) (D mm.2) ^ 2 ∧
      solNorm Ah B T aQ 0 (Qm mm.1 - Qm mm.2) ≤
        enhancedDataDistance S B ϰ T (D mm.1) (D mm.2) ^ 2 := by
    let d := D mm.1
    let d' := D mm.2
    let Δ : EnhancedData 𝔤 V :=
      { ansatz :=
          { linearConn := d.ansatz.linearConn - d'.ansatz.linearConn
            linearHiggs := d.ansatz.linearHiggs - d'.ansatz.linearHiggs
            quadraticConn := d.ansatz.quadraticConn - d'.ansatz.quadraticConn
            quadraticHiggsCurrent := d.ansatz.quadraticHiggsCurrent -
              d'.ansatz.quadraticHiggsCurrent
            quadraticMixed := d.ansatz.quadraticMixed - d'.ansatz.quadraticMixed }
        derivative :=
          { connBracket := d.derivative.connBracket - d'.derivative.connBracket
            higgsCurrentBracket := d.derivative.higgsCurrentBracket -
              d'.derivative.higgsCurrentBracket
            mixedCurrent := d.derivative.mixedCurrent - d'.derivative.mixedCurrent
            connHiggs := d.derivative.connHiggs - d'.derivative.connHiggs
            higgsCurrentHiggs := d.derivative.higgsCurrentHiggs -
              d'.derivative.higgsCurrentHiggs
            divConnMixed := d.derivative.divConnMixed - d'.derivative.divConnMixed }
        paracontrolled := d.paracontrolled - d'.paracontrolled
        powerTwo := d.powerTwo - d'.powerTwo
        powerThree := d.powerThree - d'.powerThree }
    exact localFixedPoint_quadratic_le S B T ϰ Δ
  obtain ⟨qcLim, hqcLim⟩ := exists_quadraticLimit hB
    (fun m => (hBound m).1.trans (hR m))
    (tendsto_zero_of_nonneg_le (fun mm => (hDiff mm).1) hCauchySq)
  obtain ⟨qhLim, hqhLim⟩ := exists_quadraticLimit hB
    (fun m => (hBound m).2.1.trans (hR m))
    (tendsto_zero_of_nonneg_le (fun mm => (hDiff mm).2.1) hCauchySq)
  obtain ⟨qmLim, hqmLim⟩ := exists_quadraticLimit hB
    (fun m => (hBound m).2.2.trans (hR m))
    (tendsto_zero_of_nonneg_le (fun mm => (hDiff mm).2.2) hCauchySq)
  exact ⟨qcLim, qhLim, qmLim, hqcLim, hqhLim, hqmLim⟩

private theorem limit_remainder_component_bounds (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T lam : ℝ}
    (hlam₁ : lam < 1) (hT : 0 < T) (hT' : T ≤ 1 / 128)
    {Rc : ℕ → ℕ → ℝ → Torus2 → OneFormVal 𝔤} {RcLim : ℕ → ℝ → Torus2 → OneFormVal 𝔤}
    {Rh : ℕ → ℕ → ℝ → Torus2 → V} {RhLim : ℕ → ℝ → Torus2 → V}
    {supBound normBound : ℝ≥0∞} (hFin : normBound ≠ ⊤)
    (hcLim : Tendsto (fun m =>
      solNorm (oneFormAct S.bracket) B T (1 - lam) 0 (Rc m - RcLim)) atTop (𝓝 0))
    (hhLim : Tendsto (fun m =>
      solNorm (higgsAct S) B T (1 - lam) 0 (Rh m - RhLim)) atTop (𝓝 0))
    (hCutoff : ∀ m, reconstructionSup T (Rc m) + reconstructionSup T (Rh m) ≤ supBound ∧
      solNorm (oneFormAct S.bracket) B T (1 - lam) 0 (Rc m) +
        solNorm (higgsAct S) B T (1 - lam) 0 (Rh m) ≤ normBound) :
    reconstructionSup T RcLim + reconstructionSup T RhLim ≤ supBound ∧
      solNorm (oneFormAct S.bracket) B T (1 - lam) 0 RcLim +
        solNorm (higgsAct S) B T (1 - lam) 0 RhLim ≤ normBound := by
  let Ac := oneFormAct S.bracket
  let Ah := higgsAct S
  let a := 1 - lam
  have hNorm : solNorm Ac B T a 0 RcLim + solNorm Ah B T a 0 RhLim ≤ normBound := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      (show Tendsto
        (fun m => normBound + (solNorm Ac B T a 0 (Rc m - RcLim) +
          solNorm Ah B T a 0 (Rh m - RhLim))) atTop (𝓝 normBound) from by
        simpa only [add_zero] using tendsto_const_nhds.add (hcLim.add hhLim))
    exact Eventually.of_forall fun m => by
      have h := add_le_add
        (solNorm_limit_le_add_error (act := Ac) (B := B) (T := T) (α := a) (η := 0) (Rc m) RcLim)
        (solNorm_limit_le_add_error (act := Ah) (B := B) (T := T) (α := a) (η := 0) (Rh m) RhLim)
      exact (h.trans_eq (add_add_add_comm _ _ _ _)).trans (add_le_add (hCutoff m).2 le_rfl)
  have hSup : reconstructionSup T RcLim + reconstructionSup T RhLim ≤ supBound := by
    have hcRec := tendsto_reconstructionSup hlam₁ hT hT' hcLim
    have hhRec := tendsto_reconstructionSup hlam₁ hT hT' hhLim
    have hFinLeft {p q : ℝ≥0∞} (h : p + q ≤ normBound) : p ≠ ⊤ :=
      ne_top_of_le_ne_top hFin ((le_self_add : p ≤ p + q).trans h)
    have hFinRight {p q : ℝ≥0∞} (h : p + q ≤ normBound) : q ≠ ⊤ :=
      ne_top_of_le_ne_top hFin ((le_add_self : q ≤ p + q).trans h)
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      (show Tendsto
        (fun m => supBound + (reconstructionSup T (Rc m - RcLim) +
          reconstructionSup T (Rh m - RhLim))) atTop (𝓝 supBound) from by
        simpa only [add_zero] using tendsto_const_nhds.add (hcRec.add hhRec))
    exact Eventually.of_forall fun m => by
      have h := add_le_add
        (reconstructionSup_limit_le_add_error (act := Ac) (B := B) hlam₁ hT hT' (Rc m) RcLim
          (hFinLeft (hCutoff m).2) (hFinLeft hNorm))
        (reconstructionSup_limit_le_add_error (act := Ah) (B := B) hlam₁ hT hT' (Rh m) RhLim
          (hFinRight (hCutoff m).2) (hFinRight hNorm))
      exact (h.trans_eq (add_add_add_comm _ _ _ _)).trans (add_le_add (hCutoff m).1 le_rfl)
  exact ⟨hSup, hNorm⟩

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

/-- Internal. The cutoff remainder bounds pass to any limits in the stated solution norms. -/
theorem local_remainder_limit_bounds (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T ϰ γ₀ K : ℝ}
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
    (hzs : ∀ m, IsLocalBlockSupported T (1 / 16) (u m).yHiggs)
    (hBounds : ∀ m,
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
        ENNReal.ofReal K * ENNReal.ofReal (T ^ (-(1 / γ₀) - lambda2Of ϰ))) :
    (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
        ‖∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j},
          (qcLim j t x + qhLim j t x + uLim.xWhite j t x +
            uLim.xBlack j t x + uLim.yConn j t x)‖ₑ) +
      (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
        ‖∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j},
          (qmLim j t x + uLim.xHiggs j t x + uLim.yHiggs j t x)‖ₑ) ≤
      ENNReal.ofReal K *
        ENNReal.ofReal (T ^ ((1 - lambdaOf ϰ) / 2 - 1 / γ₀ - lambda2Of ϰ)) ∧
    solNorm (oneFormAct S.bracket) B T (1 - lambdaOf ϰ) 0
        (qcLim + qhLim + uLim.xWhite + uLim.xBlack + uLim.yConn) +
      solNorm (higgsAct S) B T (1 - lambdaOf ϰ) 0
        (qmLim + uLim.xHiggs + uLim.yHiggs) ≤
      ENNReal.ofReal K * ENNReal.ofReal (T ^ (-(1 / γ₀) - lambda2Of ϰ)) := by
  let Ac := oneFormAct S.bracket
  let Ah := higgsAct S
  let a := 1 - lambdaOf ϰ
  let Rc (m : ℕ) := (D m).ansatz.quadraticConn + (D m).ansatz.quadraticHiggsCurrent +
    (u m).xWhite + (u m).xBlack + (u m).yConn
  let Rh (m : ℕ) := (D m).ansatz.quadraticMixed + (u m).xHiggs + (u m).yHiggs
  let RcLim := qcLim + qhLim + uLim.xWhite + uLim.xBlack + uLim.yConn
  let RhLim := qmLim + uLim.xHiggs + uLim.yHiggs
  have hlam₁ : lambdaOf ϰ < 1 := pow_lt_one₀ hϰ.1.le (hϰ.2.trans (by norm_num)) (by decide)
  obtain ⟨hcLim, hhLim⟩ := tendsto_local_remainders S hT hT' hϰ D u uLim qcLim qhLim qmLim
    hqcLim hqhLim hqmLim hx hh hy hz hys hzs
  let normBound := ENNReal.ofReal K * ENNReal.ofReal (T ^ (-(1 / γ₀) - lambda2Of ϰ))
  let supBound := ENNReal.ofReal K *
    ENNReal.ofReal (T ^ ((1 - lambdaOf ϰ) / 2 - 1 / γ₀ - lambda2Of ϰ))
  have hCutoff (m : ℕ) :
      reconstructionSup T (Rc m) + reconstructionSup T (Rh m) ≤ supBound ∧
      solNorm Ac B T a 0 (Rc m) + solNorm Ah B T a 0 (Rh m) ≤ normBound :=
    hBounds m
  have hFin : normBound ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  exact limit_remainder_component_bounds S (Rc := Rc) (RcLim := RcLim) (Rh := Rh) (RhLim := RhLim)
    hlam₁ hT hT' hFin hcLim hhLim hCutoff

/-- Internal (AQ4(b)). The blockwise fixed points and the three quadratic limits satisfy both
remainder bounds with the uniform cutoff constant. -/
theorem localMap_limit_remainder_le_blockwise (S : YMHSetting n 𝔤 V) :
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
                  localMap S B T ϰ χ q p ρ m (D m) Sd hd (u m) = u m) ∧
                Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0
                  ((u m).xWhite + (u m).xBlack - (uLim.xWhite + uLim.xBlack))) atTop (𝓝 0) ∧
                Tendsto (fun m => solNorm (higgsAct S) B T (1 - reg1Of ϰ) 0
                  ((u m).xHiggs - uLim.xHiggs)) atTop (𝓝 0) ∧
                Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 + reg2Of ϰ)
                  (-lambdaOf ϰ) ((u m).yConn - uLim.yConn)) atTop (𝓝 0) ∧
                Tendsto (fun m => solNorm (higgsAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
                  ((u m).yHiggs - uLim.yHiggs)) atTop (𝓝 0) ∧
                (∀ m,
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
                    ENNReal.ofReal K * ENNReal.ofReal (T ^ (-(1 / γ₀) - lambda2Of ϰ))) ∧
                ∃ (qConnLim qHiggsCurrentLim : ℕ → ℝ → Torus2 → OneFormVal 𝔤)
                  (qMixedLim : ℕ → ℝ → Torus2 → V),
                  Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 - 2 * kappaOf ϰ) 0
                    ((D m).ansatz.quadraticConn - qConnLim)) atTop (𝓝 0) ∧
                  Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 - 2 * kappaOf ϰ) 0
                    ((D m).ansatz.quadraticHiggsCurrent - qHiggsCurrentLim)) atTop (𝓝 0) ∧
                  Tendsto (fun m => solNorm (higgsAct S) B T (1 - 2 * kappaOf ϰ) 0
                    ((D m).ansatz.quadraticMixed - qMixedLim)) atTop (𝓝 0) ∧
                  (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
                      ‖∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j},
                        (qConnLim j t x + qHiggsCurrentLim j t x + uLim.xWhite j t x +
                          uLim.xBlack j t x + uLim.yConn j t x)‖ₑ) +
                    (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
                      ‖∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j},
                        (qMixedLim j t x + uLim.xHiggs j t x + uLim.yHiggs j t x)‖ₑ) ≤
                    ENNReal.ofReal K *
                      ENNReal.ofReal (T ^ ((1 - lambdaOf ϰ) / 2 - 1 / γ₀ - lambda2Of ϰ)) ∧
                  solNorm (oneFormAct S.bracket) B T (1 - lambdaOf ϰ) 0
                      (qConnLim + qHiggsCurrentLim + uLim.xWhite + uLim.xBlack + uLim.yConn) +
                    solNorm (higgsAct S) B T (1 - lambdaOf ϰ) 0
                      (qMixedLim + uLim.xHiggs + uLim.yHiggs) ≤
                    ENNReal.ofReal K * ENNReal.ofReal (T ^ (-(1 / γ₀) - lambda2Of ϰ)) := by
  filter_upwards [localMap_fixedPoints_tendsto_blockwise S] with C₀ h
  filter_upwards [h] with γ₀ h
  filter_upwards [h, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 64)] with ϰ h hϰ
  intro χ hχ
  obtain ⟨T₀, hT₀, K, hK, h⟩ := h χ hχ
  refine ⟨T₀, hT₀, K, hK, ?_⟩
  intro T A₀ B H₀ Hrough₀ h₀ q p' p ρ input hρ hT hTT₀ hB hLoss hq hp' hp hSplit
    hLc hLh hQc hQh hQm κ A Rr D hData hSize hCauchy
  obtain ⟨qcLim, qhLim, qmLim, hqcLim, hqhLim, hqmLim⟩ :=
    enhancedData_quadraticLimits S D hB.2.1.exists_bound hSize hCauchy
  obtain ⟨C, H, hSol, hNS, hNh, hProp, h⟩ :=
    h input hρ hT hTT₀ hB hLoss hq hp' hp hSplit hLc hLh hQc hQh hQm hData hSize hCauchy
  refine ⟨C, H, hSol, hNS, hNh, hProp, ?_⟩
  intro v hv Sd hd Rad
  obtain ⟨u, uLim, hFixed, hx, hh, hy, hz, hBounds⟩ := h v hv
  refine ⟨u, uLim, hFixed, hx, hh, hy, hz, hBounds, qcLim, qhLim, qmLim,
    hqcLim, hqhLim, hqmLim, ?_⟩
  exact local_remainder_limit_bounds S (γ₀ := γ₀) (K := K) hT (hTT₀.trans hT₀.2) hϰ
    D u uLim qcLim qhLim qmLim hqcLim hqhLim hqmLim hx hh hy hz
    (fun m => (hFixed m).1.2.2.2.2.1) (fun m => (hFixed m).1.2.2.2.2.2) hBounds

/-- Internal. Both blockwise remainder bounds hold for every fixed-point limit and every
triple of quadratic limits. The fixed-point and quadratic limits exist in the stated norms. -/
theorem localMap_limit_remainder_le_forEveryLimit_blockwise (S : YMHSetting n 𝔤 V) :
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
              ∃ (u : ℕ → LocalUnknowns 𝔤 V),
                (∀ m, u m ∈ localBall S B T ϰ Rad (1 / 16) ∧
                  localMap S B T ϰ χ q p ρ m (D m) Sd hd (u m) = u m) ∧
                (∀ m,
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
                    ENNReal.ofReal K * ENNReal.ofReal (T ^ (-(1 / γ₀) - lambda2Of ϰ))) ∧
                (∃ (uLim : LocalUnknowns 𝔤 V),
                  Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0
                    ((u m).xWhite + (u m).xBlack - (uLim.xWhite + uLim.xBlack))) atTop (𝓝 0) ∧
                  Tendsto (fun m => solNorm (higgsAct S) B T (1 - reg1Of ϰ) 0
                    ((u m).xHiggs - uLim.xHiggs)) atTop (𝓝 0) ∧
                  Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 + reg2Of ϰ)
                    (-lambdaOf ϰ) ((u m).yConn - uLim.yConn)) atTop (𝓝 0) ∧
                  Tendsto (fun m => solNorm (higgsAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
                    ((u m).yHiggs - uLim.yHiggs)) atTop (𝓝 0)) ∧
                (∃ (qConnLim qHiggsCurrentLim : ℕ → ℝ → Torus2 → OneFormVal 𝔤)
                  (qMixedLim : ℕ → ℝ → Torus2 → V),
                  Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 - 2 * kappaOf ϰ) 0
                    ((D m).ansatz.quadraticConn - qConnLim)) atTop (𝓝 0) ∧
                  Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 - 2 * kappaOf ϰ) 0
                    ((D m).ansatz.quadraticHiggsCurrent - qHiggsCurrentLim)) atTop (𝓝 0) ∧
                  Tendsto (fun m => solNorm (higgsAct S) B T (1 - 2 * kappaOf ϰ) 0
                    ((D m).ansatz.quadraticMixed - qMixedLim)) atTop (𝓝 0)) ∧
                ∀ (uLim : LocalUnknowns 𝔤 V)
                  (qConnLim qHiggsCurrentLim : ℕ → ℝ → Torus2 → OneFormVal 𝔤)
                  (qMixedLim : ℕ → ℝ → Torus2 → V),
                  Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0
                    ((u m).xWhite + (u m).xBlack - (uLim.xWhite + uLim.xBlack))) atTop (𝓝 0) →
                  Tendsto (fun m => solNorm (higgsAct S) B T (1 - reg1Of ϰ) 0
                    ((u m).xHiggs - uLim.xHiggs)) atTop (𝓝 0) →
                  Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 + reg2Of ϰ)
                    (-lambdaOf ϰ) ((u m).yConn - uLim.yConn)) atTop (𝓝 0) →
                  Tendsto (fun m => solNorm (higgsAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
                    ((u m).yHiggs - uLim.yHiggs)) atTop (𝓝 0) →
                  Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 - 2 * kappaOf ϰ) 0
                    ((D m).ansatz.quadraticConn - qConnLim)) atTop (𝓝 0) →
                  Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 - 2 * kappaOf ϰ) 0
                    ((D m).ansatz.quadraticHiggsCurrent - qHiggsCurrentLim)) atTop (𝓝 0) →
                  Tendsto (fun m => solNorm (higgsAct S) B T (1 - 2 * kappaOf ϰ) 0
                    ((D m).ansatz.quadraticMixed - qMixedLim)) atTop (𝓝 0) →
                  (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
                      ‖∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j},
                        (qConnLim j t x + qHiggsCurrentLim j t x + uLim.xWhite j t x +
                          uLim.xBlack j t x + uLim.yConn j t x)‖ₑ) +
                    (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
                      ‖∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j},
                        (qMixedLim j t x + uLim.xHiggs j t x + uLim.yHiggs j t x)‖ₑ) ≤
                    ENNReal.ofReal K *
                      ENNReal.ofReal (T ^ ((1 - lambdaOf ϰ) / 2 - 1 / γ₀ - lambda2Of ϰ)) ∧
                  solNorm (oneFormAct S.bracket) B T (1 - lambdaOf ϰ) 0
                      (qConnLim + qHiggsCurrentLim + uLim.xWhite + uLim.xBlack + uLim.yConn) +
                    solNorm (higgsAct S) B T (1 - lambdaOf ϰ) 0
                      (qMixedLim + uLim.xHiggs + uLim.yHiggs) ≤
                    ENNReal.ofReal K * ENNReal.ofReal (T ^ (-(1 / γ₀) - lambda2Of ϰ)) := by
  filter_upwards [localMap_limit_remainder_le_blockwise S] with C₀ h
  filter_upwards [h] with γ₀ h
  filter_upwards [h, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 64)] with ϰ h hϰ
  intro χ hχ
  obtain ⟨T₀, hT₀, K, hK, h⟩ := h χ hχ
  refine ⟨T₀, hT₀, K, hK, ?_⟩
  intro T A₀ B H₀ Hrough₀ h₀ q p' p ρ input hρ hT hTT₀ hB hLoss hq hp' hp hSplit
    hLc hLh hQc hQh hQm κ A Rr D hData hSize hCauchy
  obtain ⟨C, H, hSol, hNS, hNh, hProp, h⟩ :=
    h input hρ hT hTT₀ hB hLoss hq hp' hp hSplit hLc hLh hQc hQh hQm hData hSize hCauchy
  refine ⟨C, H, hSol, hNS, hNh, hProp, ?_⟩
  intro v hv Sd hd Rad
  obtain ⟨u, uLim, hFixed, hx, hh, hy, hz, hBounds, qcLim, qhLim, qmLim,
    hqcLim, hqhLim, hqmLim, _⟩ := h v hv
  refine ⟨u, hFixed, hBounds, ⟨uLim, hx, hh, hy, hz⟩,
    ⟨qcLim, qhLim, qmLim, hqcLim, hqhLim, hqmLim⟩, ?_⟩
  intro uLim qcLim qhLim qmLim hx hh hy hz hqcLim hqhLim hqmLim
  exact local_remainder_limit_bounds S (γ₀ := γ₀) (K := K) hT (hTT₀.trans hT₀.2) hϰ
    D u uLim qcLim qhLim qmLim hqcLim hqhLim hqmLim hx hh hy hz
    (fun m => (hFixed m).1.2.2.2.2.1) (fun m => (hFixed m).1.2.2.2.2.2) hBounds

end YangMillsGlobal.Proofs
