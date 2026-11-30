/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedContracts

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import YangMillsGlobal.Frozen.Section5.LargeHiggsUniqueness
import YangMillsGlobal.Global.Admissibility
import YangMillsGlobal.Global.ModifiedAdjacentBasic
import YangMillsGlobal.Global.ModifiedRemainder
import YangMillsGlobal.Global.OrdinaryStepEnergyTwo

/-! # Energy expansion before the outgoing modified transfer -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- Internal (#98; J8). The decrease is monotone in the two coefficients
and depends on the large Higgs through its restriction to the positive elapsed slab. -/
private theorem expansionDecrease_le (S : YMHSetting n 𝔤 V)
    {r γ₁ c₄ cᵣ c₄' cᵣ' t : ℝ} {Bs A : ℝ → Torus2 → Conn} {h₀ : Torus2 → V}
    {h h' : ℝ → Torus2 → V} (ht : 0 < t) (hc₄ : c₄ ≤ c₄') (hcᵣ : cᵣ ≤ cᵣ')
    (hh : EqOn h h' (Ioc 0 t)) :
    deterministicDecrease S r γ₁ c₄ cᵣ t Bs A h₀ h ≤
      deterministicDecrease S r γ₁ c₄' cᵣ' t Bs A h₀ h' := by
  have hDiss : higgsFourDissipation S t A h = higgsFourDissipation S t A h' := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    dsimp only
    rw [hh hs]
  unfold deterministicDecrease
  rw [hh ⟨ht, le_rfl⟩, hDiss]
  refine add_le_add (add_le_add_right ?_ _) ?_
  · split
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcᵣ (by positivity)) ht.le
    · exact le_rfl
  · split
    · exact max_le_max le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₄ (by positivity)) ht.le)
    · exact le_rfl

/-- Internal (#98; J8). The fourth row is monotone in its coefficient. -/
private theorem expansionTerms_le (S : YMHSetting n 𝔤 V) {γ₁ K K' t : ℝ}
    (B : ℝ → Torus2 → Conn) (H : Torus2 → V) (v : TransferRows 𝔤 V) (hK : K ≤ K') :
    iterationTerms S γ₁ K t B H v ≤ iterationTerms S γ₁ K' t B H v := by
  unfold iterationTerms
  exact add_le_add_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg ENNReal.toReal_nonneg _)) (abs_nonneg _)) _

/-- Internal (#98; J8). The large Higgs equation and strong trace persist on a shorter slab. -/
private theorem expansionLargeHiggs_restrict (S : YMHSetting n 𝔤 V) {r t T : ℝ}
    {B C : ℝ → Torus2 → Conn} {h₀ : Torus2 → V} {h : ℝ → Torus2 → V} (ht : t ≤ T)
    (hh : IsLargeHiggs S r T B C h₀ h) : IsLargeHiggs S r t B C h₀ h := by
  have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht
  exact ⟨⟨hh.1.1.mono (prod_mono hsub Subset.rfl),
    fun s hs => hh.1.2 s (interior_mono hsub hs)⟩,
    hh.2.1, hh.2.2.mono_left (nhdsWithin_mono 0 hsub)⟩

/-- Internal (#98; TeX L14489–14518). Energy at the untransferred endpoint of each
modified slab. The initial step uses the crude deterministic bound, and the later
steps use the linear rows of the actual run. -/
theorem modifiedExpansionGoal_internal_thm (S : YMHSetting n 𝔤 V) :
    modifiedExpansionGoal.{uLaw, _, _} S := by
  unfold modifiedExpansionGoal ForModifiedRuns
  intro χ hχ
  have hBasic := modifiedBasicGoal_internal_thm.{uLaw, _, _} S
  have hRemainder := modifiedRemainderGoal_internal_thm.{uLaw, _, _} S
  unfold modifiedBasicGoal ForModifiedRuns at hBasic
  unfold modifiedRemainderGoal ForModifiedRuns at hRemainder
  specialize hBasic χ hχ
  specialize hRemainder χ hχ
  have hEnergy := restartEnergyAndReplacement_uniform_internal_thm S
  unfold restartEnergyAndReplacement_uniform_internal at hEnergy
  specialize hEnergy χ hχ
  filter_upwards [ordinaryStep_midEnergy_internal S, hEnergy, hBasic, hRemainder] with
    C₀ hInitial hEnergy hBasic hRemainder
  filter_upwards [hInitial, hEnergy, hBasic, hRemainder] with
    γ₀ hInitial hEnergy hBasic hRemainder
  filter_upwards [hInitial, hEnergy, hBasic, hRemainder, self_mem_nhdsWithin] with
    γ₁ hInitial hEnergy hBasic hRemainder (hγ : 4 < γ₁)
  filter_upwards [hInitial, hEnergy, hBasic, hRemainder] with
    a hInitial hEnergy hBasic hRemainder
  filter_upwards [hInitial, hEnergy, hBasic, hRemainder, largeHiggs_eqOn S] with
    ϰ hInitial hEnergy hBasic hRemainder hLarge
  obtain ⟨c₄I, hc₄I, cᵣI, hcᵣI, hInitial⟩ := hInitial
  obtain ⟨c₄E, hc₄E, cᵣE, hcᵣE, hEnergy⟩ := hEnergy
  obtain ⟨c₄B, cᵣB, hc₄B, hcᵣB, hBasic⟩ := hBasic
  obtain ⟨c₄R, cᵣR, hc₄R, hcᵣR, hRemainder⟩ := hRemainder
  refine ⟨min (min c₄I c₄E) (min c₄B c₄R), min (min cᵣI cᵣE) (min cᵣB cᵣR),
    lt_min (lt_min hc₄I hc₄E) (lt_min hc₄B hc₄R),
    lt_min (lt_min hcᵣI hcᵣE) (lt_min hcᵣB hcᵣR), ?_⟩
  intro c₄ hc₄ cᵣ hcᵣ Krough hKrough
  have hc₄IE := hc₄.2.trans (min_le_left _ _)
  have hcᵣIE := hcᵣ.2.trans (min_le_left _ _)
  have hc₄BR := hc₄.2.trans (min_le_right _ _)
  have hcᵣBR := hcᵣ.2.trans (min_le_right _ _)
  obtain ⟨KI, hKI, eI, heI, hInitial⟩ := hInitial Krough hKrough
  obtain ⟨KE, hKE, eE, heE, hEnergy⟩ := hEnergy Krough hKrough
  obtain ⟨KB, hKB, hBasic⟩ := hBasic c₄ ⟨hc₄.1, hc₄BR.trans (min_le_left _ _)⟩
    cᵣ ⟨hcᵣ.1, hcᵣBR.trans (min_le_left _ _)⟩ Krough hKrough
  obtain ⟨KR, hKR, hRemainder⟩ :=
    hRemainder c₄ ⟨hc₄.1, hc₄BR.trans (min_le_right _ _)⟩
      cᵣ ⟨hcᵣ.1, hcᵣBR.trans (min_le_right _ _)⟩ Krough hKrough
  refine ⟨max KE (max KB KR), hKE.trans_le (le_max_left _ _), ?_⟩
  intro Kmid hKmid
  obtain ⟨eB, heB, hBasic⟩ :=
    hBasic Kmid ((le_max_left _ _).trans ((le_max_right _ _).trans hKmid))
  obtain ⟨eR, heR, hRemainder⟩ :=
    hRemainder Kmid ((le_max_right _ _).trans ((le_max_right _ _).trans hKmid))
  let e₀ := min (min eI eE) (min eB eR)
  refine ⟨e₀, ⟨lt_min (lt_min heI.1 heE) (lt_min heB.1 heR.1),
    ((min_le_right _ _).trans (min_le_left _ _)).trans heB.2⟩, ?_⟩
  intro ε hε
  have hεIE := hε.2.trans (min_le_left _ _)
  have hεBR := hε.2.trans (min_le_right _ _)
  have hεI := hεIE.trans (min_le_left _ _)
  have hεE : ε ∈ Ioc (0 : ℝ) eE := ⟨hε.1, hεIE.trans (min_le_right _ _)⟩
  obtain ⟨changeB, hChangeB, hBasic⟩ := hBasic ε ⟨hε.1, hεBR.trans (min_le_left _ _)⟩
  obtain ⟨changeR, hChangeR, hRemainder⟩ :=
    hRemainder ε ⟨hε.1, hεBR.trans (min_le_right _ _)⟩
  refine ⟨max changeB changeR, hChangeB.trans_le (le_max_left _ _), ?_⟩
  intro Cchange hChange
  let k : Coefficients := ⟨γ₁, c₄, cᵣ, Kmid, Cchange⟩
  obtain ⟨δB, hδB, CB, hBasic⟩ := hBasic Cchange ((le_max_left _ _).trans hChange)
  obtain ⟨δR, hδR, Krem, hRemainder⟩ := hRemainder Cchange ((le_max_right _ _).trans hChange)
  refine ⟨min δB δR, lt_min hδB hδR, ?_⟩
  -- C6 uses the same basic and remainder constants for every mollifier.
  by_cases hConstants : 0 < CB ∧ ∀ β, 0 < Krem β
  · obtain ⟨CE, hCE, hEnergy⟩ :=
      hEnergy ε hεE CB (min δB δR) Krem hConstants.1 (lt_min hδB hδR) hConstants.2 hγ
    let C := max KI (2 * CE)
    refine ⟨C, ?_⟩
    intro ρ hρ δ hδ D E hOrd Ω mΩ P hProb 𝓕 hRC W hW hNull L₀ hL₀ z hz hAneg hHneg R hRun
    have hPrepare := hOrd.2.2.2.1
    have hBasicRows := (hBasic ρ hρ δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩ D E hOrd
      P 𝓕 W hW hNull L₀ hL₀ z hz hAneg hHneg R hRun).2.2
    have hRemRows := (hRemainder ρ hρ δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩ D E hOrd
      P 𝓕 W hW hNull L₀ hL₀ z hz hAneg hHneg R hRun).2
    have hSteps := hRun.1.2.2.2.2
    refine ⟨hKI.trans_le (le_max_left _ _), ?_, ?_⟩
    · filter_upwards [hSteps 0] with x hx
      let b := R.state 0 x
      let d := D.base.plan b
      let T := R.TNN 1 x
      let t := R.τNN D W 1 x
      let u := D.base.path (R.runInput W 0 x)
      obtain ⟨ht, htT, _, _, hClosed, _⟩ := hx
      obtain ⟨hCap, hSlab, hWitness, hChosen, _⟩ := hPrepare b
      have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
      have htT' : (t : ℝ) ≤ T := NNReal.coe_le_coe.mpr htT
      have hTε : (T : ℝ) ≤ ε := by
        change (capOf S ε δ (rOf ϰ) γ₀ b.val.1.Aplus b.val.1.Hplus b.val.2 : ℝ) ≤ ε
        unfold capOf
        rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
        exact AdmissibleRestart.restartHorizon_le_eps S δ (rOf ϰ) γ₀ b.val.2
          hε.1.le b.val.1.Aplus b.val.1.Hplus
      obtain ⟨h, _, v, hh, _, _, ⟨B₀, hBg⟩, hBounds⟩ :=
        hInitial ⟨ht'.trans_le htT', hTε.trans hεI⟩ b.property.2.2.1 hCap.1 hSlab hWitness
      obtain ⟨_, _, _, _, hFlow, _, _, _, _, _, _, _, hSol, _⟩ := hCap.1
      have hhEq : EqOn (D.large b) h (Ioc 0 (t : ℝ)) := fun s hs =>
        hLarge (ht'.trans_le htT') (hTε.trans (hεI.trans heI.2)) hBg hSol hChosen hh s
          (Ioc_subset_Ioc_right htT' hs)
      have hDec := expansionDecrease_le S ht' (hc₄IE.trans (min_le_left _ _))
        (hcᵣIE.trans (min_le_left _ _)) (r := rOf ϰ) (γ₁ := γ₁)
        (Bs := d.Bplus) (A := d.B + d.C)
        (h₀ := b.val.1.Hplus) hhEq
      have hBound := (hBounds t ⟨ht', htT'⟩).1.2.2.2.2
      have hEnd := hClosed.2.2.2.2.2.2.2 t ⟨ht', le_rfl⟩
      change (covEnergy S (rOf ϰ) γ₁ 3 (u.state t).Aplus (u.state t).Hplus).toReal ≤
        R.X k 0 x - decrease D k b t / 4 + C * (t : ℝ) ^ (-7 / 4 : ℝ)
      rw [hEnd.1, hEnd.2.1]
      change (covEnergy S (rOf ϰ) γ₁ 3 (d.B t + d.C t) (d.H t)).toReal ≤ _
      have hErr := mul_le_mul_of_nonneg_right (le_max_left KI (2 * CE))
        (Real.rpow_nonneg ht'.le (-7 / 4 : ℝ))
      have hCrude := hBound.1
      have hNonneg := hBound.2.1
      simp only [Pi.add_apply, hFlow.2] at hCrude
      change _ ≤ (covEnergy S (rOf ϰ) γ₁ 3 b.val.1.Aplus b.val.1.Hplus).toReal -
        deterministicDecrease S (rOf ϰ) γ₁ c₄ cᵣ t d.Bplus (d.B + d.C) b.val.1.Hplus
          (D.large b) / 4 + C * (t : ℝ) ^ (-7 / 4 : ℝ)
      linarith only [hCrude, hNonneg, hDec, hErr]
    · intro m
      filter_upwards [hSteps m, hSteps (m + 1), hBasicRows m, hRemRows m,
        (hRun.2.2.2.2 m).1] with x hPrev hStep hBasic hRemainder hTerms
      let j := m + 1
      let b := R.state j x
      let d := D.base.plan b
      let τ := R.τNN D W j x
      let t := R.τNN D W (j + 1) x
      let u := D.base.path (R.runInput W j x)
      let i := R.runInput W m x
      let U := endpointLinear D k i
      let Z := (D.base.path i).Z τ
      let p := (t : ℝ) ^ (-1 + kappaOf ϰ)
      let dec := decrease D k b t
      let decE := deterministicDecrease S (rOf ϰ) γ₁ c₄E cᵣE t d.Bplus (d.B + d.C)
        b.val.1.Hplus (D.large b)
      obtain ⟨ht, htT, _, _, hClosed, _⟩ := hStep
      obtain ⟨hCap, hSlab, hWitness, hChosen, _⟩ := hPrepare b
      have hRem β (hl : 2 * deltaLossOf ϰ ≤ β) (hu : β < 1 - lambdaOf ϰ) :
          RemainderAtSplit S ϰ ε δ γ₀ (Krem β) τ β b.val.1 U Z :=
        (hRemainder β hl hu).1
      have hBound := hEnergy ρ hρ δ hδ b.property hPrev.1 ht htT hCap hSlab hWitness hClosed
        hBasic hRem hγ
      obtain ⟨_, Hplus, v, vlin, hRow⟩ := hTerms.1
      have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
      have hRow' : IsStepEnergyTransfer S ϰ t d b.val.1 U Z (D.large b) Hplus v vlin :=
        ⟨expansionLargeHiggs_restrict S (NNReal.coe_le_coe.mpr htT) hChosen, hRow.2⟩
      have hE : (covEnergy S (rOf ϰ) γ₁ 3 (u.state t).Aplus (u.state t).Hplus).toReal ≤
          R.X k j x - decE / 4 + 2 * (CE * p) +
            iterationTerms S γ₁ KE t d.Bplus b.val.1.Hplus vlin :=
        (hBound.2.2.2 (D.large b) Hplus v vlin hRow').2.2
      have hFirst : R.first (j + 1) x = iterationTerms S γ₁ Kmid t d.Bplus b.val.1.Hplus vlin :=
        hTerms.2 (D.large b) Hplus v vlin hRow'
      have hTermsLe := expansionTerms_le S d.Bplus b.val.1.Hplus vlin
        ((le_max_left KE (max KB KR)).trans hKmid) (γ₁ := γ₁) (t := t)
      have hDec : dec ≤ decE :=
        expansionDecrease_le S ht' (hc₄IE.trans (min_le_right _ _))
          (hcᵣIE.trans (min_le_right _ _)) (fun _ _ => rfl)
      have hErr : 2 * CE * p ≤ C * p := mul_le_mul_of_nonneg_right (le_max_right KI (2 * CE))
        (Real.rpow_nonneg ht'.le _)
      change _ ≤ R.X k j x - dec / 4 + C * p + R.first (j + 1) x
      rw [hFirst]
      exact hE.trans (by linarith only [hTermsLe, hDec, hErr])
  · refine ⟨1, ?_⟩
    intro ρ hρ δ hδ D E hOrd Ω mΩ P hProb 𝓕 hRC W hW hNull L₀ hL₀ z hz hAneg hHneg R hRun
    exact (hConstants
      ⟨(hBasic ρ hρ δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩ D E hOrd P 𝓕 W
        hW hNull L₀ hL₀ z hz hAneg hHneg R hRun).1,
       (hRemainder ρ hρ δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩ D E hOrd P 𝓕 W
        hW hNull L₀ hL₀ z hz hAneg hHneg R hRun).1⟩).elim

end YangMillsGlobal.Modified

end
