/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.InvNorm.GaugeInvNorm
public import YangMillsGlobal.Frozen.Main.IsGlobalSYMHSol
public import YangMillsGlobal.Frozen.Noise.IsCylindricalWiener
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Global.ModifiedContracts
public import YangMillsGlobal.Global.ModifiedIteration
public import YangMillsGlobal.Global.ModifiedRandomStart
public import YangMillsGlobal.Global.ModifiedRestart

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import YangMillsGlobal.Global.DeterministicTimeMoments
import YangMillsGlobal.Global.ModifiedRareErrors
import YangMillsGlobal.Global.ModifiedRareErrorsTwo
import YangMillsGlobal.Global.ModifiedStepPacket
import YangMillsGlobal.Global.ModifiedUniformMoments
import YangMillsGlobal.Global.SoftAssembly
import YangMillsGlobal.InvNorm.GaugeInvNormSlabWitness
import YangMillsGlobal.InvNorm.MeasurableGaugeInvNormWitness
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.Proofs.Section11.ModifiedIterationConsumerEstimates

/-!
# Provider for the frozen anchor `global_soft_v1`

This module proves `YangMillsGlobal.Proofs.global_soft`, the exact statement of the frozen
anchor `YangMillsGlobal.global_soft` (`YangMillsGlobal/Frozen/Main/GlobalSoft.lean`,
`thm:global_soft`, L1940–1954; R-029). Source proof: L15366–15369 (the global iteration scheme,
`main:thm-covariant-local`, `prop:modified-iteration-uniform-bounds`,
`prop:det-time-energy-bound`). Proof obligations are listed in `formalization/PROGRESS.md`
(main theorems paragraph). The anchor is SEALED (#104).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace YangMillsGlobal.Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Intersect the parameter ranges for the initial inverse durations, the rare
level and uniform energy moments, and the gauge norm on each selected slab. -/
private theorem with_softMomentRows_of_selectedSlab_internal (S : YMHSetting n 𝔤 V)
    (hSlab : ForModifiedRuns.{uLaw} S ℝ
      (fun _ _ _ C _ _ {ϰ _ _ _ _ _} [_] _ D _ R P W =>
        0 < C ∧ ∀ m : ℕ, ∀ᵐ x ∂P,
          let u := D.base.path (R.runInput W m x)
          let τ := R.τ D W (m + 1) x
          ∀ s ∈ Ioc (0 : ℝ) τ,
            gaugeInvNorm S (kappaOf ϰ) (u.A s) (u.H s) ≤
              ENNReal.ofReal (C * τ⁻¹ ^ (4 : ℕ)))) :
    WithModifiedRun.{uLaw} S (StepBounds × (ℝ → ℝ → ℝ → ℝ) ×
      (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × ℝ)
      (fun _ _ _ _ c _ _ b L₀ _ {ϰ _ _ δ _ Ω} [_] _ D k R P W =>
        ModifiedInverseAt D k R P W c b.1.inverseShortened ∧
        RareErrorsAt D k R P W (b.2.1 δ) ∧ UniformAt D k R P W L₀ (b.2.2.1 δ) ∧
        (∀ q ≥ (1 : ℝ), 0 < b.2.2.2.1 δ q ∧ ∀ (J : Ω → ℕ)
          (hJ : IsStoppingTime R.G (fun x => (J x : WithTop ℕ))),
          (∀ᵐ x ∂P, 1 ≤ J x) →
          ∀ᵐ x ∂P, (⨆ l : ℕ, condLExp (stoppingTime_atModifiedIndex hJ).measurableSpace P
            (fun y => ENNReal.ofReal (R.τ D W (J y + l + 1) y ^ (-q))) x) ≤
              ENNReal.ofReal (b.2.2.2.1 δ q) *
                (R.XENN k (J x) x ^ (4 * q) + ENNReal.ofReal (R.L (J x) x) ^ (4 * q))) ∧
        0 < b.2.2.2.2 ∧ ∀ m : ℕ, ∀ᵐ x ∂P,
          let u := D.base.path (R.runInput W m x)
          let τ := R.τ D W (m + 1) x
          ∀ s ∈ Ioc (0 : ℝ) τ,
            gaugeInvNorm S (kappaOf ϰ) (u.A s) (u.H s) ≤
              ENNReal.ofReal (b.2.2.2.2 * τ⁻¹ ^ (4 : ℕ))) := by
  have hStep := stepEstimates_forModifiedRuns_internal.{uLaw, _, _} S
  have hRare := rareErrorsGoal_internal_thm.{uLaw, _, _} S
  have hUniform := uniformIterationGoal_internal_thm.{uLaw, _, _} S
  have hRandom := randomStartGoal_internal_thm.{uLaw, _, _} S
  unfold rareErrorsGoal at hRare
  unfold uniformIterationGoal at hUniform
  unfold randomStartGoal at hRandom
  have hRows := rareErrors_forModifiedRuns_prod hStep
    (rareErrors_forModifiedRuns_prod hRare (rareErrors_forModifiedRuns_prod hUniform
      (rareErrors_forModifiedRuns_prod hRandom hSlab)))
  refine withModifiedRun_of_forModifiedRuns_internal.{uLaw} S hRows id ?_
  intro χ ρ C₀ Krough c Krem b L₀ z ϰ a ε δ γ₀ Ω mΩ 𝓕 D k R P W hRows
  obtain ⟨hStep, hRare, hUniform, hRandom, hSlab⟩ := hRows
  obtain ⟨_, _, _, _, hInverse, _⟩ := hStep
  exact ⟨hInverse, hRare, hUniform, hRandom, hSlab⟩

end YangMillsGlobal.Modified

end

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A common modified-run row can be used for the soft theorem from the zero
smooth carrier. Its parameters and bound are selected before the mollifier,
the probability space, and the rough initial datum. -/
private theorem eventually_soft_zeroInitialRun_with_internal (S : YMHSetting n 𝔤 V) {B : Type}
    {Q : _} (hRows : WithModifiedRun.{uLaw} S B Q) :
    ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      0 < kappaOf ϰ ∧ kappaOf ϰ < 1 / 2 ∧
      ∃ (χ : ℝ → ℝ) (C₀ γ₀ a ε δ Krough c C : ℝ) (k : Coefficients)
          (Krem : ℝ → ℝ) (b : B),
        0 < ϰ ∧ 0 < a ∧ 0 < ε ∧ 0 < δ ∧ 4 < k.γ₁ ∧ 0 < c ∧ 0 < C ∧
        ∀ ρ ∈ mollifierClass,
          ∃ (D : ModifiedData S ϰ a ε δ γ₀) (E Emod : Set (Input S ϰ a ε δ γ₀)),
            OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E ∧
            ModifiedMapData.{uLaw, _, _} D k χ ρ Emod ∧
            ({ D.base with next := D.next }).IsCausal ∧
            ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
              (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous]
              (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)),
              IsCylindricalWiener 𝓕 P W → (∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N) →
              OrdinaryRowsAt D k χ ρ C₀ c C Krem P 𝓕 W ∧
              ∀ (A₀ : TestDual (OneFormVal 𝔤)) (Φ₀ : TestDual V),
                A₀ ∈ negHolderSpace (-kappaOf ϰ) → Φ₀ ∈ negHolderSpace (-kappaOf ϰ) →
                let L₀ := hardInitialLevel_internal S ϰ a ε δ γ₀ A₀ Φ₀
                let z : Split 𝔤 V := ⟨0, 0, A₀, Φ₀⟩
                ∃ b₀ : RestartState S ϰ a ε δ γ₀, b₀.val = (z, ⌈L₀⌉₊) ∧ 1 ≤ L₀ ∧
                  (b₀.val.2 : ℝ) ≤ 2 * L₀ ∧
                  ∃ R : ModifiedRun S ϰ a ε δ γ₀ 𝓕,
                    IsModifiedRun D k χ ρ P 𝓕 W b₀ R ∧
                      Q χ ρ C₀ Krough c C Krem b L₀ z 𝓕 D k R P W := by
  obtain ⟨χ, hχ⟩ := dyadicCutoffClass_nonempty
  obtain ⟨C₀, hC₀⟩ := (hRows χ hχ).exists
  obtain ⟨γ₀, hγ₀⟩ := hC₀.exists
  have h4 : ∀ᶠ γ₁ : ℝ in 𝓝[>] (4 : ℝ), 4 < γ₁ := self_mem_nhdsWithin
  obtain ⟨γ₁, hγ₁, hγ₁pos⟩ := (hγ₀.and h4).exists
  have h0 : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a, ha, hapos⟩ := (hγ₁.and h0).exists
  filter_upwards [ha, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ϰ hϰ hsmall
  have hκ : 0 < kappaOf ϰ := pow_pos hsmall.1 _
  have hκHalf : kappaOf ϰ < 1 / 2 := by
    have hκLe : kappaOf ϰ ≤ ϰ :=
      pow_le_of_le_one hsmall.1.le (hsmall.2.le.trans (by norm_num)) (by decide)
    exact hκLe.trans_lt (hsmall.2.trans (by norm_num))
  obtain ⟨ε, hε, hAt⟩ := hϰ
  obtain ⟨k, hk, _, _, _, _, Krough, c, δ, _, hc, hδ, Krem, b, C, _, hC, hAt⟩ :=
    hAt ε ⟨hε.1, le_rfl⟩
  have hγ : 4 < k.γ₁ := hk ▸ hγ₁pos
  have hεOne : ε ≤ 1 := hε.2.trans (by norm_num)
  refine ⟨hκ, hκHalf, χ, C₀, γ₀, a, ε, δ, Krough, c, C, k, Krem, b,
    hsmall.1, hapos, hε.1, hδ, hγ, hc, hC, fun ρ hρ => ?_⟩
  obtain ⟨D, E, Emod, hOrd, hMod, hCausal, hAt⟩ := hAt ρ hρ δ ⟨hδ, le_rfl⟩
  refine ⟨D, E, Emod, hOrd, hMod, hCausal, ?_⟩
  intro Ω mΩ P hProb 𝓕 hRight W hW hNull
  obtain ⟨hOrd, hAt⟩ := hAt P 𝓕 W hW hNull
  refine ⟨hOrd, fun A₀ Φ₀ hA₀ hΦ₀ => ?_⟩
  let L₀ := hardInitialLevel_internal S ϰ a ε δ γ₀ A₀ Φ₀
  let z : Split 𝔤 V := ⟨0, 0, A₀, Φ₀⟩
  have hL₀ : 1 ≤ L₀ :=
    (hardZeroInitialSplit_internal S hγ hapos hκ hκHalf hε.1 hεOne hδ A₀ Φ₀ hA₀ hΦ₀).2.1
  have hz : IsLAdmissible S ϰ a ε δ γ₀ ⌈L₀⌉₊ z :=
    hardZeroInitialSplit_ceil_admissible_internal S hγ hapos hκ hκHalf hε.1 hεOne hδ A₀ Φ₀ hA₀ hΦ₀
  have hCeil : (⌈L₀⌉₊ : ℝ) ≤ 2 * L₀ := by
    have h := Nat.ceil_lt_add_one (zero_le_one.trans hL₀)
    linarith
  obtain ⟨R, hRun, hQ⟩ := hAt L₀ hL₀ z hz hA₀ hΦ₀
  exact ⟨⟨(z, ⌈L₀⌉₊), hz⟩, rfl, hL₀, hCeil, R, hRun, hQ⟩

end YangMillsGlobal.Modified

end

public section

open Filter MeasureTheory Set
open scoped NNReal

namespace YangMillsGlobal.Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} {Ω : Type uLaw}
  [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {χ ρ : ℝ → ℝ}
  {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)} {b₀ : RestartState S ϰ a ε δ γ₀}
  {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}

/-- The shared pasting adapter, read on the physical-time intervals of the
same internally constructed modified run. -/
private theorem exists_softPasting_of_zeroInitialRun_internal
    (hκ : 0 < kappaOf ϰ) (hW : IsCylindricalWiener 𝓕 P W)
    (hComplete : ∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N)
    (A₀ : TestDual (OneFormVal 𝔤)) (Φ₀ : TestDual V)
    (hA₀ : A₀ ∈ negHolderSpace (-kappaOf ϰ)) (hΦ₀ : Φ₀ ∈ negHolderSpace (-kappaOf ϰ))
    (hb₀ : b₀.val.1 = ⟨0, 0, A₀, Φ₀⟩)
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R)
    {C₀ Krough : ℝ} {E : Set (Input S ϰ a ε δ γ₀)}
    (hOrd : OrdinaryMapData D k χ ρ C₀ Krough E)
    (hCausal : ({ D.base with next := D.next }).IsCausal)
    {L₀ : ℝ} {Cu : ℝ → ℝ} (hUniform : UniformAt D k R P W L₀ Cu) :
    ∃ (A : Ω → ℝ → TestDual (OneFormVal 𝔤)) (Φ : Ω → ℝ → TestDual V),
      IsGlobalSYMHSol S (kappaOf ϰ) ρ 𝓕 P W A₀ Φ₀ A Φ R.t ∧
      (∀ᵐ x ∂P, ∀ m (t : ℝ), t ∈ Ioc (R.tReal m x) (R.tReal (m + 1) x) →
        (A x t, Φ x t) = let u := D.base.path (R.runInput W m x)
          (u.A (t - R.tReal m x), u.H (t - R.tReal m x))) := by
  have hPublic := Proofs.Section11.modifiedTimeSteps_of_internal hRun.1 hOrd hCausal
  have hStart : ∀ᵐ _ : Ω ∂P, IsRepresentedBy (A₀ - b₀.val.1.Aminus) b₀.val.1.Aplus ∧
      IsRepresentedBy (Φ₀ - b₀.val.1.Hminus) b₀.val.1.Hplus := by
    rw [hb₀]
    exact Eventually.of_forall fun _ => by simp [IsRepresentedBy]
  obtain ⟨A, Φ, hGlobal, hRead⟩ := exists_globalSolution_of_modifiedTimeSteps_internal
    S hκ χ ρ P W hW hComplete A₀ Φ₀ hA₀ hΦ₀ (fun _ => b₀) hStart D k
    (Proofs.Section11.publicRun R) hPublic hUniform.1
  refine ⟨A, Φ, hGlobal, ?_⟩
  filter_upwards [hRead] with x hx
  intro m t ht
  have hLen : R.tReal (m + 1) x - R.tReal m x = R.τ D W (m + 1) x := by
    rw [realClock_sum hRun.1 (m + 1), realClock_sum hRun.1 m, Finset.sum_range_succ,
      add_sub_cancel_left]
  let s := t - R.tReal m x
  have hs : s ∈ Ioc (0 : ℝ) (R.τ D W (m + 1) x) :=
    ⟨sub_pos.mpr ht.1, hLen ▸ sub_le_sub_right ht.2 _⟩
  have hTime : R.tReal m x + s = t := by dsimp only [s]; linarith
  have h := hx m s hs
  change A x (R.tReal m x + s) = (D.base.path (R.runInput W m x)).A s ∧
    Φ x (R.tReal m x + s) = (D.base.path (R.runInput W m x)).H s at h
  rw [hTime] at h
  exact Prod.ext h.1 h.2

end YangMillsGlobal.Modified

end

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

universe u

namespace YangMillsGlobal.Modified

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

/-- The run-row limit function uses constants selected before the mollifier,
probability space, and initial data. -/
private noncomputable def softMomentLimitFromRows_internal
    (C δ : ℝ) (Cinv CU : ℝ → ℝ → ℝ) (Crare : ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ := fun p =>
  softGaugeMomentLimit_internal
    (C ^ p * (∑' r : ℕ, (10 * δ / ((r : ℝ) + 1)) ^ (8 * p)) *
      (Cinv δ (16 * p) + Cinv δ (8 * p)))
    (CU δ) (Crare δ) p

/-- The initial and later moment estimates apply to the same pasted modified run. -/
private theorem actual_run_softGaugeMomentBounds_internal
    {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {D : ModifiedData S ϰ a ε δ γ₀}
    {k : Coefficients} {χ ρ : ℝ → ℝ} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
    {b₀ : RestartState S ϰ a ε δ γ₀} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
    {A₀ : TestDual (OneFormVal 𝔤)} {Φ₀ : TestDual V}
    {A : Ω → ℝ → TestDual (OneFormVal 𝔤)} {Φ : Ω → ℝ → TestDual V}
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R)
    {c C L₀ : ℝ} {Cshort : ℝ → ℝ} {CU Cinv : ℝ → ℝ → ℝ}
    {Crare : ℝ → ℝ → ℝ → ℝ}
    (hγ : 0 ≤ k.γ₁) (hϰ : 0 < ϰ) (hκ : 0 < kappaOf ϰ)
    (hκHalf : kappaOf ϰ < 1 / 2) (hε : 0 < ε) (hδ : 0 < δ)
    (hL₀ : 1 ≤ L₀) (hLinit : (b₀.val.2 : ℝ) ≤ 2 * L₀) (hC : 0 ≤ C)
    (hA₀ : A₀ ∈ negHolderSpace (-kappaOf ϰ))
    (hΦ₀ : Φ₀ ∈ negHolderSpace (-kappaOf ϰ))
    (hInverse : ModifiedInverseAt D k R P W c Cshort)
    (hRare : RareErrorsAt D k R P W (Crare δ))
    (hUniform : UniformAt D k R P W L₀ (CU δ))
    (hRandomStartRow : ∀ q ≥ (1 : ℝ), 0 < Cinv δ q ∧
      ∀ (J : Ω → ℕ) (hJ : IsStoppingTime R.G (fun x => (J x : WithTop ℕ))),
        (∀ᵐ x ∂P, 1 ≤ J x) →
        ∀ᵐ x ∂P,
          (⨆ r : ℕ, condLExp (stoppingTime_atModifiedIndex hJ).measurableSpace P
            (fun y => ENNReal.ofReal
              (R.τ D W (J y + r + 1) y ^ (-q))) x) ≤
            ENNReal.ofReal (Cinv δ q) *
              (R.XENN k (J x) x ^ (4 * q) +
                ENNReal.ofReal (R.L (J x) x) ^ (4 * q)))
    (hGlobal : IsGlobalSYMHSol S (kappaOf ϰ) ρ 𝓕 P W A₀ Φ₀ A Φ R.t)
    (hGlue : ∀ᵐ x ∂P, ∀ m (t : ℝ),
      t ∈ Ioc (R.tReal m x) (R.tReal (m + 1) x) →
      (A x t, Φ x t) = let u := D.base.path (R.runInput W m x)
        (u.A (t - R.tReal m x), u.H (t - R.tReal m x)))
    (hrow : ∀ m : ℕ, ∀ᵐ x ∂P,
      let u := D.base.path (R.runInput W m x)
      let τ := R.τ D W (m + 1) x
      ∀ s ∈ Ioc (0 : ℝ) τ,
        gaugeInvNorm S (kappaOf ϰ) (u.A s) (u.H s) ≤
          ENNReal.ofReal (C * τ⁻¹ ^ (4 : ℕ)))
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N) :
    ∀ p : ℝ, 1 ≤ p →
      (⨆ t ∈ Ici (0 : ℝ),
        ∫⁻ x, gaugeInvNorm S (kappaOf ϰ) (A x t) (Φ x t) ^ p ∂P) < ⊤ ∧
      limsup (fun t : ℝ =>
        ∫⁻ x, gaugeInvNorm S (kappaOf ϰ) (A x t) (Φ x t) ^ p ∂P) atTop ≤
          ENNReal.ofReal (softMomentLimitFromRows_internal C δ Cinv CU Crare p) := by
  intro p hp
  let X : Ω → ℝ → TestDual (OneFormVal 𝔤) × TestDual V :=
    fun x t => (A x t, Φ x t)
  have hZero (x : Ω) : X x 0 = (A₀, Φ₀) := by
    dsimp only [X]
    exact Prod.ext (hGlobal.2.2.2.2.1 x).1 (hGlobal.2.2.2.2.1 x).2
  let Kp : ℝ := C ^ p *
    (∑' r : ℕ, (10 * δ / ((r : ℝ) + 1)) ^ (8 * p)) *
      (Cinv δ (16 * p) + Cinv δ (8 * p))
  have hLater : ∀ t : ℝ, 3 * δ < t →
      (∫⁻ x, gaugeInvNorm S (kappaOf ϰ) (X x t).1 (X x t).2 ^ p ∂P) ≤
        ENNReal.ofReal Kp *
          ((∫⁻ x, R.XENN k (R.crossing D W (t - 3 * δ) x + 1) x ^ (64 * p) ∂P) +
            (∫⁻ x, ENNReal.ofReal
              (R.L (R.crossing D W (t - 3 * δ) x + 1) x) ^ (64 * p) ∂P)) +
          ENNReal.ofReal Kp := by
    intro t ht
    simpa only [Kp, X] using
      lintegral_actual_run_shifted_shortWindow_gaugeInvNorm_crossingMoments_internal
        hRun hδ hp hC (le_of_lt hε) t ht hUniform hNull hRandomStartRow hGlue hrow
  have hMoment := actual_run_deterministicTimeGaugeMomentBounds_internal hRun
    hγ hϰ hκ hκHalf hε hδ hp hL₀ hLinit hC hInverse hRare hUniform
    hA₀ hΦ₀ hZero hGlue hrow Kp hLater
  simpa only [softMomentLimitFromRows_internal, Kp] using hMoment

end YangMillsGlobal.Modified

namespace YangMillsGlobal.Proofs

open Filter MeasureTheory
open scoped Topology NNReal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Choose the numerical moment constant before the law and initial data, then
construct a pasted solution that satisfies the uniform and limiting bounds. -/
theorem eventually_exists_globalSoft_with_gaugeMomentBounds_internal
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      0 < kappaOf ϰ ∧ kappaOf ϰ < 1 / 2 ∧ ∃ C : ℝ → ℝ,
      ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous]
        (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)), IsCylindricalWiener 𝓕 P W →
        (∀ s : Set Ω, P s = 0 → MeasurableSet[𝓕 0] s) →
      ∀ (A₀ : TestDual (OneFormVal 𝔤)) (Φ₀ : TestDual V),
        A₀ ∈ negHolderSpace (-kappaOf ϰ) → Φ₀ ∈ negHolderSpace (-kappaOf ϰ) →
      ∀ ρ ∈ mollifierClass,
      ∃ (A : Ω → ℝ → TestDual (OneFormVal 𝔤)) (Φ : Ω → ℝ → TestDual V)
        (τ : ℕ → Ω → WithTop ℝ≥0),
        IsGlobalSYMHSol S (kappaOf ϰ) ρ 𝓕 P W A₀ Φ₀ A Φ τ ∧
        ∀ p : ℝ, 1 ≤ p →
          (⨆ t ∈ Set.Ici (0 : ℝ),
            ∫⁻ ω, gaugeInvNorm S (kappaOf ϰ) (A ω t) (Φ ω t) ^ p ∂P) < ⊤ ∧
          limsup (fun t : ℝ =>
            ∫⁻ ω, gaugeInvNorm S (kappaOf ϰ) (A ω t) (Φ ω t) ^ p ∂P) atTop ≤
              ENNReal.ofReal (C p) := by
  have hSlab := Modified.selectedSlabGaugeInvNorm_forModifiedRuns_internal.{u} S
  have hRows := Modified.with_softMomentRows_of_selectedSlab_internal S hSlab
  have hNear := Modified.eventually_soft_zeroInitialRun_with_internal S hRows
  filter_upwards [hNear] with ϰ hϰ
  rcases hϰ with ⟨hκ, hκHalf, χ, C₀, γ₀, a, ε, δ, Krough, c, Cord,
    k, Krem, b, hϰpos, ha, hε, hδ, hγ₁, hc, hCord, hMollifier⟩
  let Csoft : ℝ → ℝ := fun p => Modified.softMomentLimitFromRows_internal
    (b.2.2.2.2) δ (b.2.2.2.1) (b.2.2.1) (b.2.1) p
  refine ⟨hκ, hκHalf, Csoft, ?_⟩
  intro Ω mΩ P hProb 𝓕 hRight W hW hNull A₀ Φ₀ hA₀ hΦ₀ ρ hρ
  obtain ⟨D, E, Emod, hOrd, hMod, hCausal, hAt⟩ := hMollifier ρ hρ
  obtain ⟨_, hInitial⟩ := hAt P 𝓕 W hW hNull
  obtain ⟨b₀, hb₀, hL₀, hLinit, R, hRun, hRowsRun⟩ :=
    hInitial A₀ Φ₀ hA₀ hΦ₀
  rcases hRowsRun with ⟨hInverse, hRare, hUniform, hRandom, hCslab, hrow⟩
  have hb₀zero : b₀.val.1 = ⟨0, 0, A₀, Φ₀⟩ := by
    have hfst := congrArg Prod.fst hb₀
    simpa using hfst
  obtain ⟨A, Φ, hGlobal, hGlue⟩ := Modified.exists_softPasting_of_zeroInitialRun_internal
    hκ hW hNull A₀ Φ₀ hA₀ hΦ₀ hb₀zero hRun hOrd hCausal hUniform
  refine ⟨A, Φ, R.t, hGlobal, ?_⟩
  have hγ : 0 ≤ k.γ₁ := by linarith [hγ₁]
  intro p hp
  have hMoment := Modified.actual_run_softGaugeMomentBounds_internal
    hRun hγ hϰpos hκ hκHalf hε hδ hL₀ hLinit hCslab.le hA₀ hΦ₀
    hInverse hRare hUniform hRandom hGlobal hGlue hrow hNull p hp
  simpa only [Csoft, Modified.softMomentLimitFromRows_internal] using hMoment

private theorem zero_mem_negHolderSpace_of_neg_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ} (hα : α < 0) :
    (0 : TestDual E) ∈ negHolderSpace α := by
  have hdist : IsDistribution (0 : TestDual E) := by
    refine ⟨0, 0, ?_⟩
    intro φ
    simp
  refine ⟨hdist, ?_⟩
  refine ⟨fun _ => 0, fun _ => 0, ?_, ?_⟩
  · intro j
    constructor
    · exact contDiff_const
    · intro φ
      simp
  · simp [negHolderNorm, hα, hdist, heatFlow]

/-- Repair the exceptional fixed-time rough-data set with zero. The only
measurability input is the deterministic tested-little-data theorem. -/
private theorem aemeasurable_gaugeInvNorm_of_globalSolution_internal
    {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (S : YMHSetting n 𝔤 V) (κ : ℝ) (hκ : 0 < κ) (hκHalf : κ < 1 / 2)
    (ρ : ℝ → ℝ)
    (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V))
    (A₀ : TestDual (OneFormVal 𝔤)) (Φ₀ : TestDual V)
    (A : Ω → ℝ → TestDual (OneFormVal 𝔤)) (Φ : Ω → ℝ → TestDual V)
    (τ : ℕ → Ω → WithTop ℝ≥0)
    (hGlobal : IsGlobalSYMHSol S κ ρ 𝓕 P W A₀ Φ₀ A Φ τ)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N)
    (t : ℝ) (ht : 0 ≤ t) :
    AEMeasurable (fun ω => gaugeInvNorm S κ (A ω t) (Φ ω t)) P := by
  classical
  have htNN : ((t.toNNReal : ℝ)) = t := Real.coe_toNNReal _ ht
  have hAmeas : ∀ φ : testFunctions,
      Measurable[mΩ, borel (OneFormVal 𝔤)] (fun ω => A ω t φ) := by
    intro φ
    have hm := (hGlobal.1 t.toNNReal φ).1
    simpa only [htNN] using hm.mono (𝓕.le t.toNNReal) le_rfl
  have hΦmeas : ∀ φ : testFunctions,
      Measurable[mΩ, borel V] (fun ω => Φ ω t φ) := by
    intro φ
    have hm := (hGlobal.1 t.toNNReal φ).2
    simpa only [htNN] using hm.mono (𝓕.le t.toNNReal) le_rfl
  have hLoc : ∀ᵐ ω ∂P,
      IsLocBddNegHolder (-κ) (A ω) ∧ IsLocBddNegHolder (-κ) (Φ ω) :=
    hGlobal.2.2.2.2.2.2.2.1
  have hLittle : ∀ᵐ ω ∂P,
      A ω t ∈ negHolderSpace (-κ) ∧ Φ ω t ∈ negHolderSpace (-κ) := by
    filter_upwards [hLoc] with ω hω
    exact ⟨hω.1.1 t ht, hω.2.1 t ht⟩
  let bad : Set Ω :=
    {ω | ¬ (A ω t ∈ negHolderSpace (-κ) ∧ Φ ω t ∈ negHolderSpace (-κ))}
  have hbad0 : P bad = 0 := by
    simpa [bad] using (ae_iff.mp hLittle)
  have hbadF : MeasurableSet[𝓕 0] bad := hNull bad hbad0
  have hbad : MeasurableSet[mΩ] bad := 𝓕.le 0 bad hbadF
  let A' : Ω → TestDual (OneFormVal 𝔤) := fun ω => if ω ∈ bad then 0 else A ω t
  let Φ' : Ω → TestDual V := fun ω => if ω ∈ bad then 0 else Φ ω t
  have hA'meas : ∀ φ : testFunctions,
      Measurable[mΩ, borel (OneFormVal 𝔤)] (fun ω => A' ω φ) := by
    intro φ
    have hZero : Measurable[mΩ, borel (OneFormVal 𝔤)]
        (fun _ : Ω => (0 : TestDual (OneFormVal 𝔤)) φ) := measurable_const
    simpa only [A', bad, Set.mem_ofPred_eq,
      apply_ite (fun u : TestDual (OneFormVal 𝔤) => u φ)] using
      (Measurable.ite hbad hZero (hAmeas φ))
  have hΦ'meas : ∀ φ : testFunctions,
      Measurable[mΩ, borel V] (fun ω => Φ' ω φ) := by
    intro φ
    have hZero : Measurable[mΩ, borel V]
        (fun _ : Ω => (0 : TestDual V) φ) := measurable_const
    simpa only [Φ', bad, Set.mem_ofPred_eq, apply_ite (fun u : TestDual V => u φ)] using
      (Measurable.ite hbad hZero (hΦmeas φ))
  have hA'Little : ∀ ω, A' ω ∈ negHolderSpace (-κ) := by
    intro ω
    by_cases hω : ω ∈ bad
    · simpa [A', hω] using
        (zero_mem_negHolderSpace_of_neg_internal (E := OneFormVal 𝔤)
          (neg_lt_zero.mpr hκ))
    · have hpair : A ω t ∈ negHolderSpace (-κ) ∧ Φ ω t ∈ negHolderSpace (-κ) := by
        simpa [bad] using hω
      simpa [A', hω] using hpair.1
  have hΦ'Little : ∀ ω, Φ' ω ∈ negHolderSpace (-κ) := by
    intro ω
    by_cases hω : ω ∈ bad
    · simpa [Φ', hω] using
        (zero_mem_negHolderSpace_of_neg_internal (E := V) (neg_lt_zero.mpr hκ))
    · have hpair : A ω t ∈ negHolderSpace (-κ) ∧ Φ ω t ∈ negHolderSpace (-κ) := by
        simpa [bad] using hω
      simpa [Φ', hω] using hpair.2
  have houtside : ∀ᵐ ω ∂P, ω ∉ bad :=
    (ae_iff).2 (by simpa only [not_not, Set.ofPred_mem_eq] using hbad0)
  have hGaugeEq :
      (fun ω => gaugeInvNorm S κ (A' ω) (Φ' ω)) =ᵐ[P]
        (fun ω => gaugeInvNorm S κ (A ω t) (Φ ω t)) := by
    filter_upwards [houtside] with ω hω
    simp [A', Φ', hω]
  exact (measurable_gaugeInvNorm_of_tested_little_internal
    S hκ hκHalf A' Φ' hA'Little hΦ'Little hA'meas hΦ'meas).aemeasurable.congr hGaugeEq

/-- Global existence and moment bounds on the same pasted solution. -/
theorem global_soft (S : YMHSetting n 𝔤 V) :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∃ C : ℝ → ℝ,
      ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous]
        (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)), IsCylindricalWiener 𝓕 P W →
        (∀ s : Set Ω, P s = 0 → MeasurableSet[𝓕 0] s) →
      ∀ (A₀ : TestDual (OneFormVal 𝔤)) (Φ₀ : TestDual V),
        A₀ ∈ negHolderSpace (-kappaOf ϰ) → Φ₀ ∈ negHolderSpace (-kappaOf ϰ) →
      ∀ ρ ∈ mollifierClass,
      ∃ (A : Ω → ℝ → TestDual (OneFormVal 𝔤)) (Φ : Ω → ℝ → TestDual V)
        (τ : ℕ → Ω → WithTop ℝ≥0),
        IsGlobalSYMHSol S (kappaOf ϰ) ρ 𝓕 P W A₀ Φ₀ A Φ τ ∧
        ∀ p : ℝ, 1 ≤ p →
          (∀ t : ℝ, 0 ≤ t →
            AEMeasurable (fun ω => gaugeInvNorm S (kappaOf ϰ) (A ω t) (Φ ω t)) P) ∧
          (⨆ t ∈ Set.Ici (0 : ℝ), ∫⁻ ω, gaugeInvNorm S (kappaOf ϰ) (A ω t) (Φ ω t) ^ p ∂P) < ⊤ ∧
          limsup (fun t : ℝ => ∫⁻ ω, gaugeInvNorm S (kappaOf ϰ) (A ω t) (Φ ω t) ^ p ∂P) atTop ≤
            ENNReal.ofReal (C p) := by
  filter_upwards [eventually_exists_globalSoft_with_gaugeMomentBounds_internal S] with ϰ hϰ
  obtain ⟨hκ, hκHalf, C, hForInputs⟩ := hϰ
  refine ⟨C, ?_⟩
  intro Ω mΩ P hProb 𝓕 hRight W hW hNull A₀ Φ₀ hA₀ hΦ₀ ρ hρ
  obtain ⟨A, Φ, τ, hGlobal, hMoments⟩ :=
    hForInputs Ω P 𝓕 W hW hNull A₀ Φ₀ hA₀ hΦ₀ ρ hρ
  refine ⟨A, Φ, τ, hGlobal, fun p hp => ⟨?_, hMoments p hp⟩⟩
  intro t ht
  exact aemeasurable_gaugeInvNorm_of_globalSolution_internal
    S (kappaOf ϰ) hκ hκHalf ρ 𝓕 P W A₀ Φ₀ A Φ τ hGlobal hNull t ht

end YangMillsGlobal.Proofs

end
