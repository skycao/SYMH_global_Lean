/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section11.ModifiedIterationConsumerEstimatesStatement
public import YangMillsGlobal.Global.ModifiedIteration

import Mathlib.Tactic
import YangMillsGlobal.Global.ModifiedInteriorRemainder
import YangMillsGlobal.Global.ModifiedPacket
import YangMillsGlobal.Global.OrdinaryCloseAndSelectTwo
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.Global.UniformMomentBounds

/-! # Proof of `modifiedIterationConsumerEstimates` -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs.Section11

open Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}

private theorem initialSplit_ceil {L₀ : ℝ} {z : Split 𝔤 V} (ha : 0 ≤ a)
    (hz : IsModifiedInitialSplit S ϰ a ε δ γ₀ L₀ z) :
    IsLAdmissible S ϰ a ε δ γ₀ ⌈L₀⌉₊ z := by
  obtain ⟨hL, hA, hH, hAn, hHn⟩ := hz
  have hceil : L₀ ≤ (⌈L₀⌉₊ : ℝ) := Nat.le_ceil _
  have h1 : (1 : ℕ) ≤ ⌈L₀⌉₊ := by exact_mod_cast hL.trans hceil
  have hpow : ENNReal.ofReal L₀ ^ a ≤ (⌈L₀⌉₊ : ℝ≥0∞) ^ a := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal hceil) ha
  exact ⟨h1, hA, hH, hAn.trans hpow, hHn.trans hpow⟩

/-- Internal (#98; TeX L14169–14258). Project the clock, states and stopping laws
from an internal run to the public record. -/
@[expose] def publicRun (R : ModifiedRun S ϰ a ε δ γ₀ 𝓕) : ModifiedPublicRun S ϰ a ε δ γ₀ 𝓕 :=
  ⟨R.clock, R.state, R.stop, R.mono⟩

/-- Internal (#98; TeX L14169–14258). Project the internal run and map laws to
`modifiedTimeSteps` on the same maps and coefficients. -/
theorem modifiedTimeSteps_of_internal
    {P : Measure Ω} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
    {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
    {χ ρ : ℝ → ℝ} {C₀ Krough : ℝ} {b₀ : RestartState S ϰ a ε δ γ₀}
    {E : Set (Input S ϰ a ε δ γ₀)}
    (hRun : RunData D k χ ρ P 𝓕 W b₀ R) (hOrd : OrdinaryMapData D k χ ρ C₀ Krough E)
    (hCausal : ({ D.base with next := D.next }).IsCausal) :
    modifiedTimeSteps C₀ Krough χ ρ P W (fun _ => b₀) D k (publicRun R) := by
  obtain ⟨hMeas, _, _, hPrep, _, hPath, _, _, _⟩ := hOrd
  refine ⟨hRun, hCausal, hPath, hMeas, ?_⟩
  intro s
  obtain ⟨hp, hs, hw, hh, hb⟩ := hPrep s
  exact ⟨hp, hs, hw, hb, hh⟩

-- The ordinary coefficient rows project without changing the maps or coefficients.
private theorem modifiedOrdinaryCoefficientRows_of_internal
    {P : Measure Ω} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
    {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}
    {χ ρ : ℝ → ℝ} {C₀ c C : ℝ} {Krem : ℝ → ℝ}
    (hC : 0 < C) (hOrd : OrdinaryRowsAt D k χ ρ C₀ c C Krem P 𝓕 W) :
    modifiedOrdinaryCoefficientRows C₀ C D k P 𝓕 W :=
  ⟨hC, hOrd.2.2.2⟩

-- The projection to the public record preserves the fixed-law estimates of the packet.
private theorem publicRun_estimates_of_internal
    {P : Measure Ω} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
    {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
    {χ ρ : ℝ → ℝ} {b₀ : RestartState S ϰ a ε δ γ₀} {z : Split 𝔤 V} {L₀ C₀ c : ℝ}
    {b : PacketBounds} (hRun : RunData D k χ ρ P 𝓕 W b₀ R) (hz : b₀.val.1 = z)
    (hStep : StepEstimatesAt D k R P W c C₀ b.toStepBounds)
    (hRare : RareErrorsAt D k R P W (b.rareErrors δ))
    (hUniform : UniformAt D k R P W L₀ (b.uniform δ)) :
    modifiedIterationUniformAt D k (publicRun R) P W L₀ z (b.uniform δ) ∧
      modifiedIterationStepBoundsAt D k (publicRun R) P W c b.basic (b.moments δ)
        (b.rareErrors δ 1) := by
  constructor
  · refine ⟨hUniform.1, hUniform.2.1, ?_⟩
    intro p hp
    obtain ⟨hC, Zn, Zt, hZn, hZt, hBounds⟩ := hUniform.2.2 p hp
    refine ⟨hC, Zn, Zt, hZn, hZt, ?_⟩
    simpa only [ModifiedRun.XENN, hRun.2.1, hz] using hBounds
  · obtain ⟨_, hBasicC, _, _, hInv, _, _, hBasic, _, _, _, _, hLinear⟩ := hStep
    refine ⟨hInv.1, hBasicC, hInv.2.1, ?_, hBasic.2, hLinear, ?_⟩
    · intro p hp m
      obtain ⟨hMeasTau, hMoment, _⟩ := (hInv.2.2 p hp).2 m
      exact ⟨hMeasTau, hMoment⟩
    · intro p hp
      obtain ⟨hC, hLevel⟩ := hRare 1 p zero_lt_one hp
      exact ⟨hC, fun m => (hLevel m).mono fun _ h => h.2.2.2.1⟩

/-- For fixed maps, noise and initial state, the two stopped clocks and indexed
splits in the modified scheme agree almost surely at all indices (L14189–14256). -/
theorem modifiedRunData_unique_ae
    {P : Measure Ω} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
    {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {χ ρ : ℝ → ℝ}
    {b₀ : Ω → RestartState S ϰ a ε δ γ₀}
    {R R' : ModifiedPublicRun S ϰ a ε δ γ₀ 𝓕}
    (h : modifiedRunData D k χ ρ P 𝓕 W b₀ R) (h' : modifiedRunData D k χ ρ P 𝓕 W b₀ R') :
    ∀ᵐ x ∂P, ∀ m, R.t m x = R'.t m x ∧ R.state m x = R'.state m x := by
  rw [ae_all_iff]
  intro m
  induction m with
  | zero =>
    exact ae_of_all P fun x =>
      ⟨(congrFun h.1 x).trans (congrFun h'.1 x).symm,
        (congrFun h.2.1 x).trans (congrFun h'.2.1 x).symm⟩
  | succ m ih =>
    filter_upwards [ih, h.2.2.2.2 m, h'.2.2.2.2 m] with x hx hs hs'
    have hi : R.runInput W m x = R'.runInput W m x := by
      unfold ModifiedPublicRun.runInput restartInput
      refine Prod.ext hx.2 ?_
      funext j
      unfold testedWienerPath shiftNoise
      rw [hx.1]
    have hτ : R.tauNN D W (m + 1) x = R'.tauNN D W (m + 1) x :=
      congrArg D.base.duration hi
    obtain ⟨_, _, _, _, _, _, _, _, hNext, _, _, _⟩ := hs
    obtain ⟨_, _, _, _, _, _, _, _, hNext', _, _, _⟩ := hs'
    exact ⟨by rw [h.2.2.1 m x, h'.2.2.1 m x, hx.1, hτ],
      hNext.trans ((congrArg D.next hi).trans hNext'.symm)⟩

section Transport

variable {P : Measure Ω} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
  {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}
  {R R' : ModifiedPublicRun S ϰ a ε δ γ₀ 𝓕}

private theorem runInput_eq_at {m : ℕ} {x : Ω}
    (ht : R.t m x = R'.t m x) (hb : R.state m x = R'.state m x) :
    R.runInput W m x = R'.runInput W m x := by
  unfold ModifiedPublicRun.runInput restartInput
  refine Prod.ext hb ?_
  funext j
  unfold testedWienerPath shiftNoise
  rw [ht]

private theorem stoppingSpace_eq_of_ae_eq {t t' : Ω → WithTop ℝ≥0}
    (hStop : IsStoppingTime 𝓕 t) (hStop' : IsStoppingTime 𝓕 t')
    (h : t =ᵐ[P] t') (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N) :
    hStop.measurableSpace = hStop'.measurableSpace := by
  have mono_of_eq {u v : Ω → WithTop ℝ≥0} (hu : IsStoppingTime 𝓕 u) (hv : IsStoppingTime 𝓕 v)
      (heq : u =ᵐ[P] v) : hu.measurableSpace ≤ hv.measurableSpace := by
    intro s hs
    refine (hv.measurableSet s).2 ⟨((hu.measurableSet s).1 hs).1, fun i => ?_⟩
    let N := {x | u x ≠ v x}
    let A := s ∩ {x | u x ≤ i}
    let B := s ∩ {x | v x ≤ i}
    have hN : P N = 0 := ae_iff.1 heq
    have hMeas (E : Set Ω) (hE : E ⊆ N) : MeasurableSet[𝓕 i] E :=
      𝓕.mono (show (0 : ℝ≥0) ≤ i from bot_le) E (hNull E (measure_mono_null hE hN))
    have hAB : B \ N = A \ N := by
      ext x
      by_cases hx : u x = v x <;> simp [A, B, N, hx]
    change MeasurableSet[𝓕 i] B
    rw [← sdiff_union_inter B N, hAB]
    exact ((((hu.measurableSet s).1 hs).2 i).diff (hMeas N subset_rfl)).union
      (hMeas (B ∩ N) inter_subset_right)
  exact le_antisymm (mono_of_eq hStop hStop' h) (mono_of_eq hStop' hStop h.symm)

private theorem uniformAt_transport {L₀ : ℝ} {z : Split 𝔤 V} {C : ℝ → ℝ}
    (hAgree : ∀ᵐ x ∂P, ∀ m, R.t m x = R'.t m x ∧ R.state m x = R'.state m x)
    (h : modifiedIterationUniformAt D k R P W L₀ z C) :
    modifiedIterationUniformAt D k R' P W L₀ z C := by
  have hEnergy {x : Ω} {m : ℕ} (he : R.state m x = R'.state m x) :
      R.XENN k m x = R'.XENN k m x := by simp only [ModifiedPublicRun.XENN, he]
  have hIndex (m : ℕ) : R.XENN k m =ᵐ[P] R'.XENN k m := hAgree.mono fun _ hx => hEnergy (hx m).2
  have hCross (t : ℝ) : (fun x => R.XENN k (R.crossing D W t x + 1) x) =ᵐ[P]
      fun x => R'.XENN k (R'.crossing D W t x + 1) x := by
    filter_upwards [hAgree] with x hx
    have hτ : ∀ j, R.tau D W j x = R'.tau D W j x
      | 0 => rfl
      | j+1 => by
        simp only [ModifiedPublicRun.tau, ModifiedPublicRun.tauNN, Function.comp_apply,
          runInput_eq_at (W := W) (hx j).1 (hx j).2]
    have he : R.crossing D W t x = R'.crossing D W t x := by
      unfold ModifiedPublicRun.crossing crossingIndex
      simp only [hτ]
    rw [he]
    exact hEnergy (hx _).2
  obtain ⟨hDiv, hFinite, hMom⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hAgree, hDiv] with x hx hd
    simpa only [show (fun m => R.t m x) = (fun m => R'.t m x) from funext (fun m =>
      (hx m).1)] using hd
  · intro t ht
    filter_upwards [hAgree, hFinite t ht] with x hx he
    obtain ⟨m, hm, ht'⟩ := he
    exact ⟨m, hm, by simpa only [ModifiedPublicRun.tReal, (hx m).1] using ht'⟩
  · intro p hp
    obtain ⟨hC, Zn, Zt, hn, ht, hBounds⟩ := hMom p hp
    refine ⟨hC, Zn, Zt, ?_, ?_, hBounds⟩
    · intro m
      obtain ⟨hm, hZm, he⟩ := hn m
      exact ⟨hm.congr (hIndex m), hZm,
        he.trans (condLExp_congr_ae ((hIndex m).mono fun _ hx => congrArg (· ^ p) hx))⟩
    · intro t ht'
      obtain ⟨hm, hZm, he⟩ := ht t ht'
      exact ⟨hm.congr (hCross t), hZm,
        he.trans (condLExp_congr_ae ((hCross t).mono fun _ hx => congrArg (· ^ p) hx))⟩

private theorem stepBoundsAt_transport {χ ρ : ℝ → ℝ} {b₀ : Ω → RestartState S ϰ a ε δ γ₀}
    {c Cbasic : ℝ} {Clinear Clevel : ℝ → ℝ}
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N)
    (hRun' : modifiedRunData D k χ ρ P 𝓕 W b₀ R')
    (hAgree : ∀ᵐ x ∂P, ∀ m, R.t m x = R'.t m x ∧ R.state m x = R'.state m x)
    (hCap : ∀ b : RestartState S ϰ a ε δ γ₀,
      (stateCap S ϰ a ε δ γ₀ b : ℝ)⁻¹ ≤
        2 / ε * (covEnergy S (rOf ϰ) k.γ₁ 3 b.val.1.Aplus b.val.1.Hplus).toReal + δ⁻¹ + ε⁻¹ +
          (b.val.2 : ℝ))
    (h : modifiedIterationStepBoundsAt D k R P W c Cbasic Clinear Clevel) :
    modifiedIterationStepBoundsAt D k R' P W c Cbasic Clinear Clevel := by
  have hG (m : ℕ) : (R.G m : MeasurableSpace Ω) = R'.G m :=
    stoppingSpace_eq_of_ae_eq (R.stop m) (R'.stop m) (hAgree.mono fun _ hx => (hx m).1) hNull
  have hInput (m : ℕ) : R.runInput W m =ᵐ[P] R'.runInput W m :=
    hAgree.mono fun _ hx => runInput_eq_at (hx m).1 (hx m).2
  have hDuration (m : ℕ) : R.tauNN D W (m + 1) =ᵐ[P] R'.tauNN D W (m + 1) :=
    (hInput m).mono fun _ hx => congrArg D.base.duration hx
  obtain ⟨hc, hC, _, hInv, hBasic, hLinear, hLevel⟩ := h
  refine ⟨hc, hC, fun m x => hCap (R'.state m x), ?_, ?_, ?_, ?_⟩
  · intro p hp m
    refine ⟨((hRun'.2.2.2.1 m).2.2.2.1).mono (R'.G.le (m + 1)) le_rfl, ?_⟩
    have hInt : (fun x => ENNReal.ofReal (R.tau D W (m + 1) x ^ (-p))) =ᵐ[P]
        fun x => ENNReal.ofReal (R'.tau D W (m + 1) x ^ (-p)) :=
      (hDuration m).mono fun _ hx => congrArg (fun v : ℝ≥0 => ENNReal.ofReal ((v : ℝ) ^ (-p))) hx
    have he := condLExp_congr_ae (mΩ := R.G m) hInt
    rw [hG m] at he
    have hb := (hInv p hp m).2
    rw [hG m] at hb
    filter_upwards [he, hb, hAgree] with x hx hb hstate
    rw [← hx, ← show R.T (m + 1) x = R'.T (m + 1) x by
      simp only [ModifiedPublicRun.T, ModifiedPublicRun.TNN, Function.comp_apply, (hstate m).2]]
    exact hb
  · intro m
    filter_upwards [hBasic m, hAgree, hInput m, hDuration m] with x hb hx hi hd
    simpa only [ModifiedPublicRun.TNN, Function.comp_apply, (hx (m + 1)).2, hi, hd] using hb
  · intro p hp
    obtain ⟨hpos, hLinear⟩ := hLinear p hp
    refine ⟨hpos, fun m => ?_⟩
    let F (r : ModifiedPublicRun S ϰ a ε δ γ₀ 𝓕) (x : Ω) : ℝ≥0∞ :=
      let j := m + 1
      let i := r.runInput W m x
      let z := (r.state j x).val.1
      let κ := kappaOf ϰ
      let v := rOf ϰ
      globalCovHolderNormCurv S S.bracket κ (-κ) ε δ v γ₀ z.Aplus (endpointLinear D k i) ^ p +
        globalCovHolderNorm S (higgsAct S) κ (-κ) ε δ v γ₀ z.Aplus
          ((D.base.path i).Z (r.tau D W j x)) ^ p
    have hF : F R =ᵐ[P] F R' := by
      filter_upwards [hAgree, hInput m, hDuration m] with x hx hi hd
      simp only [F, ModifiedPublicRun.tau, (hx (m + 1)).2, hi, hd]
    have hm : AEMeasurable (F R) P ∧
        condLExp (R.G m) P (F R) ≤ᵐ[P] fun _ => ENNReal.ofReal (Clinear p) := hLinear m
    rw [hG m] at hm
    exact ⟨hm.1.congr hF, (condLExp_congr_ae (mΩ := R'.G m) hF).symm.le.trans hm.2⟩
  · intro p hp
    obtain ⟨hpos, hLevel⟩ := hLevel p hp
    refine ⟨hpos, fun m => ?_⟩
    have hL : (fun x => ENNReal.ofReal (R.L (m + 1) x) ^ p) =ᵐ[P]
        fun x => ENNReal.ofReal (R'.L (m + 1) x) ^ p :=
      hAgree.mono fun x hx => by simp only [ModifiedPublicRun.L, (hx (m + 1)).2]
    have hX : (fun x => ENNReal.ofReal (R.X k (m + 1) x) ^ (p / 10)) =ᵐ[P]
        fun x => ENNReal.ofReal (R'.X k (m + 1) x) ^ (p / 10) :=
      hAgree.mono fun x hx => by
        simp only [ModifiedPublicRun.X, ModifiedPublicRun.XENN, (hx (m + 1)).2]
    have heL := condLExp_congr_ae (mΩ := R.G m) hL
    have heX := condLExp_congr_ae (mΩ := R.G m) hX
    have hb := hLevel m
    unfold condMoment at hb ⊢
    rw [hG m] at heL heX hb
    filter_upwards [heL, heX, hb] with x hLx hXx hb
    rwa [← hLx, ← hXx]

end Transport

/-- The #98 bounds used by the hard global theorem and the deterministic-time estimates,
on every lawful run for one choice of the modified maps (L14299–14310, L14335–14370,
L14449–14474, L14713–14719 and L14990–14994, and L9228–9232 as used in §11.4). -/
theorem modifiedIterationConsumerEstimates (S : YMHSetting n 𝔤 V) :
    modifiedIterationConsumerEstimatesStatement.{uLaw} S := by
  have hPacket := modifiedPacketGoal_internal_thm.{uLaw, _, _} S
  unfold modifiedPacketGoal WithModifiedRun at hPacket
  intro χ hχ
  filter_upwards [hPacket χ hχ, interiorRemainder_of_closedStep S χ hχ] with C₀ hPacket hRemainder
  filter_upwards [hPacket, inverseCap_internal S, hRemainder] with γ₀ hPacket hInv hRemainder
  filter_upwards [hPacket, hInv] with γ₁ hPacket hInv
  filter_upwards [hPacket, hInv, self_mem_nhdsWithin (a := (0 : ℝ)) (s :=
    Ioi 0)] with a hPacket hInv ha
  filter_upwards [hPacket, hInv, hRemainder] with ϰ hPacket hInv hRemainder
  obtain ⟨ε₀, hε₀, hPacket⟩ := hPacket
  obtain ⟨e, he, Crem, hCrem, hRemainder⟩ := hRemainder
  refine ⟨min ε₀ e, ⟨lt_min hε₀.1 he, (min_le_left _ _).trans hε₀.2⟩, ?_⟩
  intro ε hε
  have hεPacket := Ioc_subset_Ioc_right (min_le_left _ _) hε
  obtain ⟨k, hγ, h₄, hᵣ, hmid, hchange, Krough, c, δPacket, hKr, _, hδPacket,
      Krem, bounds, Cstep, _, hCstep, hPacket⟩ := hPacket ε hεPacket
  obtain ⟨δInv, hδInv, hInv⟩ := hInv ε ⟨hε.1, hεPacket.2.trans hε₀.2⟩
  refine ⟨k, hγ, h₄, hᵣ, hmid, hchange, Krough, hKr, min δPacket δInv, lt_min hδPacket hδInv, ?_⟩
  intro δ hδ
  refine ⟨⟨Cstep, c, bounds.basic, bounds.moments δ, bounds.rareErrors δ 1,
    bounds.uniform δ, Crem⟩, ?_⟩
  intro ρ hρ
  obtain ⟨D, E, _, hOrd, _, hCausal, hLaw⟩ :=
    hPacket ρ hρ δ (Ioc_subset_Ioc_right (min_le_left _ _) hδ)
  refine ⟨D, ?_⟩
  intro Ω mΩ P hP 𝓕 h𝓕 W hW hNull L₀ z hz hA hH
  obtain ⟨hOrdRows, hExists⟩ := hLaw P 𝓕 W hW hNull
  let hceil := initialSplit_ceil (mem_Ioi.mp ha).le hz
  obtain ⟨R, hRun, hSteps, _, hRare, _, _, _, _, _, hUniform⟩ := hExists L₀ hz.1 z hceil hA hH
  have hPublic := modifiedTimeSteps_of_internal hRun.1 hOrd hCausal
  have hBounds := publicRun_estimates_of_internal hRun.1 rfl hSteps hRare hUniform
  refine ⟨⟨(z, ⌈L₀⌉₊), hceil⟩, rfl, ⟨publicRun R, hPublic⟩, fun R' hRun' => ?_⟩
  have hAgree := modifiedRunData_unique_ae hPublic.1 hRun'.1
  refine ⟨modifiedOrdinaryCoefficientRows_of_internal hCstep hOrdRows,
    uniformAt_transport hAgree hBounds.1, stepBoundsAt_transport hNull hRun'.1 hAgree ?_ hBounds.2,
    ?_⟩
  · intro b
    rw [hγ]
    exact hInv δ (Ioc_subset_Ioc_right (min_le_right _ _) hδ) b
  · refine ⟨hCrem, fun m => ?_⟩
    obtain ⟨_, _, _, hPrepare, _, _, hEm, hFull, hPath⟩ := hOrd
    have hSection (b : RestartState S ϰ a ε δ γ₀) :
        ∀ᵐ y ∂(P.map (testedWienerPath W)), (b, y) ∈ E :=
      (ae_map_iff hW.measurable_testedWienerPath.aemeasurable
        (hEm.preimage measurable_prodMk_left)).2 (hFull P 𝓕 W hW b)
    have hFinite (j : ℕ) (x : Ω) : R'.t j x ≠ ⊤ := by
      induction j with
      | zero =>
        rw [congrFun hRun'.1.1 x]
        exact WithTop.coe_ne_top
      | succ j ih =>
        rw [hRun'.1.2.2.1 j x]
        exact WithTop.add_ne_top.mpr ⟨ih, WithTop.coe_ne_top⟩
    have hHit : ∀ᵐ x ∂P, R'.runInput W m x ∈ E :=
      hW.ae_ordinaryRestart_mem_of_ae_ae (R'.stop m) (ae_of_all P (hFinite m))
        (hRun'.1.2.2.2.1 m).1 hEm (Eventually.of_forall hSection)
    filter_upwards [hRun'.1.2.2.2.2 m, hHit] with x hx hmem
    let i := R'.runInput W m x
    let τ := R'.tauNN D W (m + 1) x
    let w := shiftNoise W (R'.t m) x
    obtain ⟨hτ, hτcap, _, hCert, hClosed, _⟩ := hx
    have hw : RegularNoisePath w :=
      ⟨hW.isDistribution_shiftNoise (R'.t m) x, hW.continuous_shiftNoise (R'.t m) x⟩
    obtain ⟨_, _, _, _, hFacts, _, _, _⟩ := hPath i.1 w hw hmem
    obtain ⟨hPrep, hSlab, _, _, _⟩ := hPrepare i.1
    have hCap := ordinaryRestart_cap_le_epsilon_internal hε.1.le i.1
    have hτe : (τ : ℝ) ≤ e :=
      ((NNReal.coe_le_coe.mpr hτcap).trans hCap).trans (hε.2.trans (min_le_right _ _))
    exact hRemainder hτ hτcap hτe hρ hPrep.1 hSlab hFacts hCert hClosed

end YangMillsGlobal.Proofs.Section11

end
