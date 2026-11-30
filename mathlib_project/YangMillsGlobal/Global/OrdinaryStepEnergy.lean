/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryPreparationSelection
public import YangMillsGlobal.Frozen.Section5.DeterministicIterationEnergyBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Deterministic.IterationHiggsPairing
import YangMillsGlobal.Deterministic.IterationParameters
import YangMillsGlobal.Deterministic.IterationStep
import YangMillsGlobal.Deterministic.RegularLinearHiggs
import YangMillsGlobal.Frozen.Gauge.ExistsUniqueGaugeActionHiggs
import YangMillsGlobal.Frozen.Section5.DeterministicSystemUniqueness
import YangMillsGlobal.Gauge.HiggsActionLimit
import YangMillsGlobal.InvNorm.HolderGaugeOperations
import YangMillsGlobal.InvNorm.RelativeGaugeActionTrace
import YangMillsGlobal.InvNorm.RelativeGaugeChartInitial

/-! # The ordinary step energy inequality and replacement -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- Internal (#100; C6). The mid-step energy inequality and the absolute replacement bound. -/
@[expose] def restartEnergyAndReplacement_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2,
    ∀ᶠ γ₁ : ℝ in 𝓝[>] 4, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ c₄ > (0 : ℝ), ∃ cᵣ > (0 : ℝ), ∀ Krough > (0 : ℝ),
    ∃ Kmid > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
    ∀ ε ∈ Ioc 0 ε₀, ∀ ρ ∈ mollifierClass, ∀ (Cbasic δ₀ : ℝ) (Krem : ℝ → ℝ),
    0 < Cbasic → 0 < δ₀ → (∀ β, 0 < Krem β) → 4 < γ₁ →
    ∃ C > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀,
    ∀ {z₂ : Split 𝔤 V} {L : ℕ} {d₂ : Prepared S} {B₂ : ℝ → Torus2 → Conn}
      {w₂ : ℝ → TestDual Noise} {u₂ : StepPath S} {τ t : ℝ≥0}
      {U : TestDual Conn} {Z : TestDual V},
    let T₂ := capOf S ε δ (rOf ϰ) γ₀ z₂.Aplus z₂.Hplus L
    IsLAdmissible S ϰ a ε δ γ₀ L z₂ → 0 < τ → 0 < t → t ≤ T₂ →
    IsCapPreparation S C₀ ϰ T₂ z₂ d₂ B₂ →
    PreparedSlabBounds S C₀ ϰ a γ₀ T₂ z₂ d₂ →
    HasIterationWitness S C₀ ϰ a Krough T₂ z₂ d₂ →
    IsClosedStep S ϰ t χ ρ d₂ w₂ u₂ →
    OrdinaryBasicBounds S ϰ a ε δ γ₀ Cbasic T₂ τ L d₂ z₂ U Z →
    (∀ β, 2 * deltaLossOf ϰ ≤ β → β < 1 - lambdaOf ϰ →
      RemainderAtSplit S ϰ ε δ γ₀ (Krem β) τ β z₂ U Z) →
    StepEnergyBounds S ϰ γ₁ c₄ cᵣ Kmid C t d₂ z₂ (u₂.state t) U Z

/-- Internal (#98). The mid-step energy and absolute replacement bounds with one constant for
all admissible mollifiers. -/
@[expose] def restartEnergyAndReplacement_uniform_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2,
    ∀ᶠ γ₁ : ℝ in 𝓝[>] 4, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ c₄ > (0 : ℝ), ∃ cᵣ > (0 : ℝ), ∀ Krough > (0 : ℝ),
    ∃ Kmid > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
    ∀ ε ∈ Ioc 0 ε₀, ∀ (Cbasic δ₀ : ℝ) (Krem : ℝ → ℝ),
    0 < Cbasic → 0 < δ₀ → (∀ β, 0 < Krem β) → 4 < γ₁ →
    ∃ C > (0 : ℝ), ∀ ρ ∈ mollifierClass, ∀ δ ∈ Ioc 0 δ₀,
    ∀ {z₂ : Split 𝔤 V} {L : ℕ} {d₂ : Prepared S} {B₂ : ℝ → Torus2 → Conn}
      {w₂ : ℝ → TestDual Noise} {u₂ : StepPath S} {τ t : ℝ≥0}
      {U : TestDual Conn} {Z : TestDual V},
    let T₂ := capOf S ε δ (rOf ϰ) γ₀ z₂.Aplus z₂.Hplus L
    IsLAdmissible S ϰ a ε δ γ₀ L z₂ → 0 < τ → 0 < t → t ≤ T₂ →
    IsCapPreparation S C₀ ϰ T₂ z₂ d₂ B₂ →
    PreparedSlabBounds S C₀ ϰ a γ₀ T₂ z₂ d₂ →
    HasIterationWitness S C₀ ϰ a Krough T₂ z₂ d₂ →
    IsClosedStep S ϰ t χ ρ d₂ w₂ u₂ →
    OrdinaryBasicBounds S ϰ a ε δ γ₀ Cbasic T₂ τ L d₂ z₂ U Z →
    (∀ β, 2 * deltaLossOf ϰ ≤ β → β < 1 - lambdaOf ϰ →
      RemainderAtSplit S ϰ ε δ γ₀ (Krem β) τ β z₂ U Z) →
    StepEnergyBounds S ϰ γ₁ c₄ cᵣ Kmid C t d₂ z₂ (u₂.state t) U Z

/-- Internal (#100; C6). Doubling a positive parameter preserves the right-neighborhood filter. -/
private theorem stepEnergy_eventually_double_internal {P : ℝ → Prop}
    (h : ∀ᶠ a in 𝓝[>] (0 : ℝ), P a) : ∀ᶠ a in 𝓝[>] (0 : ℝ), P (2 * a) := by
  obtain ⟨b, hb, hP⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp h
  filter_upwards [Ioc_mem_nhdsGT (half_pos hb)] with a ha
  exact hP ⟨by linarith only [ha.1], by linarith only [ha.2]⟩

/-- Internal (#100; C6). Increasing the size budget preserves the prepared connection witness. -/
private theorem stepEnergy_roughWitness_mono_internal (S : YMHSetting n 𝔤 V)
    {κ C₀ T K K' C : ℝ} (hK : 0 ≤ K) (hKK' : K ≤ K') (hC : 0 ≤ C)
    {Bs B U L : ℝ → Torus2 → Conn} {u₀ : TestDual Conn}
    {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hw : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀) :
    RoughAdmissibleWitness S κ C₀ T K' C Bs u₀ B U L g g₀ := by
  rcases hw with ⟨h0, hg, hlim, hsm, hODE, hflow, hU, hgauge, hL, hrem, hcurv, henergy⟩
  refine ⟨h0, hg, hlim, hsm, hODE, hflow, hU, hgauge, hL, ?_, ?_, ?_⟩
  · intro t ht
    refine (hrem t ht).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have := Real.rpow_nonneg ht.1.le ((1 - κ) / 2)
    gcongr
  · intro t ht p hp
    obtain ⟨hval, hderiv⟩ := hcurv t ht p hp
    have hweight : C * K * t ^ (-(κ / 2)) ≤ C * K' * t ^ (-(κ / 2)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK' hC)
        (Real.rpow_nonneg ht.1.le _)
    exact ⟨hval.trans (add_le_add_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hweight (add_nonneg (Real.rpow_nonneg ht.1.le _) zero_le_one)))
      _), hderiv.trans (add_le_add_right
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal hweight) _) _)⟩
  · intro t ht
    refine (henergy t ht).trans (mul_le_mul_right ?_ _)
    refine add_le_add (add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      (ENNReal.ofReal_le_ofReal ?_)) (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK hKK' _)
        (Real.rpow_nonneg ht.1.le _)
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK hKK' _)
        (Real.rpow_nonneg ht.1.le _)
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK hKK' _)
        (Real.rpow_nonneg ht.1.le _)

/-- Internal (#100; C6). The same-gauge heat comparison persists for a larger size budget. -/
private theorem stepEnergy_heatWitness_mono_internal (S : YMHSetting n 𝔤 V)
    {κ C₀ T K K' C : ℝ} (hKK' : K ≤ K')
    {Bs B : ℝ → Torus2 → Conn} {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hw : RoughSameGaugeHeatBounds S κ C₀ T K C Bs B g g₀) :
    RoughSameGaugeHeatBounds S κ C₀ T K' C Bs B g g₀ := by
  intro t ht α hα p hp
  obtain ⟨hV, hConn, hCurv⟩ := hw t ht α hα p hp
  have hz : ENNReal.ofReal (t ^ ((1 - κ) / 2) * K) ≤
      ENNReal.ofReal (t ^ ((1 - κ) / 2) * K') :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hKK' (Real.rpow_nonneg ht.1.le _))
  refine ⟨?_, ?_, ?_⟩
  · intro v₀ w₀ v w hact hv hw
    obtain ⟨h₁, h₂⟩ := hV v₀ w₀ v w hact hv hw
    exact ⟨h₁.trans (mul_le_mul_left (mul_le_mul_right hz _) _),
      h₂.trans (mul_le_mul_left (mul_le_mul_right (add_le_add_right hz _) _) _)⟩
  · intro v₀ w₀ v w hact hv hw
    obtain ⟨h₁, h₂⟩ := hConn v₀ w₀ v w hact hv hw
    exact ⟨h₁.trans (mul_le_mul_left (mul_le_mul_right hz _) _),
      h₂.trans (mul_le_mul_left (mul_le_mul_right (add_le_add_right hz _) _) _)⟩
  · intro v₀ w₀ v w hact hv hw
    exact (hCurv v₀ w₀ v w hact hv hw).trans
      (mul_le_mul_left (mul_le_mul_right hz _) _)

/-- Internal (#100; C6). A sufficiently short slab absorbs the volume factor at exponent twice
the packet exponent. -/
private theorem stepEnergy_doubledL4_internal {a : ℝ} (ha : 0 < a) :
    ∃ e > (0 : ℝ), ∀ T ∈ Ioc 0 e,
      Real.sqrt (2 * Real.pi) * T ^ (-a) ≤ T ^ (-(2 * a)) := by
  obtain ⟨e, he, hcut⟩ := Proofs.exists_iteration_cutoff_internal
    (fun _ : Fin 1 => a) (fun _ => Real.sqrt (2 * Real.pi)) (fun _ => 1)
    (fun _ => ha) (fun _ => Real.sqrt_nonneg _) (fun _ => zero_lt_one)
  refine ⟨e, he.1, fun T hT => ?_⟩
  have hP : 0 < T ^ a := Real.rpow_pos_of_pos hT.1 _
  apply (mul_le_mul_iff_left₀ hP).mp
  calc
    Real.sqrt (2 * Real.pi) * T ^ (-a) * T ^ a = Real.sqrt (2 * Real.pi) := by
      rw [mul_assoc, ← Real.rpow_add hT.1, neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ T ^ (-(2 * a)) * T ^ a := by
      rw [← Real.rpow_add hT.1, show -(2 * a) + a = -a by ring, Real.rpow_neg hT.1.le]
      rw [← one_div]
      exact (le_div_iff₀ hP).2 (hcut T hT 0)

/-- Internal (#100; C6). The prepared regular Higgs trace pulls back to the smooth input. -/
private theorem stepEnergy_referenceTrace_internal (S : YMHSetting n 𝔤 V)
    {κ : ℝ} (hκ : 0 < κ) {g : Torus2 → S.G}
    {f : Torus2 → V} {F D P : TestDual V}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) (hF : IsRepresentedBy F f)
    (hD : IsRepresentedBy D (fun x => S.ρ (g x) (f x)))
    (hAct : IsGaugeActionHiggs S κ g P D) (hP : P ∈ negHolderSpace (-κ)) : P = F := by
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hg := hAct.1
  let Fc : C(Torus2, V) := ⟨f, continuous_of_continuous_comp_torusProj hf.continuous⟩
  have hFn : F ∈ negHolderSpace (-κ) :=
    IsRepresentedBy.mem_negHolderSpace (neg_lt_zero.mpr hκ) Fc hF
  have hFAct := isGaugeActionHiggs_of_smooth_representation S hg hf hF hD
  obtain ⟨D', hD', hD'n⟩ := exists_isGaugeActionHiggs_and_mem_negHolderSpace S hg hFn
  obtain ⟨_, _, hUnique⟩ := existsUnique_isGaugeActionHiggs S hg hFn
  have hDn : D ∈ negHolderSpace (-κ) := ((hUnique D' hD').trans (hUnique D hFAct).symm) ▸ hD'n
  have hOne : IsHolderGauge S (1 - κ) (fun _ => 1) :=
    S.isHolderGauge_of_isSmoothGauge hg.1 hg.2.1 (by
      unfold IsSmoothGauge gaugeMatrix
      exact contDiff_const)
  have hinv {X : TestDual V} (hx : X ∈ negHolderSpace (-κ))
      (ha : IsGaugeActionHiggs S κ g X D) : IsGaugeActionHiggs S κ g⁻¹ D X := by
    have h := S.isGaugeActionHiggs_relative hκ ha (isGaugeActionHiggs_one S hOne hx) hDn hx
    change IsGaugeActionHiggs S κ (1 * g⁻¹) D X at h
    simpa only [one_mul] using h
  obtain ⟨_, _, hUni⟩ := existsUnique_isGaugeActionHiggs S (S.isHolderGauge_inv hg) hDn
  exact (hUni P (hinv hP hAct)).trans (hUni F (hinv hFn hFAct)).symm

/-- Internal (#100; C6). Apply the deterministic energy estimate to the prepared path at twice
the packet exponent, and identify its reference propagations. -/
theorem ordinaryStep_midEnergy_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ γ₁ : ℝ in 𝓝[>] 4,
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ c₄ > (0 : ℝ), ∃ cᵣ > (0 : ℝ), ∀ Krough > (0 : ℝ),
    ∃ Kmid > (0 : ℝ), ∃ e ∈ Ioc (0 : ℝ) 1,
    ∀ {z : Split 𝔤 V} {d : Prepared S} {T : ℝ≥0},
      (T : ℝ) ∈ Ioc 0 e → ContDiff ℝ (⊤ : ℕ∞) (z.Hplus ∘ torusProj) →
      IsPrepared S ϰ T z d → PreparedSlabBounds S C₀ ϰ a γ₀ T z d →
      HasIterationWitness S C₀ ϰ a Krough T z d →
      let h₀ := fun x => S.ρ (d.g 0 x) (z.Hplus x)
      ∃ (h : ℝ → Torus2 → V) (Hplus : TestDual V) (v : TransferRows 𝔤 V),
        IsLargeHiggs S (rOf ϰ) T d.B d.C h₀ h ∧ IsRepresentedBy Hplus z.Hplus ∧
        IsTransfer S (kappaOf ϰ) T d.Bplus Hplus z.Aminus z.Hminus v ∧
        (∃ B₀, IsDeterministicBackground S (kappaOf ϰ) T B₀ d.B) ∧
        ∀ t ∈ Ioc (0 : ℝ) T,
          deterministicIterationEnergyBounds S (kappaOf ϰ) (rOf ϰ) γ₁ c₄ cᵣ Kmid t
            d.Bplus (d.B + d.C) v.a z.Hplus d.H h v.hplus v.hminus ∧
          eLpNorm (v.hplus t) 4 volume ≤ eLpNorm z.Hplus 4 volume := by
  obtain ⟨c, hc, hStep⟩ := Proofs.iterationStep_bounds_internal S
  filter_upwards [hStep] with C₀ hStep
  filter_upwards [hStep, Proofs.eventually_iterationParameterBounds_internal] with γ₀ hStep hp
  filter_upwards [hStep, hp] with γ₁ hStep hp
  filter_upwards [stepEnergy_eventually_double_internal hStep, hp] with a hStep hp
  filter_upwards [hStep, hp, deterministicSystemSol_eqOn_of_continuityNorm_lt_top S]
    with ϰ hStep hp hUni
  let κ := kappaOf ϰ
  let r := rOf ϰ
  refine ⟨c γ₁ 4, hc γ₁ 4 (by linarith only [hp.gammaOne_gt]) (by norm_num),
    c 3 r, hc 3 r (by norm_num) (by linarith only [hp.r_ge_four]), ?_⟩
  intro Krough hKrough
  obtain ⟨e₀, he₀, K, hK, hStep⟩ := hStep (Krough := Krough) hKrough
  obtain ⟨e₁, he₁, hL4⟩ := stepEnergy_doubledL4_internal hp.a_pos
  refine ⟨K, hK, min e₀ e₁, ⟨lt_min he₀.1 he₁, (min_le_left _ _).trans he₀.2⟩, ?_⟩
  intro z d T hT hHplus hPrep hSlab hWitness h₀
  have hTe₀ : (T : ℝ) ∈ Ioc (0 : ℝ) e₀ := Ioc_subset_Ioc_right (min_le_left _ _) hT
  have hTe₁ : (T : ℝ) ∈ Ioc (0 : ℝ) e₁ := Ioc_subset_Ioc_right (min_le_right _ _) hT
  have hT₁ : (T : ℝ) ≤ 1 := hTe₀.2.trans he₀.2
  obtain ⟨_, P₀, _, hP₀, hBs, _, _, hActQ, _, _, _, _, hSol, hC, hH, _⟩ := hPrep
  obtain ⟨_, _, hSplit, _, hLoss, hJets, hReg, hRough, Q, hQ, hQ4⟩ := hSlab
  obtain ⟨_U, L, hW, hHeat⟩ := hWitness
  obtain ⟨x, hx, hx₀, _⟩ := hW.2.2.2.2.2.2.2.2.1.2.1
  have hu₀ : z.Aminus ∈ negHolderSpace (-κ) := hx₀ ▸ hx.1 0 ⟨le_rfl, hT.1.le⟩
  have hPow {p q : ℝ} (hpq : q ≤ p) :
      ENNReal.ofReal ((T : ℝ) ^ p) ≤ ENNReal.ofReal ((T : ℝ) ^ q) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT.1 hT₁ hpq)
  have hBudget : (T : ℝ) ^ (-2 * a) ≤ (T : ℝ) ^ (-2 * (2 * a)) :=
    Real.rpow_le_rpow_of_exponent_ge hT.1 hT₁ (by linarith only [hp.a_pos])
  have hW' := stepEnergy_roughWitness_mono_internal S (Real.rpow_nonneg hT.1.le _)
    hBudget hKrough.le hW
  have hHeat' := stepEnergy_heatWitness_mono_internal S hBudget hHeat
  obtain ⟨hBg, hBuild⟩ := hStep hTe₀ (show IsSmoothYMFlowFrom S (d.Bplus 0) d.Bplus
    from ⟨hBs.1, rfl⟩) hu₀
    (hLoss.trans (hPow (by linarith only [hp.a_pos])))
    (hJets.trans (hPow (by linarith only [hp.a_pos]))) ⟨hW', hHeat'⟩
  obtain ⟨C', H', h, P, P₀', hSol', hh, _, hC', hH', hActP, hP, hEnergy⟩ :=
    hBuild hSplit hActQ hQ hReg (hQ4.trans (ENNReal.ofReal_le_ofReal (hL4 T hTe₁)))
      (hRough.trans (hPow (by linarith only [hp.a_pos])))
  obtain ⟨B₀, hB₀⟩ := hBg
  have hPaths := hUni hT.1 hT₁ hB₀ hSol' hSol hC' hC hH' hH
  obtain ⟨Y, hY, hY₀, _⟩ := hP.2.1
  have hP₀' : P₀' ∈ negHolderSpace (-κ) := hY₀ ▸ hY.1 0 ⟨le_rfl, hT.1.le⟩
  have hTrace : P₀' = P₀ :=
    stepEnergy_referenceTrace_internal S hp.kappa_pos hHplus hP₀ hSplit.2.1 hActP hP₀'
  have hh' : IsLargeHiggs S r T d.B d.C h₀ h := by
    refine ⟨⟨hh.1.1, fun s hs x => ?_⟩, hh.2⟩
    have heq := (hPaths s (interior_subset hs)).1
    simpa only [heq] using hh.1.2 s hs x
  let v : TransferRows 𝔤 V := ⟨L, P, Q⟩
  have hL : IsCovHeatPropagationCurv S S.bracket κ T d.Bplus z.Aminus L :=
    hW.2.2.2.2.2.2.2.2.1
  refine ⟨h, P₀, v, hh', hP₀, ⟨hL, hTrace ▸ hP, hQ⟩, ⟨B₀, hB₀⟩, ?_⟩
  let f : C(Torus2, V) := ⟨z.Hplus, continuous_of_continuous_comp_torusProj hHplus.continuous⟩
  have hNorm (p : ℝ≥0∞) :
      eLpNorm (fun x => S.ρ (d.g 0 x) (z.Hplus x)) p volume = eLpNorm z.Hplus p volume :=
    eLpNorm_rho_apply_comp_of_isHolderGauge S hActQ.1 f p volume
  obtain ⟨_, Plin, hPlin, hPlinReg⟩ :=
    Proofs.exists_regularLinearHiggs_with_covHeatPropagation S hp.kappa_pos hp.kappa_lt_half
      (by linarith only [hp.r_ge_four]) hp.inv_r_lt hT.1 hT₁ hB₀ hSplit.1 hSplit.2.1
  have hFour := Proofs.eLpNorm_four_referencePropagation_le_internal S
    hp.kappa_pos hp.kappa_lt_half hp.r_ge_four hp.inv_r_lt ⟨hT.1, hT₁⟩
    ⟨hBs.1, rfl⟩ hActP hP hPlin hPlinReg
  intro t ht
  refine ⟨?_, (hFour t ht).trans_eq (hNorm 4)⟩
  have hDiss : higgsFourDissipation S t (d.B + C') h =
      higgsFourDissipation S t (d.B + d.C) h := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    simp only [Pi.add_apply, (hPaths s (Ioc_subset_Ioc_right ht.2 hs)).1]
  have hCeq := (hPaths t ht).1
  have hHeq := (hPaths t ht).2
  have hE := (hEnergy t ht).1
  unfold deterministicIterationEnergyBounds deterministicDecrease covEnergy at hE ⊢
  simpa only [hBs.2, hNorm, Pi.add_apply, hCeq, hHeq, hDiss] using hE

end YangMillsGlobal

end
