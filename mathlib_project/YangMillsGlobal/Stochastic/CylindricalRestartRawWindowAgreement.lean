/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalRestartJointWindow
public import YangMillsGlobal.Stochastic.CylindricalRestartRawWindowContinuity

import YangMillsGlobal.Stochastic.CylindricalKernelMovingTerminalTorus

/-! # Common pathwise agreement on positive restart windows -/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace YangMillsGlobal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}

section RestartWindow

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- On one common event, the continuous restart-window version agrees with the
actual pathwise integral at every positive point of the closed triangle. -/
theorem IsCylindricalWiener.exists_ae_common_regularizedRestart_agreement
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)] [IsProbabilityMeasure P]
    {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W)
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    (x : Torus2) :
    let A : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T}
    ∃ (Z : A × Ω → OneFormVal 𝔤),
      (∀ ω, Continuous fun z : A => Z (z, ω)) ∧
      ∀ᵐ ω ∂P, ∀ z : A, 0 < z.1.1 →
        noisePathIntegral (W ω) (regularizedCovariantHeatKernel q ρ ε z.1.2 x)
          z.1.1 z.1.2 = Z (z, ω) := by
  intro A
  obtain ⟨Z, C, hC, hMeas, hCont, hPoint, hLimit, hZero, hMoment⟩ :=
    hW.exists_continuous_regularizedRestart_jointWindow S hT hB hq hρ hε x
  let triangle (n : ℕ) : Set (ℝ × ℝ) :=
    {p | T / ((n : ℝ) + 1) ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T}
  let Bn (n : ℕ) := {z : A // T / ((n : ℝ) + 1) ≤ z.1.1}
  have hcutPos (n : ℕ) : 0 < T / ((n : ℝ) + 1) := by
    apply div_pos hT
    positivity
  have hcutT (n : ℕ) : T / ((n : ℝ) + 1) ≤ T := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
    nlinarith [hT]
  have hRawCont (n : ℕ) (ω : Ω) :
      Continuous fun z : Bn n =>
        noisePathIntegral (W ω) (regularizedCovariantHeatKernel q ρ ε z.1.1.2 x)
          z.1.1.1 z.1.1.2 := by
    have hRaw := hW.continuousOn_noisePathIntegral_regularizedRestart_triangle
      (W₀ := W) ω S hT hB hq hρ hε x (r₀ := T / ((n : ℝ) + 1))
      (hcutPos n) (hcutT n)
    let emb (z : Bn n) : ℝ × ℝ := z.1.1
    have hemb : Continuous emb := continuous_subtype_val.comp continuous_subtype_val
    have hmem (z : Bn n) : emb z ∈ triangle n := by
      exact ⟨z.2, z.1.2.2.1, z.1.2.2.2⟩
    exact hRaw.comp_continuous hemb hmem
  have hVersionCont (n : ℕ) (ω : Ω) :
      Continuous fun z : Bn n => Z (z.1, ω) :=
    (hCont ω).comp continuous_subtype_val
  have hPointBn (n : ℕ) (z : Bn n) :
      ∀ᵐ ω ∂P,
        noisePathIntegral (W ω) (regularizedCovariantHeatKernel q ρ ε z.1.1.2 x)
          z.1.1.1 z.1.1.2 = Z (z.1, ω) := by
    have hp : 0 < z.1.1.1 := (hcutPos n).trans_le z.2
    exact (hPoint z.1 hp).symm
  have hAllN (n : ℕ) :
      ∀ᵐ ω ∂P, ∀ z : Bn n,
        noisePathIntegral (W ω) (regularizedCovariantHeatKernel q ρ ε z.1.1.2 x)
          z.1.1.1 z.1.1.2 = Z (z.1, ω) := by
    filter_upwards [ae_forall_eq_of_continuous_of_forall_ae_eq
      (B := Bn n) (ι := Unit) (P := P)
      (fun _ z ω =>
        noisePathIntegral (W ω) (regularizedCovariantHeatKernel q ρ ε z.1.1.2 x)
          z.1.1.1 z.1.1.2)
      (fun _ z ω => Z (z.1, ω))
      (fun _ ω => hRawCont n ω)
      (fun _ ω => hVersionCont n ω)
      (fun _ z => hPointBn n z)] with ω hω
    intro z
    exact hω () z
  have hAll : ∀ᵐ ω ∂P, ∀ n (z : Bn n),
      noisePathIntegral (W ω) (regularizedCovariantHeatKernel q ρ ε z.1.1.2 x)
        z.1.1.1 z.1.1.2 = Z (z.1, ω) :=
    ae_all_iff.2 fun n => hAllN n
  have hCutoff (r : ℝ) (hr : 0 < r) : ∃ n : ℕ, T / ((n : ℝ) + 1) ≤ r := by
    obtain ⟨n, hn⟩ := exists_nat_gt (T / r)
    refine ⟨n, ?_⟩
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
    have hmul : T < (n : ℝ) * r := (div_lt_iff₀ hr).1 hn
    nlinarith [hr]
  refine ⟨Z, hCont, ?_⟩
  filter_upwards [hAll] with ω hω z hz
  obtain ⟨n, hn⟩ := hCutoff z.1.1 hz
  exact hω n ⟨z, hn⟩

private theorem isCompact_regularizedRestart_triangle (T : ℝ) :
    IsCompact {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T} := by
  let R := Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T
  have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hClosed : IsClosed {p : ℝ × ℝ | p.1 ≤ p.2} :=
    isClosed_le continuous_fst continuous_snd
  have hEq : {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T} =
      R ∩ {p : ℝ × ℝ | p.1 ≤ p.2} := by
    ext p
    change (0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T) ↔
      ((0 ≤ p.1 ∧ p.1 ≤ T) ∧ (0 ≤ p.2 ∧ p.2 ≤ T)) ∧ p.1 ≤ p.2
    constructor
    · rintro ⟨h₀, hrb, hbT⟩
      exact ⟨⟨⟨h₀, hrb.trans hbT⟩, ⟨h₀.trans hrb, hbT⟩⟩, hrb⟩
    · rintro ⟨⟨⟨h₀, hrT⟩, ⟨hb₀, hbT⟩⟩, hrb⟩
      exact ⟨h₀, hrb, hbT⟩
  rw [hEq]
  exact hR.inter_right hClosed

/-- The common event also gives convergence to the initial face uniformly over
all terminal times that remain above the positive cutoff. -/
theorem IsCylindricalWiener.exists_ae_common_regularizedRestart_agreement_uniform
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)] [IsProbabilityMeasure P]
    {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W)
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    (x : Torus2) :
    let A : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T}
    ∃ (Z : A × Ω → OneFormVal 𝔤),
      (∀ ω, Continuous fun z : A => Z (z, ω)) ∧
      ∀ᵐ ω ∂P,
        (∀ z : A, 0 < z.1.1 →
          noisePathIntegral (W ω) (regularizedCovariantHeatKernel q ρ ε z.1.2 x)
            z.1.1 z.1.2 = Z (z, ω)) ∧
        ∀ δtol : ℝ, 0 < δtol → ∃ δ : ℝ, 0 < δ ∧
          ∀ (r : ℝ) (hr : 0 < r), r < δ →
            ∀ (b : ℝ) (hrb : r ≤ b) (hbT : b ≤ T),
            ‖noisePathIntegral (W ω) (regularizedCovariantHeatKernel q ρ ε b x) r b -
              Z (⟨(0, b), ⟨le_rfl, ⟨(le_of_lt hr).trans hrb, hbT⟩⟩⟩, ω)‖ < δtol := by
  classical
  intro A
  obtain ⟨Z, hCont, hAgree⟩ :=
    hW.exists_ae_common_regularizedRestart_agreement S hT hB hq hρ hε x
  have hAcompact : IsCompact A := isCompact_regularizedRestart_triangle T
  refine ⟨Z, hCont, ?_⟩
  filter_upwards [hAgree] with ω hω
  constructor
  · exact hω
  · intro δtol hδtol
    let F (p : ℝ × ℝ) : OneFormVal 𝔤 :=
      if hp : p ∈ A then Z (⟨p, hp⟩, ω) else 0
    have hF : ContinuousOn F A := by
      rw [continuousOn_iff_continuous_domRestrict]
      simpa [F] using hCont ω
    obtain ⟨δ, hδ, hclose⟩ :=
      Metric.uniformContinuousOn_iff.1
        (hAcompact.uniformContinuousOn_of_continuous hF) δtol hδtol
    refine ⟨δ, hδ, fun r hr hsmall b hrb hbT => ?_⟩
    have hp : (r, b) ∈ A := ⟨le_of_lt hr, hrb, hbT⟩
    have hzero : (0, b) ∈ A :=
      ⟨le_rfl, (le_of_lt hr).trans hrb, hbT⟩
    have hdist : dist (r, b) (0, b) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [sub_zero, sub_self, abs_of_pos hr, abs_zero, max_eq_left hr.le]
      exact hsmall
    have hclose' := hclose (r, b) hp (0, b) hzero hdist
    have hEq := hω ⟨(r, b), hp⟩ hr
    simpa [F, hp, hzero, dist_eq_norm, hEq] using hclose'

end RestartWindow

end YangMillsGlobal

end
