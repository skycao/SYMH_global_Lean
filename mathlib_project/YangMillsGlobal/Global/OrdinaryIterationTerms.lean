/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryPacketVocabulary

import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Global.AdmissibleRestartHiggs
import YangMillsGlobal.Global.RestartEndpoints
import YangMillsGlobal.Heat.CovariantRoughPropagation
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.InvNorm.GaugeInvNormMeasurability
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon

/-! # Measurable inputs and transfer rows for ordinary iteration terms -/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- Internal (#100; C7 support). Measurability and identification of the actual iteration terms. -/
@[expose] def measurableOrdinaryIterationTerms_internal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} (γ₁ K : ℝ)
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise)
    (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ)
    (b : Ω → RestartState S ϰ a ε δ γ₀) (M : RestartMaps S ϰ a ε δ γ₀) : Prop :=
  4 < γ₁ →
  IsCylindricalWiener 𝓕 P W →
  kappaOf ϰ < 1 / 2 →
  Measurable[hσ.measurableSpace] b → M.IsCausal → M.IsPathMeasurable →
  MeasurablePreparation S M.plan M.continuation →
  (∀ᵐ x ∂P,
    let j := adjacentSlabs W σ b M x
    IsYMFlowOn S (Icc 0 (M.duration j.second : ℝ)) (M.plan j.second.1).Bplus) →
  (∀ᵐ x ∂P,
    let j := adjacentSlabs W σ b M x
    let τ := M.duration j.first
    let t := M.duration j.second
    0 < τ ∧ 0 < t ∧
      (M.path j.first).U τ ∈ negHolderSpace (-kappaOf ϰ) ∧
      (M.path j.first).Z τ ∈ negHolderSpace (-kappaOf ϰ) ∧
      ∃ h : ℝ → Torus2 → V,
        let d := M.plan j.second.1
        let z := j.second.1.val.1
        IsLargeHiggs S (rOf ϰ) t d.B d.C (fun y => S.ρ (d.g 0 y) (z.Hplus y)) h) →
  ∃ F : Ω → ℝ, AEMeasurable F P ∧ ∀ᵐ x ∂P,
    let j := adjacentSlabs W σ b M x
    let z := j.second.1.val.1
    let d := M.plan j.second.1
    let τ := M.duration j.first
    let t := M.duration j.second
    let u := M.path j.first
    let Row := IsStepEnergyTransfer S ϰ t d z (u.U τ) (u.Z τ)
    (∃ h Hplus v vlin, Row h Hplus v vlin) ∧
    ∀ h Hplus v vlin, Row h Hplus v vlin →
      F x = iterationTerms S γ₁ K t d.Bplus z.Hplus vlin

section RandomInputs

variable {Ω Y : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y}

/-- Internal (#100; C7 support). The tested Wiener shift is measurable at a
globally measurable time, with the prescribed value at infinity. -/
private theorem measurable_testedShift_at_measurableTime_internal
    (hW : IsCylindricalWiener 𝓕 P W) {σ : Ω → WithTop ℝ≥0} (hσ : Measurable[mΩ] σ) :
    Measurable[mΩ] (testedWienerPath (shiftNoise W σ)) := by
  borelize Y
  let full : Filtration ℝ≥0 mΩ := Filtration.const ℝ≥0 mΩ le_rfl
  have hstop : IsStoppingTime full σ := fun _ => measurableSet_le hσ measurable_const
  apply Measurable.of_eval
  intro i
  let w : ℝ≥0 → Ω → Y := fun s x => W x s i.2.1
  have hw : Adapted full w := fun s => (hW.adapted s i.2.1).mono (𝓕.le s) le_rfl
  have hprog : IsStronglyProgressive full w :=
    hw.stronglyAdapted.isStronglyProgressive_of_continuous fun x => hW.continuous x i.2.1
  let π : Ω → WithTop ℝ≥0 := fun x => σ x + (i.1 : WithTop ℝ≥0)
  have hπ : IsStoppingTime full π := stoppingTime_add_delay hstop i.1
  have hm₁ := (measurable_stoppedValue hprog hπ).mono hπ.measurableSpace_le le_rfl
  have hm₂ := (measurable_stoppedValue hprog hstop).mono hstop.measurableSpace_le le_rfl
  have hmeas : Measurable[mΩ, borel Y] (fun x => shiftNoise W σ x i.1 i.2.1) := by
    have he : (fun x => shiftNoise W σ x i.1 i.2.1) =
        fun x => if σ x = ⊤ then 0 else stoppedValue w π x - stoppedValue w σ x := by
      funext x
      by_cases hx : σ x = ⊤
      · simp only [hx, ite_true, shiftNoise_apply_of_eq_top hx, LinearMap.zero_apply]
      · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hx
        have hπx : π x = (↑(s + i.1) : WithTop ℝ≥0) := by
          change σ x + (i.1 : WithTop ℝ≥0) = _
          rw [← hs, WithTop.coe_add]
        rw [ite_eq_right hx, shiftNoise_apply_of_eq_coe hs.symm]
        simp only [LinearMap.sub_apply, stoppedValue, hπx, ← hs]
        change W x ((s : ℝ) + i.1) i.2.1 - W x s i.2.1 =
          W x (↑(s + i.1) : ℝ) i.2.1 - W x s i.2.1
        rw [NNReal.coe_add]
    rw [he]
    exact measurable_const.ite ((measurableSet_singleton _).preimage hσ) (hm₁.sub hm₂)
  exact (continuous_id.inner (continuous_const (y := i.2.2))).measurable.comp hmeas

/-- Internal (#100; C7 support). Both slab inputs, both durations, and the
outgoing linear test coordinates are measurable in the ambient σ-algebra. -/
theorem measurable_adjacentSlabInputs_internal
    {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ)
    {b : Ω → RestartState S ϰ a ε δ γ₀} {M : RestartMaps S ϰ a ε δ γ₀}
    (hb : Measurable[hσ.measurableSpace] b) (hC : M.IsCausal) (hPath : M.IsPathMeasurable) :
    let j := adjacentSlabs W σ b M
    Measurable[mΩ] (fun x => (j x).first) ∧ Measurable[mΩ] (fun x => (j x).second) ∧
    Measurable[mΩ] (fun x => M.duration (j x).first) ∧
    Measurable[mΩ] (fun x => M.duration (j x).second) ∧
    ∀ φ : testFunctions,
      Measurable[mΩ, borel Conn] (fun x => (M.path (j x).first).U (M.duration (j x).first) φ) ∧
      Measurable[mΩ, borel V] (fun x => (M.path (j x).first).Z (M.duration (j x).first) φ) := by
  have hFirst : Measurable[mΩ] (restartInput W σ b) :=
    (hb.mono hσ.measurableSpace_le le_rfl).prodMk (hW.measurable_testedWienerPath_shiftNoise hσ)
  have hDuration := hC.1.comp hFirst
  let U : Ω → ℝ≥0∞ := σ
  have hσm : Measurable[mΩ] U := hσ.measurable.mono hσ.measurableSpace_le le_rfl
  have hEnd : Measurable[mΩ] (restartEnd M W σ b) := by
    change Measurable[mΩ] (fun x => U x + (M.duration (restartInput W σ b x) : ℝ≥0∞))
    exact hσm.add hDuration.coe_nnreal_ennreal
  have hSecond : Measurable[mΩ] (fun x => (adjacentSlabs W σ b M x).second) :=
    (hC.2.1.comp hFirst).prodMk (measurable_testedShift_at_measurableTime_internal hW hEnd)
  refine ⟨hFirst, hSecond, hDuration, hC.1.comp hSecond, fun φ => ?_⟩
  exact ⟨(hPath.1 φ StepPath.U (Or.inr (Or.inl rfl))).comp (hDuration.prodMk hFirst),
    (hPath.2.1 φ StepPath.Z (Or.inr (Or.inl rfl))).comp (hDuration.prodMk hFirst)⟩

end RandomInputs

/-- Internal (#100; C7 support). The restart-state coordinates and preparation
give the measurable smooth terminal background and the transfer data. -/
theorem measurable_iterationPreparation_internal
    {X : Type*} [mX : MeasurableSpace X] {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
    {M : RestartMaps S ϰ a ε δ γ₀} (hPrep : MeasurablePreparation S M.plan M.continuation)
    {b : X → RestartState S ϰ a ε δ γ₀} (hb : Measurable[mX] b)
    {t : X → ℝ} (ht : Measurable[mX] t) :
    Measurable[_, borel Conn] (fun p : X × Torus2 => (M.plan (b p.1)).Bplus (t p.1) p.2) ∧
    Measurable[_, borel V] (fun p : X × Torus2 => (b p.1).val.1.Hplus p.2) ∧
    ∀ φ : testFunctions,
      Measurable[mX, borel Conn] (fun x => (b x).val.1.Aminus φ) ∧
      Measurable[mX, borel V] (fun x => (b x).val.1.Hminus φ) := by
  borelize Conn V
  let coords (s : RestartState S ϰ a ε δ γ₀) :=
    (s.val.2, s.val.1.Aplus, s.val.1.Hplus, (fun φ : testFunctions => s.val.1.Aminus φ),
      (fun φ : testFunctions => s.val.1.Hminus φ))
  have hCoords : Measurable[mX] (fun x => coords (b x)) := (comap_measurable coords).comp hb
  refine ⟨?_, ?_, fun φ => ?_⟩
  · exact (hPrep.2.1 Prepared.Bplus (Or.inl rfl)).comp
      ((hb.comp measurable_fst).prodMk ((ht.comp measurable_fst).prodMk measurable_snd))
  · refine (measurable_uncurry_of_continuous_of_measurable
      (u := fun y x => (b x).val.1.Hplus y) ?_ ?_).comp measurable_swap
    · intro x
      exact continuous_of_continuous_comp_torusProj (b x).property.2.2.1.continuous
    · intro y
      exact (measurable_pi_apply y).comp hCoords.snd.snd.fst
  · exact ⟨(measurable_pi_apply φ).comp hCoords.snd.snd.snd.fst,
      (measurable_pi_apply φ).comp hCoords.snd.snd.snd.snd⟩

/-- Internal (#100; C7 support). A smooth flow supplies the trace and weighted
curvature data for both frozen propagation theorems on a finite slab. -/
private theorem smoothIterationPropagationData_internal
    (S : YMHSetting n 𝔤 V) {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t)
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Icc 0 t) B) :
    (∃ A : ℝ → TestDual Conn, IsContNegHolderOn (-κ) (Icc 0 t) A ∧
      ∀ s ∈ Ioc 0 t, IsRepresentedBy (A s) (B s)) ∧
    (∃ C : ℝ, ∀ s ∈ Ioc 0 t, ∀ x,
      s ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B s) x) ≤ C) ∧
    (∃ C : ℝ, ∀ s ∈ Ioc 0 t, ∀ x,
      s ^ ((2 + κ) / 2) * ‖covDivCurvature S (B s) x‖ ≤ C) := by
  obtain ⟨A, hA, hRep⟩ :=
    exists_contNegHolderOn_of_contDiffOn_torusLift (neg_lt_zero.mpr hκ) hB.1
  obtain ⟨M, N, _, _, hBound⟩ :=
    exists_uniform_curvature_covDiv_bounds_of_isYMFlowOn_Icc S ht hB
  refine ⟨⟨A, hA, fun s hs => hRep s (Ioc_subset_Icc_self hs)⟩,
    ⟨t ^ ((1 + κ) / 2) * M, fun s hs x => ?_⟩,
    ⟨t ^ ((2 + κ) / 2) * N, fun s hs x => ?_⟩⟩
  · exact mul_le_mul (Real.rpow_le_rpow hs.1.le hs.2 (by linarith))
      (hBound s (Ioc_subset_Icc_self hs) x).1 (Real.sqrt_nonneg _) (Real.rpow_nonneg ht.le _)
  · exact mul_le_mul (Real.rpow_le_rpow hs.1.le hs.2 (by linarith))
      (hBound s (Ioc_subset_Icc_self hs) x).2 (norm_nonneg _) (Real.rpow_nonneg ht.le _)

/-- Internal (#100; C7 support). Existence and terminal identification of the
transfer rows in the regularity range of the covariant heat propagation theorems. -/
theorem exists_stepEnergyTransfer_of_smallKappa_internal
    (S : YMHSetting n 𝔤 V) {ϰ a ε δ γ₀ t : ℝ} {L : ℕ} {z : Split 𝔤 V}
    {d : Prepared S} {U : TestDual Conn} {Z : TestDual V}
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2) (ht : 0 < t)
    (hz : IsLAdmissible S ϰ a ε δ γ₀ L z)
    (hB : IsYMFlowOn S (Icc 0 t) d.Bplus)
    (hU : U ∈ negHolderSpace (-kappaOf ϰ)) (hZ : Z ∈ negHolderSpace (-kappaOf ϰ))
    (hh : ∃ h, IsLargeHiggs S (rOf ϰ) t d.B d.C (fun x => S.ρ (d.g 0 x) (z.Hplus x)) h) :
    ∃ h Hplus v vlin, IsStepEnergyTransfer S ϰ t d z U Z h Hplus v vlin ∧
      ∀ h' Hplus' v' vlin', IsStepEnergyTransfer S ϰ t d z U Z h' Hplus' v' vlin' →
        vlin'.a t = vlin.a t ∧ vlin'.hplus t = vlin.hplus t ∧ vlin'.hminus t = vlin.hminus t := by
  have hL : (L : ℝ≥0∞) ^ a ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hz.1))
      (ENNReal.natCast_ne_top L)
  have hA₀ := mem_negHolderSpace_of_globalCovHolderNormCurv_ne_top S
    (ne_top_of_le_ne_top hL hz.2.2.2.1)
  have hH₀ := mem_negHolderSpace_of_globalCovHolderNorm_ne_top S
    (ne_top_of_le_ne_top hL hz.2.2.2.2)
  let H : C(Torus2, V) :=
    ⟨z.Hplus, continuous_of_continuous_comp_torusProj hz.2.2.1.continuous⟩
  let Hplus := torusContinuousTestDual H
  have hHplus : Hplus ∈ negHolderSpace (-kappaOf ϰ) :=
    torusContinuousTestDual_mem_negHolderSpace (neg_lt_zero.mpr hκ) H
  have hOpen : IsYMFlowOn S (Ioc 0 t) d.Bplus := hB.mono Ioc_subset_Icc_self
  obtain ⟨hTrace, hCurv, hDiv⟩ := smoothIterationPropagationData_internal S hκ ht hB
  have hConn {u₀ : TestDual Conn} (hu₀ : u₀ ∈ negHolderSpace (-kappaOf ϰ)) :=
    existsUnique_isCovHeatPropagationCurv_of_roughEvolution S hκ hκ' ht hOpen hTrace hCurv hDiv hu₀
  have hHiggs {u₀ : TestDual V} (hu₀ : u₀ ∈ negHolderSpace (-kappaOf ϰ)) :=
    existsUnique_isCovHeatPropagation_of_roughEvolution S hκ hκ' ht hOpen hTrace hCurv hDiv hu₀
  obtain ⟨a, ha⟩ := (hConn hA₀).1
  obtain ⟨alin, halin⟩ := (hConn hU).1
  obtain ⟨hplus, hplusProp⟩ := (hHiggs hHplus).1
  obtain ⟨hminus, hminusProp⟩ := (hHiggs hH₀).1
  obtain ⟨hlin, hlinProp⟩ := (hHiggs hZ).1
  obtain ⟨h, hh⟩ := hh
  have hRep := isRepresentedBy_torusContinuousTestDual H
  refine ⟨h, Hplus, ⟨a, hplus, hminus⟩, ⟨alin, hplus, hlin⟩,
    ⟨hh, hRep, ⟨ha, hplusProp, hminusProp⟩, ⟨halin, hplusProp, hlinProp⟩⟩, ?_⟩
  intro h' Hplus' v' vlin' hRow
  have heq : Hplus' = Hplus :=
    LinearMap.ext fun φ => (hRow.2.1 φ).trans (hRep φ).symm
  have hLin := hRow.2.2.2
  rw [heq] at hLin
  exact ⟨(hConn hU).2 _ _ hLin.1 halin t ⟨ht, le_rfl⟩,
    (hHiggs hHplus).2 _ _ hLin.2.1 hplusProp t ⟨ht, le_rfl⟩,
    (hHiggs hZ).2 _ _ hLin.2.2 hlinProp t ⟨ht, le_rfl⟩⟩

/-- Internal (#100; C7 support). The iteration formula is measurable from
the jointly measurable terminal fields and smooth spatial connection slices. -/
theorem measurable_iterationTerminalTerms_internal (S : YMHSetting n 𝔤 V)
    {X : Type*} [mX : MeasurableSpace X] {γ₁ : ℝ} (hγ₁ : 4 < γ₁) (K : ℝ)
    {B A : X → Torus2 → Conn} {H Hp Hm : X → Torus2 → V}
    (hB : Measurable[_, borel Conn] (Function.uncurry B))
    (hA : Measurable[_, borel Conn] (Function.uncurry A))
    (hH : Measurable[_, borel V] (Function.uncurry H))
    (hHp : Measurable[_, borel V] (Function.uncurry Hp))
    (hHm : Measurable[_, borel V] (Function.uncurry Hm))
    (hBs : ∀ x, ContDiff ℝ 1 (B x ∘ torusProj))
    (hAs : ∀ x, ContDiff ℝ 1 (A x ∘ torusProj)) :
    Measurable[mX, borel ℝ] (fun x =>
      iterationTerms S γ₁ K 0 (fun _ => B x) (H x)
        ⟨fun _ => A x, fun _ => Hp x, fun _ => Hm x⟩) := by
  borelize 𝔤 Conn V
  let pr (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have hBm (y : Torus2) (i : Fin 2) : Measurable[mX, borel 𝔤] (fun x => B x y i) :=
    (pr i).continuous.measurable.comp (hB.comp (measurable_id.prodMk measurable_const))
  have hAm (y : Torus2) (i : Fin 2) : Measurable[mX, borel 𝔤] (fun x => A x y i) :=
    (pr i).continuous.measurable.comp (hA.comp (measurable_id.prodMk measurable_const))
  have hAs' (x : X) (i : Fin 2) :
      ContDiff ℝ 1 ((fun y => A x y i) ∘ torusProj) := (pr i).contDiff.comp (hAs x)
  have hBracket : Continuous fun p : 𝔤 × 𝔤 => S.bracket p.1 p.2 :=
    (S.bracket.toContinuousBilinearMap.continuous.comp continuous_fst).clm_apply continuous_snd
  let F (x : X) (y : Torus2) := curvature S (B x) y 0 1
  let J (x : X) (y : Torus2) := covariantCurl S (B x) (A x) y
  have hF : Measurable[_, borel 𝔤] (Function.uncurry F) := by
    refine (measurable_uncurry_of_continuous_of_measurable (u := fun y x => F x y)
      ?_ ?_).comp measurable_swap
    · intro x
      exact continuous_of_continuous_comp_torusProj
        (contDiff_curvature S (m := 0) (by simpa using hBs x) 0 1).continuous
    · intro y
      exact measurable_curvature_apply S hBm (fun x => (hBs x).differentiable one_ne_zero) y 0 1
  have hJ : Measurable[_, borel 𝔤] (Function.uncurry J) := by
    refine (measurable_uncurry_of_continuous_of_measurable (u := fun y x => J x y)
      ?_ ?_).comp measurable_swap
    · intro x
      exact (continuous_covD_bracket S (hBs x) (hAs' x 1) 0).sub
        (continuous_covD_bracket S (hBs x) (hAs' x 0) 1)
    · intro y
      have hD (i j : Fin 2) :
          Measurable[mX, borel 𝔤] (fun x => covD S.bracket (B x) i (fun z => A x z j) y) :=
        (measurable_torusPartial (fun z => hAm z j)
          (fun x => (hAs' x j).differentiable one_ne_zero) i y).add
          (hBracket.measurable.comp ((hBm y i).prodMk (hAm y j)))
      exact (hD 0 1).sub (hD 1 0)
  have hQ : Measurable[mX, borel ℝ] (fun x => (eLpNorm (H x) 4 volume).toReal) := by
    have hSlice (x : X) : AEStronglyMeasurable (H x) volume :=
      (hH.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top (hSlice _)]
    have hPow := ENNReal.continuous_rpow_const (y := (4 : ℝ≥0∞).toReal)
    exact ENNReal.measurable_toReal.comp (ENNReal.continuous_rpow_const.measurable.comp
      ((hPow.measurable.comp hH.enorm).lintegral_prod_right' (ν := volume)))
  have hBr : Measurable[_, borel 𝔤] (fun p : X × Torus2 =>
      S.bracket (A p.1 p.2 0) (A p.1 p.2 1)) :=
    hBracket.measurable.comp (((pr 0).continuous.measurable.comp hA).prodMk
      ((pr 1).continuous.measurable.comp hA))
  have hI {f : X × Torus2 → ℝ} (hf : Measurable f) :
      Measurable[mX, borel ℝ] (fun x => ∫ y, f (x, y)) :=
    (hf.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  exact (((hI (hJ.norm.pow_const 2)).add ((hI (hF.inner hJ)).const_mul 2)).add
    ((hI (hF.inner hBr)).const_mul 2)).add
    ((((Real.continuous_rpow_const (sub_nonneg.mpr hγ₁.le)).measurable.comp hQ).const_mul K).mul
      (continuous_abs.measurable.comp (hI ((hHp.norm.pow_const 2).mul (hHp.inner hHm)))))

end YangMillsGlobal
