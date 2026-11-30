/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalRestartJointSpatialWindow

import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Joint restart-window versions on the torus -/

public section

open MeasureTheory Set
open scoped NNReal Topology

namespace YangMillsGlobal

private theorem isCompact_restartTorusWindow_triangle (T : ℝ) :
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

private theorem dense_positive_restartTriangle {T : ℝ} (hT : 0 < T) :
    let A : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T}
    Dense {p : A | 0 < (p : ℝ × ℝ).1} := by
  intro A
  apply Metric.dense_iff.2
  intro p ε hε
  let δ := min (ε / 2) (T / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδT : δ ≤ T := (min_le_right _ _).trans (by linarith)
  have hb₀ : 0 ≤ (p : ℝ × ℝ).2 := p.2.1.trans p.2.2.1
  have hp' :
      0 ≤ max (p : ℝ × ℝ).1 δ ∧
      max (p : ℝ × ℝ).1 δ ≤ max (p : ℝ × ℝ).2 δ ∧
      max (p : ℝ × ℝ).2 δ ≤ T := by
    exact ⟨le_trans p.2.1 (le_max_left _ _),
      max_le_max p.2.2.1 le_rfl,
      max_le p.2.2.2 hδT⟩
  let p' : A := ⟨(max (p : ℝ × ℝ).1 δ, max (p : ℝ × ℝ).2 δ), hp'⟩
  have hr : |max (p : ℝ × ℝ).1 δ - (p : ℝ × ℝ).1| ≤ δ := by
    have h := abs_max_sub_max_le_max (p : ℝ × ℝ).1 δ (p : ℝ × ℝ).1 0
    simpa [max_eq_left p.2.1, max_eq_right hδ.le, abs_of_pos hδ] using h
  have hb : |max (p : ℝ × ℝ).2 δ - (p : ℝ × ℝ).2| ≤ δ := by
    have h := abs_max_sub_max_le_max (p : ℝ × ℝ).2 δ (p : ℝ × ℝ).2 0
    simpa [max_eq_left hb₀, max_eq_right hδ.le, abs_of_pos hδ] using h
  have hd : dist p' p ≤ δ := by
    rw [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq]
    exact max_le hr hb
  refine ⟨p', Metric.mem_ball.mpr ?_, hδ.trans_le (le_max_right _ _)⟩
  exact hd.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The physically regularized restart integral has a jointly measurable,
sample-continuous version on the cutoff-terminal triangle times the torus. On
one common event it agrees with the raw pathwise integral at every positive
cutoff and converges to its initial slice uniformly in terminal time and space. -/
theorem IsCylindricalWiener.exists_continuous_regularizedRestart_jointTorusWindow
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W)
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε) :
    let A : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ T}
    ∃ Z : (A × Torus2) × Ω → OneFormVal 𝔤,
      Measurable Z ∧
      (∀ ω, Continuous fun z : A × Torus2 => Z (z, ω)) ∧
      ∀ᵐ ω ∂P,
        (∀ z : A × Torus2, 0 < z.1.1.1 →
          noisePathIntegral (W ω)
            (regularizedCovariantHeatKernel q ρ ε z.1.1.2 z.2)
            z.1.1.1 z.1.1.2 = Z (z, ω)) ∧
        ∀ (η : ℝ), 0 < η → ∃ δ : ℝ, 0 < δ ∧
          ∀ (r : ℝ) (hr : 0 < r), r < δ →
          ∀ (b : ℝ) (hrb : r ≤ b) (hbT : b ≤ T) (x : Torus2),
            ‖noisePathIntegral (W ω)
                (regularizedCovariantHeatKernel q ρ ε b x) r b -
              Z ((⟨(0, b), ⟨le_rfl, ⟨(le_of_lt hr).trans hrb, hbT⟩⟩⟩, x), ω)‖ < η := by
  classical
  let A : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ T}
  let C : Set (Fin 2 → ℝ) := Icc (0 : Fin 2 → ℝ) (fun _ => 2 * Real.pi)
  obtain ⟨ZL, hZLmeas, hZLcont, hZLgood⟩ :=
    hW.exists_continuous_regularizedRestart_jointSpatialWindow S hT hB hq hρ hε
  let rep (x : Torus2) : Fin 2 → ℝ :=
    fun j => (AddCircle.equivIco (2 * Real.pi) 0 (x j) : ℝ)
  have hπ : 0 < (2 * Real.pi : ℝ) := by positivity
  have hrepMem (x : Torus2) : rep x ∈ C := by
    constructor
    · intro j
      exact (AddCircle.equivIco (2 * Real.pi) 0 (x j)).property.1
    · intro j
      have hh : rep x j < 0 + 2 * Real.pi :=
        (AddCircle.equivIco (2 * Real.pi) 0 (x j)).property.2
      simpa only [zero_add] using hh.le
  let repCell (x : Torus2) : C := ⟨rep x, hrepMem x⟩
  have hrepCoord (j : Fin 2) : Measurable (fun x : Torus2 => rep x j) := by
    have hcoord : Measurable (fun x : Torus2 => x j) := measurable_pi_apply j
    have hm := (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable.comp hcoord
    exact measurable_subtype_coe.comp hm
  have hrepMeas : Measurable rep := by
    apply measurable_pi_iff.2
    exact hrepCoord
  have hrepCellMeas : Measurable repCell := hrepMeas.subtype_mk
  have hrepProj (x : Torus2) : torusProj (repCell x) = x := by
    funext j
    exact AddCircle.coe_equivIco
  have hcellCompact : IsCompact C := isCompact_Icc
  let : CompactSpace A :=
    (isCompact_iff_compactSpace (s := A)).mp (isCompact_restartTorusWindow_triangle T)
  let : CompactSpace C := (isCompact_iff_compactSpace (s := C)).mp hcellCompact
  let π (p : A × C) : A × Torus2 := (p.1, torusProj p.2)
  have hπCont : Continuous π :=
    continuous_fst.prodMk (torusProj_isOpenQuotientMap.continuous.comp
      (continuous_subtype_val.comp continuous_snd))
  have hπSurj : Function.Surjective π := by
    rintro ⟨p, x⟩
    exact ⟨(p, repCell x), Prod.ext rfl (hrepProj x)⟩
  have hπQuot : Topology.IsQuotientMap π :=
    hπCont.isClosedMap.isQuotientMap hπCont hπSurj
  have hDense : Dense {p : A | 0 < (p : ℝ × ℝ).1} := dense_positive_restartTriangle hT
  have hperiodic : ∀ᵐ ω ∂P, ∀ (p : A) (ξ ξ' : C),
      torusProj ξ = torusProj ξ' → ZL ((p, ξ), ω) = ZL ((p, ξ'), ω) := by
    filter_upwards [hZLgood] with ω hω
    intro p ξ ξ' hξ
    let f (p : A) := ZL ((p, ξ), ω)
    let g (p : A) := ZL ((p, ξ'), ω)
    have hf : Continuous f := (hZLcont ω).comp (continuous_id.prodMk continuous_const)
    have hg : Continuous g := (hZLcont ω).comp (continuous_id.prodMk continuous_const)
    have hpos (p : A) (hp : 0 < (p : ℝ × ℝ).1) : f p = g p := by
      have h1 := hω.1 (p, ξ) hp
      have h2 := hω.1 (p, ξ') hp
      have hraw : noisePathIntegral (W ω)
          (regularizedCovariantHeatKernel q ρ ε (p : ℝ × ℝ).2 (torusProj ξ))
          (p : ℝ × ℝ).1 (p : ℝ × ℝ).2 =
        noisePathIntegral (W ω)
          (regularizedCovariantHeatKernel q ρ ε (p : ℝ × ℝ).2 (torusProj ξ'))
          (p : ℝ × ℝ).1 (p : ℝ × ℝ).2 := by rw [hξ]
      exact h1.symm.trans (hraw.trans h2)
    have hfg : f = g := Continuous.ext_on hDense hf hg hpos
    exact congrFun hfg p
  obtain ⟨N, hNbad, hNmeas, hNnull⟩ :=
    exists_measurable_superset_of_null (ae_iff.1 hperiodic)
  have hNae : ∀ᵐ ω ∂P, ω ∉ N := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hNnull
  let Z (z : (A × Torus2) × Ω) : OneFormVal 𝔤 :=
    if z.2 ∈ N then 0 else ZL ((z.1.1, repCell z.1.2), z.2)
  have hparamsMeas : Measurable (fun z : (A × Torus2) × Ω =>
      ((z.1.1, repCell z.1.2), z.2)) := by
    exact (measurable_fst.comp measurable_fst |>.prodMk
      (hrepCellMeas.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd
  have hZmeas : Measurable Z :=
    Measurable.ite (hNmeas.preimage measurable_snd) measurable_const
      (hZLmeas.comp hparamsMeas)
  have hZcont (ω : Ω) : Continuous fun z : A × Torus2 => Z (z, ω) := by
    by_cases hω : ω ∈ N
    · simp [Z, hω, continuous_const]
    · simp only [Z, hω, ite_false]
      have hGoodω : ∀ (p : A) (ξ ξ' : C),
          torusProj ξ = torusProj ξ' → ZL ((p, ξ), ω) = ZL ((p, ξ'), ω) := by
        by_contra hbad
        exact hω (hNbad hbad)
      let desc (p : A × Torus2) := ZL ((p.1, repCell p.2), ω)
      have hfactor : desc ∘ π = fun p : A × C => ZL ((p, ω)) := by
        funext p
        exact hGoodω p.1 (repCell (torusProj p.2)) p.2 (hrepProj _)
      rw [hπQuot.continuous_iff]
      change Continuous (desc ∘ π)
      rw [hfactor]
      exact (hZLcont ω)
  let : CompactSpace (A × C) := inferInstance
  have hcommon : ∀ᵐ ω ∂P, (ω ∉ N) ∧ (∀ (p : A × Torus2), 0 < p.1.1.1 →
      noisePathIntegral (W ω)
        (regularizedCovariantHeatKernel q ρ ε p.1.1.2 p.2)
        p.1.1.1 p.1.1.2 = Z (p, ω)) ∧
      ∀ (η : ℝ), 0 < η → ∃ δ : ℝ, 0 < δ ∧
        ∀ (r : ℝ) (hr : 0 < r), r < δ →
        ∀ (b : ℝ) (hrb : r ≤ b) (hbT : b ≤ T) (x : Torus2),
          ‖noisePathIntegral (W ω)
              (regularizedCovariantHeatKernel q ρ ε b x) r b -
            Z ((⟨(0, b), ⟨le_rfl, ⟨(le_of_lt hr).trans hrb, hbT⟩⟩⟩, x), ω)‖ < η := by
    filter_upwards [hZLgood, hNae] with ω hω hωN
    refine ⟨hωN, ?_, ?_⟩
    · intro z hz
      let ξ := repCell z.2
      have hraw := hω.1 (z.1, ξ) hz
      simpa [Z, hωN, ξ, hrepProj] using hraw
    · intro η hη
      obtain ⟨δ, hδ, hu⟩ := hω.2 η hη
      refine ⟨δ, hδ, fun r hr hrδ b hrb hbT x => ?_⟩
      have hu' := hu r hr hrδ b hrb hbT (repCell x)
      simpa [Z, hωN, hrepProj] using hu'
  refine ⟨Z, hZmeas, hZcont, ?_⟩
  filter_upwards [hcommon] with ω hω
  exact ⟨hω.2.1, hω.2.2⟩

end YangMillsGlobal

end
