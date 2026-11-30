/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalRestartJointWindow
public import YangMillsGlobal.Stochastic.CylindricalRestartKernelSpatialVariation
public import YangMillsGlobal.Stochastic.CylindricalRestartRawWindowSpatial

import YangMillsGlobal.Stochastic.CylindricalKernelMovingTerminalTorus

/-! # Joint restart-window versions with spatial evaluation -/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace YangMillsGlobal

private theorem abs_unitInterval_coord_sub_le_dist_restartSpatial {d : ℕ} (j : Fin d)
    (x y : Fin d → unitInterval) : |(x j : ℝ) - y j| ≤ dist x y := by
  rw [← Real.dist_eq]
  simpa only [Subtype.dist_eq] using dist_le_pi_dist x y j

private theorem isCompact_restartSpatialWindow_triangle (T : ℝ) :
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

private theorem restartSpatialCell_compact :
    IsCompact (Icc (0 : Fin 2 → ℝ) (fun _ => 2 * Real.pi)) := isCompact_Icc

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The physically regularized restart integral has a jointly measurable,
sample-continuous version on the cutoff-terminal triangle and a full period
coordinate cell. On one common event it agrees with the actual raw pathwise
integral at every positive cutoff, and its lower-cutoff limit is uniform in the
terminal time and spatial evaluation point. -/
theorem IsCylindricalWiener.exists_continuous_regularizedRestart_jointSpatialWindow
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W)
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε) :
    let A : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ T}
    let C : Set (Fin 2 → ℝ) := Icc (0 : Fin 2 → ℝ) (fun _ => 2 * Real.pi)
    ∃ Z : (A × C) × Ω → OneFormVal 𝔤,
      Measurable Z ∧
      (∀ ω, Continuous fun z : A × C => Z (z, ω)) ∧
      ∀ᵐ ω ∂P,
        (∀ z : A × C, 0 < z.1.1.1 →
          noisePathIntegral (W ω)
            (regularizedCovariantHeatKernel q ρ ε z.1.1.2 (torusProj z.2))
            z.1.1.1 z.1.1.2 = Z (z, ω)) ∧
        ∀ (η : ℝ), 0 < η → ∃ δ : ℝ, 0 < δ ∧
          ∀ (r : ℝ) (hr : 0 < r), r < δ →
          ∀ (b : ℝ) (hrb : r ≤ b) (hbT : b ≤ T),
          ∀ ξ : C,
            ‖noisePathIntegral (W ω)
                (regularizedCovariantHeatKernel q ρ ε b (torusProj ξ)) r b -
              Z ((⟨(0, b), ⟨le_rfl, ⟨(le_of_lt hr).trans hrb, hbT⟩⟩⟩, ξ), ω)‖ < η := by
  classical
  let A : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ T}
  let C : Set (Fin 2 → ℝ) := Icc (0 : Fin 2 → ℝ) (fun _ => 2 * Real.pi)
  let U := Fin 4 → unitInterval
  let lower (θ : U) : Icc (0 : ℝ) T :=
    ⟨T * min (θ 0 : ℝ) (θ 1 : ℝ), mul_nonneg hT.le (le_min (θ 0).2.1 (θ 1).2.1),
      mul_le_of_le_one_right hT.le ((min_le_right _ _).trans (θ 1).2.2)⟩
  let terminal (θ : U) : Icc (0 : ℝ) T :=
    ⟨T * (θ 1 : ℝ), mul_nonneg hT.le (θ 1).2.1,
      mul_le_of_le_one_right hT.le (θ 1).2.2⟩
  let spatial (θ : U) : Fin 2 → ℝ :=
    fun j => (2 * Real.pi) * (θ (Fin.succ (Fin.succ j)) : ℝ)
  have hπ : 0 < (2 * Real.pi : ℝ) := by positivity
  have hspatial_mem (θ : U) : spatial θ ∈ C := by
    constructor
    · intro j
      exact mul_nonneg (le_of_lt hπ) ((θ (Fin.succ (Fin.succ j))).2.1)
    · intro j
      calc
        (2 * Real.pi) * (θ (Fin.succ (Fin.succ j)) : ℝ) ≤ (2 * Real.pi) * 1 :=
          mul_le_mul_of_nonneg_left (θ (Fin.succ (Fin.succ j))).2.2 (le_of_lt hπ)
        _ = 2 * Real.pi := by ring
  have hlowerLip : LipschitzWith T.toNNReal lower := by
    refine LipschitzWith.of_dist_le_mul fun θ θ' => ?_
    rw [Subtype.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hT.le]
    change |T * min (θ 0 : ℝ) (θ 1 : ℝ) - T * min (θ' 0 : ℝ) (θ' 1 : ℝ)| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg hT.le]
    exact mul_le_mul_of_nonneg_left
      ((abs_min_sub_min_le_max _ _ _ _).trans
        (max_le (abs_unitInterval_coord_sub_le_dist_restartSpatial 0 θ θ')
          (abs_unitInterval_coord_sub_le_dist_restartSpatial 1 θ θ'))) hT.le
  have hterminalLip : LipschitzWith T.toNNReal terminal := by
    refine LipschitzWith.of_dist_le_mul fun θ θ' => ?_
    rw [Subtype.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hT.le]
    change |T * (θ 1 : ℝ) - T * (θ' 1 : ℝ)| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg hT.le]
    exact mul_le_mul_of_nonneg_left
      (abs_unitInterval_coord_sub_le_dist_restartSpatial 1 θ θ') hT.le
  have hspatialLip : LipschitzWith (2 * Real.pi).toNNReal spatial := by
    refine LipschitzWith.of_dist_le_mul fun θ θ' => ?_
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro j
    change |(2 * Real.pi) * (θ (Fin.succ (Fin.succ j)) : ℝ) -
      (2 * Real.pi) * (θ' (Fin.succ (Fin.succ j)) : ℝ)| ≤ _
    calc
      _ = (2 * Real.pi) * |(θ (Fin.succ (Fin.succ j)) : ℝ) -
          (θ' (Fin.succ (Fin.succ j)) : ℝ)| := by
            rw [← mul_sub, abs_mul, abs_of_pos hπ]
      _ ≤ (2 * Real.pi) * dist θ θ' :=
        mul_le_mul_of_nonneg_left
          (abs_unitInterval_coord_sub_le_dist_restartSpatial
            (Fin.succ (Fin.succ j)) θ θ') hπ.le
      _ = ((2 * Real.pi).toNNReal : ℝ) * dist θ θ' := by
        rw [Real.coe_toNNReal _ hπ.le]
  obtain ⟨C₀, Dₜ, hSize, hTerminal⟩ :=
    exists_regularizedCovariantHeatKernel_restart_terminal_bounds S hT hB hq hρ hε
  obtain ⟨Dₛ, hSpatial⟩ := exists_restartZeroExtendedRegularizedKernel_spatial_lipschitz
    S hT hB hq hρ hε
  let D := Dₜ * T.toNNReal + Dₛ * (2 * Real.pi).toNNReal
  have hD_nonneg : 0 ≤ D := by positivity
  let K (θ : U) : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 :=
    restartZeroExtendedRegularizedKernel q ρ ε (terminal θ) (torusProj (spatial θ))
  have hKernelSmooth (θ : U) :
      KernelSmoothOnPositiveTails (K θ) (⟨terminal θ, (terminal θ).2.1⟩ : ℝ≥0) :=
    kernelSmoothOnPositiveTails_restartZeroExtendedRegularizedKernel hq hρ hε
      (b := ⟨terminal θ, (terminal θ).2.1⟩) (terminal θ).2.2 (torusProj (spatial θ))
  have hKernelSize (θ : U) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (terminal θ : ℝ))
      (y : Torus2) : ‖K θ s y‖ ≤ (C₀ : ℝ) := by
    exact hSize s hs.1 (terminal θ) (terminal θ).2 (torusProj (spatial θ)) y
  have hKernelParam (θ θ' : U) (s : ℝ)
      (hs : s ∈ Ioc (max (lower θ : ℝ) (lower θ' : ℝ))
        (min (terminal θ : ℝ) (terminal θ' : ℝ))) (y : Torus2) :
      ‖K θ s y - K θ' s y‖ ≤ (D : ℝ) * dist θ θ' := by
    have hmaxpos : 0 ≤ max (lower θ : ℝ) (lower θ' : ℝ) :=
      (lower θ).2.1.trans (le_max_left _ _)
    have hspos : 0 < s := hmaxpos.trans_lt hs.1
    have ht := (hTerminal s hspos (torusProj (spatial θ)) y).dist_le_mul
      (terminal θ : ℝ) (terminal θ).2 (terminal θ' : ℝ) (terminal θ').2
    rw [dist_eq_norm] at ht
    have htL := (hterminalLip.dist_le_mul θ θ')
    have hsL := hSpatial s hspos (terminal θ') (terminal θ').2
      y (spatial θ) (spatial θ') (hspatial_mem θ) (hspatial_mem θ')
    have hsLip := hspatialLip.dist_le_mul θ θ'
    change ‖K θ s y - K θ' s y‖ ≤ (D : ℝ) * dist θ θ'
    calc
      _ = ‖(K θ s y -
          restartZeroExtendedRegularizedKernel q ρ ε (terminal θ')
            (torusProj (spatial θ)) s y) +
          (restartZeroExtendedRegularizedKernel q ρ ε (terminal θ')
            (torusProj (spatial θ)) s y - K θ' s y)‖ := by congr 1; abel
      _ ≤ ‖K θ s y -
          restartZeroExtendedRegularizedKernel q ρ ε (terminal θ')
            (torusProj (spatial θ)) s y‖ +
          ‖restartZeroExtendedRegularizedKernel q ρ ε (terminal θ')
            (torusProj (spatial θ)) s y - K θ' s y‖ := norm_add_le _ _
      _ ≤ (Dₜ : ℝ) * dist (terminal θ : ℝ) (terminal θ' : ℝ) +
          (Dₛ : ℝ) * ‖spatial θ - spatial θ'‖ := by
            apply add_le_add
            · simpa only [K, restartZeroExtendedRegularizedKernel] using ht
            · exact hsL
      _ ≤ (Dₜ : ℝ) * ((T : ℝ) * dist θ θ') +
          (Dₛ : ℝ) * ((2 * Real.pi) * dist θ θ') := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left
                (by simpa only [Subtype.dist_eq, Real.coe_toNNReal _ hT.le] using htL)
                Dₜ.coe_nonneg
            · exact mul_le_mul_of_nonneg_left
                (by simpa only [dist_eq_norm, Real.coe_toNNReal _ hπ.le] using hsLip)
                Dₛ.coe_nonneg
      _ = (D : ℝ) * dist θ θ' := by
            simp only [D, NNReal.coe_add, NNReal.coe_mul,
              Real.coe_toNNReal _ hT.le,
              Real.coe_toNNReal _ (le_of_lt hπ)]
            ring
  have hwindowLe (θ : U) : (lower θ : ℝ) ≤ (terminal θ : ℝ) := by
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hT.le
  obtain ⟨F, H, hH, hF, hFcont, hPositive, hInitial, hZero, hMom⟩ :=
    exists_continuous_unitBox_varyingWindows hW 4 lower terminal
      hwindowLe K T.toNNReal T.toNNReal C₀ D
      hlowerLip hterminalLip hKernelSmooth hKernelSize hKernelParam
  let v₀ (z : A × C) : unitInterval :=
    ⟨(z.1 : ℝ × ℝ).1 / T,
      div_nonneg (z.1.2.1) hT.le,
      (div_le_iff₀ hT).2
        (by simpa only [one_mul] using z.1.2.2.1.trans z.1.2.2.2)⟩
  let v₁ (z : A × C) : unitInterval :=
    ⟨(z.1 : ℝ × ℝ).2 / T,
      div_nonneg (z.1.2.1.trans z.1.2.2.1) hT.le,
      (div_le_iff₀ hT).2 (by simpa only [one_mul] using z.1.2.2.2)⟩
  let v₂ (z : A × C) (j : Fin 2) : unitInterval :=
    ⟨(z.2 : Fin 2 → ℝ) j / (2 * Real.pi),
      div_nonneg (z.2.2.1 j) (le_of_lt hπ),
      (div_le_iff₀ hπ).2 (by simpa only [one_mul] using z.2.2.2 j)⟩
  let θ (z : A × C) : U := ![v₀ z, v₁ z, v₂ z 0, v₂ z 1]
  have hcoord (j : Fin 2) : Continuous fun z : A × C => (z.2 : Fin 2 → ℝ) j :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
  have hθ : Continuous θ := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact Continuous.subtype_mk
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).div_const T) _
    · exact Continuous.subtype_mk
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).div_const T) _
    · exact Continuous.subtype_mk
        ((hcoord 0).div_const (2 * Real.pi)) _
    · exact Continuous.subtype_mk
        ((hcoord 1).div_const (2 * Real.pi)) _
  have hlowerθ (z : A × C) : (lower (θ z) : ℝ) = (z.1 : ℝ × ℝ).1 := by
    change T * min ((z.1 : ℝ × ℝ).1 / T) ((z.1 : ℝ × ℝ).2 / T) = _
    rw [min_eq_left (div_le_div_of_nonneg_right z.1.2.2.1 hT.le)]
    field_simp
  have hterminalθ (z : A × C) : (terminal (θ z) : ℝ) = (z.1 : ℝ × ℝ).2 := by
    change T * ((z.1 : ℝ × ℝ).2 / T) = _
    field_simp
  have hspatialθ (z : A × C) : spatial (θ z) = z.2 := by
    funext j
    fin_cases j <;> simp [spatial, θ, v₂] <;> field_simp
  let Z (p : (A × C) × Ω) := F (θ p.1, p.2)
  have hZmeas : Measurable Z :=
    hF.comp (hθ.measurable.comp measurable_fst |>.prodMk measurable_snd)
  have hZcont (ω : Ω) : Continuous fun z : A × C => Z (z, ω) :=
    (hFcont ω).comp hθ
  let Apos (k : ℕ) : Set (A × C) :=
    {z | T / ((k : ℝ) + 1) ≤ (z.1 : ℝ × ℝ).1}
  let Bpos (k : ℕ) := {z : A × C // z ∈ Apos k}
  have hcutPos (k : ℕ) : 0 < T / ((k : ℝ) + 1) := by
    apply div_pos hT
    positivity
  have hcutT (k : ℕ) : T / ((k : ℝ) + 1) ≤ T := by
    apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).2
    nlinarith [hT]
  have hrawCont (k : ℕ) (ω : Ω) :
      Continuous fun z : Bpos k =>
        noisePathIntegral (W ω)
          (regularizedCovariantHeatKernel q ρ ε
            ((z.1 : A × C).1 : ℝ × ℝ).2
            (torusProj (z.1 : A × C).2)
          ) ((z.1 : A × C).1 : ℝ × ℝ).1
          ((z.1 : A × C).1 : ℝ × ℝ).2 := by
    let Aₖ : Set (ℝ × ℝ) :=
      {p | T / ((k : ℝ) + 1) ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T}
    let embed (z : Bpos k) : Aₖ × Torus2 :=
      (⟨(z.1 : A × C).1, ⟨z.2, (z.1 : A × C).1.2.2.1,
        (z.1 : A × C).1.2.2.2⟩⟩, torusProj (z.1 : A × C).2)
    have hembed : Continuous embed := by
      apply Continuous.prodMk
      · exact Continuous.subtype_mk
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)) _
      · exact torusProj_isOpenQuotientMap.continuous.comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    have hraw := hW.continuousOn_noisePathIntegral_regularizedRestart_spatial
      ω S hT hB hq hρ hε (r₀ := T / ((k : ℝ) + 1)) (hcutPos k) (hcutT k)
    apply (hraw.comp hembed).congr
    intro z
    rfl
  have hversionCont (k : ℕ) (ω : Ω) :
      Continuous fun z : Bpos k => Z ((z.1 : A × C), ω) :=
    hZcont ω |>.comp continuous_subtype_val
  have hpoint (k : ℕ) (z : Bpos k) :
      ∀ᵐ ω ∂P,
        noisePathIntegral (W ω)
          (regularizedCovariantHeatKernel q ρ ε
            ((z.1 : A × C).1 : ℝ × ℝ).2
            (torusProj (z.1 : A × C).2))
          ((z.1 : A × C).1 : ℝ × ℝ).1
          ((z.1 : A × C).1 : ℝ × ℝ).2 = Z ((z.1 : A × C), ω) := by
    have hp : 0 < (lower (θ (z.1 : A × C)) : ℝ) := by
      rw [hlowerθ]
      exact (hcutPos k).trans_le z.2
    filter_upwards [hPositive (θ (z.1 : A × C)) hp] with ω hω
    change noisePathIntegral (W ω)
        (regularizedCovariantHeatKernel q ρ ε
          ((z.1 : A × C).1 : ℝ × ℝ).2
          (torusProj (z.1 : A × C).2))
        ((z.1 : A × C).1 : ℝ × ℝ).1
        ((z.1 : A × C).1 : ℝ × ℝ).2 = F (θ (z.1 : A × C), ω)
    have hactual := noisePathIntegral_restartZeroExtendedRegularizedKernel (W ω) q hρ hε
      (show ((z.1 : A × C).1 : ℝ × ℝ).1 ≤ ((z.1 : A × C).1 : ℝ × ℝ).2 from
        (z.1 : A × C).1.2.2.1)
      (torusProj (z.1 : A × C).2)
    rw [← hactual]
    simpa only [K, hlowerθ, hterminalθ, hspatialθ] using hω.symm
  have hpointAll (k : ℕ) :
      ∀ᵐ ω ∂P, ∀ z : Bpos k,
        noisePathIntegral (W ω)
          (regularizedCovariantHeatKernel q ρ ε
            ((z.1 : A × C).1 : ℝ × ℝ).2
            (torusProj (z.1 : A × C).2))
          ((z.1 : A × C).1 : ℝ × ℝ).1
          ((z.1 : A × C).1 : ℝ × ℝ).2 = Z ((z.1 : A × C), ω) := by
    have hall := ae_forall_eq_of_continuous_of_forall_ae_eq
      (B := Bpos k) (ι := Unit) (P := P)
      (fun _ z ω => noisePathIntegral (W ω)
        (regularizedCovariantHeatKernel q ρ ε
          ((z.1 : A × C).1 : ℝ × ℝ).2 (torusProj (z.1 : A × C).2))
        ((z.1 : A × C).1 : ℝ × ℝ).1 ((z.1 : A × C).1 : ℝ × ℝ).2)
      (fun _ z ω => Z ((z.1 : A × C), ω))
      (fun _ ω => hrawCont k ω) (fun _ ω => hversionCont k ω) (fun _ z => hpoint k z)
    filter_upwards [hall] with ω hω
    intro z
    exact hω () z
  have hpointAllN : ∀ᵐ ω ∂P, ∀ k (z : Bpos k),
      noisePathIntegral (W ω)
        (regularizedCovariantHeatKernel q ρ ε
          ((z.1 : A × C).1 : ℝ × ℝ).2 (torusProj (z.1 : A × C).2))
        ((z.1 : A × C).1 : ℝ × ℝ).1 ((z.1 : A × C).1 : ℝ × ℝ).2 = Z ((z.1 : A × C), ω) :=
    ae_all_iff.2 fun k => hpointAll k
  have hcutoff (r : ℝ) (hr : 0 < r) :
      ∃ k : ℕ, T / ((k : ℝ) + 1) ≤ r := by
    obtain ⟨k, hk⟩ := exists_nat_gt (T / r)
    refine ⟨k, ?_⟩
    apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).2
    have hmul : T < (k : ℝ) * r := (div_lt_iff₀ hr).1 hk
    nlinarith [hr]
  let : CompactSpace A :=
    (isCompact_iff_compactSpace (s := A)).mp (isCompact_restartSpatialWindow_triangle T)
  let : CompactSpace C :=
    (isCompact_iff_compactSpace (s := C)).mp restartSpatialCell_compact
  have hcompact : IsCompact (Set.univ : Set (A × C)) := isCompact_univ
  have hcommon : ∀ᵐ ω ∂P, ∀ z : A × C, 0 < (z.1 : ℝ × ℝ).1 →
      noisePathIntegral (W ω)
        (regularizedCovariantHeatKernel q ρ ε
          ((z.1 : ℝ × ℝ).2) (torusProj z.2))
        ((z.1 : ℝ × ℝ).1) ((z.1 : ℝ × ℝ).2) = Z (z, ω) := by
    filter_upwards [hpointAllN] with ω hω z hz
    obtain ⟨k, hk⟩ := hcutoff ((z.1 : ℝ × ℝ).1) hz
    exact hω k ⟨z, hk⟩
  refine ⟨Z, hZmeas, hZcont, ?_⟩
  filter_upwards [hcommon] with ω hω
  constructor
  · intro z hz
    exact hω z hz
  · intro η hη
    obtain ⟨δ, hδ, hclose⟩ :=
      Metric.uniformContinuousOn_iff.1
        (hcompact.uniformContinuousOn_of_continuous (hZcont ω).continuousOn)
        η hη
    refine ⟨δ, hδ, fun r hr hsmall b hrb hbT ξ => ?_⟩
    let z : A × C := (⟨(r, b), ⟨le_of_lt hr, hrb, hbT⟩⟩, ξ)
    let p₀ : A := ⟨(0, b), ⟨le_rfl, (le_of_lt hr).trans hrb, hbT⟩⟩
    let z₀ : A × C := (p₀, ξ)
    have hz : (z.1 : ℝ × ℝ) = (r, b) := rfl
    have hz₀ : (z₀.1 : ℝ × ℝ) = (0, b) := rfl
    have hdist : dist z z₀ < δ := by
      have hξ : z.2 = z₀.2 := rfl
      have hdistEq : dist z z₀ = r := by
        simp [Prod.dist_eq, Subtype.dist_eq, hz, hz₀, hξ, hr.le]
      rw [hdistEq]
      exact hsmall
    have hclose' := hclose z (show z ∈ univ from mem_univ _) z₀
      (show z₀ ∈ univ from mem_univ _) hdist
    have heq := hω z hr
    rw [hz] at heq
    change ‖noisePathIntegral (W ω)
        (regularizedCovariantHeatKernel q ρ ε b (torusProj ξ)) r b - Z (z₀, ω)‖ < η
    calc
      _ = ‖Z (z, ω) - Z (z₀, ω)‖ := by rw [heq]
      _ < η := by simpa only [dist_eq_norm] using hclose'

end YangMillsGlobal

end
