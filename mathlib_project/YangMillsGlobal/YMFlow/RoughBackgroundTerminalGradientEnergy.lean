/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.CovLapCurv
public import YangMillsGlobal.Frozen.Heat.CovLapOneForm
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantGradientEnergy
public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantLateHessian
public import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import YangMillsGlobal.Heat.CovariantGradientLocalization
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.ForcedCurvatureEnergy
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.YMFlow.RoughBackgroundLateHessianLimit
import YangMillsGlobal.YMFlow.RoughBackgroundRemainderRunningHessian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # The terminal gradient energy for a forced curvature heat equation -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace YangMillsGlobal

open Proofs

/-- Removing the terminal lag inside a time integral of a heat-row pairing.
The density is continuous on the closed slab and the outer integrand is
jointly continuous. At zero lag the pairing is the actual backward flat heat
row centred at the terminal point. -/
theorem tendsto_intervalIntegral_flatHeatRow_lag {a b : ℝ} (hab : a ≤ b) (x : Torus2)
    {g : ℝ → Torus2 → ℝ} (hg : Continuous (fun p : Icc a b × Torus2 => g p.1 p.2))
    {Ψ : ℝ → ℝ → ℝ} (hΨ : Continuous (fun p : ℝ × ℝ => Ψ p.1 p.2)) :
    Tendsto (fun ε : ℝ => ∫ r in a..b,
        Ψ r (∫ y, torusHeatKernel (b + ε - r) (x - y) * g r y))
      (𝓝[>] 0) (𝓝 (∫ r in a..b, Ψ r (∫ y, torusHeatKernel (b - r) (x - y) * g r y))) := by
  let gr (r : Icc a b) : C(Torus2, ℝ) :=
    ⟨fun y => g r y, hg.comp (continuous_const.prodMk continuous_id)⟩
  have hgr : Continuous gr := ContinuousMap.continuous_of_continuous_uncurry gr hg
  let gx : ℝ → C(Torus2, ℝ) := IccExtend hab gr
  have hgx : Continuous gx := hgr.Icc_extend'
  have hgx_eq (r : ℝ) (hr : r ∈ Icc a b) (y : Torus2) : gx r y = g r y := by
    change IccExtend hab gr r y = g r y
    rw [IccExtend_of_mem _ _ hr]
    rfl
  let F (ε r : ℝ) : ℝ := Ψ r (flatHeatEvolution (Real.toNNReal (b + ε - r)) (gx r) x)
  have hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by
    have hH : Continuous (fun p : ℝ × ℝ =>
        flatHeatEvolution (Real.toNNReal (b + p.1 - p.2)) (gx p.2)) :=
      continuous_flatHeatEvolution_apply.comp
        ((continuous_real_toNNReal.comp
          ((continuous_const.add continuous_fst).sub continuous_snd)).prodMk
          (hgx.comp continuous_snd))
    exact hΨ.comp (continuous_snd.prodMk ((ContinuousMap.evalCLM ℝ x).continuous.comp hH))
  have hP : Continuous (fun ε : ℝ => ∫ r in a..b, F ε r) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := F) hF a b
  have hzero : (∫ r in a..b, F 0 r) =
      ∫ r in a..b, Ψ r (∫ y, torusHeatKernel (b - r) (x - y) * g r y) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne b] with r hrb hr
    rw [uIoc_of_le hab] at hr
    have hlt : r < b := lt_of_le_of_ne hr.2 hrb
    have hnn : 0 ≤ b + 0 - r := by linarith
    have hpos : (0 : ℝ) < Real.toNNReal (b + 0 - r) := by
      rw [Real.coe_toNNReal _ hnn]
      linarith
    dsimp only [F]
    rw [flatHeatEvolution_apply_pos_kernel_sub hpos, Real.coe_toNNReal _ hnn]
    simp only [add_zero, smul_eq_mul, hgx_eq r (Ioc_subset_Icc_self hr)]
  have hpos_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∫ r in a..b, F ε r) =
      ∫ r in a..b, Ψ r (∫ y, torusHeatKernel (b + ε - r) (x - y) * g r y) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε₀ : (0 : ℝ) < ε := hε
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hab] at hr
    have hnn : 0 ≤ b + ε - r := by linarith [hr.2]
    have hpos : (0 : ℝ) < Real.toNNReal (b + ε - r) := by
      rw [Real.coe_toNNReal _ hnn]
      linarith [hr.2]
    dsimp only [F]
    rw [flatHeatEvolution_apply_pos_kernel_sub hpos, Real.coe_toNNReal _ hnn]
    simp only [smul_eq_mul, hgx_eq r hr]
  have hlim : Tendsto (fun ε : ℝ => ∫ r in a..b, F ε r) (𝓝[>] 0)
      (𝓝 (∫ r in a..b, F 0 r)) :=
    (hP.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [hzero] at hlim
  exact hlim.congr' hpos_eq

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The actual differentiated force `∇F·u + ∇G` is continuous on the closed slab. -/
private theorem continuous_covariantGradientForce_slab (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u G : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun r f y => covLapCurv S act (B r) f y + G r y) (Icc a b) u)
    (hG : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => G p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    Continuous (fun q : Icc a b × Torus2 =>
      curvatureGradientForcing S act (B q.1) q.2 (u q.1 q.2) +
        covariantGradientOneForm act (B q.1) (G q.1) q.2) := by
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨ha.trans_le hp.1.1, hp.1.2.trans hb⟩, hp.2⟩)
  have hB₁ : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) :=
    hBs.of_le (by simp)
  -- curvature and its covariant derivative are continuous on the closed slab
  have hF (i l : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => curvature S (B p.1) (torusProj p.2) i l)
      (Icc a b ×ˢ univ) :=
    contDiffOn_curvature_torusLift S hab (m := (⊤ : ℕ∞)) (by simpa using hBs) i l
  have hDF (i l j : Fin 2) : Continuous (fun q : Icc a b × Torus2 =>
      covD S.bracket (B q.1) j (fun z => curvature S (B q.1) z i l) q.2) :=
    continuous_torusLift_slab
      (f := fun r x => covD S.bracket (B r) j (fun z => curvature S (B r) z i l) x)
      (contDiffOn_covD_torusLift S.bracket hab (m := (⊤ : ℕ∞))
        (u := fun r z => curvature S (B r) z i l) hBs (by simpa using hF i l) j).continuousOn
  have huC : Continuous (fun q : Icc a b × Torus2 => u q.1 q.2) :=
    continuous_torusLift_slab (f := u) hu.1.continuousOn
  have hForce : Continuous (fun q : Icc a b × Torus2 =>
      curvatureGradientForcing S act (B q.1) q.2 (u q.1 q.2)) := by
    have hl (i j l : Fin 2) : Continuous (fun q : Icc a b × Torus2 =>
        act (covD S.bracket (B q.1) j (fun z => curvature S (B q.1) z i l) q.2)
          (u q.1 q.2 l)) :=
      (act.toContinuousBilinearMap.continuous.comp (hDF i l j)).clm_apply
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) l).continuous.comp huC)
    change Continuous (fun q : Icc a b × Torus2 => WithLp.toLp 2 (fun i => WithLp.toLp 2
      (fun j => (2 : ℝ) • ∑ l : Fin 2,
        act (covD S.bracket (B q.1) j (fun z => curvature S (B q.1) z i l) q.2)
          (u q.1 q.2 l))))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => OneFormVal E)).comp (continuous_pi fun i =>
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => E)).comp (continuous_pi fun j =>
        (continuous_finsetSum Finset.univ fun l _ => hl i j l).const_smul (2 : ℝ)))
  have hGc (i j : Fin 2) : Continuous (fun q : Icc a b × Torus2 =>
      covD act (B q.1) j (fun z => G q.1 z i) q.2) := by
    have hGi : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => G p.1 (torusProj p.2) i)
        (Icc a b ×ˢ univ) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp_contDiffOn hG
    exact continuous_torusLift_slab
      (f := fun r x => covD act (B r) j (fun z => G r z i) x)
      (contDiffOn_covD_torusLift act hab (m := 0) (u := fun r z => G r z i)
        (hB₁.of_le (by simp)) (by simpa only [zero_add] using hGi) j).continuousOn
  have hGrad : Continuous (fun q : Icc a b × Torus2 =>
      covariantGradientOneForm act (B q.1) (G q.1) q.2) := by
    change Continuous (fun q : Icc a b × Torus2 => WithLp.toLp 2 (fun i => WithLp.toLp 2
      (fun j => covD act (B q.1) j (fun z => G q.1 z i) q.2)))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => OneFormVal E)).comp (continuous_pi fun i =>
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => E)).comp (continuous_pi fun j => hGc i j))
  exact hForce.add hGrad

/-- Order-one forced energy against the actual backward flat heat row at the
terminal point `(b, x)`, with the terminal lag removed: the pointwise terminal
gradient plus the weighted second-derivative dissipation are bounded by the
row-weighted gradient energy and the row-weighted actual force. -/
theorem sqrt_terminal_flatHeatRow_covariantGradientOneForm_forced_energy_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hAct : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u G : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun r f y => covLapCurv S act (B r) f y + G r y) (Icc a b) u)
    (hG : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => G p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (x : Torus2) :
    Real.sqrt ((b - a) * ‖covariantGradientOneForm act (B b) (u b) x‖ ^ 2 +
      2 * ∫ r in a..b, (r - a) * ∫ y, torusHeatKernel (b - r) (x - y) *
        ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
          ‖covD act (B r) j (fun z => covD act (B r) k (fun w => u r w i) z) y‖ ^ 2) ≤
      Real.exp (∫ r in a..b, ⨆ z : Torus2, ‖covariantGradientHeatReaction S act (B r) z‖) *
        (Real.sqrt (∫ r in a..b, ∫ y, torusHeatKernel (b - r) (x - y) *
            ‖covariantGradientOneForm act (B r) (u r) y‖ ^ 2) +
          ∫ r in a..b, Real.sqrt (r - a) * Real.sqrt (∫ y, torusHeatKernel (b - r) (x - y) *
            ‖curvatureGradientForcing S act (B r) y (u r y) +
              covariantGradientOneForm act (B r) (G r) y‖ ^ 2)) := by
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨ha.trans_le hp.1.1, hp.1.2.trans hb⟩, hp.2⟩)
  have hDu (i k : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      covD act (B p.1) k (fun w => u p.1 w i) (torusProj p.2)) (Icc a b ×ˢ univ) := by
    have hUi : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2) i)
        (Icc a b ×ˢ univ) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp_contDiffOn hu.1
    exact contDiffOn_covD_torusLift act hab (m := (⊤ : ℕ∞)) (u := fun r w => u r w i) hBs
      (by simpa using hUi) k
  have hg₁ : Continuous (fun q : Icc a b × Torus2 => ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
      ‖covD act (B q.1) j (fun z => covD act (B q.1) k (fun w => u q.1 w i) z) q.2‖ ^ 2) := by
    refine continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ
      fun j _ => continuous_finsetSum Finset.univ fun k _ => ?_
    exact (continuous_torusLift_slab
      (f := fun r y => covD act (B r) j (fun z => covD act (B r) k (fun w => u r w i) z) y)
      (contDiffOn_covD_torusLift act hab (m := (⊤ : ℕ∞))
        (u := fun r z => covD act (B r) k (fun w => u r w i) z) hBs
        (by simpa using hDu i k) j).continuousOn).norm.pow 2
  have hu' := isClassicalSolOn_covariantGradientOneForm_forced S act hAct ha hab hb hB hu hG
  have hg₂ : Continuous (fun q : Icc a b × Torus2 =>
      ‖covariantGradientOneForm act (B q.1) (u q.1) q.2‖ ^ 2) :=
    (continuous_torusLift_slab (f := fun r => covariantGradientOneForm act (B r) (u r))
      hu'.1.continuousOn).norm.pow 2
  have hg₃ : Continuous (fun q : Icc a b × Torus2 =>
      ‖curvatureGradientForcing S act (B q.1) q.2 (u q.1 q.2) +
        covariantGradientOneForm act (B q.1) (G q.1) q.2‖ ^ 2) :=
    (continuous_covariantGradientForce_slab S act ha hab hb hB hu hG).norm.pow 2
  -- terminal slice: the row at lag `ε` tends to evaluation at `x`
  let f₀ : C(Torus2, ℝ) := ⟨fun y => ‖covariantGradientOneForm act (B b) (u b) y‖ ^ 2,
    (continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice (f := fun r => covariantGradientOneForm act (B r) (u r))
        hu'.1 ⟨hab.le, le_rfl⟩).continuous).norm.pow 2⟩
  have hbε (ε : ℝ) : b + ε - b = ε := by ring
  have hT₀ : Tendsto (fun ε : ℝ => ∫ y, torusHeatKernel (b + ε - b) (x - y) *
      ‖covariantGradientOneForm act (B b) (u b) y‖ ^ 2) (𝓝[>] 0)
      (𝓝 (‖covariantGradientOneForm act (B b) (u b) x‖ ^ 2)) := by
    simp only [hbε]
    exact tendsto_integral_flatHeatRow_right f₀ x
  -- the three time integrals, via the lag-removal lemma
  have hT₁ : Tendsto (fun ε : ℝ => ∫ r in a..b, (r - a) * ∫ y,
      torusHeatKernel (b + ε - r) (x - y) * ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        ‖covD act (B r) j (fun z => covD act (B r) k (fun w => u r w i) z) y‖ ^ 2)
      (𝓝[>] 0) (𝓝 (∫ r in a..b, (r - a) * ∫ y, torusHeatKernel (b - r) (x - y) *
        ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
          ‖covD act (B r) j (fun z => covD act (B r) k (fun w => u r w i) z) y‖ ^ 2)) :=
    tendsto_intervalIntegral_flatHeatRow_lag hab.le x
      (g := fun r y => ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        ‖covD act (B r) j (fun z => covD act (B r) k (fun w => u r w i) z) y‖ ^ 2) hg₁
      (Ψ := fun r v => (r - a) * v) ((continuous_fst.sub continuous_const).mul continuous_snd)
  have hT₂ : Tendsto (fun ε : ℝ => ∫ r in a..b, ∫ y, torusHeatKernel (b + ε - r) (x - y) *
      ‖covariantGradientOneForm act (B r) (u r) y‖ ^ 2) (𝓝[>] 0)
      (𝓝 (∫ r in a..b, ∫ y, torusHeatKernel (b - r) (x - y) *
        ‖covariantGradientOneForm act (B r) (u r) y‖ ^ 2)) :=
    tendsto_intervalIntegral_flatHeatRow_lag hab.le x
      (g := fun r y => ‖covariantGradientOneForm act (B r) (u r) y‖ ^ 2) hg₂
      (Ψ := fun _ v => v) continuous_snd
  have hT₃ : Tendsto (fun ε : ℝ => ∫ r in a..b, Real.sqrt (r - a) *
      Real.sqrt (∫ y, torusHeatKernel (b + ε - r) (x - y) *
        ‖curvatureGradientForcing S act (B r) y (u r y) +
          covariantGradientOneForm act (B r) (G r) y‖ ^ 2)) (𝓝[>] 0)
      (𝓝 (∫ r in a..b, Real.sqrt (r - a) * Real.sqrt (∫ y, torusHeatKernel (b - r) (x - y) *
        ‖curvatureGradientForcing S act (B r) y (u r y) +
          covariantGradientOneForm act (B r) (G r) y‖ ^ 2))) :=
    tendsto_intervalIntegral_flatHeatRow_lag hab.le x
      (g := fun r y => ‖curvatureGradientForcing S act (B r) y (u r y) +
        covariantGradientOneForm act (B r) (G r) y‖ ^ 2) hg₃
      (Ψ := fun r v => Real.sqrt (r - a) * Real.sqrt v)
      ((Real.continuous_sqrt.comp (continuous_fst.sub continuous_const)).mul
        (Real.continuous_sqrt.comp continuous_snd))
  have hL := (Real.continuous_sqrt.tendsto _).comp
    ((hT₀.const_mul (b - a)).add (hT₁.const_mul 2))
  have hR := (((Real.continuous_sqrt.tendsto _).comp hT₂).add hT₃).const_mul
    (Real.exp (∫ r in a..b, ⨆ z : Torus2, ‖covariantGradientHeatReaction S act (B r) z‖))
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε₀ : (0 : ℝ) < ε := hε
  obtain ⟨hK, hKb, hKn⟩ := lateHeatRow_backwardWeight (a := a) (b := b) (τ := b + ε)
    (by linarith) x
  exact sqrt_integral_timeWeighted_covariantGradientOneForm_forced_energy_le S act hAct hskew
    ha hab hb hB hu hG (K := fun r y => torusHeatKernel (b + ε - r) (x - y)) hK hKb hKn
    ⟨hab.le, le_rfl⟩

namespace Proofs

open scoped ENNReal

private theorem heatDiff_initial_bound
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {t : ℝ} (ht : 0 ≤ t) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ∀ r ∈ Icc 0 t, ContDiff ℝ 1 (B r ∘ torusProj))
    {p : ℝ → Torus2 → OneFormVal E}
    (hp : IsClassicalSolOn (fun r f y => covLapOneForm act (B r) f y) (Icc 0 t) p) :
    ∃ M : ℝ, 0 ≤ M ∧ ENNReal.ofReal M = (⨆ y : Torus2, ENNReal.ofReal ‖p 0 y‖) ∧
      ∀ r ∈ Icc 0 t, ∀ y, ‖p r y‖ ≤ M := by
  have hp' : IsClassicalSolOn (fun r => covLap (oneFormAct act) (B r)) (Icc 0 t) p := by
    refine ⟨hp.1, fun r hr y => ?_⟩
    have hr' := interior_subset hr
    change HasDerivAt (fun s => p s y) (covLap (oneFormAct act) (B r) (p r) y) r
    rw [covLap_oneFormAct_eq_covLapOneForm act (hB r hr')
      ((contDiff_torusLift_slice hp.1 hr').of_le (by simp))]
    exact hp.2 r hr y
  obtain ⟨P, _, hP, hPs⟩ := kernel_bundle_classical ht hp'
  have hP0 := hP 0 ⟨le_rfl, ht⟩
  refine ⟨‖P 0‖, norm_nonneg _, ?_, fun r hr y => ?_⟩
  · rw [← hP0]
    simpa only [ofReal_norm] using (P 0).enorm_eq_iSup_enorm
  · have hsub : Icc 0 r ⊆ Icc 0 t := Icc_subset_Icc_right hr.2
    have hsub' : interior (Icc 0 r) ⊆ interior (Icc 0 t) := interior_mono hsub
    have hPr : IsClassicalSolOn (fun s => covLap (oneFormAct act) (B s))
        (Icc 0 r) (fun s z => P s z) :=
      ⟨hPs.1.mono (prod_mono hsub Subset.rfl), fun s hs => hPs.2 s (hsub' hs)⟩
    rw [← hP r hr]
    refine (norm_le_flatHeatEvolution_of_isClassicalSolOn_covLap (oneFormAct act)
      (oneFormAct_skew act hskew) hr.1 (fun s hs => hB s (hsub (Ioo_subset_Icc_self hs)))
      hPr y).trans ?_
    let f : C(Torus2, ℝ) := (⟨norm, continuous_norm⟩ : C(OneFormVal E, ℝ)).comp (P 0)
    have h := pointwise_flatHeat_mono (Real.toNNReal (r - 0)) (f := f)
      (g := ContinuousMap.const Torus2 ‖P 0‖) (fun z => (P 0).norm_coe_le_norm z) y
    rwa [flatHeatEvolution_const, ContinuousMap.const_apply] at h

private theorem heatDiff_sqrt_row_le {W : Type*} [NormedAddCommGroup W] {G : Torus2 → W}
    {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hG : ∀ y, ‖G y‖ ≤ M) (x : Torus2) :
    Real.sqrt (∫ y, torusHeatKernel a (x - y) * ‖G y‖ ^ 2) ≤ M := by
  let K (y : Torus2) := torusHeatKernel a (x - y)
  have hK (y : Torus2) : 0 ≤ K y := (torusHeatKernel_pos ha _).le
  have hKc : Continuous K :=
    (continuous_torusHeatKernel ha).comp (continuous_const.sub continuous_id)
  have hKi : Integrable K := hKc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hmass : (∫ y, K y) = 1 := by
    exact (integral_sub_left_eq_self (torusHeatKernel a) volume x).trans
      (integral_torusHeatKernel ha)
  have hle : (∫ y, K y * ‖G y‖ ^ 2) ≤ M ^ 2 := by
    calc
      _ ≤ ∫ y, K y * M ^ 2 := integral_mono_of_nonneg
        (ae_of_all _ fun y => mul_nonneg (hK y) (sq_nonneg _)) (hKi.mul_const _)
        (ae_of_all _ fun y => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hG y) 2) (hK y))
      _ = _ := by rw [integral_mul_const, hmass, one_mul]
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hM)

private theorem heatDiff_terminal_energy (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {t : ℝ} (ht : 0 < t) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc 0 t ×ˢ univ))
    {u G : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun r f y => covLapCurv S act (B r) f y + G r y) (Icc 0 t) u)
    (hu0 : u 0 = 0) (hG : Continuous (fun q : Icc 0 t × Torus2 => G q.1 q.2))
    {m : ℝ → ℝ} (hm : ContinuousOn m (Icc 0 t))
    (hm0 : ∀ r ∈ Icc 0 t, 0 ≤ m r) (hGm : ∀ r ∈ Icc 0 t, ∀ y, ‖G r y‖ ≤ m r)
    (x : Torus2) :
    ‖u t x‖ ≤ Real.exp (∫ r in 0..t, ⨆ y : Torus2, ‖curvatureHeatPotential S act (B r) y‖) *
      (2 * ∫ r in 0..t, m r) := by
  let f : C(Torus2, ℝ) := ⟨fun y => ‖u t y‖ ^ 2,
    (continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hu.1 ⟨ht.le, le_rfl⟩).continuous).norm.pow 2⟩
  have hlag (ε : ℝ) : t + ε - t = ε := by ring
  have hlim : Tendsto (fun ε : ℝ =>
      Real.sqrt (∫ y, torusHeatKernel (t + ε - t) (x - y) * ‖u t y‖ ^ 2))
      (𝓝[>] 0) (𝓝 ‖u t x‖) := by
    rw [← Real.sqrt_sq (norm_nonneg (u t x))]
    simpa only [hlag, Function.comp_def, ContinuousMap.coe_mk, f] using
      (Real.continuous_sqrt.tendsto (f x)).comp
      (tendsto_integral_flatHeatRow_right f x)
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  let K (r : ℝ) (y : Torus2) := torusHeatKernel (t + ε - r) (x - y)
  obtain ⟨hK, hKb, hKn⟩ := lateHeatRow_backwardWeight (a := 0) (b := t) (τ := t + ε)
    (lt_add_of_pos_right t hε') x
  have h := sqrt_weighted_covLapCurv_forced_sup_add_sqrt_dissipation_le S act hskew ht hB
    hG hu (K := K) hK hKb hKn ⟨ht.le, le_rfl⟩
  have hinit : Real.sqrt (∫ y, K 0 y * ‖u 0 y‖ ^ 2) = 0 := by simp [hu0]
  rw [hinit, zero_add] at h
  refine (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (h.trans ?_)
  have hi : (∫ r in 0..t, Real.sqrt (∫ y, K r y * ‖G r y‖ ^ 2)) ≤ ∫ r in 0..t, m r := by
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => Real.sqrt_nonneg _)
      (hm.intervalIntegrable_of_Icc ht.le).1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr =>
        heatDiff_sqrt_row_le (sub_pos.mpr (hr.2.trans_lt (lt_add_of_pos_right _ hε')))
          (hm0 r (Ioc_subset_Icc_self hr))
          (hGm r (Ioc_subset_Icc_self hr)) x)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi zero_le_two) (Real.exp_nonneg _)

private theorem heatDiff_twoFormNorm_smul (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) {c : ℝ} (hc : 0 ≤ c) :
    twoFormNorm (fun i j => c • curvature S A x i j) = c * ‖curvature S A x 0 1‖ := by
  simp only [twoFormNorm, Fin.sum_univ_two, curvature_self, curvature_swap S A x 0 1,
    norm_zero, norm_smul, norm_neg, Real.norm_of_nonneg hc, mul_zero]
  rw [show (1 / 2 : ℝ) *
      ((0 ^ 2 + (c * ‖curvature S A x 0 1‖) ^ 2) + ((c * ‖curvature S A x 0 1‖) ^ 2 + 0 ^ 2)) =
      (c * ‖curvature S A x 0 1‖) ^ 2 by ring,
    Real.sqrt_sq (mul_nonneg hc (norm_nonneg _))]

private theorem heatDiff_weighted_curvature (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {t T e : ℝ} (ht : 0 < t) (htT : t ≤ T) (he : e ≤ 0) :
    ENNReal.ofReal (t ^ e) *
        ENNReal.ofReal (∫ r in 0..t, ⨆ y : Torus2, ‖curvature S (B r) y 0 1‖) ≤
      curvNorm S B (fun r y i j => r ^ e • curvature S (B r) y i j) 0 T 0 := by
  let F (r : ℝ) (y : Torus2) (i j : Fin 2) := r ^ e • curvature S (B r) y i j
  refine le_trans ?_ ((twoFormL1LinfNorm_mono (G := F) le_rfl htT).trans
    (twoFormL1LinfNorm_le_curvNorm S B F 0 T 0))
  refine (mul_le_mul_of_nonneg_left (ofReal_intervalIntegral_le_lintegral ht.le
    (fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _)) zero_le).trans ?_
  rw [← restrict_Ioc_eq_restrict_Icc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    twoFormL1LinfNorm_eq_Ioc]
  refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
  refine (mul_le_mul_of_nonneg_left (ofReal_iSup_le_iSup_ofReal _) zero_le).trans ?_
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun y => ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
    heatDiff_twoFormNorm_smul S (B r) y (Real.rpow_nonneg hr.1.le _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hr.1 hr.2 he) (norm_nonneg _))

/-- TeX L4684–4707. On a smooth closed slab the difference solves the curved
equation with zero initial value, forced by twice the curvature acting on the
scalar solution. Weight it by the backward flat heat row ending at the terminal
point, apply the zeroth-order forced curved energy with its Gronwall loss, bound
the scalar solution by its initial supremum, and convert at the terminal point.
Integrate the curvature term with its initial-time weight. -/
theorem exists_zeroOrder_heat_difference_weighted_internal
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) :
    ∃ C C₀ : ℝ, 0 < C ∧ 0 < C₀ ∧
      ∀ {T α : ℝ}, 0 < T → α ∈ Ico (0 : ℝ) 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
      ∀ {p q : ℝ → Torus2 → OneFormVal E},
      IsClassicalSolOn (fun r f y => covLapOneForm act (B r) f y) (Icc 0 T) p →
      IsClassicalSolOn (fun r f y => covLapCurv S act (B r) f y) (Icc 0 T) q →
      p 0 = q 0 → ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
        ENNReal.ofReal (t ^ (-(1 - α) / 2) * ‖q t x - p t x‖) ≤
          ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 T *
            curvNorm S B (fun r y i j => r ^ (-(1 - α) / 2) • curvature S (B r) y i j)
              0 T 0 * (⨆ y : Torus2, ENNReal.ofReal ‖p 0 y‖) := by
  let c := 2 * ‖act.toContinuousBilinearMap‖ + 1
  have hc : 0 < c := add_pos_of_nonneg_of_pos
    (mul_nonneg zero_le_two (ContinuousLinearMap.opNorm_nonneg _)) zero_lt_one
  refine ⟨2 * c, c, mul_pos zero_lt_two hc, hc, ?_⟩
  intro T α _ hα B hB p q hp hq hpq t ht x
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hsub' : interior (Icc 0 t) ⊆ interior (Icc 0 T) := interior_mono hsub
  have hBs := hB.1.mono (prod_mono hsub Subset.rfl)
  have hps := hp.1.mono (prod_mono hsub Subset.rfl)
  have hqs := hq.1.mono (prod_mono hsub Subset.rfl)
  have hB₁ := hBs.of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  have hBslice (r : ℝ) (hr : r ∈ Icc 0 t) : ContDiff ℝ 1 (B r ∘ torusProj) :=
    (contDiff_torusLift_slice hBs hr).of_le (by simp)
  obtain ⟨M, hM0, hM, hpM⟩ := heatDiff_initial_bound act hskew ht.1.le hBslice
    (show IsClassicalSolOn _ (Icc 0 t) p from ⟨hps, fun r hr => hp.2 r (hsub' hr)⟩)
  let G (r : ℝ) (y : Torus2) := curvatureHeatPotential S act (B r) y (p r y)
  let u (r : ℝ) (y : Torus2) := q r y - p r y
  have hu : IsClassicalSolOn (fun r f y => covLapCurv S act (B r) f y + G r y) (Icc 0 t) u := by
    refine ⟨hqs.sub hps, fun r hr y => ?_⟩
    have hr' := interior_subset hr
    change HasDerivAt (fun s => q s y - p s y)
      (covLapCurv S act (B r) (fun z => q r z - p r z) y + G r y) r
    rw [covLapCurv_sub_of_spatialContDiff S act (hBslice r hr')
        ((contDiff_torusLift_slice hqs hr').of_le (by simp))
        ((contDiff_torusLift_slice hps hr').of_le (by simp))]
    convert (hq.2 r (hsub' hr) y).sub (hp.2 r (hsub' hr) y) using 1
    simp only [covLapCurv, ← curvatureHeatPotential_apply, G]
    abel
  have hu0 : u 0 = 0 := by
    funext y
    simp [u, hpq]
  have hF (i j : Fin 2) : Continuous (fun z : Icc 0 t × Torus2 => curvature S (B z.1) z.2 i j) :=
    continuous_torusLift_slab (f := fun r y => curvature S (B r) y i j)
      (contDiffOn_curvature_torusLift S ht.1 (m := 0)
        (by simpa only [zero_add] using hB₁) i j).continuousOn
  have hG : Continuous (fun z : Icc 0 t × Torus2 => G z.1 z.2) := by
    change Continuous (fun z : Icc 0 t × Torus2 =>
      ((2 : ℝ) • curvatureHeatAction act (curvature S (B z.1) z.2)) (p z.1 z.2))
    exact (((curvatureHeatAction act).continuous.comp
      (continuous_pi fun i => continuous_pi (hF i))).const_smul (2 : ℝ)).clm_apply
      (continuous_torusLift_slab hps.continuousOn)
  let f (r : ℝ) := ⨆ y : Torus2, ‖curvature S (B r) y 0 1‖
  have hf : ContinuousOn f (Icc 0 t) := continuousOn_iSup_norm_of_torusSlab (hF 0 1)
  have hf0 (r : ℝ) : 0 ≤ f r := Real.iSup_nonneg fun _ => norm_nonneg _
  have hGm (r : ℝ) (hr : r ∈ Icc 0 t) (y : Torus2) : ‖G r y‖ ≤ (c * M) * f r := by
    have hFr : Continuous (fun z => curvature S (B r) z 0 1) :=
      (hF 0 1).comp (continuous_const (y := (⟨r, hr⟩ : Icc 0 t)) |>.prodMk continuous_id)
    have hFy : ‖curvature S (B r) y 0 1‖ ≤ f r :=
      le_ciSup (isCompact_range hFr.norm).bddAbove y
    have hP := (norm_curvatureHeatPotential_le_component S act (B r) y).trans
      (mul_le_mul (le_add_of_nonneg_right zero_le_one) hFy (norm_nonneg _) hc.le)
    exact ((curvatureHeatPotential S act (B r) y).le_opNorm (p r y)).trans
      ((mul_le_mul hP (hpM r hr y) (norm_nonneg _) (mul_nonneg hc.le (hf0 r))).trans_eq
        (by ring))
  have henergy := heatDiff_terminal_energy S act hskew ht.1 hB₁ hu hu0 hG
    (continuousOn_const.mul hf) (fun r _ => mul_nonneg (mul_nonneg hc.le hM0) (hf0 r)) hGm x
  let L := Real.exp (∫ r in 0..t, ⨆ y : Torus2, ‖curvatureHeatPotential S act (B r) y‖)
  have hL : ENNReal.ofReal L ≤ gronwallFactor c (fun r => curvature S (B r)) 0 T := by
    have h := ofReal_exp_curvatureHeatPotential_act_le_gronwallFactor S act B zero_le_one ht.1.le
    rw [one_mul, one_mul] at h
    exact h.trans ((gronwallFactor_mono_const (le_add_of_nonneg_right zero_le_one) _ _ _).trans
      (gronwallFactor_mono_interval hc.le _ le_rfl ht.2))
  let e := -(1 - α) / 2
  have he : e ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hα.2]) zero_le_two
  have hw := heatDiff_weighted_curvature S B ht.1 ht.2 he
  have hw0 : 0 ≤ t ^ e := Real.rpow_nonneg ht.1.le _
  have hi0 : 0 ≤ ∫ r in 0..t, f r := intervalIntegral.integral_nonneg ht.1.le (fun r _ => hf0 r)
  change ‖u t x‖ ≤ L * (2 * ∫ r in 0..t, (c * M) * f r) at henergy
  rw [intervalIntegral.integral_const_mul] at henergy
  change ENNReal.ofReal (t ^ e * ‖u t x‖) ≤ _
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left henergy hw0) |>.trans ?_
  rw [show t ^ e * (L * (2 * ((c * M) * ∫ r in 0..t, f r))) =
      (2 * c) * L * (t ^ e * ∫ r in 0..t, f r) * M by ring,
    ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hc.le)
      (Real.exp_nonneg _)) (mul_nonneg hw0 hi0)), ENNReal.ofReal_mul
      (mul_nonneg (mul_nonneg zero_le_two hc.le) (Real.exp_nonneg _)),
    ENNReal.ofReal_mul (mul_nonneg zero_le_two hc.le), ENNReal.ofReal_mul hw0, hM]
  exact mul_le_mul' (mul_le_mul' (mul_le_mul_of_nonneg_left hL zero_le) hw) le_rfl

end Proofs

end YangMillsGlobal

end
