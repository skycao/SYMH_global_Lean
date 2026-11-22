module

public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantGradientEnergy
public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantLateHessian
public import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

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

end YangMillsGlobal

end
