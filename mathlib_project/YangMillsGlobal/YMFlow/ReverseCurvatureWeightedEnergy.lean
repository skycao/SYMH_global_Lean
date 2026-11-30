/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.YMFlow.Defs
public import YangMillsGlobal.Heat.CurvatureBackwardRegularity
public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantGradientEnergy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import YangMillsGlobal.Heat.Monotonicity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PositiveTimeEvolution

/-! # Terminal double-time-weighted gradient energy on a reversed Yang–Mills slab

Order-one ingredients for `lemma:time-reversal-higher-regularity`
(`Yang-Mills_Global.tex` L4802–4855) through the double-time-weighted estimate (4173)–(4179)
with `α = 1`. Internal: none of these is a source anchor.

* `hasDerivAt_reverse_covariantGradientOneForm_oneForm`: the differentiated reversed equation
  (L4828–4831, `k₀ = 0`) reassembled over the gradient carrier: diagonal connection, the curvature
  reaction `2F` on both indices, and the force `∇F·u + ∇^*F·u`.
* `hasDerivAt_terminalWeighted_integral_oneForm_norm_sq_forced`: the time derivative of
  `(r - a)(T₁ - r) ∫ K |u|²` for any forced one-form solution. The weight derivative is
  `(T₁ - r) - (r - a)`; the second term is the good term on the left of (4173)–(4175).
* `hasDerivAt_terminalWeighted_reverse_covariantGradientOneForm_energy`: the same for the
  actual reversed gradient.
* `inner_covariantGradientHeatReaction_add_reverse_forcing_le`: pointwise forcing bound
  keeping the zeroth-order (`F₀₁`) and first-order (`∇F₀₁`, `∇^*F`) curvature terms.
* The integrated energy identities give the endpoint term, positive Hessian dissipation,
  and signed forcing. The final inequality bounds the forcing by curvature and its first jet.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal

open Proofs

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### Slab regularity of the reversed connection and its forces -/

private theorem terminal_reverse_connection_contDiff (S : YMHSetting n 𝔤 V) {a b σ T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (ha : 0 < σ - b) (hb : σ - a ≤ T) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B (σ - p.1) (torusProj p.2))
      (Icc a b ×ˢ univ) := by
  have hQ : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => (σ - q.1, q.2)) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  exact hB.1.comp hQ.contDiffOn (fun q hq =>
    ⟨⟨ha.trans_le (sub_le_sub_left hq.1.2 σ), (sub_le_sub_left hq.1.1 σ).trans hb⟩, hq.2⟩)

private theorem terminal_continuous_reverse_forcing (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ} (hab : a < b) {A : ℝ → Torus2 → OneFormVal 𝔤}
    (hAs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => A p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    {u : ℝ → Torus2 → OneFormVal E}
    (huC : Continuous (fun q : Icc a b × Torus2 => u q.1 q.2)) :
    Continuous (fun q : Icc a b × Torus2 => covariantGradientHeatReaction S act (A q.1) q.2) ∧
    Continuous (fun q : Icc a b × Torus2 =>
      curvatureGradientForcing S act (A q.1) q.2 (u q.1 q.2) +
        reverseCurvatureDivergenceForce S act (A q.1) q.2 (u q.1 q.2)) := by
  have hF (i l : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => curvature S (A p.1) (torusProj p.2) i l)
      (Icc a b ×ˢ univ) :=
    contDiffOn_curvature_torusLift S hab (m := (⊤ : ℕ∞)) (by simpa using hAs) i l
  have hFc (i l : Fin 2) :
      Continuous (fun q : Icc a b × Torus2 => curvature S (A q.1) q.2 i l) :=
    continuous_torusLift_slab (f := fun r x => curvature S (A r) x i l) (hF i l).continuousOn
  have hDF (i l j : Fin 2) : Continuous (fun q : Icc a b × Torus2 =>
      covD S.bracket (A q.1) j (fun z => curvature S (A q.1) z i l) q.2) :=
    continuous_torusLift_slab
      (f := fun r x => covD S.bracket (A r) j (fun z => curvature S (A r) z i l) x)
      (contDiffOn_covD_torusLift S.bracket hab (m := (⊤ : ℕ∞))
        (u := fun r z => curvature S (A r) z i l) hAs (by simpa using hF i l) j).continuousOn
  have hR : Continuous (fun q : Icc a b × Torus2 =>
      covariantGradientHeatReaction S act (A q.1) q.2) := by
    refine continuous_clm_apply.mpr fun W => ?_
    have hC (i : Fin 2) (w : Fin 2 → E) : Continuous (fun q : Icc a b × Torus2 =>
        curvatureContraction act (fun l => curvature S (A q.1) q.2 i l) w) := by
      have hl (l : Fin 2) : Continuous (fun q : Icc a b × Torus2 =>
          act (curvature S (A q.1) q.2 i l) (w l)) :=
        (act.toContinuousBilinearMap.continuous.comp (hFc i l)).clm_apply continuous_const
      change Continuous (fun q : Icc a b × Torus2 =>
        (2 : ℝ) • ∑ l : Fin 2, act (curvature S (A q.1) q.2 i l) (w l))
      exact (continuous_finsetSum Finset.univ fun l _ => hl l).const_smul (2 : ℝ)
    change Continuous (fun q : Icc a b × Torus2 => WithLp.toLp 2 (fun i => WithLp.toLp 2
      (fun j =>
        curvatureContraction act (fun l => curvature S (A q.1) q.2 j l) (fun l => W i l) +
        curvatureContraction act (fun l => curvature S (A q.1) q.2 i l) (fun l => W l j))))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => OneFormVal E)).comp (continuous_pi fun i =>
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => E)).comp (continuous_pi fun j =>
        (hC j (fun l => W i l)).add (hC i (fun l => W l j))))
  have hForce : Continuous (fun q : Icc a b × Torus2 =>
      curvatureGradientForcing S act (A q.1) q.2 (u q.1 q.2)) := by
    have hl (i j l : Fin 2) : Continuous (fun q : Icc a b × Torus2 =>
        act (covD S.bracket (A q.1) j (fun z => curvature S (A q.1) z i l) q.2)
          (u q.1 q.2 l)) :=
      (act.toContinuousBilinearMap.continuous.comp (hDF i l j)).clm_apply
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) l).continuous.comp huC)
    change Continuous (fun q : Icc a b × Torus2 => WithLp.toLp 2 (fun i => WithLp.toLp 2
      (fun j => (2 : ℝ) • ∑ l : Fin 2,
        act (covD S.bracket (A q.1) j (fun z => curvature S (A q.1) z i l) q.2)
          (u q.1 q.2 l))))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => OneFormVal E)).comp (continuous_pi fun i =>
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => E)).comp (continuous_pi fun j =>
        (continuous_finsetSum Finset.univ fun l _ => hl i j l).const_smul (2 : ℝ)))
  have hDiv (j : Fin 2) : Continuous (fun q : Icc a b × Torus2 =>
      covDivCurvature S (A q.1) q.2 j) := by
    change Continuous (fun q : Icc a b × Torus2 =>
      -∑ k : Fin 2, covD S.bracket (A q.1) k (fun z => curvature S (A q.1) z k j) q.2)
    exact (continuous_finsetSum Finset.univ fun k _ => hDF k j k).neg
  have hRev : Continuous (fun q : Icc a b × Torus2 =>
      reverseCurvatureDivergenceForce S act (A q.1) q.2 (u q.1 q.2)) := by
    change Continuous (fun q : Icc a b × Torus2 => WithLp.toLp 2 (fun i =>
      (2 : ℝ) • WithLp.toLp 2 (fun j => act (covDivCurvature S (A q.1) q.2 j) (u q.1 q.2 i))))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => OneFormVal E)).comp (continuous_pi fun i =>
      ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => E)).comp (continuous_pi fun j =>
        (act.toContinuousBilinearMap.continuous.comp (hDiv j)).clm_apply
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).continuous.comp huC))).const_smul
        (2 : ℝ))
  exact ⟨hR, hForce.add hRev⟩

omit [FiniteDimensional ℝ E] in
private theorem terminal_hasDerivAt_twoIndex_of_components
    {f : ℝ → OneFormVal (OneFormVal E)} {f' : OneFormVal (OneFormVal E)} {r : ℝ}
    (hf : ∀ i j : Fin 2, HasDerivAt (fun t => f t i j) (f' i j) r) :
    HasDerivAt f f' r := by
  have hrow (i : Fin 2) : HasDerivAt (fun t => f t i) (f' i) r := by
    have h : HasDerivAt (fun t j => f t i j) (fun j => f' i j) r := hasDerivAt_pi.mpr (hf i)
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => E)).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt r h
  have h : HasDerivAt (fun t i => f t i) (fun i => f' i) r := hasDerivAt_pi.mpr hrow
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => OneFormVal E)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt r h

/-! ### The reversed differentiated equation over the gradient carrier -/

/-- L4828–4831 with `k₀ = 0`, in reversed time `B̃(r) = B(σ - r)`: the gradient of a
solution of `∂ᵣ u = Δ^F_{B̃} u` solves, as a one-form over `OneFormVal E`, the diagonal heat
equation with the curvature reaction on both indices and the force `∇F·u + ∇^*F·u`. -/
theorem hasDerivAt_reverse_covariantGradientOneForm_oneForm (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hAct : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {a b σ T : ℝ} (hab : a < b) (ha : 0 < σ - b) (hb : σ - a ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun r => covLapCurv S act (B (σ - r))) (Icc a b) u)
    {r : ℝ} (hr : r ∈ Ioo a b) (y : Torus2) :
    HasDerivAt (fun v => covariantGradientOneForm act (B (σ - v)) (u v) y)
      (covLapOneForm (oneFormDiagonalAction act) (B (σ - r))
          (covariantGradientOneForm act (B (σ - r)) (u r)) y +
        covariantGradientHeatReaction S act (B (σ - r)) y
          (covariantGradientOneForm act (B (σ - r)) (u r) y) +
        (curvatureGradientForcing S act (B (σ - r)) y (u r y) +
          reverseCurvatureDivergenceForce S act (B (σ - r)) y (u r y))) r := by
  have hrI : r ∈ Icc a b := Ioo_subset_Icc_self hr
  have hEv := reverse_covariantGradientOneForm_evolution S act hAct hab ha hb hB hu
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      covariantGradientOneForm act (B (σ - p.1)) (u p.1) (torusProj p.2))
      (Icc a b ×ˢ univ) := hEv.1
  have hd : ∀ i j : Fin 2, HasDerivAt
      (fun v => covariantGradientOneForm act (B (σ - v)) (u v) y i j)
      (covLapCurv S act (B (σ - r))
          (fun z => covariantGradientOneForm act (B (σ - r)) (u r) z i) y j +
        (2 : ℝ) • (∑ l : Fin 2, act (curvature S (B (σ - r)) y i l)
          (covariantGradientOneForm act (B (σ - r)) (u r) y l j)) +
        curvatureGradientForcing S act (B (σ - r)) y (u r y) i j +
        reverseCurvatureDivergenceForce S act (B (σ - r)) y (u r y) i j) r :=
    fun i j => hEv.2 r hr y i j
  have hAs := terminal_reverse_connection_contDiff S hB ha hb
  have hBt : ContDiff ℝ 1 (B (σ - r) ∘ torusProj) :=
    (contDiff_torusLift_slice (f := fun v => B (σ - v)) hAs hrI).of_le (by simp)
  have hD : ContDiff ℝ 2 (covariantGradientOneForm act (B (σ - r)) (u r) ∘ torusProj) :=
    (contDiff_torusLift_slice
      (f := fun v => covariantGradientOneForm act (B (σ - v)) (u v)) hg hrI).of_le (by simp)
  apply terminal_hasDerivAt_twoIndex_of_components
  intro i j
  refine (hd i j).congr_deriv ?_
  have hCurv : covLapCurv S act (B (σ - r))
      (fun z => covariantGradientOneForm act (B (σ - r)) (u r) z i) y j =
      covLap act (B (σ - r))
          (fun z => covariantGradientOneForm act (B (σ - r)) (u r) z i j) y +
        (2 : ℝ) • ∑ l : Fin 2, act (curvature S (B (σ - r)) y j l)
          (covariantGradientOneForm act (B (σ - r)) (u r) y i l) := rfl
  simp only [PiLp.add_apply]
  rw [hCurv, covLapOneForm_oneFormDiagonalAction_apply act hBt hD i j y,
    covariantGradientHeatReaction_apply]
  simp only [curvatureContraction]
  abel

/-- Slab form of `hasDerivAt_reverse_covariantGradientOneForm_oneForm`, shaped for the
forced one-form energy of `Heat/ForcedCurvatureEnergy.lean`. -/
theorem isClassicalSolOn_reverse_covariantGradientOneForm (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hAct : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {a b σ T : ℝ} (hab : a < b) (ha : 0 < σ - b) (hb : σ - a ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun r => covLapCurv S act (B (σ - r))) (Icc a b) u) :
    IsClassicalSolOn (fun r f y => covLapOneForm (oneFormDiagonalAction act) (B (σ - r)) f y +
        covariantGradientHeatReaction S act (B (σ - r)) y (f y) +
        (curvatureGradientForcing S act (B (σ - r)) y (u r y) +
          reverseCurvatureDivergenceForce S act (B (σ - r)) y (u r y)))
      (Icc a b) (fun r => covariantGradientOneForm act (B (σ - r)) (u r)) := by
  refine ⟨(reverse_covariantGradientOneForm_evolution S act hAct hab ha hb hB hu).1,
    fun r hr y => ?_⟩
  exact hasDerivAt_reverse_covariantGradientOneForm_oneForm S act hAct hab ha hb hB hu
    (by rwa [interior_Icc] at hr) y

/-! ### The terminal double time weight -/

/-- Derivative of the double-weighted energy `(r - a)(T₁ - r) ∫ K |u|²` for a forced
one-form solution of `∂ᵣ u = Δ_B u + R u + G` and a backward heat weight `K`. The weight
derivative `(T₁ - r) - (r - a)` gives the terms `α ‖t^{(α-1)/2}(T₁-t)^{α/2} K^{1/2} φ‖²`
(right side) and `α ‖t^{α/2}(T₁-t)^{(α-1)/2} K^{1/2} φ‖²` (left side) of (4173)–(4176) at
`α = 1`. No sign, size or order condition on `T₁` is needed. -/
theorem hasDerivAt_terminalWeighted_integral_oneForm_norm_sq_forced
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T₁ : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {u G : ℝ → Torus2 → OneFormVal E}
    {R : ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hR : Continuous (fun q : Icc a b × Torus2 => R q.1 q.2))
    (hG : Continuous (fun q : Icc a b × Torus2 => G q.1 q.2))
    (hu : IsClassicalSolOn
      (fun r f y => covLapOneForm act (B r) f y + R r y (f y) + G r y) (Icc a b) u)
    {K : ℝ → Torus2 → ℝ}
    (hK : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hKb : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun p => K p y) (-flatLap (K r) y) r)
    {r : ℝ} (hr : r ∈ Ioo a b) :
    HasDerivAt (fun p => (p - a) * (T₁ - p) * ∫ y, K p y * ‖u p y‖ ^ 2)
      (((T₁ - r) - (r - a)) * (∫ y, K r y * ‖u r y‖ ^ 2) +
        (r - a) * (T₁ - r) *
          (2 * (∫ y, K r y * inner ℝ (u r y) (R r y (u r y))) +
            2 * (∫ y, K r y * inner ℝ (u r y) (G r y)) -
            2 * ∫ y, K r y * ∑ i : Fin 2, ∑ j : Fin 2,
              ‖covD act (B r) j (fun z => u r z i) y‖ ^ 2)) r := by
  have hE := hasDerivAt_integral_weighted_oneForm_norm_sq_forced act hskew hab hB hR hG hu
    hK hKb hr
  have h1 : HasDerivAt (fun p : ℝ => p - a) 1 r := (hasDerivAt_id' r).sub_const a
  have h2 : HasDerivAt (fun p : ℝ => T₁ - p) (-1) r := (hasDerivAt_id' r).const_sub T₁
  have hw : HasDerivAt (fun p : ℝ => (p - a) * (T₁ - p)) ((T₁ - r) - (r - a)) r :=
    (h1.mul h2).congr_deriv (by ring)
  exact hw.mul hE

/-- Order-one terminal double-weighted energy derivative for the actual reversed
curvature-coupled equation (`k₀ = 0` in L4828–4834 fed into (4173)). The reaction carries
the zeroth-order curvature; the force carries `∇F` and `∇^*F`. -/
theorem hasDerivAt_terminalWeighted_reverse_covariantGradientOneForm_energy
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hAct : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b σ T T₁ : ℝ} (hab : a < b) (ha : 0 < σ - b) (hb : σ - a ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun r => covLapCurv S act (B (σ - r))) (Icc a b) u)
    {K : ℝ → Torus2 → ℝ}
    (hK : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hKb : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun p => K p y) (-flatLap (K r) y) r)
    {r : ℝ} (hr : r ∈ Ioo a b) :
    HasDerivAt (fun p => (p - a) * (T₁ - p) *
        ∫ y, K p y * ‖covariantGradientOneForm act (B (σ - p)) (u p) y‖ ^ 2)
      (((T₁ - r) - (r - a)) *
          (∫ y, K r y * ‖covariantGradientOneForm act (B (σ - r)) (u r) y‖ ^ 2) +
        (r - a) * (T₁ - r) *
          (2 * (∫ y, K r y * inner ℝ (covariantGradientOneForm act (B (σ - r)) (u r) y)
                (covariantGradientHeatReaction S act (B (σ - r)) y
                  (covariantGradientOneForm act (B (σ - r)) (u r) y))) +
            2 * (∫ y, K r y * inner ℝ (covariantGradientOneForm act (B (σ - r)) (u r) y)
                (curvatureGradientForcing S act (B (σ - r)) y (u r y) +
                  reverseCurvatureDivergenceForce S act (B (σ - r)) y (u r y))) -
            2 * ∫ y, K r y * ∑ i : Fin 2, ∑ j : Fin 2,
              ‖covD (oneFormDiagonalAction act) (B (σ - r)) j
                (fun z => covariantGradientOneForm act (B (σ - r)) (u r) z i) y‖ ^ 2)) r := by
  have hAs := terminal_reverse_connection_contDiff S hB ha hb
  have huC : Continuous (fun q : Icc a b × Torus2 => u q.1 q.2) :=
    continuous_torusLift_slab (f := u) hu.1.continuousOn
  obtain ⟨hRc, hGc⟩ :=
    terminal_continuous_reverse_forcing S act hab (A := fun r => B (σ - r)) hAs huC
  exact hasDerivAt_terminalWeighted_integral_oneForm_norm_sq_forced
    (oneFormDiagonalAction act) (oneFormDiagonalAction_inner_skew act hskew) hab
    (B := fun r => B (σ - r))
    (u := fun r => covariantGradientOneForm act (B (σ - r)) (u r))
    (R := fun r y => covariantGradientHeatReaction S act (B (σ - r)) y)
    (G := fun r y => curvatureGradientForcing S act (B (σ - r)) y (u r y) +
      reverseCurvatureDivergenceForce S act (B (σ - r)) y (u r y))
    (hAs.of_le (by simp)) hRc hGc
    (isClassicalSolOn_reverse_covariantGradientOneForm S act hAct hab ha hb hB hu) hK hKb hr

/-! ### Pointwise forcing bound -/

/-- The two forcing pairings in the reversed order-one energy, bounded by the zeroth-order
curvature `F₀₁` (quadratic in the gradient) and the first-order curvature `∇F₀₁`, `∇^*F`
(bilinear in the solution and its gradient). -/
theorem inner_covariantGradientHeatReaction_add_reverse_forcing_le (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤) (y : Torus2)
    (W : OneFormVal (OneFormVal E)) (v : OneFormVal E) :
    inner ℝ W (covariantGradientHeatReaction S act A y W) +
        inner ℝ W (curvatureGradientForcing S act A y v +
          reverseCurvatureDivergenceForce S act A y v) ≤
      16 * ‖act.toContinuousBilinearMap‖ * ‖curvature S A y 0 1‖ * ‖W‖ ^ 2 +
        2 * ‖act.toContinuousBilinearMap‖ *
          (‖covariantGradient S.bracket A (fun z => curvature S A z 0 1) y‖ +
            ‖covDivCurvature S A y‖) * ‖v‖ * ‖W‖ := by
  have hR : ‖covariantGradientHeatReaction S act A y W‖ ≤
      16 * ‖act.toContinuousBilinearMap‖ * ‖curvature S A y 0 1‖ * ‖W‖ :=
    ((covariantGradientHeatReaction S act A y).le_opNorm W).trans
      (mul_le_mul_of_nonneg_right (norm_covariantGradientHeatReaction_le S act A y)
        (norm_nonneg W))
  have hG : ‖curvatureGradientForcing S act A y v +
      reverseCurvatureDivergenceForce S act A y v‖ ≤
      2 * ‖act.toContinuousBilinearMap‖ *
        (‖covariantGradient S.bracket A (fun z => curvature S A z 0 1) y‖ +
          ‖covDivCurvature S A y‖) * ‖v‖ :=
    (norm_add_le _ _).trans ((add_le_add (norm_curvatureGradientForcing_le S act A y v)
      (norm_reverseCurvatureDivergenceForce_le S act A y v)).trans_eq (by ring))
  calc inner ℝ W (covariantGradientHeatReaction S act A y W) +
        inner ℝ W (curvatureGradientForcing S act A y v +
          reverseCurvatureDivergenceForce S act A y v)
      ≤ ‖W‖ * ‖covariantGradientHeatReaction S act A y W‖ +
          ‖W‖ * ‖curvatureGradientForcing S act A y v +
            reverseCurvatureDivergenceForce S act A y v‖ :=
        add_le_add (real_inner_le_norm _ _) (real_inner_le_norm _ _)
    _ ≤ ‖W‖ * (16 * ‖act.toContinuousBilinearMap‖ * ‖curvature S A y 0 1‖ * ‖W‖) +
          ‖W‖ * (2 * ‖act.toContinuousBilinearMap‖ *
            (‖covariantGradient S.bracket A (fun z => curvature S A z 0 1) y‖ +
              ‖covDivCurvature S A y‖) * ‖v‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hR (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hG (norm_nonneg _))
    _ = _ := by ring

/-! ## Integrated terminal double-weighted energy -/

private theorem terminal_continuousOn_rowIntegral {a b : ℝ} {f : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun q : Icc a b × Torus2 => f q.1 q.2)) :
    ContinuousOn (fun t => ∫ x, f t x) (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun t : Icc a b => ∫ x, f t x)
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ) (f := fun (t : Icc a b) x => f t x)
    hf isCompact_univ

private theorem terminal_integrable_slice {a b : ℝ} {f : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun q : Icc a b × Torus2 => f q.1 q.2)) {r : ℝ} (hr : r ∈ Icc a b) :
    Integrable (f r) volume :=
  (hf.comp (continuous_const (y := (⟨r, hr⟩ : Icc a b)) |>.prodMk continuous_id))
    |>.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem terminal_continuous_rowCovD (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) (j : Fin 2) :
    Continuous (fun q : Icc a b × Torus2 => covD act (B q.1) j (u q.1) q.2) := by
  have hBproj : Continuous (fun q : Icc a b × Torus2 => B q.1 q.2 j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp
      (continuous_torusLift_slab (f := B) hB.continuousOn)
  have hAct := act.toContinuousBilinearMap.continuous.comp hBproj
  have hPart := contDiffOn_torusPartial_lift (f := u) hab (m := 0)
    (by simpa only [zero_add] using hu) j
  exact (continuous_torusLift_slab (f := fun r => torusPartial j (u r)) hPart.continuousOn).add
    (hAct.clm_apply (continuous_torusLift_slab (f := u) hu.continuousOn))

/-- Continuity on the slab of the three curvature coefficients in
`inner_covariantGradientHeatReaction_add_reverse_forcing_le`. -/
private theorem terminal_continuous_curvature_coefficients (S : YMHSetting n 𝔤 V)
    {a b : ℝ} (hab : a < b) {A : ℝ → Torus2 → OneFormVal 𝔤}
    (hAs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => A p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    Continuous (fun q : Icc a b × Torus2 => ‖curvature S (A q.1) q.2 0 1‖) ∧
    Continuous (fun q : Icc a b × Torus2 =>
      ‖covariantGradient S.bracket (A q.1) (fun z => curvature S (A q.1) z 0 1) q.2‖) ∧
    Continuous (fun q : Icc a b × Torus2 => ‖covDivCurvature S (A q.1) q.2‖) := by
  have hF (i l : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => curvature S (A p.1) (torusProj p.2) i l)
      (Icc a b ×ˢ univ) :=
    contDiffOn_curvature_torusLift S hab (m := (⊤ : ℕ∞)) (by simpa using hAs) i l
  have hFc (i l : Fin 2) :
      Continuous (fun q : Icc a b × Torus2 => curvature S (A q.1) q.2 i l) :=
    continuous_torusLift_slab (f := fun r x => curvature S (A r) x i l) (hF i l).continuousOn
  have hDF (i l j : Fin 2) : Continuous (fun q : Icc a b × Torus2 =>
      covD S.bracket (A q.1) j (fun z => curvature S (A q.1) z i l) q.2) :=
    continuous_torusLift_slab
      (f := fun r x => covD S.bracket (A r) j (fun z => curvature S (A r) z i l) x)
      (contDiffOn_covD_torusLift S.bracket hab (m := (⊤ : ℕ∞))
        (u := fun r z => curvature S (A r) z i l) hAs (by simpa using hF i l) j).continuousOn
  have hGrad : Continuous (fun q : Icc a b × Torus2 =>
      covariantGradient S.bracket (A q.1) (fun z => curvature S (A q.1) z 0 1) q.2) := by
    change Continuous (fun q : Icc a b × Torus2 => WithLp.toLp 2
      (fun j => covD S.bracket (A q.1) j (fun z => curvature S (A q.1) z 0 1) q.2))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => 𝔤)).comp
      (continuous_pi fun j => hDF 0 1 j)
  have hDiv : Continuous (fun q : Icc a b × Torus2 => covDivCurvature S (A q.1) q.2) := by
    change Continuous (fun q : Icc a b × Torus2 => WithLp.toLp 2
      (fun i => -∑ k : Fin 2, covD S.bracket (A q.1) k (fun z => curvature S (A q.1) z k i) q.2))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => 𝔤)).comp (continuous_pi fun i =>
      (continuous_finsetSum Finset.univ fun k _ => hDF k i k).neg)
  exact ⟨(hFc 0 1).norm, hGrad.norm, hDiv.norm⟩

/-- Scalar FTC for the terminal double weight `w(r) = (r - a)(T₁ - r)`, which vanishes at `a`.
Both signs of `w' = (T₁ - r) - (r - a)` are kept: `∫ (r - a) En` stays on the left. -/
private theorem terminal_doubleWeight_energy_balance {a t T₁ : ℝ} (hat : a ≤ t)
    {En D J : ℝ → ℝ} (hE : ContinuousOn En (Icc a t)) (hD : ContinuousOn D (Icc a t))
    (hJ : ContinuousOn J (Icc a t))
    (hd : ∀ r ∈ Ioo a t, HasDerivAt (fun p => (p - a) * (T₁ - p) * En p)
      (((T₁ - r) - (r - a)) * En r + (r - a) * (T₁ - r) * (2 * J r - 2 * D r)) r) :
    (t - a) * (T₁ - t) * En t + (∫ r in a..t, (r - a) * En r) +
        2 * ∫ r in a..t, (r - a) * (T₁ - r) * D r =
      (∫ r in a..t, (T₁ - r) * En r) + 2 * ∫ r in a..t, (r - a) * (T₁ - r) * J r := by
  have hc₁ : Continuous (fun r : ℝ => r - a) := continuous_id.sub continuous_const
  have hc₂ : Continuous (fun r : ℝ => T₁ - r) := continuous_const.sub continuous_id
  have hw : ContinuousOn (fun r : ℝ => (r - a) * (T₁ - r)) (Icc a t) :=
    (hc₁.mul hc₂).continuousOn
  have h₁ : IntervalIntegrable (fun r => (T₁ - r) * En r) volume a t :=
    (hc₂.continuousOn.mul hE).intervalIntegrable_of_Icc hat
  have h₂ : IntervalIntegrable (fun r => (r - a) * En r) volume a t :=
    (hc₁.continuousOn.mul hE).intervalIntegrable_of_Icc hat
  have h₃ : IntervalIntegrable (fun r => (r - a) * (T₁ - r) * J r) volume a t :=
    (hw.mul hJ).intervalIntegrable_of_Icc hat
  have h₄ : IntervalIntegrable (fun r => (r - a) * (T₁ - r) * D r) volume a t :=
    (hw.mul hD).intervalIntegrable_of_Icc hat
  have h₃' : IntervalIntegrable (fun r => 2 * ((r - a) * (T₁ - r) * J r)) volume a t :=
    h₃.const_mul 2
  have h₄' : IntervalIntegrable (fun r => 2 * ((r - a) * (T₁ - r) * D r)) volume a t :=
    h₄.const_mul 2
  have h₁₂ : IntervalIntegrable (fun r => (T₁ - r) * En r - (r - a) * En r) volume a t :=
    h₁.sub h₂
  have h₃₄ : IntervalIntegrable
      (fun r => 2 * ((r - a) * (T₁ - r) * J r) - 2 * ((r - a) * (T₁ - r) * D r))
      volume a t :=
    h₃'.sub h₄'
  have hftc : (∫ r in a..t, ((T₁ - r) * En r - (r - a) * En r) +
        (2 * ((r - a) * (T₁ - r) * J r) - 2 * ((r - a) * (T₁ - r) * D r))) =
      (t - a) * (T₁ - t) * En t - (a - a) * (T₁ - a) * En a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat (hw.mul hE)
      (f' := fun r => ((T₁ - r) * En r - (r - a) * En r) +
        (2 * ((r - a) * (T₁ - r) * J r) - 2 * ((r - a) * (T₁ - r) * D r)))
      (fun r hr => (hd r hr).congr_deriv (by ring)) (h₁₂.add h₃₄)
  have e₁ := intervalIntegral.integral_add h₁₂ h₃₄
  have e₂ := intervalIntegral.integral_sub h₁ h₂
  have e₃ := intervalIntegral.integral_sub h₃' h₄'
  have e₄ : (∫ r in a..t, 2 * ((r - a) * (T₁ - r) * J r)) =
      2 * ∫ r in a..t, (r - a) * (T₁ - r) * J r := by
    rw [intervalIntegral.integral_const_mul]
  have e₅ : (∫ r in a..t, 2 * ((r - a) * (T₁ - r) * D r)) =
      2 * ∫ r in a..t, (r - a) * (T₁ - r) * D r := by
    rw [intervalIntegral.integral_const_mul]
  have ha : (a - a) * (T₁ - a) * En a = 0 := by ring
  linarith

/-- (4173)–(4179) at `α = 1`, integrated on `[a, t]`, for any forced one-form solution of
`∂ᵣ u = Δ_B u + R u + G` and backward heat weight `K`, with the weight `(r - a)(T₁ - r)`.
Internal helper (no sign condition on `T₁` or `K`); not a source result. -/
theorem integral_terminalWeighted_oneForm_norm_sq_forced_eq
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T₁ : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {u G : ℝ → Torus2 → OneFormVal E}
    {R : ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hR : Continuous (fun q : Icc a b × Torus2 => R q.1 q.2))
    (hG : Continuous (fun q : Icc a b × Torus2 => G q.1 q.2))
    (hu : IsClassicalSolOn
      (fun r f y => covLapOneForm act (B r) f y + R r y (f y) + G r y) (Icc a b) u)
    {K : ℝ → Torus2 → ℝ}
    (hK : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hKb : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun p => K p y) (-flatLap (K r) y) r)
    {t : ℝ} (ht : t ∈ Icc a b) :
    (t - a) * (T₁ - t) * (∫ y, K t y * ‖u t y‖ ^ 2) +
        (∫ r in a..t, (r - a) * ∫ y, K r y * ‖u r y‖ ^ 2) +
        2 * ∫ r in a..t, (r - a) * (T₁ - r) * ∫ y, K r y * ∑ i : Fin 2, ∑ j : Fin 2,
          ‖covD act (B r) j (fun z => u r z i) y‖ ^ 2 =
      (∫ r in a..t, (T₁ - r) * ∫ y, K r y * ‖u r y‖ ^ 2) +
        2 * ∫ r in a..t, (r - a) * (T₁ - r) *
          ((∫ y, K r y * inner ℝ (u r y) (R r y (u r y))) +
            ∫ y, K r y * inner ℝ (u r y) (G r y)) := by
  have hu₂ : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Icc a b ×ˢ univ) := hu.1.of_le (by simp)
  have huC : Continuous (fun q : Icc a b × Torus2 => u q.1 q.2) :=
    continuous_torusLift_slab (f := u) hu₂.continuousOn
  have hKc : Continuous (fun q : Icc a b × Torus2 => K q.1 q.2) :=
    continuous_torusLift_slab (f := K) hK.continuousOn
  have hU₁ (i : Fin 2) : ContDiffOn ℝ 1
      (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2) i) (Icc a b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp_contDiffOn
      (hu₂.of_le one_le_two)
  have hGd : Continuous (fun q : Icc a b × Torus2 => K q.1 q.2 *
      ∑ i : Fin 2, ∑ j : Fin 2, ‖covD act (B q.1) j (fun z => u q.1 z i) q.2‖ ^ 2) :=
    hKc.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (terminal_continuous_rowCovD act hab (u := fun r z => u r z i) hB (hU₁ i) j).norm.pow 2)
  have hE := terminal_continuousOn_rowIntegral
    (f := fun r y => K r y * ‖u r y‖ ^ 2) (hKc.mul (huC.norm.pow 2))
  have hD := terminal_continuousOn_rowIntegral
    (f := fun r y => K r y * ∑ i : Fin 2, ∑ j : Fin 2,
      ‖covD act (B r) j (fun z => u r z i) y‖ ^ 2) hGd
  have hJ := terminal_continuousOn_rowIntegral
    (f := fun r y => K r y * inner ℝ (u r y) (R r y (u r y)))
    (hKc.mul (huC.inner (hR.clm_apply huC)))
  have hL := terminal_continuousOn_rowIntegral
    (f := fun r y => K r y * inner ℝ (u r y) (G r y)) (hKc.mul (huC.inner hG))
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  exact terminal_doubleWeight_energy_balance ht.1 (hE.mono hsub) (hD.mono hsub)
    ((hJ.add hL).mono hsub) (fun r hr =>
      (hasDerivAt_terminalWeighted_integral_oneForm_norm_sq_forced act hskew hab hB hR hG hu
        hK hKb (T₁ := T₁) ⟨hr.1, hr.2.trans_le ht.2⟩).congr_deriv
        (by (try dsimp only); ring))

/-- Integrated order-one terminal double-weighted energy identity for the reversed gradient
`W = ∇_{B(σ-·)} u` (`k₀ = 0` in L4828–4834 fed into (4173)): weight `(r - a)(T₁ - r)`,
good weight-derivative term `∫ (r - a) E₁` and Hessian dissipation on the left; bad
weight-derivative term `∫ (T₁ - r) E₁`, curvature reaction and `∇F·u + ∇^*F·u` forcing on the
right. Internal; not a source result. -/
theorem integral_terminalWeighted_reverse_covariantGradientOneForm_energy_eq
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hAct : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b σ T T₁ : ℝ} (hab : a < b) (ha : 0 < σ - b) (hb : σ - a ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun r => covLapCurv S act (B (σ - r))) (Icc a b) u)
    {K : ℝ → Torus2 → ℝ}
    (hK : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hKb : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun p => K p y) (-flatLap (K r) y) r)
    {t : ℝ} (ht : t ∈ Icc a b) :
    (t - a) * (T₁ - t) *
        (∫ y, K t y * ‖covariantGradientOneForm act (B (σ - t)) (u t) y‖ ^ 2) +
        (∫ r in a..t, (r - a) *
          ∫ y, K r y * ‖covariantGradientOneForm act (B (σ - r)) (u r) y‖ ^ 2) +
        2 * ∫ r in a..t, (r - a) * (T₁ - r) * ∫ y, K r y * ∑ i : Fin 2, ∑ j : Fin 2,
          ‖covD (oneFormDiagonalAction act) (B (σ - r)) j
            (fun z => covariantGradientOneForm act (B (σ - r)) (u r) z i) y‖ ^ 2 =
      (∫ r in a..t, (T₁ - r) *
          ∫ y, K r y * ‖covariantGradientOneForm act (B (σ - r)) (u r) y‖ ^ 2) +
        2 * ∫ r in a..t, (r - a) * (T₁ - r) *
          ((∫ y, K r y * inner ℝ (covariantGradientOneForm act (B (σ - r)) (u r) y)
              (covariantGradientHeatReaction S act (B (σ - r)) y
                (covariantGradientOneForm act (B (σ - r)) (u r) y))) +
            ∫ y, K r y * inner ℝ (covariantGradientOneForm act (B (σ - r)) (u r) y)
              (curvatureGradientForcing S act (B (σ - r)) y (u r y) +
                reverseCurvatureDivergenceForce S act (B (σ - r)) y (u r y))) := by
  have hAs := terminal_reverse_connection_contDiff S hB ha hb
  have huC : Continuous (fun q : Icc a b × Torus2 => u q.1 q.2) :=
    continuous_torusLift_slab (f := u) hu.1.continuousOn
  obtain ⟨hRc, hGc⟩ :=
    terminal_continuous_reverse_forcing S act hab (A := fun r => B (σ - r)) hAs huC
  exact integral_terminalWeighted_oneForm_norm_sq_forced_eq
    (oneFormDiagonalAction act) (oneFormDiagonalAction_inner_skew act hskew) hab
    (B := fun r => B (σ - r))
    (u := fun r => covariantGradientOneForm act (B (σ - r)) (u r))
    (R := fun r y => covariantGradientHeatReaction S act (B (σ - r)) y)
    (G := fun r y => curvatureGradientForcing S act (B (σ - r)) y (u r y) +
      reverseCurvatureDivergenceForce S act (B (σ - r)) y (u r y))
    (hAs.of_le (by simp)) hRc hGc
    (isClassicalSolOn_reverse_covariantGradientOneForm S act hAct hab ha hb hB hu) hK hKb ht

/-- Integrated order-one terminal double-weighted energy inequality on the reversed slab: the
identity above with the pairings bounded pointwise by the zeroth-order curvature `|F₀₁|`
(quadratic in `W`) and the first-order curvature `|∇F₀₁| + |∇^*F|` (bilinear in `u`, `W`).
Needs `K ≥ 0` and `b ≤ T₁`. Internal; not a source result. -/
theorem integral_terminalWeighted_reverse_covariantGradientOneForm_energy_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hAct : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b σ T T₁ : ℝ} (hab : a < b) (ha : 0 < σ - b) (hb : σ - a ≤ T) (hbT : b ≤ T₁)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun r => covLapCurv S act (B (σ - r))) (Icc a b) u)
    {K : ℝ → Torus2 → ℝ}
    (hK : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hKb : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun p => K p y) (-flatLap (K r) y) r)
    (hKn : ∀ r ∈ Icc a b, ∀ y, 0 ≤ K r y)
    {t : ℝ} (ht : t ∈ Icc a b) :
    (t - a) * (T₁ - t) *
        (∫ y, K t y * ‖covariantGradientOneForm act (B (σ - t)) (u t) y‖ ^ 2) +
        (∫ r in a..t, (r - a) *
          ∫ y, K r y * ‖covariantGradientOneForm act (B (σ - r)) (u r) y‖ ^ 2) +
        2 * ∫ r in a..t, (r - a) * (T₁ - r) * ∫ y, K r y * ∑ i : Fin 2, ∑ j : Fin 2,
          ‖covD (oneFormDiagonalAction act) (B (σ - r)) j
            (fun z => covariantGradientOneForm act (B (σ - r)) (u r) z i) y‖ ^ 2 ≤
      (∫ r in a..t, (T₁ - r) *
          ∫ y, K r y * ‖covariantGradientOneForm act (B (σ - r)) (u r) y‖ ^ 2) +
        2 * ∫ r in a..t, (r - a) * (T₁ - r) * ∫ y, K r y *
          (16 * ‖act.toContinuousBilinearMap‖ * ‖curvature S (B (σ - r)) y 0 1‖ *
              ‖covariantGradientOneForm act (B (σ - r)) (u r) y‖ ^ 2 +
            2 * ‖act.toContinuousBilinearMap‖ *
              (‖covariantGradient S.bracket (B (σ - r))
                  (fun z => curvature S (B (σ - r)) z 0 1) y‖ +
                ‖covDivCurvature S (B (σ - r)) y‖) * ‖u r y‖ *
              ‖covariantGradientOneForm act (B (σ - r)) (u r) y‖) := by
  have hEq := integral_terminalWeighted_reverse_covariantGradientOneForm_energy_eq S act hAct
    hskew hab ha hb hB hu hK hKb (T₁ := T₁) ht
  have hAs := terminal_reverse_connection_contDiff S hB ha hb
  have huC : Continuous (fun q : Icc a b × Torus2 => u q.1 q.2) :=
    continuous_torusLift_slab (f := u) hu.1.continuousOn
  obtain ⟨hRc, hGc⟩ :=
    terminal_continuous_reverse_forcing S act hab (A := fun r => B (σ - r)) hAs huC
  obtain ⟨hC₁, hC₂, hC₃⟩ :=
    terminal_continuous_curvature_coefficients S hab (A := fun r => B (σ - r)) hAs
  have hWC : Continuous (fun q : Icc a b × Torus2 =>
      covariantGradientOneForm act (B (σ - q.1)) (u q.1) q.2) :=
    continuous_torusLift_slab (f := fun r => covariantGradientOneForm act (B (σ - r)) (u r))
      (isClassicalSolOn_reverse_covariantGradientOneForm S act hAct hab ha hb hB
        hu).1.continuousOn
  have hKc : Continuous (fun q : Icc a b × Torus2 => K q.1 q.2) :=
    continuous_torusLift_slab (f := K) hK.continuousOn
  have hJc : Continuous (fun q : Icc a b × Torus2 => K q.1 q.2 *
      inner ℝ (covariantGradientOneForm act (B (σ - q.1)) (u q.1) q.2)
        (covariantGradientHeatReaction S act (B (σ - q.1)) q.2
          (covariantGradientOneForm act (B (σ - q.1)) (u q.1) q.2))) :=
    hKc.mul (hWC.inner (hRc.clm_apply hWC))
  have hLc : Continuous (fun q : Icc a b × Torus2 => K q.1 q.2 *
      inner ℝ (covariantGradientOneForm act (B (σ - q.1)) (u q.1) q.2)
        (curvatureGradientForcing S act (B (σ - q.1)) q.2 (u q.1 q.2) +
          reverseCurvatureDivergenceForce S act (B (σ - q.1)) q.2 (u q.1 q.2))) :=
    hKc.mul (hWC.inner hGc)
  have hΦc : Continuous (fun q : Icc a b × Torus2 => K q.1 q.2 *
      (16 * ‖act.toContinuousBilinearMap‖ * ‖curvature S (B (σ - q.1)) q.2 0 1‖ *
          ‖covariantGradientOneForm act (B (σ - q.1)) (u q.1) q.2‖ ^ 2 +
        2 * ‖act.toContinuousBilinearMap‖ *
          (‖covariantGradient S.bracket (B (σ - q.1))
              (fun z => curvature S (B (σ - q.1)) z 0 1) q.2‖ +
            ‖covDivCurvature S (B (σ - q.1)) q.2‖) * ‖u q.1 q.2‖ *
          ‖covariantGradientOneForm act (B (σ - q.1)) (u q.1) q.2‖)) :=
    hKc.mul (((continuous_const.mul hC₁).mul (hWC.norm.pow 2)).add
      (((continuous_const.mul (hC₂.add hC₃)).mul huC.norm).mul hWC.norm))
  have hJ := terminal_continuousOn_rowIntegral
    (f := fun r y => K r y * inner ℝ (covariantGradientOneForm act (B (σ - r)) (u r) y)
      (covariantGradientHeatReaction S act (B (σ - r)) y
        (covariantGradientOneForm act (B (σ - r)) (u r) y))) hJc
  have hL := terminal_continuousOn_rowIntegral
    (f := fun r y => K r y * inner ℝ (covariantGradientOneForm act (B (σ - r)) (u r) y)
      (curvatureGradientForcing S act (B (σ - r)) y (u r y) +
        reverseCurvatureDivergenceForce S act (B (σ - r)) y (u r y))) hLc
  have hΦ := terminal_continuousOn_rowIntegral
    (f := fun r y => K r y *
      (16 * ‖act.toContinuousBilinearMap‖ * ‖curvature S (B (σ - r)) y 0 1‖ *
          ‖covariantGradientOneForm act (B (σ - r)) (u r) y‖ ^ 2 +
        2 * ‖act.toContinuousBilinearMap‖ *
          (‖covariantGradient S.bracket (B (σ - r))
              (fun z => curvature S (B (σ - r)) z 0 1) y‖ +
            ‖covDivCurvature S (B (σ - r)) y‖) * ‖u r y‖ *
          ‖covariantGradientOneForm act (B (σ - r)) (u r) y‖)) hΦc
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hw : Continuous (fun r : ℝ => (r - a) * (T₁ - r)) :=
    (continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id)
  have hmono : (∫ r in a..t, (r - a) * (T₁ - r) *
        ((∫ y, K r y * inner ℝ (covariantGradientOneForm act (B (σ - r)) (u r) y)
            (covariantGradientHeatReaction S act (B (σ - r)) y
              (covariantGradientOneForm act (B (σ - r)) (u r) y))) +
          ∫ y, K r y * inner ℝ (covariantGradientOneForm act (B (σ - r)) (u r) y)
            (curvatureGradientForcing S act (B (σ - r)) y (u r y) +
              reverseCurvatureDivergenceForce S act (B (σ - r)) y (u r y)))) ≤
      ∫ r in a..t, (r - a) * (T₁ - r) * ∫ y, K r y *
        (16 * ‖act.toContinuousBilinearMap‖ * ‖curvature S (B (σ - r)) y 0 1‖ *
            ‖covariantGradientOneForm act (B (σ - r)) (u r) y‖ ^ 2 +
          2 * ‖act.toContinuousBilinearMap‖ *
            (‖covariantGradient S.bracket (B (σ - r))
                (fun z => curvature S (B (σ - r)) z 0 1) y‖ +
              ‖covDivCurvature S (B (σ - r)) y‖) * ‖u r y‖ *
            ‖covariantGradientOneForm act (B (σ - r)) (u r) y‖) := by
    refine intervalIntegral.integral_mono_on ht.1
      ((hw.continuousOn.mul ((hJ.add hL).mono hsub)).intervalIntegrable_of_Icc ht.1)
      ((hw.continuousOn.mul (hΦ.mono hsub)).intervalIntegrable_of_Icc ht.1) fun r hr => ?_
    have hrI : r ∈ Icc a b := hsub hr
    have hwn : 0 ≤ (r - a) * (T₁ - r) :=
      mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr (hr.2.trans (ht.2.trans hbT)))
    refine mul_le_mul_of_nonneg_left ?_ hwn
    have hI₁ : Integrable (fun y => K r y *
        inner ℝ (covariantGradientOneForm act (B (σ - r)) (u r) y)
          (covariantGradientHeatReaction S act (B (σ - r)) y
            (covariantGradientOneForm act (B (σ - r)) (u r) y))) volume :=
      terminal_integrable_slice
        (f := fun r y => K r y * inner ℝ (covariantGradientOneForm act (B (σ - r)) (u r) y)
          (covariantGradientHeatReaction S act (B (σ - r)) y
            (covariantGradientOneForm act (B (σ - r)) (u r) y))) hJc hrI
    have hI₂ : Integrable (fun y => K r y *
        inner ℝ (covariantGradientOneForm act (B (σ - r)) (u r) y)
          (curvatureGradientForcing S act (B (σ - r)) y (u r y) +
            reverseCurvatureDivergenceForce S act (B (σ - r)) y (u r y))) volume :=
      terminal_integrable_slice
        (f := fun r y => K r y * inner ℝ (covariantGradientOneForm act (B (σ - r)) (u r) y)
          (curvatureGradientForcing S act (B (σ - r)) y (u r y) +
            reverseCurvatureDivergenceForce S act (B (σ - r)) y (u r y))) hLc hrI
    have hIΦ : Integrable (fun y => K r y *
        (16 * ‖act.toContinuousBilinearMap‖ * ‖curvature S (B (σ - r)) y 0 1‖ *
            ‖covariantGradientOneForm act (B (σ - r)) (u r) y‖ ^ 2 +
          2 * ‖act.toContinuousBilinearMap‖ *
            (‖covariantGradient S.bracket (B (σ - r))
                (fun z => curvature S (B (σ - r)) z 0 1) y‖ +
              ‖covDivCurvature S (B (σ - r)) y‖) * ‖u r y‖ *
            ‖covariantGradientOneForm act (B (σ - r)) (u r) y‖)) volume :=
      terminal_integrable_slice
        (f := fun r y => K r y *
          (16 * ‖act.toContinuousBilinearMap‖ * ‖curvature S (B (σ - r)) y 0 1‖ *
              ‖covariantGradientOneForm act (B (σ - r)) (u r) y‖ ^ 2 +
            2 * ‖act.toContinuousBilinearMap‖ *
              (‖covariantGradient S.bracket (B (σ - r))
                  (fun z => curvature S (B (σ - r)) z 0 1) y‖ +
                ‖covDivCurvature S (B (σ - r)) y‖) * ‖u r y‖ *
              ‖covariantGradientOneForm act (B (σ - r)) (u r) y‖)) hΦc hrI
    have hI₁₂ : Integrable (fun y =>
        K r y * inner ℝ (covariantGradientOneForm act (B (σ - r)) (u r) y)
          (covariantGradientHeatReaction S act (B (σ - r)) y
            (covariantGradientOneForm act (B (σ - r)) (u r) y)) +
        K r y * inner ℝ (covariantGradientOneForm act (B (σ - r)) (u r) y)
          (curvatureGradientForcing S act (B (σ - r)) y (u r y) +
            reverseCurvatureDivergenceForce S act (B (σ - r)) y (u r y))) volume :=
      hI₁.add hI₂
    exact (integral_add hI₁ hI₂).symm.trans_le (integral_mono hI₁₂ hIΦ fun y =>
      (mul_add _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left
        (inner_covariantGradientHeatReaction_add_reverse_forcing_le S act (B (σ - r)) y
          (covariantGradientOneForm act (B (σ - r)) (u r) y) (u r y)) (hKn r hrI y)))
  linarith

end YangMillsGlobal

namespace YangMillsGlobal.Proofs

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- TeX L4173–4182 and L4828–4854. Integrate the polynomial double-time weight against the
existing unweighted weighted-energy balance. -/
theorem doubleTimeWeighted_energy_identity
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {a b T₁ : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {u G : ℝ → Torus2 → E}
    {R : ℝ → Torus2 → E →L[ℝ] E}
    (hB : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hR : Continuous (fun p : Icc a b × Torus2 => R p.1 p.2))
    (hG : Continuous (fun p : Icc a b × Torus2 => G p.1 p.2))
    (hu : IsClassicalSolOn
      (fun r f y => covLap act (B r) f y + R r y (f y) + G r y) (Icc a b) u)
    {K : ℝ → Torus2 → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hKb : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun p => K p y) (-flatLap (K r) y) r)
    (j : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    let W := fun r => ((r - a) * (T₁ - r)) ^ j
    let En := fun r => ∫ y : Torus2, K r y * ‖u r y‖ ^ 2
    let Diss := fun r => ∫ y : Torus2, K r y * ∑ i : Fin 2, ‖covD act (B r) i (u r) y‖ ^ 2
    let Work := fun r => ∫ y : Torus2, K r y * inner ℝ (u r y) (R r y (u r y) + G r y)
    W t * En t + 2 * (∫ r in a..t, W r * Diss r) =
      W a * En a + (∫ r in a..t, deriv W r * En r) + 2 * (∫ r in a..t, W r * Work r) := by
  dsimp only
  let W (r : ℝ) := ((r - a) * (T₁ - r)) ^ j
  let F (r : ℝ) (y : Torus2) := R r y (u r y) + G r y
  let Kt (r : ℝ) (y : Torus2) := -flatLap (K r) y
  let ut (r : ℝ) (y : Torus2) := covLap act (B r) (u r) y + F r y
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hoo : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2
  let restrict : Icc a t × Torus2 → Icc a b × Torus2 :=
    fun q => (⟨q.1, hsub q.1.property⟩, q.2)
  have hrestrict : Continuous restrict :=
    (continuous_subtype_val.comp continuous_fst |>.subtype_mk
      (fun q => hsub q.1.property)).prodMk continuous_snd
  -- The spatial derivatives are continuous on the full slab, including its time faces.
  have hu₂ : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) := hu.1.of_le (by simp)
  have hD₁ (i : Fin 2) := contDiffOn_covD_torusLift act hab (u := u) hB
    (by simpa only [one_add_one_eq_two] using hu₂) i
  have hDc (i : Fin 2) : Continuous (fun q : Icc a b × Torus2 =>
      covD act (B q.1) i (u q.1) q.2) :=
    continuous_torusLift_slab (f := fun r => covD act (B r) i (u r)) (hD₁ i).continuousOn
  have hDDc (i : Fin 2) : Continuous (fun q : Icc a b × Torus2 =>
      covD act (B q.1) i (covD act (B q.1) i (u q.1)) q.2) :=
    continuous_torusLift_slab
      (f := fun r => covD act (B r) i (covD act (B r) i (u r)))
      (contDiffOn_covD_torusLift act hab (m := 0) (u := fun r => covD act (B r) i (u r))
        (hB.of_le (by simp)) (by simpa only [zero_add] using hD₁ i) i).continuousOn
  have hKpartial (i : Fin 2) : Continuous (fun q : Icc a b × Torus2 =>
      torusPartial i (torusPartial i (K q.1)) q.2) := by
    have hK₁ := contDiffOn_torusPartial_lift (f := K) hab (m := 1)
      (by simpa only [one_add_one_eq_two] using hK) i
    exact continuous_torusLift_slab
      (f := fun r => torusPartial i (torusPartial i (K r)))
      (contDiffOn_torusPartial_lift (f := fun r => torusPartial i (K r)) hab (m := 0)
        (by simpa only [zero_add] using hK₁) i).continuousOn
  have huc : Continuous (fun q : Icc a b × Torus2 => u q.1 q.2) :=
    continuous_torusLift_slab (f := u) hu₂.continuousOn
  have hKc : Continuous (fun q : Icc a b × Torus2 => K q.1 q.2) :=
    continuous_torusLift_slab (f := K) hK.continuousOn
  have hFc : Continuous (fun q : Icc a b × Torus2 => F q.1 q.2) :=
    (hR.clm_apply huc).add hG
  have hutc : Continuous (fun q : Icc a b × Torus2 => ut q.1 q.2) :=
    (continuous_finsetSum Finset.univ fun i _ => hDDc i).add hFc
  have hKtc : Continuous (fun q : Icc a b × Torus2 => Kt q.1 q.2) :=
    (continuous_finsetSum Finset.univ fun i _ => hKpartial i).neg
  have hKd (r : ℝ) (hr : r ∈ Ioo a t) (y : Torus2) :
      HasDerivAt (fun s => K s y) (Kt r y) r := hKb r (hoo hr) y
  have hud (r : ℝ) (hr : r ∈ Ioo a t) (y : Torus2) :
      HasDerivAt (fun s => u s y) (ut r y) r := by
    simpa only [ut, F, add_assoc] using hu.2 r (by rw [interior_Icc]; exact hoo hr) y
  have hW : ContDiff ℝ 1 W :=
    ((contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id)).pow j
  have hEn : ContinuousOn (fun r => ∫ y : Torus2, K r y * ‖u r y‖ ^ 2) (Icc a t) := by
    have hdensity : Continuous (fun q : Icc a t × Torus2 => K q.1 q.2 * ‖u q.1 q.2‖ ^ 2) :=
      (hKc.comp hrestrict).mul ((huc.comp hrestrict).norm.pow 2)
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : Icc a t => ∫ y : Torus2, K r y * ‖u r y‖ ^ 2)
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (s := univ)
      (f := fun (r : Icc a t) y => K r y * ‖u r y‖ ^ 2) hdensity isCompact_univ
  have hWEn : IntervalIntegrable (fun r => deriv W r * ∫ y : Torus2, K r y * ‖u r y‖ ^ 2)
      volume a t :=
    (hW.continuous_deriv_one.continuousOn.mul hEn).intervalIntegrable_of_Icc ht.1
  exact integral_timeWeighted_norm_sq_covHeat_identity act hskew ht.1
    (hKc.comp hrestrict) (hKtc.comp hrestrict) (huc.comp hrestrict) (hutc.comp hrestrict)
    (hFc.comp hrestrict) (fun i => (hDc i).comp hrestrict) hKd hud
    (fun _ hr => contDiff_torusLift_slice hB (Ioo_subset_Icc_self (hoo hr)))
    (fun _ hr => contDiff_torusLift_slice hu₂ (Ioo_subset_Icc_self (hoo hr)))
    (fun _ hr => contDiff_torusLift_slice hK (Ioo_subset_Icc_self (hoo hr)))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) hW.continuous.continuousOn
    (fun r _ => (hW.differentiable one_ne_zero r).hasDerivAt) hWEn

end YangMillsGlobal.Proofs

end
