module

public import YangMillsGlobal.Heat.CurvatureBackwardRegularity
public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantGradientEnergy

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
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
      show Continuous (fun q : Icc a b × Torus2 =>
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

end YangMillsGlobal

end
