/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.Gauge.ChartCovariance
public import YangMillsGlobal.YMFlow.RoughBackgroundMild
import YangMillsGlobal.YMFlow.Gauge.ChartForcing
import YangMillsGlobal.YMFlow.Gauge.RoughLocalLinear
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughCoefficientBounds
import YangMillsGlobal.YMFlow.RoughBackgroundRegularity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Zero-initial mild evolution in the exponential DeTurck gauge chart -/

public section

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable local instance chartMildJetSpace :
    NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1

private noncomputable def chartMildJetAt (z : torusC1Submodule E) (x : Torus2) :
    E × (Fin 2 → E) :=
  (z.1.1 x, fun j => z.1.2 x (Pi.single j 1))

private theorem continuous_chartMildJetAt :
    Continuous (fun zx : torusC1Submodule E × Torus2 => chartMildJetAt zx.1 zx.2) := by
  have hv : Continuous (fun zx : torusC1Submodule E × Torus2 => zx.1.1.1 zx.2) :=
    continuous_eval.comp ((continuous_fst.comp
      (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  have hd : Continuous (fun zx : torusC1Submodule E × Torus2 => zx.1.1.2 zx.2) :=
    continuous_eval.comp ((continuous_snd.comp
      (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  exact hv.prodMk (continuous_pi fun j => hd.clm_apply continuous_const)

private theorem norm_chartMildJetAt_le (z : torusC1Submodule E) (x : Torus2) :
    ‖chartMildJetAt z x‖ ≤ ‖z‖ := by
  apply max_le
  · exact (z.1.1.norm_coe_le_norm x).trans (le_max_left _ _)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    have h := (z.1.2 x).le_opNorm (Pi.single j (1 : ℝ))
    simp only [Pi.norm_single, norm_one, mul_one] at h
    exact h.trans ((z.1.2.norm_coe_le_norm x).trans (le_max_right _ _))

private theorem norm_chartMildJetAt_sub_le (z w : torusC1Submodule E) (x : Torus2) :
    ‖chartMildJetAt z x - chartMildJetAt w x‖ ≤ ‖z - w‖ := by
  change ‖chartMildJetAt (z - w) x‖ ≤ _
  exact norm_chartMildJetAt_le (z - w) x

private noncomputable def chartMildClip {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (r : ℝ) (z : Z) : Z := (r / max r ‖z‖) • z

private theorem continuous_chartMildClip {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {r : ℝ} (hr : 0 < r) : Continuous (chartMildClip (Z := Z) r) :=
  (continuous_const.div (continuous_const.max continuous_norm)
    (fun z => (hr.trans_le (le_max_left r ‖z‖)).ne')).smul continuous_id

private theorem chartMildClip_mem {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {r : ℝ} (hr : 0 < r) (z : Z) : chartMildClip r z ∈ Metric.closedBall 0 r := by
  rw [Metric.mem_closedBall, dist_zero_right, chartMildClip, norm_smul,
    Real.norm_of_nonneg (div_nonneg hr.le (hr.le.trans (le_max_left _ _)))]
  have hm := hr.trans_le (le_max_left r ‖z‖)
  rw [div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le

private theorem chartMildClip_eq {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {r : ℝ} (hr : 0 < r) {z : Z} (hz : ‖z‖ ≤ r) : chartMildClip r z = z := by
  rw [chartMildClip, max_eq_left hz, div_self hr.ne', one_smul]

private theorem exists_chartMildNormalizedMap {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] {T b r : ℝ}
    (hT : T ≤ 1) (hb : 0 ≤ b) (hr : 0 < r)
    (W : C(Icc (0 : ℝ) T, C(Torus2, A)))
    {Q : E × (Fin 2 → E) → E} {L : E × (Fin 2 → E) → A →L[ℝ] E}
    {Cq Cl : ℝ≥0} (hQ : LipschitzOnWith Cq Q (Metric.closedBall 0 r))
    (hL : LipschitzOnWith Cl L (Metric.closedBall 0 r)) :
    ∃ N : C(Icc (0 : ℝ) T × torusC1Submodule E, C(Torus2, E)),
      (∀ t z x, ‖z‖ ≤ r → N (t, z) x =
        (t : ℝ) ^ b • Q (chartMildJetAt z x) + L (chartMildJetAt z x) (W t x)) ∧
      ∀ t z w, ‖z‖ ≤ r → ‖w‖ ≤ r →
        ‖N (t, z) - N (t, w)‖ ≤ ((Cq : ℝ) + (Cl : ℝ) * ‖W‖) * ‖z - w‖ := by
  let I := Icc (0 : ℝ) T
  let Y := torusC1Submodule E
  let D := (I × Y) × Torus2
  let e (p : D) := chartMildClip r (chartMildJetAt p.1.2 p.2)
  let w (p : D) := W p.1.1 p.2
  let pow (p : D) := (p.1.1 : ℝ) ^ b
  have he : Continuous e := (continuous_chartMildClip hr).comp
    (continuous_chartMildJetAt.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hmem (p : D) : e p ∈ Metric.closedBall 0 r := chartMildClip_mem hr _
  have hw : Continuous w := continuous_eval.comp
    ((W.continuous.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)
  have hp : Continuous pow := (Real.continuous_rpow_const hb).comp
    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
  let F : C((I × Y) × Torus2, E) :=
    ⟨fun p => pow p • Q (e p) + L (e p) (w p),
      (hp.smul (hQ.continuousOn.comp_continuous he hmem)).add
        ((hL.continuousOn.comp_continuous he hmem).clm_apply hw)⟩
  let N := F.curry
  have hEval (t : I) (z : Y) (x : Torus2) (hz : ‖z‖ ≤ r) :
      N (t, z) x = (t : ℝ) ^ b • Q (chartMildJetAt z x) +
        L (chartMildJetAt z x) (W t x) := by
    change pow ((t, z), x) • Q (e ((t, z), x)) + L (e ((t, z), x)) (W t x) = _
    dsimp only [e, pow]
    rw [chartMildClip_eq hr ((norm_chartMildJetAt_le z x).trans hz)]
  refine ⟨N, hEval, fun t z v hz hv => ?_⟩
  have hC : 0 ≤ (Cq : ℝ) + (Cl : ℝ) * ‖W‖ := by positivity
  refine (ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg _))).2 fun x => ?_
  let Z := chartMildJetAt z x
  let V := chartMildJetAt v x
  have hcZ : Z ∈ Metric.closedBall 0 r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (norm_chartMildJetAt_le z x).trans hz
  have hcV : V ∈ Metric.closedBall 0 r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (norm_chartMildJetAt_le v x).trans hv
  have hq : ‖Q Z - Q V‖ ≤ (Cq : ℝ) * ‖Z - V‖ := by
    simpa only [dist_eq_norm] using hQ.dist_le_mul Z hcZ V hcV
  have hl : ‖L Z - L V‖ ≤ (Cl : ℝ) * ‖Z - V‖ := by
    simpa only [dist_eq_norm] using hL.dist_le_mul Z hcZ V hcV
  have hd : ‖Z - V‖ ≤ ‖z - v‖ := norm_chartMildJetAt_sub_le z v x
  have hp₀ := Real.rpow_nonneg t.property.1 b
  have hp₁ : (t : ℝ) ^ b ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow t.property.1 (t.property.2.trans hT) hb
  simp only [ContinuousMap.sub_apply, hEval t z x hz, hEval t v x hv]
  rw [show (t : ℝ) ^ b • Q Z + L Z (W t x) - ((t : ℝ) ^ b • Q V + L V (W t x)) =
    (t : ℝ) ^ b • (Q Z - Q V) + (L Z - L V) (W t x) by
      rw [smul_sub, sub_apply]
      abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hp₀]
  have hq' := (mul_le_of_le_one_left (norm_nonneg (Q Z - Q V)) hp₁).trans
    (hq.trans (mul_le_mul_of_nonneg_left hd Cq.coe_nonneg))
  have hw' := ((W t).norm_coe_le_norm x).trans (W.norm_coe_le_norm t)
  have hl' := ((L Z - L V).le_opNorm (W t x)).trans
    (mul_le_mul (hl.trans (mul_le_mul_of_nonneg_left hd Cl.coe_nonneg)) hw'
      (norm_nonneg _) (mul_nonneg Cl.coe_nonneg (norm_nonneg _)))
  refine (add_le_add hq' hl').trans_eq ?_
  rw [add_mul, mul_right_comm (Cl : ℝ) ‖z - v‖ ‖W‖]
  rfl

private theorem exists_chartMildFixedPoint {b T r L : ℝ}
    [CompleteSpace E] (hb : b < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hr : 0 < r) (hL : 0 ≤ L)
    (N : C(Icc (0 : ℝ) T × torusC1Submodule E, C(Torus2, E)))
    (hLip : ∀ t z w, ‖z‖ ≤ r → ‖w‖ ≤ r →
      ‖N (t, z) - N (t, w)‖ ≤ L * ‖z - w‖) :
    ∃ τ : Ioc (0 : ℝ) T,
      ∃ J : C(Icc (0 : ℝ) (τ : ℝ), torusC1Submodule E),
      ∃ f : C(Icc (0 : ℝ) (τ : ℝ), C(Torus2, E)),
        ‖J‖ ≤ r ∧ J ⟨0, le_rfl, τ.property.1.le⟩ = 0 ∧
        ∀ t : Icc (0 : ℝ) (τ : ℝ),
          J t = roughFlatJetDuhamel τ.property.1.le b f t ∧
          f t = N (⟨t, t.property.1, t.property.2.trans τ.property.2⟩, J t) := by
  let Y := torusC1Submodule E
  let X := C(Torus2, E)
  obtain ⟨C, hC, hKernel⟩ := exists_roughFlatJetDuhamelCLM_unweighted (E := E) b hb
  let M₀ : C(Icc (0 : ℝ) T, X) :=
    ⟨fun t => N (t, 0), N.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let A := ‖M₀‖ / r + L
  have hA : 0 ≤ A := add_nonneg (div_nonneg (norm_nonneg _) hr.le) hL
  have hAL : L ≤ A := le_add_of_nonneg_left (div_nonneg (norm_nonneg _) hr.le)
  let α := (1 / 2 : ℝ) - b
  have hα : 0 < α := sub_pos.mpr hb
  have hSmall : ∀ᶠ t : ℝ in 𝓝[>] 0, C * t ^ α * A < 1 / 2 := by
    have hCont : Continuous (fun s : ℝ => C * s ^ α * A) :=
      ((Real.continuous_rpow_const hα.le).const_mul C).mul_const A
    have hLim : Tendsto (fun s : ℝ => C * s ^ α * A) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.zero_rpow hα.ne', mul_zero, zero_mul] using
        (hCont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hLim.eventually_lt_const (by norm_num)
  obtain ⟨tEnd, htEnd, htSmall⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 T
    from Ioc_mem_nhdsGT hT).and hSmall).exists
  let τ : Ioc (0 : ℝ) T := ⟨tEnd, htEnd⟩
  let I := Icc (0 : ℝ) (τ : ℝ)
  let ρ : C(I, Icc (0 : ℝ) T) :=
    ⟨fun t => ⟨t, t.property.1, t.property.2.trans τ.property.2⟩,
      continuous_subtype_val.subtype_mk _⟩
  let M := M₀.comp ρ
  have hM : ‖M‖ ≤ ‖M₀‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => M₀.norm_coe_le_norm (ρ t)
  let N' : C(I × Y, X) := N.comp
    ⟨fun p => (ρ p.1, p.2), (ρ.continuous.comp continuous_fst).prodMk continuous_snd⟩
  let Mc : C(I × Y, X) := M.comp ⟨Prod.fst, continuous_fst⟩
  let Nc := N' - Mc
  have hNc₀ (t : I) : Nc (t, 0) = 0 := sub_self _
  have hNc (t : I) (z w : Y) (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) :
      ‖Nc (t, z) - Nc (t, w)‖ ≤ L * ‖z - w‖ := by
    change ‖N (ρ t, z) - M t - (N (ρ t, w) - M t)‖ ≤ _
    rw [sub_sub_sub_cancel_right]
    exact hLip (ρ t) z w hz hw
  obtain ⟨H, hH, hHEq⟩ := hKernel htEnd.1.le (htEnd.2.trans hT₁)
  have hHA : ‖H‖ * A ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hH hA).trans htSmall.le
  have hContraction : ‖H‖ * L < 1 :=
    ((mul_le_mul_of_nonneg_left hAL (norm_nonneg H)).trans hHA).trans_lt
      (show (1 / 2 : ℝ) < 1 by norm_num)
  have hRadius : ‖H M‖ + (‖H‖ * L) * r ≤ r := by
    have hScale : A * r = ‖M₀‖ + L * r := by
      rw [show A = ‖M₀‖ / r + L by rfl, add_mul, div_mul_cancel₀ _ hr.ne']
    calc
      _ ≤ ‖H‖ * ‖M₀‖ + (‖H‖ * L) * r :=
        add_le_add ((H.le_opNorm M).trans (mul_le_mul_of_nonneg_left hM (norm_nonneg H))) le_rfl
      _ = ‖H‖ * (‖M₀‖ + L * r) := by rw [mul_add, mul_assoc]
      _ = (‖H‖ * A) * r := by rw [← hScale, ← mul_assoc]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hHA hr.le).trans (by linarith only [hr])
  obtain ⟨J, ⟨hJ, hFix⟩, _⟩ := existsUnique_slabMildPath_of_lipschitz
    hr.le hL H (H M) Nc hNc₀ hNc hRadius hContraction
  let f := N'.comp ((ContinuousMap.id _).prodMk J)
  have hF : f = M + Nc.comp ((ContinuousMap.id _).prodMk J) := by
    ext t x
    change N (ρ t, J t) x = (M t + (N (ρ t, J t) - M t)) x
    rw [← add_sub_assoc, add_comm (M t), add_sub_cancel_right]
  have hJE (t : I) : J t = roughFlatJetDuhamel htEnd.1.le b f t := by
    rw [← hHEq, hF, map_add]
    exact congrArg (fun P : C(I, Y) => P t) hFix
  refine ⟨τ, J, f, hJ, ?_, fun t => ⟨hJE t, rfl⟩⟩
  rw [hJE]
  simp only [roughFlatJetDuhamel, intervalIntegral.integral_same]

namespace YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

omit [FiniteDimensional ℝ 𝔤] in
private theorem continuousOn_divFlat_chartBackground {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      B z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => divFlat (B z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := by
  intro z hz
  let a := z.1 / 2
  have ha : 0 < a := half_pos hz.1.1
  have haz : a < z.1 := half_lt_self hz.1.1
  have haT : a < T := haz.trans_le hz.1.2
  have hSub : Icc a T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    fun _ hp => ⟨⟨ha.trans_le hp.1.1, hp.1.2⟩, hp.2⟩
  have hOne (j : Fin 2) : ContinuousOn
      (fun w : ℝ × (Fin 2 → ℝ) => torusPartial j (fun y => B w.1 y j) (torusProj w.2))
        (Icc a T ×ˢ univ) := by
    let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
    apply (contDiffOn_torusPartial (f := fun s y => B s y j) haT (m := 0) ?_ j).continuousOn
    exact (p.contDiff.comp_contDiffOn (hB.mono hSub)).of_le (by simp)
  have hDiv : ContinuousOn
      (fun w : ℝ × (Fin 2 → ℝ) => divFlat (B w.1) (torusProj w.2)) (Icc a T ×ˢ univ) := by
    simpa only [divFlat, Fin.sum_univ_two, Pi.add_def] using (hOne 0).add (hOne 1)
  apply (hDiv z ⟨⟨haz.le, hz.1.2⟩, hz.2⟩).mono_of_mem_nhdsWithin
  have hNear : {w : ℝ × (Fin 2 → ℝ) | a < w.1} ∈ 𝓝 z :=
    continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds haz)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hNear] with w hw hw'
  exact ⟨⟨hw'.le, hw.1.2⟩, hw.2⟩

omit [FiniteDimensional ℝ 𝔤] in
private theorem exists_chartMildWeightedBackground {κ b T MB MD : ℝ}
    (hκ : 0 < κ) (hb : κ < b) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hMB : 0 ≤ MB)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      B z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hValue : ∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖B t x‖ ≤ MB)
    (hDiv : ∀ t ∈ Ioc 0 T, ∀ x, t ^ κ * ‖divFlat (B t) x‖ ≤ MD) :
    ∃ W : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤 × 𝔤)),
      (∀ t : Icc (0 : ℝ) T, 0 < (t : ℝ) → ∀ x,
        W t x = (t : ℝ) ^ b • (B t x, divFlat (B t) x)) ∧
      W ⟨0, le_rfl, hT.le⟩ = 0 := by
  let A := OneFormVal 𝔤 × 𝔤
  let P : C(Ioc (0 : ℝ) T × Torus2, A) := ⟨fun p => (B p.1 p.2, divFlat (B p.1) p.2),
    (continuous_torusLift_slab (f := B) hB.continuousOn).prodMk
      (continuous_torusLift_slab (f := fun s => divFlat (B s))
        (continuousOn_divFlat_chartBackground hB))⟩
  let U (s : ℝ) : C(Torus2, A) := if hs : s ∈ Ioc 0 T then P.curry ⟨s, hs⟩ else 0
  have hU : ContinuousOn U (Ioc 0 T) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply P.curry.continuous.congr
    intro s
    change P.curry s = U s
    simp only [U, dite_eq_left s.property]
  have hEq (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) :
      U s x = (B s x, divFlat (B s) x) := by
    simp only [U, dite_eq_left hs]
    rfl
  let M := max MB MD
  have hM : 0 ≤ M := hMB.trans (le_max_left _ _)
  have hNorm (s : ℝ) (hs : s ∈ Ioc 0 T) : s ^ κ * ‖U s‖ ≤ M := by
    have he : s ^ κ * ‖U s‖ = ‖s ^ κ • U s‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
    rw [he]
    apply (ContinuousMap.norm_le _ hM).2
    intro x
    rw [ContinuousMap.smul_apply, hEq s hs]
    apply max_le
    · change ‖s ^ κ • B s x‖ ≤ M
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _),
        show κ = κ / 2 + κ / 2 by ring, Real.rpow_add hs.1, mul_assoc]
      have hp : s ^ (κ / 2) ≤ 1 := by
        simpa only [Real.one_rpow] using
          Real.rpow_le_rpow hs.1.le (hs.2.trans hT₁) (half_pos hκ).le
      have h := hValue s hs x
      exact (mul_le_of_le_one_left
        (mul_nonneg (Real.rpow_nonneg hs.1.le _) (norm_nonneg _)) hp).trans
        (h.trans (le_max_left _ _))
    · change ‖s ^ κ • divFlat (B s) x‖ ≤ M
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
      exact (hDiv s hs x).trans (le_max_right _ _)
  obtain ⟨W, _, hW, hW₀⟩ := exists_weightedPath_zeroExtension hb hT.le hM U hU hNorm
  refine ⟨W, ?_, hW₀ _ rfl⟩
  intro t ht x
  rw [hW t ht, ContinuousMap.smul_apply, hEq t ⟨ht, t.property.2⟩]

/-- A Yang–Mills background in the rough uniqueness regime admits an
exponential-chart mild solution with zero initial value and first jet.
The forcing in the flat heat Duhamel integral is the actual chart forcing
at all strictly positive times. -/
theorem exists_gaugeExpChartMild
    {κ T : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hDF : ∃ C : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C) :
    ∃ b : ℝ, κ < b ∧ b < 1 / 2 ∧
      ∃ τ : Ioc (0 : ℝ) T,
        ∃ J : C(Icc (0 : ℝ) (τ : ℝ), torusC1Submodule 𝔤),
        ∃ f : C(Icc (0 : ℝ) (τ : ℝ), C(Torus2, 𝔤)),
          J ⟨0, le_rfl, τ.property.1.le⟩ = 0 ∧ f ⟨0, le_rfl, τ.property.1.le⟩ = 0 ∧
          (∀ t : Icc (0 : ℝ) (τ : ℝ), J t = roughFlatJetDuhamel τ.property.1.le b f t) ∧
          ∀ t : Ioc (0 : ℝ) (τ : ℝ),
            let q : Icc (0 : ℝ) (τ : ℝ) := ⟨t, t.property.1.le, t.property.2⟩
            (J q).1.1 = ∫ s in 0..(t : ℝ),
              flatHeatOperator (t - s) (roughHeatUnweight τ.property.1.le b f s) ∧
            ∀ x : Torus2,
              (S.gaugeExpRightLogDifferential ((J q).1.1 x)).IsInvertible ∧
              roughHeatUnweight τ.property.1.le b f t x =
                S.gaugeExpChartForcing (J q).1.1 (B t) x := by
  obtain ⟨b, hκb, hb⟩ := exists_between hκ₁
  have hb₀ := hκ.trans hκb
  obtain ⟨MB, hMB, hVal⟩ := exists_weighted_norm_ymFlow hκ hT hB hDF
  obtain ⟨MD, _, hDiv⟩ := exists_weighted_norm_divFlat_ymFlow hκ hT hB hDF
  obtain ⟨W, hW, hW₀⟩ := exists_chartMildWeightedBackground hκ hκb hT hT₁ hMB hB.1 hVal hDiv
  obtain ⟨r, hr, Q, L, Cq, Cl, hQ, hL, hCoeff⟩ := S.exists_gaugeChart_forcingCoefficients
  obtain ⟨N, hN, hLip⟩ := exists_chartMildNormalizedMap hT₁ hb₀.le hr W hQ hL
  obtain ⟨τ, J, f, hJ, hJ₀, hFix⟩ :=
    exists_chartMildFixedPoint hb hT hT₁ hr (by positivity) N hLip
  have hF₀ : f ⟨0, le_rfl, τ.property.1.le⟩ = 0 := by
    ext x
    let t₀ : Icc (0 : ℝ) (τ : ℝ) := ⟨0, le_rfl, τ.property.1.le⟩
    let q₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
    change f t₀ x = 0
    have h0 : ‖J t₀‖ ≤ r := (J.norm_coe_le_norm t₀).trans hJ
    rw [(hFix t₀).2]
    change N (q₀, J t₀) x = 0
    rw [hN q₀ (J t₀) x h0]
    change (0 : ℝ) ^ b • Q (chartMildJetAt (J t₀) x) +
      L (chartMildJetAt (J t₀) x) (W q₀ x) = 0
    rw [show W q₀ = 0 from hW₀, Real.zero_rpow hb₀.ne', zero_smul,
      ContinuousMap.zero_apply, map_zero, add_zero]
  refine ⟨b, hκb, hb, τ, J, f, hJ₀, hF₀, fun t => (hFix t).1, ?_⟩
  intro t
  let q : Icc (0 : ℝ) (τ : ℝ) := ⟨t, t.property.1.le, t.property.2⟩
  let s : Icc (0 : ℝ) T := ⟨t, t.property.1.le, t.property.2.trans τ.property.2⟩
  change (J q).1.1 = (∫ w in 0..(t : ℝ),
    flatHeatOperator (t - w) (roughHeatUnweight τ.property.1.le b f w)) ∧ _
  refine ⟨?_, fun x => ?_⟩
  · rw [(hFix q).1]
    exact roughFlatJetDuhamel_value_eq_integral τ.property.1.le (τ.property.2.trans hT₁)
      (hb.trans (by norm_num)) f t.property
  let z := chartMildJetAt (J q) x
  let U := (J q).1.1
  let K := S.gaugeExpRightLogDifferential (U x)
  have hjNorm : ‖J q‖ ≤ r := (J.norm_coe_le_norm q).trans hJ
  have hz : z ∈ Metric.closedBall 0 r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (norm_chartMildJetAt_le (J q) x).trans hjNorm
  obtain ⟨hK, hKQ, hKL⟩ := hCoeff z hz
  have hjet (j : Fin 2) : z.2 j = torusPartial j U x :=
    (torusPartial_eq_torusC1Submodule_snd (J q) j x).symm
  have hInv (v : 𝔤) : K.inverse (K v) = v :=
    DFunLike.congr_fun hK.inverse_comp_self v
  have hSum : Q z + L z (B t x, divFlat (B t) x) = S.gaugeExpChartForcing U (B t) x := by
    calc
      _ = K.inverse (K (Q z)) + K.inverse (K (L z (B t x, divFlat (B t) x))) := by
        rw [hInv, hInv]
      _ = _ := by
        change K.inverse (S.gaugeExpRightLogDifferential z.1 (Q z)) +
          K.inverse (S.gaugeExpRightLogDifferential z.1 (L z (B t x, divFlat (B t) x))) = _
        rw [hKQ, hKL, map_neg]
        simp only [hjet, gaugeExpChartForcing, sub_eq_add_neg]
        rfl
  have hfVal : f q x = (t : ℝ) ^ b • S.gaugeExpChartForcing U (B t) x := by
    rw [(hFix q).2]
    change N (s, J q) x = _
    rw [hN s (J q) x hjNorm, hW s t.property.1 x, map_smul, ← smul_add]
    exact congrArg (fun y : 𝔤 => (t : ℝ) ^ b • y) hSum
  refine ⟨hK, ?_⟩
  rw [roughHeatUnweight, IccExtend_of_mem τ.property.1.le f q.property,
    ContinuousMap.smul_apply, hfVal, smul_smul, ← Real.rpow_add t.property.1,
    neg_add_cancel, Real.rpow_zero, one_smul]

end YMHSetting

end YangMillsGlobal
