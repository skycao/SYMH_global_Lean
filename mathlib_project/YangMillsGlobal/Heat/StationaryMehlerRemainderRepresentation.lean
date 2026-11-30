/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerDuhamelPairing
public import YangMillsGlobal.Heat.StationaryMehlerLocalizedRemainderRegularity

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.Bochner.Set
import YangMillsGlobal.Heat.StationaryMehlerRemainderTrace
import YangMillsGlobal.Heat.StationaryMehlerTerminalTrace

/-! # Duhamel pairing for the actual localized time-zero Mehler remainder

The two boundary traces and the interior Green identity give the representation
under time integrability of the residual pairing (TeX L5946 and L5969–5975). -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal Duhamel representation of the actual cutoff remainder whenever
its residual pairing is interval integrable. -/
theorem inner_localizedMehlerTimeZeroRemainder_eq_intervalIntegral
    (S : YMHSetting n 𝔤 V) {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (y : Fin 2 → ℝ) (e : OneFormVal 𝔤)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    (hψ0 : ψ 0 = 1) (hχ : ContDiff ℝ 2 χ)
    (hχs : tsupport χ ⊆ Metric.closedBall 0 (1 / 10)) (hχ0 : χ 0 = 1)
    {b : ℝ} (hb : b ∈ Ioo 0 T) (x : Fin 2 → ℝ) (w : OneFormVal 𝔤) :
    let u := localizedMehlerTimeZeroRemainder S hB q y e ψ χ
    let X := curvature S (B 0) (torusProj y) 0 1
    let v (s : ℝ) (z : Fin 2 → ℝ) :=
      (stationaryMehlerFTheta (S.bracket X) (S.inner_bracket_left X) s z b x).adjoint w
    let g (s : ℝ) (z : Fin 2 → ℝ) :=
      deriv (fun r => u r z) s - stationaryPhasedOpV (S.bracket X) (u s) z
    IntervalIntegrable (fun s => ∫ z, inner ℝ (g s z) (v s z)) volume 0 b →
      inner ℝ (u b x) w = ∫ s in (0 : ℝ)..b, ∫ z, inner ℝ (g s z) (v s z) := by
  intro u X v g hint
  let K := Metric.closedBall (0 : Fin 2 → ℝ) (1 / 10)
  have hU : ContDiffOn ℝ 2 (Function.uncurry u) (Ioo 0 T ×ˢ univ) :=
    contDiffOn_localizedMehlerTimeZeroRemainder S hB hq y e hψ hρ hψρ hχ
  have hD : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => deriv (fun r => u r p.2) p.1)
      (Ioo 0 T ×ˢ univ) :=
    continuousOn_deriv_localizedMehlerTimeZeroRemainder S hB hq y e hψ hρ hψρ hχ
  have hSupport (s : ℝ) : tsupport (u s) ⊆ K :=
    (tsupport_localizedMehlerTimeZeroRemainder_subset S hB (q := q) y e
      (ψ := ψ) (χ := χ) s).trans hχs
  have hInterior : Ioo 0 b ⊆ Ioo 0 T := fun _ hs => ⟨hs.1, hs.2.trans hb.2⟩
  have hTerminal : Icc (b / 2) b ⊆ Ioo 0 T := fun _ hs =>
    ⟨(half_pos hb.1).trans_le hs.1, hs.2.trans_lt hb.2⟩
  have hSlice (s : ℝ) (hs : s ∈ Ioo 0 b) : ContDiff ℝ 2 (u s) :=
    hU.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun z =>
      ⟨hInterior hs, mem_univ z⟩)
  have hSum (s : ℝ) (z : Fin 2 → ℝ) :
      stationaryPhasedOpV (S.bracket X) (u s) z + g s z = deriv (fun r => u r z) s := by
    dsimp only [g]
    abel
  have hPDE (s : ℝ) (hs : s ∈ Ioo 0 b) (z : Fin 2 → ℝ) :
      HasDerivAt (fun r => u r z) (stationaryPhasedOpV (S.bracket X) (u s) z + g s z) s := by
    have hLine : ContDiff ℝ 2 (fun r : ℝ => (r, z)) := contDiff_id.prodMk contDiff_const
    have hLineMaps : MapsTo (fun r : ℝ => (r, z)) (Ioo 0 T) (Ioo 0 T ×ˢ univ) :=
      fun _ hr => ⟨hr, mem_univ z⟩
    have hUz : ContDiffOn ℝ 2 (fun r => u r z) (Ioo 0 T) :=
      hU.comp hLine.contDiffOn hLineMaps
    rw [hSum]
    exact ((hUz.contDiffAt (isOpen_Ioo.mem_nhds (hInterior hs))).differentiableAt
      (by norm_num)).hasDerivAt
  have hLower : Tendsto (fun s => ∫ z, inner ℝ (u s z) (v s z)) (𝓝[>] 0) (𝓝 0) := by
    have hTrace := tendsto_integral_inner_phased_test_localizedMehlerRemainder_zero
      S (hb.1.trans hb.2) hB hq y e hψ.continuous hρ hψρ hψ0
      hχ.continuous hχs hχ0 hb.1 x w
    refine hTrace.congr' (Eventually.of_forall fun s => ?_)
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      simp only [u, v, X, localizedMehlerTimeZeroRemainder, adjoint_stationaryMehlerFTheta]
      exact real_inner_comm _ _
  have hUpper : Tendsto (fun s => ∫ z, inner ℝ (u s z) (v s z)) (𝓝[<] b)
      (𝓝 (inner ℝ (u b x) w)) :=
    tendsto_integral_inner_stationaryMehlerFTheta_adjoint (S.inner_bracket_left X)
      (half_lt_self hb.1) (isCompact_closedBall _ _)
      (hU.continuousOn.mono (prod_mono hTerminal Subset.rfl))
      (fun s _ => hSupport s) x w
  have hFTC := intervalIntegral_inner_adjoint_stationaryMehlerFTheta_eq_sub
    (S.inner_bracket_left X) hb.1 (le_rfl : b ≤ b) (isCompact_closedBall (0 : Fin 2 → ℝ) _)
    (K := K) (u := u) (g := g)
    (fun s _ z hz => image_eq_zero_of_notMem_tsupport (fun h => hz (hSupport s h))) hSlice
    (hU.continuousOn.mono (prod_mono hInterior Subset.rfl))
    (by simpa only [hSum] using hD.mono (prod_mono hInterior Subset.rfl))
    hPDE x w hint hLower hUpper
  simpa only [sub_zero] using hFTC.symm

section GenericRepresentation

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
  (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
  {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
  (hB : IsYMFlowOn S (Icc 0 T) B)
  {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
  (hq : IsCovHeatKernelCurv S act T B q) (y : Fin 2 → ℝ) (e : OneFormVal E)
  {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
  {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
  (hχ : ContDiff ℝ 2 χ) (hχs : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))

private theorem contDiffOn_planePartialV_uncurry_skewRemainder
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {u : ℝ → (Fin 2 → ℝ) → F} {m : ℕ∞ω}
    (hu : ContDiffOn ℝ (m + 1) (Function.uncurry u) (Ioo a b ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ m (fun p : ℝ × (Fin 2 → ℝ) => planePartialV j (u p.1) p.2)
      (Ioo a b ×ˢ univ) := by
  have ho : IsOpen (Ioo a b ×ˢ (univ : Set (Fin 2 → ℝ))) := isOpen_Ioo.prod isOpen_univ
  have hF := (hu.fderiv_of_isOpen ho le_rfl).clm_apply
    (contDiffOn_const (c := ((0 : ℝ), (Pi.single j 1 : Fin 2 → ℝ))))
  refine hF.congr ?_
  intro p hp
  have hd := (hu.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
  have hs := hd.hasFDerivAt.comp p.2
    ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
  change HasFDerivAt (u p.1) _ p.2 at hs
  rw [planePartialV_eq_fderiv hs.differentiableAt j, hs.fderiv]
  rfl

private theorem continuousOn_stationaryPhasedOpV_uncurry_skewRemainder
    (X : E →ₗ[ℝ] E) {a b : ℝ} {u : ℝ → (Fin 2 → ℝ) → OneFormVal E}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Ioo a b ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => stationaryPhasedOpV X (u p.1) p.2)
      (Ioo a b ×ˢ univ) := by
  have hP (j : Fin 2) : ContDiffOn ℝ 1
      (fun p : ℝ × (Fin 2 → ℝ) => planePartialV j (u p.1) p.2) (Ioo a b ×ˢ univ) :=
    contDiffOn_planePartialV_uncurry_skewRemainder (m := 1)
      (by simpa only [one_add_one_eq_two] using hu) j
  have hPP (j : Fin 2) : ContinuousOn
      (fun p : ℝ × (Fin 2 → ℝ) => planePartialV j (planePartialV j (u p.1)) p.2)
      (Ioo a b ×ˢ univ) := by
    have hFirst : ContDiffOn ℝ ((0 : ℕ∞ω) + 1)
        (Function.uncurry fun t z => planePartialV j (u t) z) (Ioo a b ×ˢ univ) := by
      rw [zero_add]
      change ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => planePartialV j (u p.1) p.2)
        (Ioo a b ×ˢ univ)
      exact hP j
    exact (contDiffOn_planePartialV_uncurry_skewRemainder hFirst j).continuousOn
  have hLap : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => planeLapV (u p.1) p.2)
      (Ioo a b ×ˢ univ) := by
    unfold planeLapV
    exact continuousOn_finsetSum _ fun j _ => hPP j
  have hAng : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => planeAngularV (u p.1) p.2)
      (Ioo a b ×ˢ univ) := by
    have hcoord (i : Fin 2) : Continuous (fun p : ℝ × (Fin 2 → ℝ) => p.2 i) :=
      (continuous_apply i).comp continuous_snd
    refine (((hcoord 1).neg.continuousOn.smul (hP 0).continuousOn).add
      ((hcoord 0).continuousOn.smul (hP 1).continuousOn)).congr ?_
    intro p hp
    have hs : ContDiff ℝ 2 (u p.1) :=
      hu.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun z => ⟨hp.1, mem_univ z⟩)
    exact planeAngularV_eq_partials ((hs.differentiable (by norm_num)) p.2)
  have hRot : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => rotBlock X (u p.1 p.2))
      (Ioo a b ×ˢ univ) := by
    simpa only [Function.comp_def, Function.uncurry, rotBlockLin_apply] using
      (rotBlockLin X).continuous_of_finiteDimensional.comp_continuousOn hu.continuousOn
  have hSquare : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      diagBlock (X ∘ₗ X) (u p.1 p.2)) (Ioo a b ×ˢ univ) := by
    simpa only [Function.comp_def, Function.uncurry, diagBlockCLM_apply] using
      (diagBlockCLM (X ∘ₗ X)).continuous.comp_continuousOn hu.continuousOn
  have hDiag : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      diagBlock X (planeAngularV (u p.1) p.2)) (Ioo a b ×ˢ univ) := by
    simpa only [Function.comp_def, diagBlockCLM_apply] using
      (diagBlockCLM X).continuous.comp_continuousOn hAng
  unfold stationaryPhasedOpV
  exact ((hLap.add ((continuous_const (y := (2 : ℝ))).continuousOn.smul hRot)).add
    (((continuous_planeSq.comp continuous_snd).div_const 4).continuousOn.smul hSquare)).add hDiag

private theorem tsupport_planePartialV_subset_skewRemainder
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin 2 → ℝ) → F} (hf : Differentiable ℝ f) (j : Fin 2) :
    tsupport (planePartialV j f) ⊆ tsupport f := by
  rw [show planePartialV j f = fun z => fderiv ℝ f z (Pi.single j 1) from
    funext fun z => planePartialV_eq_fderiv (hf z) j]
  exact tsupport_fderiv_apply_subset ℝ (Pi.single j 1)

private theorem stationaryPhasedOpV_eq_zero_of_notMem_tsupport_skewRemainder
    (X : E →ₗ[ℝ] E) {f : (Fin 2 → ℝ) → OneFormVal E} (hf : ContDiff ℝ 2 f)
    {z : Fin 2 → ℝ} (hz : z ∉ tsupport f) : stationaryPhasedOpV X f z = 0 := by
  have hD := hf.differentiable (by norm_num)
  have hP (j : Fin 2) : planePartialV j f z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz
      (tsupport_planePartialV_subset_skewRemainder hD j h))
  have hPP (j : Fin 2) : planePartialV j (planePartialV j f) z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz
      (tsupport_planePartialV_subset_skewRemainder hD j
        (tsupport_planePartialV_subset_skewRemainder
          ((contDiff_planePartialV hf j).differentiable (by simp)) j h)))
  simp only [stationaryPhasedOpV, planeLapV, hPP, Finset.sum_const_zero,
    planeAngularV_eq_partials (hD z), hP, image_eq_zero_of_notMem_tsupport hz, smul_zero,
    zero_add, ← rotBlockLin_apply, ← diagBlockCLM_apply, map_zero]

end GenericRepresentation

section GenericRemainderDuhamel

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
  (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
  {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
  (hB : IsYMFlowOn S (Icc 0 T) B)
  {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
  (hq : IsCovHeatKernelCurv S act T B q) (y : Fin 2 → ℝ) (e : OneFormVal E)
  {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
  {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
  (hχ : ContDiff ℝ 2 χ) (hχs : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))

include hq hψ hρ hψρ hχ in
/-- The localized skew-action residual is continuous at positive interior times
and vanishes outside the spatial cutoff support. -/
theorem continuousOn_and_eq_zero_localizedMehlerTimeZeroResidualSkew :
    let u := localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ
    let X₀ := curvature S (B 0) (torusProj y) 0 1
    let X := act X₀
    let g (s : ℝ) (z : Fin 2 → ℝ) :=
      deriv (fun r => u r z) s - stationaryPhasedOpV X (u s) z
    ContinuousOn (Function.uncurry g) (Ioo 0 T ×ˢ univ) ∧
      ∀ s ∈ Ioo 0 T, ∀ z ∉ tsupport χ, g s z = 0 := by
  intro u X₀ X g
  have hU : ContDiffOn ℝ 2 (Function.uncurry u) (Ioo 0 T ×ˢ univ) :=
    contDiffOn_localizedMehlerTimeZeroRemainderSkew S act hskew hB hq y e hψ hρ hψρ hχ
  have hD : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => deriv (fun r => u r p.2) p.1)
      (Ioo 0 T ×ˢ univ) :=
    continuousOn_deriv_localizedMehlerTimeZeroRemainderSkew S act hskew hB hq y e
      hψ hρ hψρ hχ
  have hOp : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      stationaryPhasedOpV X (u p.1) p.2) (Ioo 0 T ×ˢ univ) :=
    continuousOn_stationaryPhasedOpV_uncurry_skewRemainder X hU
  have hSupport (s : ℝ) : tsupport (u s) ⊆ tsupport χ :=
    tsupport_localizedMehlerTimeZeroRemainderSkew_subset S act hskew hB
      (q := q) y e ψ χ s
  refine ⟨hD.sub hOp, ?_⟩
  intro s hs z hz
  have hDzero : deriv (fun r => u r z) s = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun z' => deriv (fun r => u r z') s) (fun h => hz
      (tsupport_deriv_localizedMehlerTimeZeroRemainderSkew_subset S act hskew hB
        (q := q) y e (ψ := ψ) (χ := χ) s h))
  have hSlice : ContDiff ℝ 2 (u s) :=
    hU.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun z' => ⟨hs, mem_univ z'⟩)
  have hLzero := stationaryPhasedOpV_eq_zero_of_notMem_tsupport_skewRemainder X hSlice
    (fun hm => hz (hSupport s hm))
  simp only [g, hDzero, hLzero, sub_zero]

include hq hψ hρ hψρ hχ hχs in
/-- The actual residual pairing for a skew action is interval integrable on every positive
window separated from the backward column's terminal time. -/
theorem intervalIntegrable_actualLocalizedMehler_residual_pairing_skew
    {a c b : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hb : b ∈ Ioo 0 T)
    (x : Fin 2 → ℝ) (w : OneFormVal E) :
    let u := localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ
    let X₀ := curvature S (B 0) (torusProj y) 0 1
    let X := act X₀
    let hX := hskew X₀
    let v (s : ℝ) (z : Fin 2 → ℝ) := (stationaryMehlerFTheta X hX s z b x).adjoint w
    let g (s : ℝ) (z : Fin 2 → ℝ) :=
      deriv (fun r => u r z) s - stationaryPhasedOpV X (u s) z
    IntervalIntegrable (fun s => ∫ z, inner ℝ (g s z) (v s z)) volume a c := by
  intro u X₀ X hX v g
  let K : Set (Fin 2 → ℝ) := Metric.closedBall 0 (1 / 10)
  have hK : IsCompact K := isCompact_closedBall 0 (1 / 10)
  obtain ⟨hG, hGzero⟩ := continuousOn_and_eq_zero_localizedMehlerTimeZeroResidualSkew
    S act hskew hB hq y e hψ hρ hψρ hχ
  have hsub : Icc a c ⊆ Ioo 0 T := by
    intro s hs
    exact ⟨ha.trans_le hs.1, (hs.2.trans_lt hcb).trans hb.2⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hG.mono (prod_mono hsub (subset_univ _)))
  have hV : ContinuousOn (Function.uncurry v) (Iio b ×ˢ univ) :=
    (contDiffOn_adjoint_stationaryMehlerFTheta_column hX b x w).continuousOn
  have hPair : ContinuousOn
      (fun p : ℝ × (Fin 2 → ℝ) => inner ℝ (g p.1 p.2) (v p.1 p.2)) (Ioo a c ×ˢ univ) :=
    (hG.mono (prod_mono (fun s hs => hsub (Ioo_subset_Icc_self hs)) Subset.rfl)).inner
      (hV.mono (prod_mono (fun s hs => hs.2.trans hcb) Subset.rfl))
  have hIntegral : ContinuousOn (fun s => ∫ z, inner ℝ (g s z) (v s z)) (Ioo a c) :=
    continuousOn_integral_of_compact_support hK hPair (fun s z hs hz => by
      have hgz : g s z = 0 := by
        simpa only [g, u, X, X₀] using
          hGzero s (hsub (Ioo_subset_Icc_self hs)) z (fun hm => hz (hχs hm))
      rw [hgz, inner_zero_left])
  let M := max C 0 * (Real.exp (2 * ‖X.toContinuousLinearMap‖ * (b - a)) * ‖w‖)
  refine (intervalIntegrable_const (c := M)).mono_fun' ?_ ?_
  · rw [uIoc_of_le hac.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hIntegral.aestronglyMeasurable measurableSet_Ioo
  · rw [uIoc_of_le hac.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs' := hsub (Ioo_subset_Icc_self hs)
    have hGs : Continuous (g s) :=
      hG.comp_continuous (continuous_const.prodMk continuous_id) (fun z => ⟨hs', mem_univ z⟩)
    have hGcs : HasCompactSupport (g s) := HasCompactSupport.intro hK fun z hz =>
      hGzero s hs' z (fun hm => hz (hχs hm))
    have hGnorm (z : Fin 2 → ℝ) : ‖g s z‖ ≤ max C 0 := by
      by_cases hz : z ∈ K
      · exact (hC (s, z) ⟨Ioo_subset_Icc_self hs, hz⟩).trans (le_max_left _ _)
      · have hgz : g s z = 0 := by
          simpa only [g, u, X, X₀] using hGzero s hs' z (fun hm => hz (hχs hm))
        rw [hgz, norm_zero]
        exact le_max_right _ _
    have hsb : s < b := hs.2.trans hcb
    have hBound := norm_integral_inner_stationaryMehlerFTheta_adjoint_le hX hsb x w
      hGs hGcs hGnorm
    refine hBound.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg w))
      (le_max_right _ _))
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1.le b)
      (mul_nonneg zero_le_two (norm_nonneg _))

include hq hψ hρ hψρ hχ hχs in
/-- The actual skew-action remainder satisfies the forced Duhamel pairing identity on every
strictly positive compact time window before the terminal time. -/
theorem intervalIntegral_actualLocalizedMehlerRemainderSkew_pairing_eq_sub
    {a c b : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hb : b ∈ Ioo 0 T)
    (x : Fin 2 → ℝ) (w : OneFormVal E) :
    ∫ s in a..c, ∫ z, inner ℝ
      (deriv (fun r => localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ r z) s -
        stationaryPhasedOpV (act (curvature S (B 0) (torusProj y) 0 1))
          (localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ s) z)
      ((stationaryMehlerFTheta (act (curvature S (B 0) (torusProj y) 0 1))
        (hskew (curvature S (B 0) (torusProj y) 0 1)) s z b x).adjoint w) =
      (∫ z, inner ℝ
        (localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ c z)
        ((stationaryMehlerFTheta (act (curvature S (B 0) (torusProj y) 0 1))
          (hskew (curvature S (B 0) (torusProj y) 0 1)) c z b x).adjoint w)) -
      (∫ z, inner ℝ
        (localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ a z)
        ((stationaryMehlerFTheta (act (curvature S (B 0) (torusProj y) 0 1))
          (hskew (curvature S (B 0) (torusProj y) 0 1)) a z b x).adjoint w)) := by
  let u (s : ℝ) (z : Fin 2 → ℝ) :=
    localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ s z
  let X₀ := curvature S (B 0) (torusProj y) 0 1
  let X := act X₀
  let hX := hskew X₀
  let v (s : ℝ) (z : Fin 2 → ℝ) := (stationaryMehlerFTheta X hX s z b x).adjoint w
  let g (s : ℝ) (z : Fin 2 → ℝ) :=
    deriv (fun r => u r z) s - stationaryPhasedOpV X (u s) z
  let F (s : ℝ) := ∫ z, inner ℝ (u s z) (v s z)
  let α := a / 2
  let β := (c + b) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  have hαa : α < a := by dsimp [α]; linarith
  have hcβ : c < β := by dsimp [β]; linarith
  have hβb : β < b := by dsimp [β]; linarith
  have hwindow : Ioo α β ⊆ Ioo 0 T := by
    intro s hs
    exact ⟨hα.trans hs.1, hs.2.trans (hβb.trans hb.2)⟩
  have hwindowClosed : Icc α β ⊆ Ioo 0 T := by
    intro s hs
    exact ⟨hα.trans_le hs.1, hs.2.trans_lt (hβb.trans hb.2)⟩
  have haWindow : a ∈ Ioo α β := ⟨hαa, hac.trans hcβ⟩
  have hcWindow : c ∈ Ioo α β := ⟨hαa.trans hac, hcβ⟩
  have hU : ContDiffOn ℝ 2 (Function.uncurry u) (Ioo 0 T ×ˢ univ) := by
    change ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) =>
      localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ p.1 p.2)
      (Ioo 0 T ×ˢ univ)
    exact contDiffOn_localizedMehlerTimeZeroRemainderSkew S act hskew hB hq y e hψ hρ hψρ hχ
  have hD : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => deriv (fun r => u r p.2) p.1)
      (Ioo 0 T ×ˢ univ) :=
    continuousOn_deriv_localizedMehlerTimeZeroRemainderSkew S act hskew hB hq y e
      hψ hρ hψρ hχ
  have hSupport (s : ℝ) : tsupport (u s) ⊆ Metric.closedBall 0 (1 / 10) :=
    (tsupport_localizedMehlerTimeZeroRemainderSkew_subset S act hskew hB
      (q := q) y e ψ χ s).trans hχs
  have hSu : ∀ s ∈ Ioo α β, ∀ z ∉ Metric.closedBall (0 : Fin 2 → ℝ) (1 / 10), u s z = 0 :=
    fun s hs z hz => image_eq_zero_of_notMem_tsupport (fun hm => hz (hSupport s hm))
  have hU₂ (s : ℝ) (hs : s ∈ Ioo α β) : ContDiff ℝ 2 (u s) := by
    have hline : ContDiff ℝ 2 (fun z : Fin 2 → ℝ => (s, z)) :=
      contDiff_const.prodMk contDiff_id
    exact hU.comp_contDiff hline (fun z => ⟨hwindow hs, mem_univ z⟩)
  have hu : ContinuousOn (Function.uncurry u) (Icc α β ×ˢ univ) :=
    hU.continuousOn.mono (prod_mono hwindowClosed Subset.rfl)
  have huOpen : ContinuousOn (Function.uncurry u) (Ioo α β ×ˢ univ) :=
    hU.continuousOn.mono (prod_mono hwindow Subset.rfl)
  have hdu : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      stationaryPhasedOpV X (u p.1) p.2 + g p.1 p.2) (Icc α β ×ˢ univ) := by
    have heq : (fun p : ℝ × (Fin 2 → ℝ) =>
        stationaryPhasedOpV X (u p.1) p.2 + g p.1 p.2) =
        (fun p => deriv (fun r => u r p.2) p.1) := by
      funext p
      dsimp [g]
      abel
    rw [heq]
    exact hD.mono (prod_mono hwindowClosed Subset.rfl)
  have hduOpen : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      stationaryPhasedOpV X (u p.1) p.2 + g p.1 p.2) (Ioo α β ×ˢ univ) := by
    have heq : (fun p : ℝ × (Fin 2 → ℝ) =>
        stationaryPhasedOpV X (u p.1) p.2 + g p.1 p.2) =
        (fun p => deriv (fun r => u r p.2) p.1) := by
      funext p
      dsimp [g]
      abel
    rw [heq]
    exact hD.mono (prod_mono hwindow Subset.rfl)
  have hPDE (s : ℝ) (hs : s ∈ Ioo α β) (z : Fin 2 → ℝ) :
      HasDerivAt (fun r => u r z) (stationaryPhasedOpV X (u s) z + g s z) s := by
    have hsT := hwindow hs
    have hline : ContDiff ℝ 2 (fun r : ℝ => (r, z)) := contDiff_id.prodMk contDiff_const
    have hlineMaps : MapsTo (fun r : ℝ => (r, z)) (Ioo 0 T) (Ioo 0 T ×ˢ univ) :=
      fun _ hr => ⟨hr, mem_univ z⟩
    have hUz : ContDiffOn ℝ 2 (fun r => u r z) (Ioo 0 T) :=
      hU.comp hline.contDiffOn hlineMaps
    have hderiv : HasDerivAt (fun r => u r z) (deriv (fun r => u r z) s) s :=
      ((hUz.contDiffAt (isOpen_Ioo.mem_nhds hsT)).differentiableAt (by norm_num)).hasDerivAt
    have hsum : stationaryPhasedOpV X (u s) z + g s z = deriv (fun r => u r z) s := by
      dsimp [g]
      abel
    rw [hsum]
    exact hderiv
  have hAt (s : ℝ) (hs : s ∈ Ioo α β) : HasDerivAt F
      (∫ z, inner ℝ (g s z) (v s z)) s := by
    have h := hasDerivAt_integral_inner_adjoint_stationaryMehlerFTheta hX hβb
      (isCompact_closedBall (0 : Fin 2 → ℝ) (1 / 10))
      hSu hU₂ hu hdu hPDE x w hs
    simpa only [F, v, g, u, X, hX] using h
  have hFa : Tendsto F (𝓝[>] a) (𝓝 (F a)) := by
    exact ((hAt a haWindow).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hFc : Tendsto F (𝓝[<] c) (𝓝 (F c)) := by
    exact ((hAt c hcWindow).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hWindowSub : Ioo a c ⊆ Ioo α β := by
    intro s hs
    exact ⟨hαa.trans hs.1, hs.2.trans hcβ⟩
  have hInt := intervalIntegrable_actualLocalizedMehler_residual_pairing_skew
    S act hskew hB hq y e hψ hρ hψρ hχ hχs ha hac hcb hb x w
  have hFTC := intervalIntegral_inner_adjoint_stationaryMehlerFTheta_eq_sub hX hac hcb.le
    (isCompact_closedBall (0 : Fin 2 → ℝ) (1 / 10))
    (K := Metric.closedBall (0 : Fin 2 → ℝ) (1 / 10)) (u := u) (g := g)
    (fun s hs z hz => hSu s (hWindowSub hs) z hz)
    (fun s hs => hU₂ s (hWindowSub hs))
    (huOpen.mono (prod_mono hWindowSub Subset.rfl))
    (hduOpen.mono (prod_mono hWindowSub Subset.rfl))
    (fun s hs z => hPDE s (hWindowSub hs) z) x w hInt hFa hFc
  simpa only [F, u, v, X, hX] using hFTC

end GenericRemainderDuhamel

section GenericTerminalEndpoint

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
  (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
  {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
  (hB : IsYMFlowOn S (Icc 0 T) B)
  {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
  (hq : IsCovHeatKernelCurv S act T B q) (y : Fin 2 → ℝ) (e : OneFormVal E)
  {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
  {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
  (hχ : ContDiff ℝ 2 χ) (hχs : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))

include hq hψ hρ hψρ hχ hχs in
/-- The residual of the actual localized Mehler remainder paired with the
backward phased column is integrable up to its terminal time on every window
with positive lower endpoint. -/
theorem intervalIntegrable_actualLocalizedMehler_residual_pairing_skew_terminal
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ∈ Ioo 0 T)
    (x : Fin 2 → ℝ) (w : OneFormVal E) :
    let u := localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ
    let X₀ := curvature S (B 0) (torusProj y) 0 1
    let X := act X₀
    let hX := hskew X₀
    let v (s : ℝ) (z : Fin 2 → ℝ) := (stationaryMehlerFTheta X hX s z b x).adjoint w
    let g (s : ℝ) (z : Fin 2 → ℝ) :=
      deriv (fun r => u r z) s - stationaryPhasedOpV X (u s) z
    IntervalIntegrable (fun s => ∫ z, inner ℝ (g s z) (v s z)) volume a b := by
  intro u X₀ X hX v g
  let K : Set (Fin 2 → ℝ) := Metric.closedBall 0 (1 / 10)
  have hK : IsCompact K := isCompact_closedBall 0 (1 / 10)
  obtain ⟨hG, hGzero⟩ := continuousOn_and_eq_zero_localizedMehlerTimeZeroResidualSkew
    S act hskew hB hq y e hψ hρ hψρ hχ
  have hsub : Icc a b ⊆ Ioo 0 T := by
    intro s hs
    exact ⟨ha.trans_le hs.1, hs.2.trans_lt hb.2⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hG.mono (prod_mono hsub (subset_univ _)))
  have hV : ContinuousOn (Function.uncurry v) (Iio b ×ˢ univ) :=
    (contDiffOn_adjoint_stationaryMehlerFTheta_column hX b x w).continuousOn
  have hPair : ContinuousOn
      (fun p : ℝ × (Fin 2 → ℝ) => inner ℝ (g p.1 p.2) (v p.1 p.2))
      (Ioo a b ×ˢ univ) :=
    (hG.mono (prod_mono (fun s hs => hsub (Ioo_subset_Icc_self hs)) Subset.rfl)).inner
      (hV.mono (prod_mono Ioo_subset_Iio_self Subset.rfl))
  have hIntegral : ContinuousOn
      (fun s => ∫ z, inner ℝ (g s z) (v s z)) (Ioo a b) :=
    continuousOn_integral_of_compact_support hK hPair (fun s z hs hz => by
      have hgz : g s z = 0 := by
        simpa only [g, u, X, X₀] using
          hGzero s (hsub (Ioo_subset_Icc_self hs)) z (fun hm => hz (hχs hm))
      rw [hgz, inner_zero_left])
  let M := max C 0 * (Real.exp (2 * ‖X.toContinuousLinearMap‖ * (b - a)) * ‖w‖)
  refine (intervalIntegrable_const (c := M)).mono_fun' ?_ ?_
  · rw [uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hIntegral.aestronglyMeasurable measurableSet_Ioo
  · rw [uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs' := hsub (Ioo_subset_Icc_self hs)
    have hGs : Continuous (g s) :=
      hG.comp_continuous (continuous_const.prodMk continuous_id) (fun z => ⟨hs', mem_univ z⟩)
    have hGcs : HasCompactSupport (g s) := HasCompactSupport.intro hK fun z hz => by
      have hgz : g s z = 0 := by
        simpa only [g, u, X, X₀] using hGzero s hs' z (fun hm => hz (hχs hm))
      exact hgz
    have hGnorm (z : Fin 2 → ℝ) : ‖g s z‖ ≤ max C 0 := by
      by_cases hz : z ∈ K
      · exact (hC (s, z) ⟨Ioo_subset_Icc_self hs, hz⟩).trans (le_max_left _ _)
      · have hgz : g s z = 0 := by
          simpa only [g, u, X, X₀] using hGzero s hs' z (fun hm => hz (hχs hm))
        rw [hgz, norm_zero]
        exact le_max_right _ _
    have hBound := norm_integral_inner_stationaryMehlerFTheta_adjoint_le hX hs.2 x w
      hGs hGcs hGnorm
    refine hBound.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg w))
      (le_max_right _ _))
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1.le b)
      (mul_nonneg zero_le_two (norm_nonneg _))

include hq hψ hρ hψρ hχ hχs in
/-- The actual skew-action remainder pairing converges to its terminal value
against the backward phased column as the time variable tends up to the
terminal time. -/
theorem tendsto_integral_inner_actualLocalizedMehlerRemainderSkew_terminal
    {b : ℝ} (hb : b ∈ Ioo 0 T)
    (x : Fin 2 → ℝ) (w : OneFormVal E) :
    Tendsto (fun s => ∫ z, inner ℝ
      (localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ s z)
      ((stationaryMehlerFTheta (act (curvature S (B 0) (torusProj y) 0 1))
        (hskew (curvature S (B 0) (torusProj y) 0 1)) s z b x).adjoint w))
      (𝓝[<] b) (𝓝 (inner ℝ
        (localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ b x) w)) := by
  let u := localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ
  let X₀ := curvature S (B 0) (torusProj y) 0 1
  let X := act X₀
  let hX := hskew X₀
  have ha : 0 < b / 2 := half_pos hb.1
  have hab : b / 2 < b := half_lt_self hb.1
  have hsub : Icc (b / 2) b ⊆ Ioo 0 T := by
    intro s hs
    exact ⟨ha.trans_le hs.1, hs.2.trans_lt hb.2⟩
  have hU : ContDiffOn ℝ 2 (Function.uncurry u) (Ioo 0 T ×ˢ univ) := by
    change ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) =>
      localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ p.1 p.2)
      (Ioo 0 T ×ˢ univ)
    exact contDiffOn_localizedMehlerTimeZeroRemainderSkew S act hskew hB hq y e
      hψ hρ hψρ hχ
  have hSupport (s : ℝ) : tsupport (u s) ⊆ Metric.closedBall 0 (1 / 10) :=
    (tsupport_localizedMehlerTimeZeroRemainderSkew_subset S act hskew hB
      (q := q) y e ψ χ s).trans hχs
  have hTendsto := tendsto_integral_inner_stationaryMehlerFTheta_adjoint hX hab
    (isCompact_closedBall (0 : Fin 2 → ℝ) (1 / 10))
    (hU.continuousOn.mono (prod_mono hsub Subset.rfl))
    (fun s _ => hSupport s) x w
  simpa only [u, X, X₀, hX] using hTendsto

include hq hψ hρ hψρ hχ hχs in
/-- Internal Duhamel representation of the actual localized skew-action
remainder, once its forcing pairing is integrable from time zero. -/
theorem inner_localizedMehlerTimeZeroRemainderSkew_eq_intervalIntegral
    (hψ0 : ψ 0 = 1) (hχ0 : χ 0 = 1) {b : ℝ} (hb : b ∈ Ioo 0 T) (x : Fin 2 → ℝ) (w : OneFormVal E) :
    let u := localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ
    let X₀ := curvature S (B 0) (torusProj y) 0 1
    let X := act X₀
    let hX := hskew X₀
    let v (s : ℝ) (z : Fin 2 → ℝ) :=
      (stationaryMehlerFTheta X hX s z b x).adjoint w
    let g (s : ℝ) (z : Fin 2 → ℝ) :=
      deriv (fun r => u r z) s - stationaryPhasedOpV X (u s) z
    IntervalIntegrable (fun s => ∫ z, inner ℝ (g s z) (v s z)) volume 0 b →
      inner ℝ (u b x) w = ∫ s in (0 : ℝ)..b, ∫ z, inner ℝ (g s z) (v s z) := by
  intro u X₀ X hX v g hint
  let K := Metric.closedBall (0 : Fin 2 → ℝ) (1 / 10)
  have hU : ContDiffOn ℝ 2 (Function.uncurry u) (Ioo 0 T ×ˢ univ) := by
    change ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) =>
      localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ p.1 p.2)
      (Ioo 0 T ×ˢ univ)
    exact contDiffOn_localizedMehlerTimeZeroRemainderSkew S act hskew hB hq y e
      hψ hρ hψρ hχ
  have hD : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => deriv (fun r => u r p.2) p.1)
      (Ioo 0 T ×ˢ univ) :=
    continuousOn_deriv_localizedMehlerTimeZeroRemainderSkew S act hskew hB hq y e
      hψ hρ hψρ hχ
  have hSupport (s : ℝ) : tsupport (u s) ⊆ K :=
    (tsupport_localizedMehlerTimeZeroRemainderSkew_subset S act hskew hB
      (q := q) y e ψ χ s).trans hχs
  have hInterior : Ioo 0 b ⊆ Ioo 0 T := fun _ hs => ⟨hs.1, hs.2.trans hb.2⟩
  have hSlice (s : ℝ) (hs : s ∈ Ioo 0 b) : ContDiff ℝ 2 (u s) :=
    hU.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun z =>
      ⟨hInterior hs, mem_univ z⟩)
  have hSum (s : ℝ) (z : Fin 2 → ℝ) :
      stationaryPhasedOpV X (u s) z + g s z = deriv (fun r => u r z) s := by
    dsimp only [g]
    abel
  have hPDE (s : ℝ) (hs : s ∈ Ioo 0 b) (z : Fin 2 → ℝ) :
      HasDerivAt (fun r => u r z) (stationaryPhasedOpV X (u s) z + g s z) s := by
    have hLine : ContDiff ℝ 2 (fun r : ℝ => (r, z)) := contDiff_id.prodMk contDiff_const
    have hLineMaps : MapsTo (fun r : ℝ => (r, z)) (Ioo 0 T) (Ioo 0 T ×ˢ univ) :=
      fun _ hr => ⟨hr, mem_univ z⟩
    have hUz : ContDiffOn ℝ 2 (fun r => u r z) (Ioo 0 T) :=
      hU.comp hLine.contDiffOn hLineMaps
    rw [hSum]
    exact ((hUz.contDiffAt (isOpen_Ioo.mem_nhds (hInterior hs))).differentiableAt
      (by norm_num)).hasDerivAt
  have hLower : Tendsto (fun s => ∫ z, inner ℝ (u s z) (v s z))
      (𝓝[>] 0) (𝓝 0) := by
    have hTrace := tendsto_integral_inner_phased_test_localizedMehlerRemainder_zero_skew
      S act hskew (hb.1.trans hb.2) hB hq y e hψ.continuous hρ hψρ hψ0
      hχ.continuous hχs hχ0 hb.1 x w
    refine hTrace.congr' (Eventually.of_forall fun s => ?_)
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      simp only [u, v, localizedMehlerTimeZeroRemainderSkew,
        adjoint_stationaryMehlerFTheta]
      exact real_inner_comm _ _
  have hUpper : Tendsto (fun s => ∫ z, inner ℝ (u s z) (v s z))
      (𝓝[<] b) (𝓝 (inner ℝ (u b x) w)) :=
    tendsto_integral_inner_actualLocalizedMehlerRemainderSkew_terminal
      S act hskew hB hq y e hψ hρ hψρ hχ hχs hb x w
  have hDSum : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      stationaryPhasedOpV X (u p.1) p.2 + g p.1 p.2) (Ioo 0 b ×ˢ univ) :=
    (hD.mono (prod_mono hInterior Subset.rfl)).congr (fun p _ => hSum p.1 p.2)
  have hFTC := intervalIntegral_inner_adjoint_stationaryMehlerFTheta_eq_sub (X := X) hX hb.1
    (le_rfl : b ≤ b) (isCompact_closedBall (0 : Fin 2 → ℝ) (1 / 10))
    (K := K) (u := u) (g := g)
    (fun s _ z hz => image_eq_zero_of_notMem_tsupport (fun h => hz (hSupport s h)))
    hSlice (hU.continuousOn.mono (prod_mono hInterior Subset.rfl))
    hDSum hPDE x w hint hLower hUpper
  simpa only [sub_zero] using hFTC.symm

end GenericTerminalEndpoint

end YangMillsGlobal
