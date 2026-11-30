/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryRestartWindowKernel
public import YangMillsGlobal.Stochastic.CutoffLinearLimit

import YangMillsGlobal.Stochastic.CylindricalRestartJointTorusWindow
import YangMillsGlobal.Stochastic.CylindricalRestartRawKernelJets
import YangMillsGlobal.Stochastic.CylindricalKernelCutoffScale
import YangMillsGlobal.Stochastic.CutoffPathwiseRegularity
import YangMillsGlobal.Stochastic.CutoffPathwiseRegularityFour
import YangMillsGlobal.Stochastic.CylindricalDyadicReconstruction
import YangMillsGlobal.Stochastic.NoiseProjectionWick
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.LocalTheory.SolutionNormSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.SetToL1.DominatedConvergence
import Mathlib.MeasureTheory.Function.Floor

/-! # Joint measurable regulated responses at an ordinary restart -/

public section

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace YangMillsGlobal

local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
local notation "Cover" => (Fin 2 → ℝ)

section Clipping

variable {Y : Type*}

/-- Internal (#100; H5 time samples). Round a time down on the level `n` dyadic grid. -/
@[expose] noncomputable def responseFloor (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  ((⌊(2 : ℝ≥0) ^ n * t⌋₊ : ℕ) : ℝ≥0) / 2 ^ n

/-- Internal (#100; H5 time samples). The lower grid sample is in the observed prefix. -/
private theorem responseFloor_le (n : ℕ) (t : ℝ≥0) : responseFloor n t ≤ t := by
  unfold responseFloor
  rw [div_le_iff₀ (by positivity), mul_comm t]
  exact Nat.floor_le (by positivity)

/-- Internal (#100; H5 time samples). Lower dyadic grid samples approach the query time. -/
private theorem tendsto_responseFloor (t : ℝ≥0) :
    Tendsto (fun n => responseFloor n t) atTop (𝓝 t) := by
  have hp (n : ℕ) : 0 < (2 : ℝ≥0) ^ n := by positivity
  have h (n : ℕ) : t ≤ responseFloor n t + (1 / (2 : ℝ≥0) ^ n) := by
    unfold responseFloor
    rw [← add_div, le_div_iff₀ (hp n), mul_comm t]
    exact (Nat.lt_floor_add_one _).le
  have hlim : Tendsto (fun n : ℕ => 1 / (2 : ℝ≥0) ^ n) atTop (𝓝 0) := by
    simpa [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2⁻¹ : ℝ≥0) from zero_le)
        (by norm_num : (2⁻¹ : ℝ≥0) < 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun n => t - 1 / (2 : ℝ≥0) ^ n) ?_ tendsto_const_nhds ?_
    (fun n => responseFloor_le n t)
  · have hc : Continuous (fun u : ℝ≥0 => t - u) := continuous_const.sub continuous_id
    simpa only [tsub_zero, Function.comp_def] using (hc.continuousAt (x := 0)).tendsto.comp hlim
  · exact fun n => tsub_le_iff_right.mpr (h n)

/-- Internal (#100; H5 clipping). Keep the prefix and fill later times using the limit
of observations from below at the terminal time. -/
@[expose] noncomputable def restartResponseClip (t : ℝ≥0) (x : TestedWienerPath Y) :
    TestedWienerPath Y := fun i =>
  if i.1 ≤ t then x i else
    restartLimitKernel (H := ℝ≥0) (fun n p => p.2 (responseFloor n p.1, i.2.1, i.2.2)) (t, x)

variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Internal (#100; H5 clipping). Clipping is measurable in terminal time and the tested path. -/
theorem measurable_restartResponseClip :
    Measurable (fun z : ℝ≥0 × TestedWienerPath Y => restartResponseClip z.1 z.2) := by
  apply Measurable.of_eval
  intro i
  unfold restartResponseClip
  refine Measurable.ite (measurableSet_le measurable_const measurable_fst)
    ((measurable_pi_apply i).comp measurable_snd) (measurable_restartLimitKernel ?_)
  intro n
  exact measurable_selectedCoordinate
    (i := fun k : ℕ => (((k : ℝ≥0) / 2 ^ n, i.2.1, i.2.2) : ℝ≥0 × testFunctions × Y))
    (Nat.measurable_floor.comp (measurable_const.mul measurable_id))

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] in
/-- Internal (#100; H5 clipping). The clipped path reads only its prefix. -/
theorem restartResponseClip_congr {t : ℝ≥0} {x x' : TestedWienerPath Y}
    (h : ∀ i : ℝ≥0 × testFunctions × Y, i.1 ≤ t → x i = x' i) :
    restartResponseClip t x = restartResponseClip t x' := by
  funext i
  unfold restartResponseClip
  split_ifs with hi
  · exact h i hi
  · have he : (fun n => x (responseFloor n t, i.2.1, i.2.2)) =
        fun n => x' (responseFloor n t, i.2.1, i.2.2) :=
      funext fun n => h _ (responseFloor_le n t)
    classical
    change (if ∃ v, Tendsto (fun n => x (responseFloor n t, i.2.1, i.2.2)) atTop (𝓝 v)
      then limUnder atTop (fun n => x (responseFloor n t, i.2.1, i.2.2)) else 0) = _
    rw [he]
    rfl

/-- Internal (#100; H5 clipping). On time-continuous tests the fill uses the terminal value. -/
theorem restartResponseClip_eq {t : ℝ≥0} {x : TestedWienerPath Y}
    (hx : ∀ (φ : testFunctions) (e : Y), Continuous fun s : ℝ≥0 => x (s, φ, e))
    (i : ℝ≥0 × testFunctions × Y) :
    restartResponseClip t x i = x (min i.1 t, i.2.1, i.2.2) := by
  unfold restartResponseClip
  split_ifs with hi
  · rw [min_eq_left hi]
  · rw [min_eq_right (le_of_not_ge hi)]
    exact restartLimitKernel_eq_of_tendsto
      (((hx i.2.1 i.2.2).tendsto t).comp (tendsto_responseFloor t))

end Clipping

section PositiveWindow

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (#100; H5 positive windows). The source cutoff gives a smooth kernel on the
whole source-time line while leaving the closed integration window intact. -/
@[expose] noncomputable def restartWeightedWindowKernel (K : X → Kernel E) (cap : X → ℝ≥0)
    (ρ a : ℝ → ℝ) (r : ℝ≥0) (z : X × ℝ≥0 × Torus2) (s : ℝ) (y : Torus2) : E →L[ℝ] E :=
  if (r : ℝ) / 8 < s ∧ s < (z.2.1 : ℝ) ∧ z.2.1 ≤ cap z.1 then
    (ρ (4 * s / r) * a ((z.2.1 : ℝ) - s)) • K z.1 s y z.2.1 z.2.2
  else 0

/-- Internal (#100; H5 positive windows). Smoothness in the lifted source variables holds
across both ends of the extended kernel. -/
private theorem contDiff_restartWeightedWindowKernel {K : X → Kernel E} {cap : X → ℝ≥0}
    {L : X → ℝ → (Torus2 → E) → Torus2 → E}
    (hK : ∀ b, IsFundamentalSolOn (L b) (cap b) (K b))
    {ρ a : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0) {r : ℝ≥0} (hr : 0 < (r : ℝ))
    (z : X × ℝ≥0 × Torus2) : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Cover =>
      restartWeightedWindowKernel K cap ρ a r z p.1 (torusProj p.2)) := by
  obtain ⟨ξ, hξ⟩ := torusProj_surjective z.2.2
  by_cases ht : z.2.1 ≤ cap z.1
  swap
  · simpa only [restartWeightedWindowKernel, ht, and_false, ite_false] using
      (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ × Cover => (0 : E →L[ℝ] E)))
  apply contDiff_iff_contDiffAt.2
  intro p
  by_cases hlo : (r : ℝ) / 8 < p.1
  swap
  · have ho : IsOpen {v : ℝ × Cover | v.1 < (r : ℝ) / 4} :=
      isOpen_lt continuous_fst continuous_const
    have hn := ho.mem_nhds (show p.1 < (r : ℝ) / 4 by linarith)
    refine (contDiffAt_const (c := (0 : E →L[ℝ] E))).congr_of_eventuallyEq ?_
    filter_upwards [hn] with v hv
    unfold restartWeightedWindowKernel
    split_ifs with h
    · change v.1 < (r : ℝ) / 4 at hv
      rw [hρ.2.2.1 _ ⟨div_nonneg (by linarith [h.1]) hr.le,
        (div_le_one₀ hr).2 (by linarith)⟩, zero_mul, zero_smul]
    · rfl
  by_cases hhi : p.1 < (z.2.1 : ℝ)
  swap
  · have ho : IsOpen {v : ℝ × Cover | (z.2.1 : ℝ) - δ < v.1} :=
      isOpen_lt continuous_const continuous_fst
    have hn := ho.mem_nhds (show (z.2.1 : ℝ) - δ < p.1 by linarith)
    refine (contDiffAt_const (c := (0 : E →L[ℝ] E))).congr_of_eventuallyEq ?_
    filter_upwards [hn] with v hv
    unfold restartWeightedWindowKernel
    split_ifs with h
    · change (z.2.1 : ℝ) - δ < v.1 at hv
      rw [ha₀ _ ⟨sub_nonneg.mpr h.2.1.le, by linarith⟩, mul_zero, zero_smul]
    · rfl
  let U : Set (ℝ × Cover) := Ioo 0 (z.2.1 : ℝ) ×ˢ univ
  let f (v : ℝ × Cover) : ℝ × Cover × ℝ × Cover := (v.1, v.2, z.2.1, ξ)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    contDiff_fst.prodMk (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_const))
  have hRaw : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun v : ℝ × Cover => K z.1 v.1 (torusProj v.2) z.2.1 z.2.2) U := by
    simpa only [Function.comp_def, f, hξ] using (hK z.1).1.comp hf.contDiffOn
      (fun v (hv : v ∈ U) => ⟨hv.1.1, hv.1.2, NNReal.coe_le_coe.mpr ht⟩)
  have hFactor : ContDiff ℝ (⊤ : ℕ∞)
      (fun v : ℝ × Cover => ρ (4 * v.1 / r) * a ((z.2.1 : ℝ) - v.1)) :=
    (hρ.1.comp ((contDiff_const.mul contDiff_fst).div_const _)).mul
      (ha.comp (contDiff_const.sub contDiff_fst))
  have hP : p ∈ U := ⟨⟨(by positivity : 0 < (r : ℝ) / 8).trans hlo, hhi⟩, mem_univ _⟩
  refine (hFactor.contDiffAt.smul (hRaw.contDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds hP))).congr_of_eventuallyEq ?_
  have ho : IsOpen {v : ℝ × Cover | (r : ℝ) / 8 < v.1 ∧ v.1 < (z.2.1 : ℝ)} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  filter_upwards [ho.mem_nhds (show p ∈ _ from ⟨hlo, hhi⟩)] with v hv
  exact ite_eq_left ⟨hv.1, hv.2, ht⟩

/-- Internal (#100; H5 positive windows). On a positive window the cutoff preserves the
raw integral with the specified lag weight. -/
theorem noisePathIntegral_restartWeightedWindowKernel (K : X → Kernel E) (cap : X → ℝ≥0)
    {ρ a : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ha₀ : a 0 = 0) {r : ℝ≥0} (hr : 0 < (r : ℝ))
    (z : X × ℝ≥0 × Torus2) (hrt : r ≤ z.2.1) (ht : z.2.1 ≤ cap z.1) (w : ℝ → TestDual E) :
    noisePathIntegral w (restartWeightedWindowKernel K cap ρ a r z) r z.2.1 =
      noisePathIntegral w (fun s y => a ((z.2.1 : ℝ) - s) • K z.1 s y z.2.1 z.2.2) r z.2.1 := by
  apply noisePathIntegral_congr_of_eqOn_Icc w (NNReal.coe_le_coe.mpr hrt)
  intro s hs
  funext y
  by_cases hst : s < (z.2.1 : ℝ)
  · have hlo : (r : ℝ) / 8 < s := by linarith [hs.1]
    have hOne : ρ (4 * s / r) = 1 :=
      hρ.2.2.2.2.1 _ ((le_div_iff₀ hr).2 (by linarith [hs.1]))
    simp [restartWeightedWindowKernel, hlo, hst, ht, hOne]
  · have he : s = (z.2.1 : ℝ) := hs.2.antisymm (le_of_not_gt hst)
    simp [restartWeightedWindowKernel, he, ha₀]

/-- Internal (#100; H5 positive windows). Evaluate a regulated band from a lower cutoff
using only the tested noise up to the terminal time. -/
@[expose] noncomputable def restartWeightedWindow (K : X → Kernel E) (cap : X → ℝ≥0)
    (ρ a : ℝ → ℝ) (r : ℝ≥0) (z : (X × ℝ≥0 × Torus2) × TestedWienerPath E) : E :=
  if r ≤ z.1.2.1 then
    restartWindowNoise (restartWeightedWindowKernel K cap ρ a r) (fun h => h.2.1) r
      (z.1, restartResponseClip z.1.2.1 z.2)
  else 0

/-- Internal (#100; H5 positive windows). All positive window approximants are causal. -/
theorem restartWeightedWindow_congr (K : X → Kernel E) (cap : X → ℝ≥0) (ρ a : ℝ → ℝ)
    (r : ℝ≥0) (z : X × ℝ≥0 × Torus2) {x x' : TestedWienerPath E}
    (h : ∀ i : ℝ≥0 × testFunctions × E, i.1 ≤ z.2.1 → x i = x' i) :
    restartWeightedWindow K cap ρ a r (z, x) = restartWeightedWindow K cap ρ a r (z, x') := by
  unfold restartWeightedWindow
  rw [restartResponseClip_congr h]

/-- Internal (#100; H5 positive windows). Identify the causal approximant on every path
with distributional time slices and continuous tests. -/
theorem restartWeightedWindow_eq (K : X → Kernel E) (cap : X → ℝ≥0) {ρ a : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (ha₀ : a 0 = 0) {r : ℝ≥0} (hr : 0 < (r : ℝ))
    (z : X × ℝ≥0 × Torus2) (hrt : r ≤ z.2.1) (ht : z.2.1 ≤ cap z.1)
    {Ω : Type*} (W : Ω → ℝ → TestDual E) (sample : Ω)
    (hw : ∀ s : ℝ≥0, IsDistribution (W sample (s : ℝ)))
    (hc : ∀ φ : testFunctions, Continuous (fun s : ℝ≥0 => W sample (s : ℝ) φ)) :
    restartWeightedWindow K cap ρ a r (z, testedWienerPath W sample) =
      noisePathIntegral (W sample) (fun s y => a ((z.2.1 : ℝ) - s) • K z.1 s y z.2.1 z.2.2) r
        z.2.1 := by
  let t := z.2.1
  let w (s : ℝ) := W sample (min s (t : ℝ))
  have hw' (s : ℝ≥0) : IsDistribution (w (s : ℝ)) := hw (min s t)
  have hc' (φ : testFunctions) : Continuous (fun s : ℝ≥0 => w (s : ℝ) φ) :=
    (hc φ).comp (continuous_id.min continuous_const)
  have hClip (i : ℝ≥0 × testFunctions × E) :
      restartResponseClip t (testedWienerPath W sample) i = inner ℝ (w i.1 i.2.1) i.2.2 :=
    restartResponseClip_eq (fun φ e => (hc φ).inner continuous_const) i
  rw [restartWeightedWindow, ite_eq_left hrt, restartWindowNoise_eq _ _ _ _ hw'
    (fun s φ e => hClip (s, φ, e)) (fun φ e => ((hc' φ).inner continuous_const).congr
      fun s => (hClip (s, φ, e)).symm)]
  rw [noisePathIntegral_restartWeightedWindowKernel K cap hρ ha₀ hr z hrt ht]
  unfold noisePathIntegral
  rw [show w t = W sample t from congrArg (W sample) (min_self (t : ℝ)),
    show w r = W sample r from congrArg (W sample) (min_eq_left (NNReal.coe_le_coe.mpr hrt))]
  congr 1
  exact intervalIntegral.integral_congr_Ioo_of_le (NNReal.coe_le_coe.mpr hrt) fun s hs => by
    rw [show w s = W sample s from congrArg (W sample) (min_eq_left hs.2.le)]

/-- Internal (#100; H5 positive windows). The regulated band is jointly measurable for
measurable families of actual kernels. -/
theorem measurable_restartWeightedWindow [MeasurableSpace X]
    {K : X → Kernel E} {cap : X → ℝ≥0} (hcap : Measurable cap)
    (hKm : Measurable[_, borel _] (fun z : X × ℝ × Torus2 × ℝ × Torus2 =>
      K z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2))
    {L : X → ℝ → (Torus2 → E) → Torus2 → E}
    (hK : ∀ b, IsFundamentalSolOn (L b) (cap b) (K b))
    {ρ a : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0) {r : ℝ≥0} (hr : 0 < (r : ℝ)) :
    Measurable[_, borel E] (restartWeightedWindow K cap ρ a r) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace (E →L[ℝ] E) := borel (E →L[ℝ] E)
  let : BorelSpace (E →L[ℝ] E) := ⟨rfl⟩
  let H := X × ℝ≥0 × Torus2
  let J := restartWeightedWindowKernel K cap ρ a r
  let t (z : (H × ℝ) × Torus2) := (z.1.1.2.1 : ℝ)
  let s (z : (H × ℝ) × Torus2) := z.1.2
  let b (z : (H × ℝ) × Torus2) := z.1.1.1
  let hd := (measurable_fst.comp measurable_snd : Measurable fun z : H => z.2.1)
  have ht : Measurable t := ((hd.comp measurable_fst).comp measurable_fst).coe_nnreal_real
  have hs : Measurable s := measurable_snd.comp measurable_fst
  have hb : Measurable b := (measurable_fst.comp measurable_fst).comp measurable_fst
  have hx : Measurable (fun z : (H × ℝ) × Torus2 => z.1.1.2.2) :=
    ((measurable_snd.comp measurable_snd).comp measurable_fst).comp measurable_fst
  have hρm : Measurable (fun z : (H × ℝ) × Torus2 => ρ (4 * s z / r)) :=
    hρ.1.continuous.measurable.comp ((measurable_const.mul hs).div_const _)
  have ham : Measurable (fun z : (H × ℝ) × Torus2 => a (t z - s z)) :=
    ha.continuous.measurable.comp (ht.sub hs)
  have hGuard : MeasurableSet {z : (H × ℝ) × Torus2 |
      (r : ℝ) / 8 < s z ∧ s z < t z ∧ z.1.1.2.1 ≤ cap (b z)} :=
    (measurableSet_lt measurable_const hs).inter ((measurableSet_lt hs ht).inter
      (measurableSet_le ((hd.comp measurable_fst).comp measurable_fst) (hcap.comp hb)))
  have hJ : Measurable (fun z : (H × ℝ) × Torus2 => J z.1.1 z.1.2 z.2) := by
    unfold J restartWeightedWindowKernel
    exact Measurable.ite hGuard ((hρm.mul ham).smul (hKm.comp (hb.prodMk
      (hs.prodMk (measurable_snd.prodMk (ht.prodMk hx)))))) measurable_const
  let F (z : H) (p : ℝ × Cover) := J z p.1 (torusProj p.2)
  have hF (z : H) : ContDiff ℝ (⊤ : ℕ∞) (F z) :=
    contDiff_restartWeightedWindowKernel hK hρ ha hδ ha₀ hr z
  have hDiff (z : H) (s₀ : ℝ) (y : Torus2) : DifferentiableAt ℝ (fun u => J z u y) s₀ := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    exact ((hF z).comp (contDiff_id.prodMk (contDiff_const (c := η)))).differentiable (by simp) s₀
  have hN : Measurable (restartWindowNoise J (fun h => h.2.1) r) := by
    refine measurable_restartWindowNoise_of_jointly_measurable hd r hJ
      (measurable_restartWindowKernelDeriv hJ hDiff) ?_ ?_
    · intro z s₀
      exact (hF z).comp (contDiff_const.prodMk contDiff_id)
    · rintro ⟨z, s₀⟩
      have hPoint (η : Cover) : restartWindowKernelDeriv J (z, s₀) (torusProj η) =
          fderiv ℝ (F z) (s₀, η) (1, 0) := by
        have hLine : HasDerivAt (fun u => (u, η)) (1, 0) s₀ :=
          (hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ η)
        exact (((hF z).differentiable (by simp) (s₀, η)).hasFDerivAt.comp_hasDerivAt s₀ hLine).deriv
      change ContDiff ℝ (⊤ : ℕ∞) (fun η => restartWindowKernelDeriv J (z, s₀) (torusProj η))
      simp_rw [hPoint]
      exact (((hF z).fderiv_right (by simp)).comp
        (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  refine Measurable.ite (measurableSet_le measurable_const (hd.comp measurable_fst)) ?_
    measurable_const
  exact hN.comp (measurable_fst.prodMk (measurable_restartResponseClip.comp
    ((hd.comp measurable_fst).prodMk measurable_snd)))

end PositiveWindow

section TestedFields

variable {E Z Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Internal (#100; H5 tested fields). Read a field as a distribution when its spatial slice
is integrable, with the zero distribution as fallback. -/
@[expose] noncomputable def restartResponseTestDual (f : Torus2 → E) : TestDual E :=
  open Classical in if h : Integrable f then integralTestDual f h else 0

/-- Internal (#100; H5 tested fields). An integrable slice represents the test functional. -/
theorem isRepresentedBy_restartResponseTestDual {f : Torus2 → E} (hf : Integrable f) :
    IsRepresentedBy (restartResponseTestDual f) f := by
  rw [restartResponseTestDual, dite_eq_left hf]
  exact isRepresentedBy_integralTestDual f hf

/-- Internal (#100; H5 tested fields). Testing a measurable family of fields is measurable. -/
theorem measurable_restartResponseTestDual [MeasurableSpace Z] [FiniteDimensional ℝ E]
    {F : Z → Torus2 → E} (hF : Measurable[_, borel E] (fun z : Z × Torus2 => F z.1 z.2))
    (φ : testFunctions) :
    Measurable[_, borel E] (fun z => restartResponseTestDual (F z) φ) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let C : Set Z := {z | Integrable (F z)}
  have hC : MeasurableSet C := measurableSet_integrable hF.stronglyMeasurable
  have hφ : Measurable (fun z : Z × Torus2 => (φ : Torus2 → ℝ) z.2) :=
    (continuous_testFunction φ).measurable.comp measurable_snd
  have hI : Measurable (fun z => ∫ y, (φ : Torus2 → ℝ) y • F z y) :=
    (hφ.smul hF).stronglyMeasurable.integral_prod_right'.measurable
  convert hI.indicator hC using 1
  funext z
  by_cases hz : Integrable (F z)
  · simp only [restartResponseTestDual, dite_eq_left hz, integralTestDual_apply,
      indicator_of_mem (show z ∈ C from hz)]
  · simp only [restartResponseTestDual, dite_eq_right hz, LinearMap.zero_apply,
      indicator_of_notMem (show z ∉ C from hz)]

/-- Internal (#100; H5 noise projections). Read a component of a tested path using its
fixed embedding in the noise space. -/
@[expose] def restartResponseRead (ι : E → Y) (x : TestedWienerPath Y) : TestedWienerPath E :=
  fun i => x (i.1, i.2.1, ι i.2.2)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Internal (#100; H5 noise projections). A fixed component of a tested path is measurable. -/
theorem measurable_restartResponseRead (ι : E → Y) : Measurable (restartResponseRead ι) :=
  Measurable.of_eval fun i => measurable_pi_apply (i.1, i.2.1, ι i.2.2)

end TestedFields

section DistributionControl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (#100; H5 distribution control). Reconstruct a mode from its tested basis values. -/
private noncomputable def responseMode (t : ℝ≥0) (φ : testFunctions)
    (x : TestedWienerPath E) : E :=
  ∑ j, x (t, φ, stdOrthonormalBasis ℝ E j) • stdOrthonormalBasis ℝ E j

/-- Internal (#100; H5 distribution control). The mode observation is a measurable finite sum. -/
private theorem measurable_responseMode [MeasurableSpace E] [BorelSpace E] (t : ℝ≥0)
    (φ : testFunctions) : Measurable (responseMode (E := E) t φ) := by
  unfold responseMode
  exact Finset.measurable_sum _ fun j _ =>
    (measurable_pi_apply (t, φ, stdOrthonormalBasis ℝ E j)).smul measurable_const

/-- Internal (#100; H5 distribution control). Countably many mode bounds provide a uniform
finite order on the time interval containing all restart caps. -/
private def responseModeBound : Set (TestedWienerPath E) :=
  {x | ∃ k M : ℕ, ∀ (l j : ℕ) (f : Fin 2 → ℤ),
    let t : ℝ≥0 := (j : ℝ≥0) / 2 ^ l
    t ≤ 1 →
    let b : ℝ := M * (1 + |(f 0 : ℝ)| + |(f 1 : ℝ)|) ^ k
    ‖responseMode t (trigCos f) x‖ ≤ b ∧ ‖responseMode t (trigSin f) x‖ ≤ b}

/-- Internal (#100; H5 distribution control). The dyadic-time mode bounds form a measurable set. -/
private theorem measurableSet_responseModeBound :
    MeasurableSet (responseModeBound (E := E)) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  simp only [responseModeBound, ofPred_exists, ofPred_forall]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun M =>
    MeasurableSet.iInter fun l => MeasurableSet.iInter fun j => MeasurableSet.iInter fun f => ?_
  by_cases h : (j : ℝ≥0) / 2 ^ l ≤ 1
  · simp only [h, ofPred_and]
    refine MeasurableSet.iInter fun _ => ?_
    exact (measurableSet_le (measurable_responseMode (E := E) _ _).norm measurable_const).inter
      (measurableSet_le (measurable_responseMode (E := E) _ _).norm measurable_const)
  · simp [h]

/-- Internal (#100; H5 distribution control). Mode observations recover a tested distribution. -/
private theorem responseMode_testedWienerPath {Ω : Type*} (W : Ω → ℝ → TestDual E)
    (sample : Ω) (t : ℝ≥0) (φ : testFunctions) :
    responseMode t φ (testedWienerPath W sample) = W sample t φ := by
  simpa only [responseMode, testedWienerPath, real_inner_comm] using
    (stdOrthonormalBasis ℝ E).sum_repr' (W sample t φ)

/-- Internal (#100; H5 distribution control). Every sample of a cylindrical Wiener process
satisfies the countable bounds. -/
private theorem responseModeBound_testedWienerPath {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}
    (hW : IsCylindricalWiener 𝓕 P W) (sample : Ω) :
    testedWienerPath W sample ∈ responseModeBound := by
  obtain ⟨k, B, hB⟩ := hW.isDistribution sample 1
  let C := max B 0
  obtain ⟨M, hM⟩ := exists_nat_gt (C * (k + 1))
  refine ⟨k, M, fun l j f ht => ?_⟩
  dsimp only at ht ⊢
  rw [responseMode_testedWienerPath, responseMode_testedWienerPath]
  have h (φ : testFunctions) (hφ : cNorm k φ ≤
      (k + 1) * (1 + |(f 0 : ℝ)| + |(f 1 : ℝ)|) ^ k) :
      ‖W sample ((j : ℝ≥0) / 2 ^ l : ℝ≥0) φ‖ ≤
        M * (1 + |(f 0 : ℝ)| + |(f 1 : ℝ)|) ^ k := by
    refine (hB _ ht φ).trans ?_
    calc
      B * cNorm k φ ≤ C * cNorm k φ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (cNorm_nonneg _ _)
      _ ≤ C * ((k + 1) * (1 + |(f 0 : ℝ)| + |(f 1 : ℝ)|) ^ k) :=
        mul_le_mul_of_nonneg_left hφ (le_max_right _ _)
      _ ≤ M * (1 + |(f 0 : ℝ)| + |(f 1 : ℝ)|) ^ k := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hM.le (by positivity)
  exact ⟨h _ (cNorm_trigCos_le k f), h _ (cNorm_trigSin_le k f)⟩

omit [FiniteDimensional ℝ E] in
/-- Internal (#100; H5 distribution control). Bounds on the modes of a distribution bound
the distribution in a single finite spatial seminorm. -/
private theorem responseNorm_le_of_modes {u : TestDual E} (hu : IsDistribution u)
    (k M : ℕ)
    (h : ∀ f : Fin 2 → ℤ,
      let b : ℝ := M * (1 + |(f 0 : ℝ)| + |(f 1 : ℝ)|) ^ k
      ‖u (trigCos f)‖ ≤ b ∧ ‖u (trigSin f)‖ ≤ b) (φ : testFunctions) :
    ‖u φ‖ ≤ ((2 * Real.pi)⁻¹ ^ 2 * M *
      (3 ^ (k + 4) * (2 * (volume : Measure Torus2).real univ) *
        ∑' f : Fin 2 → ℤ, ((1 + |(f 0 : ℝ)|) ^ 2)⁻¹ * ((1 + |(f 1 : ℝ)|) ^ 2)⁻¹)) *
      cNorm (k + 4) φ := by
  let g (f : Fin 2 → ℤ) := (|testCosCoeff φ f| + |testSinCoeff φ f|) *
    (1 + |(f 0 : ℝ)| + |(f 1 : ℝ)|) ^ k
  let D : ℝ := (2 * Real.pi)⁻¹ ^ 2 * M
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hterm (f : Fin 2 → ℤ) : ‖u (testFourierTerm φ f)‖ ≤ D * g f := by
    simp only [testFourierTerm, map_smul, map_add, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ((2 * Real.pi)⁻¹)), g, D]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)
      _ ≤ _ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have h₁ := mul_le_mul_of_nonneg_left (h f).1 (abs_nonneg (testCosCoeff φ f))
        have h₂ := mul_le_mul_of_nonneg_left (h f).2 (abs_nonneg (testSinCoeff φ f))
        refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (sq_nonneg _)).trans_eq ?_
        ring
  obtain ⟨n, B, hB⟩ := hu
  have hsum : Tendsto (fun s : Finset (Fin 2 → ℤ) => ∑ f ∈ s, u (testFourierTerm φ f))
      atTop (𝓝 (u φ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun s => B * cNorm n
      ((φ : Torus2 → ℝ) - ∑ f ∈ s, (testFourierTerm φ f : Torus2 → ℝ)))
      (fun _ => norm_nonneg _) (fun s => ?_) ?_
    · simpa only [norm_sub_rev, map_sub, map_sum, Submodule.coe_sub, Submodule.coe_sum] using
        (hB (φ - ∑ f ∈ s, testFourierTerm φ f))
    · simpa only [mul_zero] using (tendsto_cNorm_sub_sum_testFourierTerm φ n).const_mul B
  have hg : Summable g := summable_abs_testCoeff_mul_pow φ k
  have hfin (s : Finset (Fin 2 → ℤ)) : ‖∑ f ∈ s, u (testFourierTerm φ f)‖ ≤ D * ∑' f, g f := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun f _ => hterm f).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hg.sum_le_tsum s fun f _ => by dsimp [g]; positivity) hD
  have hu' := le_of_tendsto' hsum.norm hfin
  exact hu'.trans ((mul_le_mul_of_nonneg_left (tsum_abs_testCoeff_mul_pow_le_cNorm φ k) hD).trans_eq
    (by rw [mul_assoc D]))

/-- Internal (#100; H5 distribution control). Time continuity and finite-order slices
extend the countable mode bounds to a common order and constant on `[0,1]`. -/
private theorem response_uniformDistributionBound {Ω : Type*} (W : Ω → ℝ → TestDual E)
    (sample : Ω) (h : testedWienerPath W sample ∈ responseModeBound)
    (hw : ∀ s : ℝ≥0, IsDistribution (W sample (s : ℝ)))
    (hc : ∀ φ : testFunctions, Continuous (fun s : ℝ≥0 => W sample (s : ℝ) φ)) :
    ∃ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ≥0, s ≤ 1 → ∀ φ : testFunctions,
      ‖W sample s φ‖ ≤ B * cNorm k φ := by
  obtain ⟨k, M, hM⟩ := h
  let B : ℝ := (2 * Real.pi)⁻¹ ^ 2 * M *
    (3 ^ (k + 4) * (2 * (volume : Measure Torus2).real univ) *
      ∑' f : Fin 2 → ℤ, ((1 + |(f 0 : ℝ)|) ^ 2)⁻¹ * ((1 + |(f 1 : ℝ)|) ^ 2)⁻¹)
  refine ⟨k + 4, B, by dsimp [B]; positivity, fun s hs φ => ?_⟩
  apply responseNorm_le_of_modes (hw s) k M (fun f => ?_) φ
  let bound : ℝ := M * (1 + |(f 0 : ℝ)| + |(f 1 : ℝ)|) ^ k
  have hfin (l : ℕ) : ‖W sample (responseFloor l s : ℝ≥0) (trigCos f)‖ ≤ bound ∧
      ‖W sample (responseFloor l s : ℝ≥0) (trigSin f)‖ ≤ bound := by
    have hh := hM l ⌊(2 : ℝ≥0) ^ l * s⌋₊ f ((responseFloor_le l s).trans hs)
    simpa only [responseMode_testedWienerPath, responseFloor, bound] using hh
  exact ⟨le_of_tendsto' (((hc _).tendsto s).comp (tendsto_responseFloor s)).norm
    (fun l => (hfin l).1), le_of_tendsto' (((hc _).tendsto s).comp (tendsto_responseFloor s)).norm
    (fun l => (hfin l).2)⟩

end DistributionControl

section PathwiseContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (#100; H5 positive-window continuity). Use the smooth test represented by a
matrix entry, with zero away from the smooth domain. -/
private noncomputable def responseTestSlice (φ : Torus2 → ℝ) : testFunctions :=
  open Classical in if h : φ ∈ testFunctions then ⟨φ, h⟩ else 0

omit [FiniteDimensional ℝ E] in
/-- Internal (#100; H5 positive-window continuity). A common distribution bound makes
testing continuous in both the time and the smooth kernel parameter. -/
private theorem continuousOn_responseTest {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {w : ℝ → TestDual E} (hc : ∀ φ : testFunctions, Continuous (fun s : ℝ≥0 => w s φ))
    {r T B : ℝ} (hr : 0 ≤ r) {k : ℕ} (hB : 0 ≤ B)
    (hw : ∀ s ∈ Icc r T, ∀ φ : testFunctions, ‖w s φ‖ ≤ B * cNorm k φ)
    (φ : H → testFunctions) {S D : Set H} (hD : UniqueDiffOn ℝ D) (hS : IsCompact S)
    (hSD : S ⊆ D) (hφ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : H × Cover => (φ p.1 : Torus2 → ℝ) (torusProj p.2)) (D ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × H => w p.1 (φ p.2)) (Icc r T ×ˢ S) := by
  refine Metric.continuousOn_iff.2 fun p hp ε hε => ?_
  let η := ε / (2 * (B + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  have hηB : B * η < ε / 2 := by
    have he : η * (2 * (B + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith only [he, hη]
  obtain ⟨δ, hδ, hd⟩ := exists_cNorm_sub_le_of_contDiffOn_compact
    (f := fun h => (φ h : Torus2 → ℝ)) hD hS hSD hφ k hη
  have hs : ContinuousOn (fun s => w s (φ p.2)) (Icc r T) := by
    refine ((hc (φ p.2)).comp continuous_real_toNNReal).continuousOn.congr fun s hs => ?_
    change w s (φ p.2) = w s.toNNReal (φ p.2)
    rw [Real.coe_toNNReal _ (hr.trans hs.1)]
  obtain ⟨d, hd₀, htime⟩ := Metric.continuousOn_iff.1 hs p.1 hp.1 (ε / 2) (half_pos hε)
  refine ⟨min δ d, lt_min hδ hd₀, fun q hq hq' => ?_⟩
  rw [Prod.dist_eq] at hq'
  have hSpace : dist (w q.1 (φ q.2)) (w q.1 (φ p.2)) < ε / 2 := by
    rw [dist_eq_norm, ← map_sub]
    have hq₂ : dist q.2 p.2 < δ :=
      ((le_max_right (dist q.1 p.1) (dist q.2 p.2)).trans_lt hq').trans_le (min_le_left δ d)
    have hb : cNorm k ((φ q.2 - φ p.2 : testFunctions) : Torus2 → ℝ) ≤ η :=
      hd q.2 hq.2 p.2 hp.2 hq₂
    exact ((hw q.1 hq.1 _).trans (mul_le_mul_of_nonneg_left hb hB)).trans_lt hηB
  have hq₁ : dist q.1 p.1 < d :=
    ((le_max_left (dist q.1 p.1) (dist q.2 p.2)).trans_lt hq').trans_le (min_le_right δ d)
  have hTime := htime q.1 hq.1 hq₁
  exact (dist_triangle _ (w q.1 (φ p.2)) _).trans_lt ((add_lt_add hSpace hTime).trans_eq (by ring))

/-- Internal (#100; H5 positive-window continuity). Apply the common distribution bound to
every matrix entry of an operator kernel. -/
private theorem continuousOn_responsePair {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {w : ℝ → TestDual E} (hc : ∀ φ : testFunctions, Continuous (fun s : ℝ≥0 => w s φ))
    {r T B : ℝ} (hr : 0 ≤ r) {k : ℕ} (hB : 0 ≤ B)
    (hw : ∀ s ∈ Icc r T, ∀ φ : testFunctions, ‖w s φ‖ ≤ B * cNorm k φ)
    (K : H → Torus2 → E →L[ℝ] E) {D S : Set H} (hD : UniqueDiffOn ℝ D)
    (hS : IsCompact S) (hSD : S ⊆ D) (hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : H × Cover => K p.1 (torusProj p.2)) (D ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × H => pairKernel (w p.1) (K p.2)) (Icc r T ×ˢ S) := by
  let e := stdOrthonormalBasis ℝ E
  let f (i j : Fin (Module.finrank ℝ E)) (h : H) (y : Torus2) := inner ℝ (e j) (K h y (e i))
  have hf (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : H × Cover => f i j p.1 (torusProj p.2)) (D ×ˢ univ) :=
    (innerSL ℝ (e j)).contDiff.comp_contDiffOn
      ((ContinuousLinearMap.apply ℝ E (e i)).contDiff.comp_contDiffOn hK)
  have hslice (i j : Fin (Module.finrank ℝ E)) (h : H) (hh : h ∈ D) : f i j h ∈ testFunctions :=
    contDiff_torusSlice_of_contDiffOn (hf i j) hh
  have htest (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : H × Cover => (responseTestSlice (f i j p.1) : Torus2 → ℝ) (torusProj p.2))
      (D ×ˢ univ) := (hf i j).congr fun p hp => by
    rw [responseTestSlice, dite_eq_left (hslice _ _ _ hp.1)]
  have hcont (i j : Fin (Module.finrank ℝ E)) : ContinuousOn
      (fun p : ℝ × H => inner ℝ (w p.1 (responseTestSlice (f i j p.2))) (e i) • e j)
      (Icc r T ×ˢ S) :=
    ((continuousOn_responseTest hc hr hB hw (fun h => responseTestSlice (f i j h))
      hD hS hSD (htest i j)).inner (continuousOn_const (c := e i))).smul
      (continuousOn_const (c := e j))
  refine (continuousOn_finsetSum Finset.univ fun i _ =>
    continuousOn_finsetSum Finset.univ fun j _ => hcont i j).congr ?_
  intro p hp
  change pairKernel (w p.1) (K p.2) = ∑ i, ∑ j,
    inner ℝ (w p.1 (responseTestSlice (f i j p.2))) (e i) • e j
  rw [pairKernel_eq_sum_matrixTests _ _ (contDiff_torusSlice_of_contDiffOn hK (hSD hp.2))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [responseTestSlice, dite_eq_left (hslice _ _ _ (hSD hp.2))]
  rfl

/-- Internal (#100; H5 positive-window continuity). Integrate a continuous planar
parameter family on a compact source interval with a moving lower endpoint. -/
private theorem continuous_responsePrimitive {r₀ b T : ℝ} (hr₀b : r₀ ≤ b) (hb : b ≤ T)
    {C : Set Cover} (hC : IsCompact C) {G : ℝ × (ℝ × Cover) → E}
    (hG : ContinuousOn G (Icc r₀ T ×ˢ (Icc b T ×ˢ C))) :
    Continuous (fun p : Icc r₀ b × (Icc b T × C) =>
      ∫ s in (p.1 : ℝ)..T, G (s, p.2.1, p.2.2)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let X := Icc r₀ b × (Icc b T × C)
  let time (p : X) : ℝ := p.1
  let term (p : X) : ℝ × Cover := (p.2.1, p.2.2)
  have htime : Continuous time := continuous_subtype_val.comp continuous_fst
  have hterm : Continuous term :=
    (continuous_subtype_val.prodMap continuous_subtype_val).comp continuous_snd
  let clamp (s : ℝ) := max r₀ (min s T)
  have hclamp : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hclamp_mem (s : ℝ) : clamp s ∈ Icc r₀ T :=
    ⟨le_max_left _ _, max_le (hr₀b.trans hb) (min_le_right _ _)⟩
  let integrand (p : X) (s : ℝ) := G (clamp s, term p)
  have hIntegrand : Continuous (Function.uncurry integrand) :=
    hG.comp_continuous ((hclamp.comp continuous_snd).prodMk
      (hterm.comp continuous_fst)) fun p => ⟨hclamp_mem p.2, p.1.2.1.2, p.1.2.2.2⟩
  let : CompactSpace (Icc r₀ b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let : CompactSpace (Icc b T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let : CompactSpace X := by dsimp [X]; infer_instance
  have hIntegral : Continuous (fun p : X => ∫ s in T..time p, integrand p s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hIntegrand htime
  refine hIntegral.neg.congr fun p => ?_
  change -(∫ s in T..time p, integrand p s) = ∫ s in (p.1 : ℝ)..T, G (s, p.2.1, p.2.2)
  rw [intervalIntegral.integral_symm (f := integrand p) (time p) T, neg_neg]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le (p.1.2.2.trans hb)] at hs
  have he : clamp s = s := by
    dsimp [clamp]
    rw [min_eq_left hs.2, max_eq_right (p.1.2.1.trans hs.1)]
  simp only [integrand, he, term]

/-- Internal (#100; H5 positive-window continuity). The exact raw integrals are jointly
continuous on compact terminal slabs bounded away from the zero source face. -/
private theorem continuous_responseWeightedIntegral {w : ℝ → TestDual E}
    (hc : ∀ φ : testFunctions, Continuous (fun s : ℝ≥0 => w s φ))
    {L : ℝ → (Torus2 → E) → Torus2 → E} {K : Kernel E} {T : ℝ}
    (hK : IsFundamentalSolOn L T K) {r₀ b B : ℝ} (hr₀ : 0 < r₀) (hr₀b : r₀ ≤ b) (hb : b ≤ T)
    {k : ℕ} (hB : 0 ≤ B) (hw : ∀ s ∈ Icc r₀ T, ∀ φ : testFunctions, ‖w s φ‖ ≤ B * cNorm k φ)
    {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {C : Set Cover} (hC : IsCompact C) :
    Continuous (fun p : Icc r₀ b × (Icc b T × C) =>
      noisePathIntegral w (fun s y => a (p.2.1 - s) • K s y p.2.1 (torusProj p.2.2))
        p.1 p.2.1) := by
  let X := Icc r₀ b × (Icc b T × C)
  let H := ℝ × (ℝ × Cover)
  let D : Set H := Ioi (0 : ℝ) ×ˢ (Iic T ×ˢ univ)
  let S : Set H := Icc r₀ T ×ˢ (Icc b T ×ˢ C)
  let F (p : H) := Proofs.zeroExtendedLagKernel K a p.2.1 (torusProj p.2.2) p.1
  let G (p : H) := torusTimeDeriv (Proofs.zeroExtendedLagKernel K a p.2.1 (torusProj p.2.2)) p.1
  have hD : UniqueDiffOn ℝ D :=
    isOpen_Ioi.uniqueDiffOn.prod ((uniqueDiffOn_Iic T).prod uniqueDiffOn_univ)
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod hC)
  have hSD : S ⊆ D := fun _ p => ⟨hr₀.trans_le p.1.1, ⟨p.2.1.2, mem_univ _⟩⟩
  have hdiag : Continuous (fun p : H => (p.1, p)) := continuous_fst.prodMk continuous_id
  have hm (p : H) (hp : p ∈ S) : (p.1, p) ∈ Icc r₀ T ×ˢ S := ⟨hp.1, hp⟩
  have hFs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : H × Cover => F p.1 (torusProj p.2))
      (D ×ˢ univ) := Proofs.contDiffOn_zeroExtendedLagKernel hK ha hδ ha₀
  have hGs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : H × Cover => G p.1 (torusProj p.2))
      (D ×ˢ univ) := Proofs.contDiffOn_sourceDeriv_zeroExtendedLagKernel hK ha hδ ha₀
  have hPair (J : H → Torus2 → E →L[ℝ] E)
      (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : H × Cover => J p.1 (torusProj p.2)) (D ×ˢ univ)) :
      ContinuousOn (fun p : H => pairKernel (w p.1) (J p)) S := by
    have hj : ContinuousOn (fun p : ℝ × H => pairKernel (w p.1) (J p.2)) (Icc r₀ T ×ˢ S) :=
      continuousOn_responsePair (w := w) hc hr₀.le hB hw J hD hS hSD hJ
    exact hj.comp (f := fun p : H => (p.1, p)) (s := S) hdiag.continuousOn hm
  have hF := hPair F hFs
  have hG := hPair G hGs
  let arg (p : X) : H := (p.1, p.2.1, p.2.2)
  have harg : Continuous arg := continuous_subtype_val.prodMap
    (continuous_subtype_val.prodMap continuous_subtype_val)
  have hEnd : Continuous (fun p : X => pairKernel (w (arg p).1) (F (arg p))) :=
    hF.comp_continuous harg fun p => ⟨⟨p.1.2.1, p.1.2.2.trans hb⟩, p.2.1.2, p.2.2.2⟩
  have hInt : Continuous (fun p : X => ∫ s in (p.1 : ℝ)..T, pairKernel (w s)
      (G (s, p.2.1, p.2.2))) := continuous_responsePrimitive hr₀b hb hC hG
  refine (hEnd.neg.sub hInt).congr fun p => ?_
  exact (Proofs.noisePathIntegral_eq_fixedUpper_zeroExtendedLagKernel (T := T) w K hδ ha₀
    (p.1.2.2.trans p.2.1.2.1) p.2.1.2.2 (torusProj p.2.2)).symm

end PathwiseContinuity

section WeightedLimits

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (#100; H5 lower cutoffs). Positive cutoffs cofinal at zero. -/
@[expose] noncomputable def restartResponseCut (n : ℕ) : ℝ≥0 := 1 / (n + 1)

/-- Internal (#100; H5 lower cutoffs). The approximating lower cutoffs stay positive. -/
private theorem restartResponseCut_pos (n : ℕ) : 0 < (restartResponseCut n : ℝ) := by
  simp only [restartResponseCut, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  positivity

/-- Internal (#100; H5 lower cutoffs). The cutoffs tend to zero from above. -/
private theorem tendsto_restartResponseCut :
    Tendsto (fun n => (restartResponseCut n : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨?_, Eventually.of_forall restartResponseCut_pos⟩
  simpa only [restartResponseCut, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
    NNReal.coe_one] using tendsto_one_div_add_atTop_nhds_zero_nat

/-- Internal (#100; H5 weighted response). Take the limit of the measurable positive windows
with zero fallback where the sequence does not converge. -/
@[expose] noncomputable def restartWeightedResponse (K : X → Kernel E) (cap : X → ℝ≥0)
    (ρ a : ℝ → ℝ) : (X × ℝ≥0 × Torus2) × TestedWienerPath E → E :=
  restartLimitKernel fun n => restartWeightedWindow K cap ρ a (restartResponseCut n)

/-- Internal (#100; H5 weighted response). The lower-cutoff sequence gives a jointly
measurable weighted field for every measurable kernel family. -/
theorem measurable_restartWeightedResponse [MeasurableSpace X]
    {K : X → Kernel E} {cap : X → ℝ≥0} (hcap : Measurable cap)
    (hKm : Measurable[_, borel _] (fun z : X × ℝ × Torus2 × ℝ × Torus2 =>
      K z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2))
    {L : X → ℝ → (Torus2 → E) → Torus2 → E}
    (hK : ∀ b, IsFundamentalSolOn (L b) (cap b) (K b))
    {ρ a : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0) :
    Measurable[_, borel E] (restartWeightedResponse K cap ρ a) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact measurable_restartLimitKernel fun n =>
    measurable_restartWeightedWindow hcap hKm hK hρ ha hδ ha₀ (restartResponseCut_pos n)

/-- Internal (#100; H5 weighted response). Both convergence and the fallback value depend
only on the observed prefix. -/
theorem restartWeightedResponse_congr (K : X → Kernel E) (cap : X → ℝ≥0) (ρ a : ℝ → ℝ)
    (z : X × ℝ≥0 × Torus2) {x x' : TestedWienerPath E}
    (h : ∀ i : ℝ≥0 × testFunctions × E, i.1 ≤ z.2.1 → x i = x' i) :
    restartWeightedResponse K cap ρ a (z, x) = restartWeightedResponse K cap ρ a (z, x') := by
  classical
  unfold restartWeightedResponse
  change (if ∃ v, Tendsto (fun n => restartWeightedWindow K cap ρ a (restartResponseCut n)
    (z, x)) atTop (𝓝 v) then limUnder atTop (fun n => restartWeightedWindow K cap ρ a
    (restartResponseCut n) (z, x)) else 0) = _
  rw [show (fun n => restartWeightedWindow K cap ρ a (restartResponseCut n) (z, x)) =
      (fun n => restartWeightedWindow K cap ρ a (restartResponseCut n) (z, x')) from
    funext fun n => restartWeightedWindow_congr K cap ρ a _ z h]
  rfl

/-- Internal (#100; H5 weighted response). A genuine lower-cutoff limit determines the
value of the measurable response at its exact terminal point. -/
theorem restartWeightedResponse_eq_of_tendsto [MeasurableSpace X]
    (K : X → Kernel E) (cap : X → ℝ≥0)
    {ρ a : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ha₀ : a 0 = 0)
    (z : X × ℝ≥0 × Torus2) (ht₀ : 0 < z.2.1) (ht : z.2.1 ≤ cap z.1)
    {Ω : Type*} (W : Ω → ℝ → TestDual E) (sample : Ω)
    (hw : ∀ s : ℝ≥0, IsDistribution (W sample (s : ℝ)))
    (hc : ∀ φ : testFunctions, Continuous (fun s : ℝ≥0 => W sample (s : ℝ) φ)) {v : E}
    (h : Tendsto (fun r => noisePathIntegral (W sample)
      (fun s y => a ((z.2.1 : ℝ) - s) • K z.1 s y z.2.1 z.2.2) r z.2.1)
      (𝓝[>] (0 : ℝ)) (𝓝 v)) :
    restartWeightedResponse K cap ρ a (z, testedWienerPath W sample) = v := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply restartLimitKernel_eq_of_tendsto
  refine (h.comp tendsto_restartResponseCut).congr' ?_
  filter_upwards [tendsto_restartResponseCut.eventually
    (Ioc_mem_nhdsGT (NNReal.coe_pos.mpr ht₀))] with n hn
  exact (restartWeightedWindow_eq K cap hρ ha₀ (restartResponseCut_pos n) z
    (NNReal.coe_le_coe.mp hn.2) ht W sample hw hc).symm

/-- Internal (#100; H5 convergence event). Check the Cauchy bounds simultaneously at all
rational lower cutoffs and at the rational terminal coordinates of each positive slab. -/
private def restartWeightedCauchy (K : X → Kernel E) (cap : X → ℝ≥0) (ρ a : ℝ → ℝ) :
    Set (X × TestedWienerPath E) :=
  {z | ∀ k l : ℕ, ∃ N : ℕ, ∀ (r r' t : ℚ) (ξ : Fin 2 → ℚ),
    (r : ℝ) ∈ Ioo 0 (min (restartResponseCut k : ℝ) (restartResponseCut N : ℝ)) →
    (r' : ℝ) ∈ Ioo 0 (min (restartResponseCut k : ℝ) (restartResponseCut N : ℝ)) →
    (t : ℝ) ∈ Ioc (restartResponseCut k : ℝ) (cap z.1 : ℝ) →
    let x := torusProj (fun j => (ξ j : ℝ))
    dist (restartWeightedWindow K cap ρ a (r : ℝ).toNNReal
      ((z.1, (t : ℝ).toNNReal, x), z.2))
      (restartWeightedWindow K cap ρ a (r' : ℝ).toNNReal ((z.1, (t : ℝ).toNNReal, x), z.2)) ≤
        (restartResponseCut l : ℝ)}

/-- Internal (#100; H5 convergence event). The rational Cauchy bounds are measurable. -/
private theorem measurableSet_restartWeightedCauchy [MeasurableSpace X]
    {K : X → Kernel E} {cap : X → ℝ≥0} (hcap : Measurable cap)
    (hKm : Measurable[_, borel _] (fun z : X × ℝ × Torus2 × ℝ × Torus2 =>
      K z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2))
    {L : X → ℝ → (Torus2 → E) → Torus2 → E}
    (hK : ∀ b, IsFundamentalSolOn (L b) (cap b) (K b))
    {ρ a : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0) :
    MeasurableSet (restartWeightedCauchy K cap ρ a) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  simp only [restartWeightedCauchy, ofPred_forall, ofPred_exists]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun l =>
    MeasurableSet.iUnion fun N => MeasurableSet.iInter fun r => MeasurableSet.iInter fun r' =>
    MeasurableSet.iInter fun t => MeasurableSet.iInter fun ξ =>
    MeasurableSet.iInter fun hr => MeasurableSet.iInter fun hr' => ?_
  let x := torusProj (fun j => (ξ j : ℝ))
  let param (z : X × TestedWienerPath E) := ((z.1, (t : ℝ).toNNReal, x), z.2)
  have hp : Measurable param :=
    (measurable_fst.prodMk (measurable_const.prodMk measurable_const)).prodMk measurable_snd
  have hm (u : ℝ) (hu : 0 < u) : Measurable (fun z =>
      restartWeightedWindow K cap ρ a u.toNNReal (param z)) :=
    (measurable_restartWeightedWindow hcap hKm hK hρ ha hδ ha₀
      (by rw [Real.coe_toNNReal _ hu.le]; exact hu)).comp hp
  have ht : MeasurableSet {z : X × TestedWienerPath E |
      (t : ℝ) ∈ Ioc (restartResponseCut k : ℝ) (cap z.1 : ℝ)} :=
    (measurableSet_lt measurable_const measurable_const).inter
      (measurableSet_le measurable_const (hcap.comp measurable_fst).coe_nnreal_real)
  have h := ht.compl.union (measurableSet_le ((hm r hr.1).dist (hm r' hr'.1))
    (measurable_const (a := (restartResponseCut l : ℝ))))
  convert h using 1
  ext z
  exact imp_iff_not_or

/-- Internal (#100; H5 convergence event). The raw regulated response with a positive
lower cutoff, on lifted terminal coordinates. -/
private noncomputable def responseRawIntegral (K : Kernel E) (a : ℝ → ℝ)
    (w : ℝ → TestDual E) (r : ℝ) (z : ℝ × Cover) : E :=
  noisePathIntegral w (fun s y => a (z.1 - s) • K s y z.1 (torusProj z.2)) r z.1

/-- Internal (#100; H5 convergence event). The landed lower-cutoff limit implies the
measurable Cauchy tests on a section with frozen state. -/
private theorem ae_restartWeightedCauchy {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}
    (hW : IsCylindricalWiener 𝓕 P W) (K : X → Kernel E) (cap : X → ℝ≥0) (b : X)
    (hT : 0 < (cap b : ℝ)) {L : ℝ → (Torus2 → E) → Torus2 → E}
    (hK : IsFundamentalSolOn L (cap b) (K b))
    (hComp : ∀ {s r t : ℝ}, 0 < s → s < r → r < t → t ≤ cap b → ∀ y x,
      K b s y t x = ∫ z, (K b r z t x).comp (K b s y r z))
    (hBound : ∀ b₀ ∈ Ioc (0 : ℝ) (cap b : ℝ), ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b₀ (cap b : ℝ) → δ ≤ t - s →
        ∀ x y : Torus2, ‖K b s y t x‖ ≤ M)
    {ρ a : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0) :
    ∀ᵐ sample ∂P, (b, testedWienerPath W sample) ∈ restartWeightedCauchy K cap ρ a := by
  filter_upwards [Proofs.ae_exists_smooth_limit_weightedNoisePathIntegral
    hW hT hK hComp hBound a ha hδ ha₀] with sample hSample
  obtain ⟨U, _, hU⟩ := hSample
  intro k l
  let d := (restartResponseCut k : ℝ)
  by_cases hd : d ≤ (cap b : ℝ)
  swap
  · exact ⟨0, fun _ _ _ _ _ _ ht => False.elim (hd (ht.1.le.trans ht.2))⟩
  have hd₀ : 0 < d := restartResponseCut_pos k
  let M := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × Cover) E
    (fun _ => (0 : ℝ × Cover))
  have hU₀ : TendstoUniformlyOn (responseRawIntegral (K b) a (W sample)) U
      (𝓝[>] (0 : ℝ)) (Icc d (cap b : ℝ) ×ˢ univ) := by
    change TendstoUniformlyOn (fun (r : ℝ) (z : ℝ × Cover) =>
        responseRawIntegral (K b) a (W sample) r z)
      (fun x => U x) (𝓝[>] (0 : ℝ)) (Icc d (cap b : ℝ) ×ˢ univ)
    simpa only [M, Function.comp_def, ContinuousMultilinearMap.apply_apply,
      iteratedFDerivWithin_zero_apply, responseRawIntegral] using
      M.uniformContinuous.comp_tendstoUniformlyOn (hU d ⟨hd₀, hd⟩ 0)
  let ε := (restartResponseCut l : ℝ)
  have hClose := Metric.tendstoUniformlyOn_iff.mp hU₀ (ε / 2)
    (half_pos (restartResponseCut_pos l))
  obtain ⟨d', hd', hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hClose
  obtain ⟨N, hN⟩ := (tendsto_restartResponseCut.eventually
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd'))).exists
  refine ⟨N, fun r r' t ξ hr hr' ht => ?_⟩
  let z : ℝ × Cover := (t, fun j => (ξ j : ℝ))
  have hzc : z ∈ Icc d (cap b : ℝ) ×ˢ (univ : Set Cover) := ⟨⟨ht.1.le, ht.2⟩, mem_univ _⟩
  have hrr (u : ℚ) (hu : (u : ℝ) ∈ Ioo 0 (min d (restartResponseCut N : ℝ))) :
      dist (responseRawIntegral (K b) a (W sample) u z) (U z) < ε / 2 := by
    rw [dist_comm]
    exact hsmall ⟨hu.1, (hu.2.trans_le (min_le_right _ _)).trans (show _ < d' from hN)⟩ z hzc
  have hWindow (u : ℚ) (hu : (u : ℝ) ∈ Ioo 0 (min d (restartResponseCut N : ℝ))) :
      restartWeightedWindow K cap ρ a (u : ℝ).toNNReal
        ((b, (t : ℝ).toNNReal, torusProj z.2), testedWienerPath W sample) =
        responseRawIntegral (K b) a (W sample) u z := by
    have ht₀ : 0 ≤ (t : ℝ) := (hd₀.trans ht.1).le
    have hu₀ : 0 ≤ (u : ℝ) := hu.1.le
    have he := restartWeightedWindow_eq K cap hρ (ha₀ 0 ⟨le_rfl, hδ.le⟩)
      (r := (u : ℝ).toNNReal) (by simpa only [Real.coe_toNNReal _ hu₀] using hu.1)
      (b, (t : ℝ).toNNReal, torusProj z.2)
      (Real.toNNReal_le_toNNReal ((hu.2.trans_le (min_le_left _ _)).trans ht.1).le)
      (by exact_mod_cast (show ((t : ℝ).toNNReal : ℝ) ≤ (cap b : ℝ) by
        simpa only [Real.coe_toNNReal _ ht₀] using ht.2)) W sample (hW.isDistribution_apply sample)
      (hW.continuous sample)
    simpa only [responseRawIntegral, z, Real.coe_toNNReal _ ht₀, Real.coe_toNNReal _ hu₀] using he
  change dist (restartWeightedWindow K cap ρ a (r : ℝ).toNNReal
      ((b, (t : ℝ).toNNReal, torusProj z.2), testedWienerPath W sample))
      (restartWeightedWindow K cap ρ a (r' : ℝ).toNNReal
        ((b, (t : ℝ).toNNReal, torusProj z.2), testedWienerPath W sample)) ≤ ε
  rw [hWindow r hr, hWindow r' hr']
  exact (dist_triangle _ (U z) _).trans ((add_lt_add (hrr r hr)
    (by rw [dist_comm]; exact hrr r' hr')).le.trans_eq (by ring))

/-- Internal (#100; H5 convergence event). Approximate a real endpoint from below by
rationals that stay above a prescribed strictly smaller bound. -/
private theorem response_exists_ratSeq {l t : ℝ} (h : l < t) :
    ∃ u : ℕ → ℚ, (∀ n, (u n : ℝ) ∈ Ioo l t) ∧
      Tendsto (fun n => (u n : ℝ)) atTop (𝓝 t) := by
  obtain ⟨v, _, hv, hlim⟩ := Real.exists_seq_rat_strictMono_tendsto t
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (Ioi_mem_nhds h))
  refine ⟨fun n => v (n + N), fun n => ⟨hN _ (Nat.le_add_left _ _), hv _⟩, ?_⟩
  exact hlim.comp (tendsto_add_atTop_nat N)

/-- Internal (#100; H5 convergence event). On a regular path, the rational tests imply the
same bound for all lower cutoffs and all terminal parameters in the slab. -/
private theorem responseRaw_cauchy_bound {K : X → Kernel E} {cap : X → ℝ≥0} {b : X}
    {L : ℝ → (Torus2 → E) → Torus2 → E} (hK : IsFundamentalSolOn L (cap b) (K b))
    {ρ a : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {Ω : Type*} (W : Ω → ℝ → TestDual E) (sample : Ω)
    (hC : (b, testedWienerPath W sample) ∈ restartWeightedCauchy K cap ρ a)
    (hw : ∀ s : ℝ≥0, IsDistribution (W sample (s : ℝ)))
    (hc : ∀ φ : testFunctions, Continuous (fun s : ℝ≥0 => W sample (s : ℝ) φ))
    {k₀ : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hwb : ∀ s ∈ Icc (0 : ℝ) (cap b : ℝ), ∀ φ : testFunctions,
      ‖W sample s φ‖ ≤ B * cNorm k₀ φ) (k l : ℕ) :
    ∃ N : ℕ, ∀ {r r' t : ℝ},
      r ∈ Ioo 0 (min (restartResponseCut k : ℝ) (restartResponseCut N : ℝ)) →
      r' ∈ Ioo 0 (min (restartResponseCut k : ℝ) (restartResponseCut N : ℝ)) →
      t ∈ Ioc (restartResponseCut k : ℝ) (cap b : ℝ) → ∀ ξ : Cover,
      dist (responseRawIntegral (K b) a (W sample) r (t, ξ))
        (responseRawIntegral (K b) a (W sample) r' (t, ξ)) ≤ (restartResponseCut l : ℝ) := by
  obtain ⟨N, hN⟩ := hC k l
  refine ⟨N, fun {r r' t} hr hr' ht ξ => ?_⟩
  let d := (restartResponseCut k : ℝ)
  let r₀ := min r r' / 2
  have hr₀ : 0 < r₀ := half_pos (lt_min hr.1 hr'.1)
  have hrr : r < d := hr.2.trans_le (min_le_left _ _)
  have hrr' : r' < d := hr'.2.trans_le (min_le_left _ _)
  have hr₁ : r₀ < r := (half_lt_self (lt_min hr.1 hr'.1)).trans_le (min_le_left _ _)
  have hr₂ : r₀ < r' := (half_lt_self (lt_min hr.1 hr'.1)).trans_le (min_le_right _ _)
  let C : Set Cover := Icc (ξ - 1) ξ
  let A := Icc r₀ d × (Icc d (cap b : ℝ) × C)
  have hCont : Continuous
      (fun z : A => responseRawIntegral (K b) a (W sample) z.1 (z.2.1, z.2.2)) :=
    continuous_responseWeightedIntegral hc hK hr₀ (hr₁.trans hrr).le (ht.1.le.trans ht.2) hB
      (fun s hs => hwb s ⟨hr₀.le.trans hs.1, hs.2⟩) ha hδ ha₀ isCompact_Icc
  obtain ⟨u, hu, hlu⟩ := response_exists_ratSeq hr₁
  obtain ⟨v, hv, hlv⟩ := response_exists_ratSeq hr₂
  obtain ⟨τ, hτ, hlτ⟩ := response_exists_ratSeq ht.1
  have hξ (j : Fin 2) : ξ j - 1 < ξ j := by linarith
  choose η hη hlη using fun j => response_exists_ratSeq (hξ j)
  let space (n : ℕ) : C := ⟨fun j => (η j n : ℝ),
    ⟨fun j => (hη j n).1.le, fun j => (hη j n).2.le⟩⟩
  let ξ₀ : C := ⟨ξ, ⟨fun j => (hξ j).le, le_rfl⟩⟩
  have hspace : Tendsto space atTop (𝓝 ξ₀) :=
    tendsto_subtype_rng.2 (tendsto_pi_nhds.2 hlη)
  let term (n : ℕ) : Icc d (cap b : ℝ) × C :=
    (⟨τ n, ⟨(hτ n).1.le, (hτ n).2.le.trans ht.2⟩⟩, space n)
  let term₀ : Icc d (cap b : ℝ) × C := (⟨t, ⟨ht.1.le, ht.2⟩⟩, ξ₀)
  have hterm : Tendsto term atTop (𝓝 term₀) := (tendsto_subtype_rng.2 hlτ).prodMk_nhds hspace
  let U (n : ℕ) : A := (⟨u n, ⟨(hu n).1.le, (hu n).2.le.trans hrr.le⟩⟩, term n)
  let V (n : ℕ) : A := (⟨v n, ⟨(hv n).1.le, (hv n).2.le.trans hrr'.le⟩⟩, term n)
  let U₀ : A := (⟨r, ⟨hr₁.le, hrr.le⟩⟩, term₀)
  let V₀ : A := (⟨r', ⟨hr₂.le, hrr'.le⟩⟩, term₀)
  have hU := (hCont.tendsto U₀).comp (show Tendsto U atTop (𝓝 U₀) from
    (tendsto_subtype_rng.2 hlu).prodMk_nhds hterm)
  have hV := (hCont.tendsto V₀).comp (show Tendsto V atTop (𝓝 V₀) from
    (tendsto_subtype_rng.2 hlv).prodMk_nhds hterm)
  refine le_of_tendsto' (hU.dist hV) fun n => ?_
  have hUn : (u n : ℝ) ∈ Ioo 0 (min d (restartResponseCut N : ℝ)) :=
    ⟨hr₀.trans (hu n).1, (hu n).2.trans hr.2⟩
  have hVn : (v n : ℝ) ∈ Ioo 0 (min d (restartResponseCut N : ℝ)) :=
    ⟨hr₀.trans (hv n).1, (hv n).2.trans hr'.2⟩
  have hTn : (τ n : ℝ) ∈ Ioc d (cap b : ℝ) := ⟨(hτ n).1, (hτ n).2.le.trans ht.2⟩
  have htn₀ : 0 ≤ (τ n : ℝ) := ((restartResponseCut_pos k).trans hTn.1).le
  have hEq (q : ℚ) (hq : (q : ℝ) ∈ Ioo 0 (min d (restartResponseCut N : ℝ))) :
      restartWeightedWindow K cap ρ a (q : ℝ).toNNReal
        ((b, (τ n : ℝ).toNNReal, torusProj (space n)), testedWienerPath W sample) =
      noisePathIntegral (W sample)
        (fun s y => a ((τ n : ℝ) - s) • K b s y (τ n) (torusProj (space n))) q (τ n) := by
    have hPos : 0 < ((q : ℝ).toNNReal : ℝ) := by rw [Real.coe_toNNReal _ hq.1.le]; exact hq.1
    have hle : (τ n : ℝ).toNNReal ≤ cap b := by
      apply NNReal.coe_le_coe.mp
      rw [Real.coe_toNNReal _ htn₀]
      exact hTn.2
    have he := restartWeightedWindow_eq K cap hρ (ha₀ 0 ⟨le_rfl, hδ.le⟩) hPos
      (b, (τ n : ℝ).toNNReal, torusProj (space n))
      (Real.toNNReal_le_toNNReal ((hq.2.trans_le (min_le_left _ _)).trans hTn.1).le)
      hle W sample hw hc
    simpa only [Real.coe_toNNReal _ htn₀, Real.coe_toNNReal _ hq.1.le] using he
  change dist (responseRawIntegral (K b) a (W sample) (u n) (τ n, space n))
    (responseRawIntegral (K b) a (W sample) (v n) (τ n, space n)) ≤ _
  rw [responseRawIntegral, responseRawIntegral, ← hEq _ hUn, ← hEq _ hVn]
  exact hN (u n) (v n) (τ n) (fun j => η j n) hUn hVn hTn

/-- Internal (#100; H5 convergence event). The real bounds give uniform convergence
on every positive terminal slab. -/
private theorem responseRaw_uniformLimit {K : X → Kernel E} {cap : X → ℝ≥0} {b : X}
    {L : ℝ → (Torus2 → E) → Torus2 → E} (hK : IsFundamentalSolOn L (cap b) (K b))
    {ρ a : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {Ω : Type*} (W : Ω → ℝ → TestDual E) (sample : Ω)
    (hC : (b, testedWienerPath W sample) ∈ restartWeightedCauchy K cap ρ a)
    (hw : ∀ s : ℝ≥0, IsDistribution (W sample (s : ℝ)))
    (hc : ∀ φ : testFunctions, Continuous (fun s : ℝ≥0 => W sample (s : ℝ) φ))
    {k₀ : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hwb : ∀ s ∈ Icc (0 : ℝ) (cap b : ℝ), ∀ φ : testFunctions,
      ‖W sample s φ‖ ≤ B * cNorm k₀ φ) (k : ℕ) :
    let F := responseRawIntegral (K b) a (W sample)
    TendstoUniformlyOn F (fun z => limUnder (𝓝[>] (0 : ℝ)) (fun r => F r z)) (𝓝[>] (0 : ℝ))
      (Ioc (restartResponseCut k : ℝ) (cap b : ℝ) ×ˢ univ) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let F := responseRawIntegral (K b) a (W sample)
  let P := Ioc (restartResponseCut k : ℝ) (cap b : ℝ) ×ˢ (univ : Set Cover)
  have hCau : UniformCauchySeqOn F (𝓝[>] (0 : ℝ)) P := by
    intro u hu
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.mp hu
    obtain ⟨l, hl⟩ := (tendsto_restartResponseCut.eventually
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε))).exists
    obtain ⟨N, hN⟩ := responseRaw_cauchy_bound hK hρ ha hδ ha₀ W sample hC hw hc hB hwb k l
    let d := min (restartResponseCut k : ℝ) (restartResponseCut N : ℝ)
    have hd : 0 < d := lt_min (restartResponseCut_pos k) (restartResponseCut_pos N)
    have hn : Ioo (0 : ℝ) d ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hd
    filter_upwards [prod_mem_prod hn hn] with p hp z hz
    exact hεu ((hN hp.1 hp.2 hz.1 z.2).trans_lt hl)
  exact hCau.tendstoUniformlyOn_of_tendsto fun z hz => by
    obtain ⟨v, hv⟩ := cauchy_map_iff_exists_tendsto.mp (hCau.cauchy_map hz)
    rw [hv.limUnder_eq]
    exact hv

/-- Internal (#100; H5 positive-window continuity). A fixed positive window is continuous
on a compact spatial subset of the cover. -/
private theorem continuousOn_responseRaw_spatial {w : ℝ → TestDual E}
    (hc : ∀ φ : testFunctions, Continuous (fun s : ℝ≥0 => w s φ))
    {L : ℝ → (Torus2 → E) → Torus2 → E} {K : Kernel E} {T : ℝ}
    (hK : IsFundamentalSolOn L T K) {r t B : ℝ} (hr : 0 < r) (hrt : r ≤ t) (ht : t ≤ T)
    {k : ℕ} (hB : 0 ≤ B) (hw : ∀ s ∈ Icc r T, ∀ φ : testFunctions, ‖w s φ‖ ≤ B * cNorm k φ)
    {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0) {C : Set Cover} (hC : IsCompact C) :
    ContinuousOn (fun ξ => responseRawIntegral K a w r (t, ξ)) C := by
  rw [continuousOn_iff_continuous_domRestrict]
  let D := Icc r t × (Icc t T × C)
  let arg (x : C) : D := (⟨r, le_rfl, hrt⟩, ⟨t, le_rfl, ht⟩, x)
  have harg : Continuous arg := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hRaw : Continuous (fun p : D => responseRawIntegral K a w p.1 (p.2.1, p.2.2)) :=
    continuous_responseWeightedIntegral hc hK hr hrt ht hB hw ha hδ ha₀ hC
  change Continuous ((fun p : D => responseRawIntegral K a w p.1 (p.2.1, p.2.2)) ∘ arg)
  exact hRaw.comp harg

/-- Internal (#100; H5 convergence event). Spatial continuity and the exact value of the
measurable response follow at each positive terminal time on the event. -/
private theorem responseWeighted_identification [MeasurableSpace X]
    {K : X → Kernel E} {cap : X → ℝ≥0} {b : X} (hcap : cap b ≤ 1)
    {L : ℝ → (Torus2 → E) → Torus2 → E} (hK : IsFundamentalSolOn L (cap b) (K b))
    {ρ a : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {δ : ℝ} (hδ : 0 < δ) (ha₀ : ∀ u ∈ Icc 0 δ, a u = 0)
    {Ω : Type*} (W : Ω → ℝ → TestDual E) (sample : Ω)
    (hMode : testedWienerPath W sample ∈ responseModeBound)
    (hC : (b, testedWienerPath W sample) ∈ restartWeightedCauchy K cap ρ a)
    (hw : ∀ s : ℝ≥0, IsDistribution (W sample (s : ℝ)))
    (hc : ∀ φ : testFunctions, Continuous (fun s : ℝ≥0 => W sample (s : ℝ) φ))
    {t : ℝ≥0} (ht₀ : 0 < t) (ht : t ≤ cap b) :
    Continuous (fun y => restartWeightedResponse K cap ρ a ((b, t, y), testedWienerPath W sample)) ∧
    ∀ y, restartWeightedResponse K cap ρ a ((b, t, y), testedWienerPath W sample) =
      pathwiseResponse (W sample) (fun s x => a ((t : ℝ) - s) • K b s x t y) t := by
  obtain ⟨k₀, B, hB, hb⟩ := response_uniformDistributionBound W sample hMode hw hc
  let T := (cap b : ℝ)
  have hwb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (φ : testFunctions) :
      ‖W sample s φ‖ ≤ B * cNorm k₀ φ := by
    have hs₁ : s.toNNReal ≤ 1 := by
      apply NNReal.coe_le_coe.mp
      rw [Real.coe_toNNReal _ hs.1]
      exact hs.2.trans (NNReal.coe_le_coe.mpr hcap)
    simpa only [Real.coe_toNNReal _ hs.1] using hb s.toNNReal hs₁ φ
  obtain ⟨k, hk⟩ := (tendsto_restartResponseCut.eventually
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (NNReal.coe_pos.mpr ht₀)))).exists
  let d := (restartResponseCut k : ℝ)
  let F := responseRawIntegral (K b) a (W sample)
  let f (z : ℝ × Cover) := limUnder (𝓝[>] (0 : ℝ)) (fun r => F r z)
  have hdt : d < (t : ℝ) := hk
  have htT : (t : ℝ) ≤ T := NNReal.coe_le_coe.mpr ht
  have hU : TendstoUniformlyOn F f (𝓝[>] (0 : ℝ)) (Ioc d T ×ˢ univ) :=
    responseRaw_uniformLimit hK hρ ha hδ ha₀ W sample hC hw hc hB hwb k
  let U (y : Torus2) := restartWeightedResponse K cap ρ a ((b, t, y), testedWienerPath W sample)
  have he (ξ : Cover) : U (torusProj ξ) = f (t, ξ) := by
    have hz : ((t : ℝ), ξ) ∈ Ioc d T ×ˢ (univ : Set Cover) := ⟨⟨hdt, htT⟩, mem_univ _⟩
    have hlim : Tendsto (fun r => F r (t, ξ)) (𝓝[>] (0 : ℝ)) (𝓝 (f (t, ξ))) :=
      hU.tendsto_at hz
    exact restartWeightedResponse_eq_of_tendsto K cap hρ (ha₀ 0 ⟨le_rfl, hδ.le⟩)
      (b, t, torusProj ξ) ht₀ ht W sample hw hc (v := f (t, ξ)) hlim
  refine ⟨?_, fun y => ?_⟩
  · apply continuous_of_continuous_comp_torusProj
    have hf : Continuous (fun ξ : Cover => f (t, ξ)) := by
      refine continuous_iff_continuousAt.2 fun ξ => ?_
      let C := Metric.closedBall ξ 1
      have hC' : IsCompact C := isCompact_closedBall ξ 1
      have hUC : TendstoUniformlyOn (fun r x => F r (t, x)) (fun x => f (t, x))
          (𝓝[>] (0 : ℝ)) C := (hU.comp (fun x => ((t : ℝ), x))).mono
            (fun _ _ => ⟨⟨hdt, htT⟩, mem_univ _⟩)
      have hF : ∀ᶠ r in 𝓝[>] (0 : ℝ), ContinuousOn (fun x => F r (t, x)) C := by
        filter_upwards [Ioc_mem_nhdsGT (restartResponseCut_pos k)] with r hr
        have hRestrict (s : ℝ) (hs : s ∈ Icc r T) (φ : testFunctions) :
            ‖W sample s φ‖ ≤ B * cNorm k₀ φ := hwb s ⟨hr.1.le.trans hs.1, hs.2⟩ φ
        exact continuousOn_responseRaw_spatial (w := W sample) hc hK hr.1 (hr.2.trans hdt.le)
          htT hB hRestrict ha hδ ha₀ hC'
      exact (hUC.continuousOn hF.frequently).continuousAt
        (Metric.closedBall_mem_nhds ξ (by norm_num))
    exact hf.congr fun ξ => (he ξ).symm
  · obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    rw [pathwiseResponse, ite_eq_left (NNReal.coe_pos.mpr ht₀)]
    exact he ξ

end WeightedLimits

section CutoffBands

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (#100; H5 cutoff bands). The scalar weight in a frozen linear block. -/
private noncomputable def responseBand (χ ρ : ℝ → ℝ) (m j : ℕ) (u : ℝ) : ℝ :=
  rhoEps ρ ((2 : ℝ) ^ m)⁻¹ u * dyadicCutoffN χ ((2 : ℝ) ^ j) u

/-- Internal (#100; H5 cutoff bands). The band weights are smooth. -/
private theorem contDiff_responseBand {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hρ : ρ ∈ mollifierClass) (m j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (responseBand χ ρ m j) :=
  (hρ.1.comp (contDiff_const.mul contDiff_id)).mul (hχ.1.comp (contDiff_const.mul contDiff_id))

/-- Internal (#100; H5 cutoff bands). Every band vanishes on the regulator's zero strip. -/
private theorem responseBand_zero {χ ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (m j : ℕ) :
    ∀ u ∈ Icc 0 (((2 : ℝ) ^ m)⁻¹ ^ 2), responseBand χ ρ m j u = 0 :=
  fun u hu => by
    rw [responseBand, rhoEps_eq_zero_of_mem_Icc_lag hρ (by positivity) hu, zero_mul]

/-- Internal (#100; H5 cutoff bands). Below the cap's first active band the frozen block is
zero on the entire restart window. -/
private theorem cutoffLinearBlock_eq_zero_below_cap {T : ℝ} (hT : 0 < T) (hShort : T ≤ 1 / 128)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (ρ : ℝ → ℝ) (K : Kernel E) (w : ℝ → TestDual E)
    {m j : ℕ} (hj : (2 : ℝ) ^ j < lowDyadicScale T) {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    cutoffLinearBlock K χ ρ w m j t x = 0 := by
  unfold cutoffLinearBlock pathwiseResponse
  rw [ite_eq_left ht.1]
  apply Tendsto.limUnder_eq
  refine (tendsto_const_nhds (x := (0 : E))).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT ht.1] with r hr
  have he : EqOn (fun s y => rhoEps ρ ((2 : ℝ) ^ m)⁻¹ (t - s) •
      dyadicKernel K χ ((2 : ℝ) ^ j) t x s y) (fun _ _ => 0) (Icc r t) := by
    intro s hs
    funext y
    have hLag : t - s ≤ T := (sub_le_self _ (hr.1.le.trans hs.1)).trans ht.2
    change rhoEps ρ ((2 : ℝ) ^ m)⁻¹ (t - s) • dyadicKernel K χ ((2 : ℝ) ^ j) t x s y = 0
    rw [dyadicKernel, dyadicCutoffN_eq_zero_of_lt_lowDyadicScale hχ hT hShort hLag hj,
      zero_smul, smul_zero]
  rw [noisePathIntegral_congr_of_eqOn_Icc w hr.2 he]
  simp [noisePathIntegral, pairKernel_zero]

/-- Internal (#100; H5 cutoff bands). Assemble a causal measured linear component and its
common measurable event from a family of fundamental solutions and their verification bounds. -/
private theorem exists_measurable_restartComponent [MeasurableSpace X]
    (cap : X → ℝ≥0) (K : X → Kernel E) (hcap : Measurable cap)
    (hKm : Measurable[_, borel _] (fun z : X × ℝ × Torus2 × ℝ × Torus2 =>
      K z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2))
    (hT : ∀ b, 0 < (cap b : ℝ) ∧ (cap b : ℝ) ≤ 1 / 128)
    {L : X → ℝ → (Torus2 → E) → Torus2 → E}
    (hK : ∀ b, IsFundamentalSolOn (L b) (cap b) (K b))
    (hComp : ∀ b {s r t : ℝ}, 0 < s → s < r → r < t → t ≤ cap b → ∀ y x,
      K b s y t x = ∫ z, (K b r z t x).comp (K b s y r z))
    (hBound : ∀ b, ∀ b₀ ∈ Ioc (0 : ℝ) (cap b : ℝ), ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b₀ (cap b : ℝ) → δ ≤ t - s →
        ∀ x y : Torus2, ‖K b s y t x‖ ≤ M)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass) :
    ∃ (F : ℕ → ℝ≥0 → X × TestedWienerPath E → TestDual E) (C : Set (X × TestedWienerPath E)),
      MeasurableSet C ∧
      (∀ m φ, Measurable[_, borel E] (fun z : ℝ≥0 × (X × TestedWienerPath E) => F m z.1 z.2 φ)) ∧
      (∀ m b x x' (t : ℝ≥0), (∀ i : ℝ≥0 × testFunctions × E, i.1 ≤ t → x i = x' i) →
        F m t (b, x) = F m t (b, x')) ∧
      (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}, IsCylindricalWiener 𝓕 P W →
        ∀ b, ∀ᵐ sample ∂P, (b, testedWienerPath W sample) ∈ C) ∧
      ∀ {Ω : Type*} (W : Ω → ℝ → TestDual E) (sample : Ω) (b : X),
        (b, testedWienerPath W sample) ∈ C →
        (∀ s : ℝ≥0, IsDistribution (W sample (s : ℝ))) →
        (∀ φ : testFunctions, Continuous (fun s : ℝ≥0 => W sample (s : ℝ) φ)) →
        ∀ m (t : ℝ≥0), 0 < t → t ≤ cap b →
          IsRepresentedBy (F m t (b, testedWienerPath W sample))
            (fun y => ∑ j ∈ cappedScales (cap b) (m + 1),
              cutoffLinearBlock (K b) χ ρ (W sample) m j t y) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let D := X × TestedWienerPath E
  let a := responseBand χ ρ
  let δ (m : ℕ) := ((2 : ℝ) ^ m)⁻¹ ^ 2
  have hδ (m : ℕ) : 0 < δ m := by dsimp [δ]; positivity
  let C : Set D := Prod.snd ⁻¹' responseModeBound ∩
    ⋂ m : ℕ, ⋂ j : ℕ, restartWeightedCauchy K cap ρ (a m j)
  let U (m : ℕ) (z : ℝ≥0 × D) (y : Torus2) : E := ∑ j ∈ Finset.range (m + 2),
    restartWeightedResponse K cap ρ (a m j) ((z.2.1, z.1, y), z.2.2)
  refine ⟨fun m t z => restartResponseTestDual (U m (t, z)), C, ?_, ?_, ?_, ?_, ?_⟩
  · exact (measurableSet_responseModeBound.preimage measurable_snd).inter
      (MeasurableSet.iInter fun m => MeasurableSet.iInter fun j =>
        measurableSet_restartWeightedCauchy hcap hKm hK hρ (contDiff_responseBand hχ hρ m j)
          (hδ m) (responseBand_zero hρ m j))
  · intro m φ
    apply measurable_restartResponseTestDual (F := U m) _ φ
    have hm : Measurable fun z : (ℝ≥0 × D) × Torus2 => ((z.1.2.1, z.1.1, z.2), z.1.2.2) :=
      (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
        ((measurable_snd.comp measurable_snd).comp measurable_fst)
    exact Finset.measurable_sum _ fun j _ =>
      (measurable_restartWeightedResponse hcap hKm hK hρ (contDiff_responseBand hχ hρ m j)
        (hδ m) (responseBand_zero hρ m j)).comp hm
  · intro m b x x' t h
    apply congrArg restartResponseTestDual
    funext y
    exact Finset.sum_congr rfl fun j _ => restartWeightedResponse_congr K cap ρ (a m j) _ h
  · intro Ω mΩ P hP 𝓕 W hW b
    have h (m j : ℕ) := ae_restartWeightedCauchy hW K cap b (hT b).1 (hK b)
      (hComp b) (hBound b) hρ (contDiff_responseBand hχ hρ m j) (hδ m) (responseBand_zero hρ m j)
    filter_upwards [ae_all_iff.2 fun m => ae_all_iff.2 (h m)] with sample hS
    exact ⟨responseModeBound_testedWienerPath hW sample, mem_iInter.2 fun m => mem_iInter.2 (hS m)⟩
  · intro Ω W sample b hC hw hc m t ht₀ ht
    have hT₁ : cap b ≤ 1 := NNReal.coe_le_coe.mp ((hT b).2.trans (by norm_num))
    have h (j : ℕ) := responseWeighted_identification hT₁ (hK b) hρ
      (contDiff_responseBand hχ hρ m j) (hδ m) (responseBand_zero hρ m j)
      W sample hC.1 (mem_iInter.1 (mem_iInter.1 hC.2 m) j) hw hc ht₀ ht
    have hU : Continuous (U m (t, (b, testedWienerPath W sample))) :=
      continuous_finsetSum _ fun j _ => (h j).1
    have hEq (y : Torus2) : U m (t, (b, testedWienerPath W sample)) y =
        ∑ j ∈ cappedScales (cap b) (m + 1), cutoffLinearBlock (K b) χ ρ (W sample) m j t y := by
      calc
        _ = ∑ j ∈ Finset.range (m + 2), cutoffLinearBlock (K b) χ ρ (W sample) m j t y :=
          Finset.sum_congr rfl fun j _ => by
            simpa only [cutoffLinearBlock, dyadicKernel, responseBand, a, smul_smul] using (h j).2 y
        _ = _ := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro j hJ hNo
          have hLow : (2 : ℝ) ^ j < lowDyadicScale (cap b) :=
            lt_of_not_ge fun hle => hNo (Finset.mem_filter.mpr ⟨hJ, hle⟩)
          exact cutoffLinearBlock_eq_zero_below_cap (hT b).1 (hT b).2 hχ ρ (K b) (W sample) hLow
            ⟨NNReal.coe_pos.mpr ht₀, NNReal.coe_le_coe.mpr ht⟩ y
    rw [← funext hEq]
    exact isRepresentedBy_restartResponseTestDual (integrable_of_continuous_torus hU)

end CutoffBands

section Target

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- Internal (#100; H5 response). Joint causal versions of the regulated restart fields,
identified on a common measurable event for continuous distribution-valued paths. -/
@[expose] def measurable_closed_restartResponse_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] (cap : X → ℝ≥0) (B : X → ℝ → Torus2 → Conn)
    (A₀ : X → TestDual Conn) (q : X → Kernel Conn) (p : X → Kernel V) (ϰ : ℝ) (χ ρ : ℝ → ℝ),
    0 < kappaOf ϰ → kappaOf ϰ < 1 → χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass →
    Measurable cap →
    Measurable[_, borel _] (fun z : X × (ℝ × Torus2 × ℝ × Torus2) =>
      q z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) →
    Measurable[_, borel _] (fun z : X × (ℝ × Torus2 × ℝ × Torus2) =>
      p z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) →
    (∀ b, 0 < cap b ∧ (cap b : ℝ) ≤ 1 / 128 ∧
      IsInitialClassFlow S (kappaOf ϰ) (cap b) (A₀ b) (B b) ∧
      IsCovHeatKernelCurv S S.bracket (cap b) (B b) (q b) ∧
      IsCovHeatKernel (higgsAct S) (cap b) (B b) (p b)) →
    ∃ (A : ℕ → ℝ≥0 → X × TestedWienerPath Noise → TestDual Conn)
      (H : ℕ → ℝ≥0 → X × TestedWienerPath Noise → TestDual V)
      (C : Set (X × TestedWienerPath Noise)), MeasurableSet C ∧
      (∀ m φ, Measurable[_, borel Conn] (fun z : ℝ≥0 × (X × TestedWienerPath Noise) =>
        A m z.1 z.2 φ) ∧ Measurable[_, borel V] (fun z : ℝ≥0 × (X × TestedWienerPath Noise) =>
        H m z.1 z.2 φ)) ∧
      (∀ m b x x' (t : ℝ≥0), (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ t → x i = x' i) →
        A m t (b, x) = A m t (b, x') ∧ H m t (b, x) = H m t (b, x')) ∧
      (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}, IsCylindricalWiener 𝓕 P W →
        ∀ b, ∀ᵐ sample ∂P, (b, testedWienerPath W sample) ∈ C) ∧
      ∀ {Ω : Type*} (W : Ω → ℝ → TestDual Noise) (sample : Ω) (b : X),
        (b, testedWienerPath W sample) ∈ C →
        (∀ s : ℝ≥0, IsDistribution (W sample (s : ℝ))) →
        (∀ φ : testFunctions, Continuous (fun s : ℝ≥0 => W sample (s : ℝ) φ)) →
        ∀ m (t : ℝ≥0), 0 < t → t ≤ cap b →
          let f := cutoffLinearSum (cap b) χ ρ (q b) (p b) (W sample) m (t : ℝ)
          IsRepresentedBy (A m t (b, testedWienerPath W sample)) (fun y => (f y).fst) ∧
          IsRepresentedBy (H m t (b, testedWienerPath W sample)) (fun y => (f y).snd)

/-- Internal (#100; H5 kernel bounds). The heat envelope bounds every positive lag away
from the diagonal uniformly down to the zero source face. -/
private theorem responseGapBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : T ≤ 1) {K : Kernel E} {G : ℝ} (hG : 0 ≤ G)
    (hK : ∀ {s t : ℝ}, 0 < s → s < t → t ≤ T → ∀ y x : Torus2,
      ‖K s y t x‖ ≤ G * torusHeatKernel (t - s) (x - y)) :
    ∀ b ∈ Ioc (0 : ℝ) T, ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b T → δ ≤ t - s → ∀ x y : Torus2, ‖K s y t x‖ ≤ M := by
  obtain ⟨C, hC₀, hC⟩ := exists_torusHeatKernel_le_div_of_le_one
  intro b _ δ hδ
  refine ⟨G * (C / δ), fun {s t} hs ht hgap x y => ?_⟩
  have hl : 0 < t - s := hδ.trans_le hgap
  exact (hK hs (sub_pos.mp hl) ht.2 y x).trans (mul_le_mul_of_nonneg_left
    ((hC hl ((sub_le_self _ hs.le).trans (ht.2.trans hT)) _).trans
      (div_le_div_of_nonneg_left (zero_le_one.trans hC₀) hδ hgap)) hG)

/-- Internal (#100; H5 noise projections). A continuous linear projection preserves the
finite order of a distribution. -/
private theorem response_isDistribution_comp {E Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (π : Y →L[ℝ] E) {u : TestDual Y} (hu : IsDistribution u) :
    IsDistribution (π.toLinearMap.comp u) := by
  obtain ⟨k, C, hC⟩ := hu
  refine ⟨k, ‖π‖ * C, fun φ => ?_⟩
  exact (π.le_opNorm (u φ)).trans
    ((mul_le_mul_of_nonneg_left (hC φ) (norm_nonneg π)).trans_eq (mul_assoc _ _ _).symm)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
/-- Internal (#100; H5 noise projections). Connection coordinates of the joint noise. -/
private theorem responseRead_conn {Ω : Type*} (W : Ω → ℝ → TestDual Noise) (sample : Ω) :
    restartResponseRead (connectionNoiseEmbedding (V := V)) (testedWienerPath W sample) =
      testedWienerPath (fun s t => noiseConn (W s t)) sample := by
  funext i
  change inner ℝ (W sample i.1 i.2.1) (WithLp.toLp 2 (i.2.2, (0 : V))) =
    inner ℝ (W sample i.1 i.2.1).fst i.2.2
  simp only [WithLp.prod_inner_apply, inner_zero_right, add_zero, WithLp.fst]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
/-- Internal (#100; H5 noise projections). Higgs coordinates of the joint noise. -/
private theorem responseRead_higgs {Ω : Type*} (W : Ω → ℝ → TestDual Noise) (sample : Ω) :
    restartResponseRead (higgsNoiseEmbedding (𝔤 := 𝔤)) (testedWienerPath W sample) =
      testedWienerPath (fun s t => noiseHiggs (W s t)) sample := by
  funext i
  change inner ℝ (W sample i.1 i.2.1) (WithLp.toLp 2 ((0 : Conn), i.2.2)) =
    inner ℝ (W sample i.1 i.2.1).snd i.2.2
  simp only [WithLp.prod_inner_apply, inner_zero_right, zero_add, WithLp.snd]

/-- Internal (#100; H5 cutoff projections). The frozen capped sum projects to its two
component sums with the corresponding projected noises. -/
private theorem response_cutoffLinearSum_projections (T : ℝ) (χ ρ : ℝ → ℝ)
    (q : Kernel Conn) (p : Kernel V) (w : ℝ → TestDual Noise) (m : ℕ) (t : ℝ) (y : Torus2) :
    (cutoffLinearSum T χ ρ q p w m t y).fst = ∑ j ∈ cappedScales T (m + 1),
      cutoffLinearBlock q χ ρ (fun s => noiseConn (w s)) m j t y ∧
    (cutoffLinearSum T χ ρ q p w m t y).snd = ∑ j ∈ cappedScales T (m + 1),
      cutoffLinearBlock p χ ρ (fun s => noiseHiggs (w s)) m j t y := by
  let J := cappedScales T (m + 1)
  let Q (j : ℕ) := cutoffLinearConn q χ ρ w m j t y
  let H (j : ℕ) := cutoffLinearHiggs p χ ρ w m j t y
  let F (j : ℕ) : Noise := yInl (Q j) + yInr (H j)
  change (WithLp.fstₗ 2 ℝ Conn V) (∑ j ∈ J, F j) = ∑ j ∈ J, Q j ∧
    (WithLp.sndₗ 2 ℝ Conn V) (∑ j ∈ J, F j) = ∑ j ∈ J, H j
  simp only [map_sum]
  exact ⟨Finset.sum_congr rfl fun j _ => add_zero (Q j),
    Finset.sum_congr rfl fun j _ => zero_add (H j)⟩

/-- Internal (#100; H5 response). The two causal response fields and their common event for
the actual curvature and Higgs cutoff sums. -/
theorem measurable_closed_restartResponse_internal_thm (S : YMHSetting n 𝔤 V) :
    measurable_closed_restartResponse_internal S := by
  intro X mX cap B A₀ q p ϰ χ ρ _ hκ hχ hρ hcap hqm hpm hPrep
  have hT (b : X) : 0 < (cap b : ℝ) ∧ (cap b : ℝ) ≤ 1 / 128 :=
    ⟨NNReal.coe_pos.mpr (hPrep b).1, (hPrep b).2.1⟩
  have hT₁ (b : X) : (cap b : ℝ) ≤ 1 := (hT b).2.trans (by norm_num)
  have hI (b : X) := (hPrep b).2.2.1
  have hFlow (b : X) := (hI b).1.2.1
  have hq (b : X) := (hPrep b).2.2.2.1
  have hp (b : X) := (hPrep b).2.2.2.2
  have hQ (b : X) : IsFundamentalSolOn (fun t => covLapCurv S S.bracket (B b t)) (cap b) (q b) :=
    hq b
  have hP (b : X) : IsFundamentalSolOn (fun t => covLap (higgsAct S) (B b t)) (cap b) (p b) := hp b
  have hCQ (b : X) {s r t : ℝ} (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ cap b) (y x) :
      q b s y t x = ∫ z, (q b r z t x).comp (q b s y r z) :=
    Proofs.isCovHeatKernelCurv_bracket_comp S (hFlow b) (hq b) hs hsr hrt ht y x
  have hCP (b : X) {s r t : ℝ} (hs : 0 < s) (hsr : s < r) (hrt : r < t) (ht : t ≤ cap b) (y x) :
      p b s y t x = ∫ z, (p b r z t x).comp (p b s y r z) := by
    refine Proofs.isCovHeatKernel_comp (higgsAct S) S.inner_rhoStar_left (hp b) hs hsr hrt ht ?_ y x
    exact (hFlow b).1.mono (fun _ hz => ⟨⟨(hs.trans hsr).trans_le hz.1.1, hz.1.2⟩, hz.2⟩)
  have hBQ (b : X) : ∀ b₀ ∈ Ioc (0 : ℝ) (cap b : ℝ), ∀ δ > 0, ∃ M : ℝ,
      ∀ {s t : ℝ}, 0 < s → t ∈ Icc b₀ (cap b : ℝ) → δ ≤ t - s →
        ∀ x y : Torus2, ‖q b s y t x‖ ≤ M := by
    obtain ⟨G, hG⟩ := (hI b).exists_norm_isCovHeatKernelCurv_le_uniform hκ (hq b)
    exact responseGapBound (hT₁ b) G.coe_nonneg
      (fun {s t} hs hst ht y x => hG s t hs hst ht y x)
  have hBP (b : X) := responseGapBound (K := p b) (G := 1) (hT₁ b) zero_le_one
    (fun {s t} hs hst ht y x => by
      simpa only [one_mul] using
        Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew (higgsAct S) S.inner_rhoStar_left
          (hp b) hs hst ht (fun r hr => contDiff_torusLift_slice (f := B b)
            ((hFlow b).1.of_le (by simp)) ⟨hs.trans hr.1, hr.2.le.trans ht⟩) y x)
  obtain ⟨A, CA, hCA, hAm, hAa, hAae, hAi⟩ :=
    exists_measurable_restartComponent cap q hcap hqm hT hQ hCQ hBQ hχ hρ
  obtain ⟨H, CH, hCH, hHm, hHa, hHae, hHi⟩ :=
    exists_measurable_restartComponent cap p hcap hpm hT hP hCP hBP hχ hρ
  let D := X × TestedWienerPath Noise
  let a (z : D) := (z.1, restartResponseRead (connectionNoiseEmbedding (V := V)) z.2)
  let h (z : D) := (z.1, restartResponseRead (higgsNoiseEmbedding (𝔤 := 𝔤)) z.2)
  have ham : Measurable a := measurable_fst.prodMk
    ((measurable_restartResponseRead _).comp measurable_snd)
  have hhm : Measurable h := measurable_fst.prodMk
    ((measurable_restartResponseRead _).comp measurable_snd)
  refine ⟨fun m t z => A m t (a z), fun m t z => H m t (h z), a ⁻¹' CA ∩ h ⁻¹' CH,
    (hCA.preimage ham).inter (hCH.preimage hhm), ?_, ?_, ?_, ?_⟩
  · exact fun m φ => ⟨(hAm m φ).comp (measurable_fst.prodMk (ham.comp measurable_snd)),
      (hHm m φ).comp (measurable_fst.prodMk (hhm.comp measurable_snd))⟩
  · intro m b x x' t hxx
    exact ⟨hAa m b _ _ t (fun i hi => hxx _ hi), hHa m b _ _ t (fun i hi => hxx _ hi)⟩
  · intro Ω mΩ P hP₀ 𝓕 W hW b
    filter_upwards [hAae hW.noiseConn b, hHae hW.noiseHiggs b] with sample hA hH
    constructor
    · change (b, restartResponseRead _ (testedWienerPath W sample)) ∈ CA
      rw [responseRead_conn]
      exact hA
    · change (b, restartResponseRead _ (testedWienerPath W sample)) ∈ CH
      rw [responseRead_higgs]
      exact hH
  · intro Ω W sample b hC hw hc m t ht₀ ht
    let πA := (WithLp.fstₗ 2 ℝ Conn V).toContinuousLinearMap
    let πH := (WithLp.sndₗ 2 ℝ Conn V).toContinuousLinearMap
    have hA := hAi (fun s t => noiseConn (W s t)) sample b
      (by rw [← responseRead_conn]; exact hC.1)
      (fun s => response_isDistribution_comp πA (hw s))
      (fun φ => πA.continuous.comp (hc φ)) m t ht₀ ht
    have hH := hHi (fun s t => noiseHiggs (W s t)) sample b
      (by rw [← responseRead_higgs]; exact hC.2)
      (fun s => response_isDistribution_comp πH (hw s))
      (fun φ => πH.continuous.comp (hc φ)) m t ht₀ ht
    simp only [a, h, responseRead_conn, responseRead_higgs]
    constructor
    · rw [funext fun y => (response_cutoffLinearSum_projections (cap b) χ ρ (q b) (p b)
        (W sample) m t y).1]
      exact hA
    · rw [funext fun y => (response_cutoffLinearSum_projections (cap b) χ ρ (q b) (p b)
        (W sample) m t y).2]
      exact hH

end Target

end YangMillsGlobal

end
