/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerBackwardRegularity
public import YangMillsGlobal.Heat.StationaryMehlerGreenIdentity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import YangMillsGlobal.Heat.StationaryMehlerPairingDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! # Interior Duhamel pairing with the actual adjoint phased Mehler column

The Green identity cancels the two spatial operator terms when the localized forward field
is paired with the backward column. On a positive-lag interior window this gives the
time derivative of the pairing as the pairing with the forcing (L5946, L5969–5975). -/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X : E →ₗ[ℝ] E} (hX : ∀ u v : E, inner ℝ (X u) v = -inner ℝ u (X v))

private theorem continuous_stationaryPhasedOpV
    (X : E →ₗ[ℝ] E) {f : (Fin 2 → ℝ) → OneFormVal E} (hf : ContDiff ℝ 2 f) :
    Continuous (stationaryPhasedOpV X f) := by
  have hLap : Continuous (planeLapV f) := by
    unfold planeLapV
    exact continuous_finsetSum _ fun i _ =>
      continuous_planePartialV (contDiff_planePartialV hf i) i
  have hR : Continuous (fun z => rotBlock X (f z)) := by
    simpa only [Function.comp_def, rotBlockLin_apply] using
      (rotBlockLin X).continuous_of_finiteDimensional.comp hf.continuous
  have hD₂ : Continuous (fun z => diagBlock (X ∘ₗ X) (f z)) := by
    simpa only [Function.comp_def, diagBlockCLM_apply] using
      (diagBlockCLM (X ∘ₗ X)).continuous.comp hf.continuous
  have hD : Continuous (fun z => diagBlock X (planeAngularV f z)) := by
    simpa only [Function.comp_def, diagBlockCLM_apply] using
      (diagBlockCLM X).continuous.comp (continuous_planeAngularV (hf.of_le (by norm_num)))
  have h2 : Continuous (fun _ : Fin 2 → ℝ => (2 : ℝ)) := continuous_const
  unfold stationaryPhasedOpV
  exact ((hLap.add (h2.smul hR)).add ((continuous_planeSq.div_const 4).smul hD₂)).add hD

private theorem hasCompactSupport_stationaryPhasedOpV
    (X : E →ₗ[ℝ] E) {f : (Fin 2 → ℝ) → OneFormVal E}
    (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f) :
    HasCompactSupport (stationaryPhasedOpV X f) := by
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hLap (j : Fin 2) : HasCompactSupport (planePartialV j (planePartialV j f)) :=
    hasCompactSupport_planePartialV (contDiff_planePartialV hf j)
      (hasCompactSupport_planePartialV hf₁ hfs j) j
  have hLapEq : planeLapV f =
      planePartialV 0 (planePartialV 0 f) + planePartialV 1 (planePartialV 1 f) :=
    funext fun z => by simp only [planeLapV, Fin.sum_univ_two, Pi.add_apply]
  have hLapS : HasCompactSupport (planeLapV f) := by
    rw [hLapEq]
    exact (hLap 0).add (hLap 1)
  have hR : HasCompactSupport (fun z => rotBlock X (f z)) := by
    simpa only [Function.comp_def, rotBlockLin_apply] using
      hfs.comp_left (g := fun z => rotBlockLin X z) (map_zero (rotBlockLin X))
  have hD₂ : HasCompactSupport (fun z => diagBlock (X ∘ₗ X) (f z)) := by
    simpa only [Function.comp_def, diagBlockCLM_apply] using
      hfs.comp_left (g := fun z => diagBlockCLM (X ∘ₗ X) z) (map_zero (diagBlockCLM (X ∘ₗ X)))
  have hD : HasCompactSupport (fun z => diagBlock X (planeAngularV f z)) := by
    simpa only [Function.comp_def, diagBlockCLM_apply] using
      (hasCompactSupport_planeAngularV hf₁ hfs).comp_left
        (g := fun z => diagBlockCLM X z) (map_zero (diagBlockCLM X))
  have hRs : HasCompactSupport (fun z => (2 : ℝ) • rotBlock X (f z)) :=
    hR.smul_left (f := fun _ => (2 : ℝ))
  have hD₂s : HasCompactSupport (fun z => (planeSq z / 4) • diagBlock (X ∘ₗ X) (f z)) :=
    hD₂.smul_left (f := fun z => planeSq z / 4)
  unfold stationaryPhasedOpV
  exact ((hLapS.add hRs).add hD₂s).add hD

private theorem continuous_pairing_timeSlice {F : Type*} [TopologicalSpace F]
    {u : ℝ → (Fin 2 → ℝ) → F} {I : Set ℝ} {s : ℝ}
    (hu : ContinuousOn (Function.uncurry u) (I ×ˢ univ)) (hs : s ∈ I) :
    Continuous (u s) :=
  hu.comp_continuous (continuous_const.prodMk continuous_id) (fun z => ⟨hs, mem_univ z⟩)

/-- Interior cancellation with the actual adjoint column. A compactly supported (C²) forward
slice obeying `∂ₛu = L u + g` pairs with the backward column with derivative `∫ ⟪g,v⟫`.
The force pairing is integrable because both the spatial operator and the time derivative
preserve compact support on each interior slice. -/
theorem hasDerivAt_integral_inner_adjoint_stationaryMehlerFTheta
    {u g : ℝ → (Fin 2 → ℝ) → OneFormVal E} {a c b : ℝ} (hcb : c < b)
    {K : Set (Fin 2 → ℝ)} (hK : IsCompact K)
    (hSu : ∀ s ∈ Ioo a c, ∀ z ∉ K, u s z = 0)
    (hu₂ : ∀ s ∈ Ioo a c, ContDiff ℝ 2 (u s))
    (hu : ContinuousOn (Function.uncurry u) (Icc a c ×ˢ univ))
    (hdu : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      stationaryPhasedOpV X (u p.1) p.2 + g p.1 p.2) (Icc a c ×ˢ univ))
    (hPDE : ∀ s ∈ Ioo a c, ∀ z, HasDerivAt (fun r => u r z)
      (stationaryPhasedOpV X (u s) z + g s z) s)
    (x : Fin 2 → ℝ) (w : OneFormVal E) {s : ℝ} (hs : s ∈ Ioo a c) :
    let v (r : ℝ) (z : Fin 2 → ℝ) := (stationaryMehlerFTheta X hX r z b x).adjoint w
    HasDerivAt (fun r => ∫ z, inner ℝ (u r z) (v r z))
      (∫ z, inner ℝ (g s z) (v s z)) s := by
  intro v
  let du (r : ℝ) (z : Fin 2 → ℝ) := stationaryPhasedOpV X (u r) z + g r z
  let dv (r : ℝ) (z : Fin 2 → ℝ) := -stationaryPhasedOpV X (v r) z
  have hvd (r : ℝ) (hr : r < b) (z : Fin 2 → ℝ) : HasDerivAt (fun t => v t z) (dv r z) r :=
    adjoint_stationaryMehlerFTheta_hasDerivAt_source hX hr z x w
  have hI : Icc a c ⊆ Iio b := fun _ hr => hr.2.trans_lt hcb
  have hv : ContinuousOn (Function.uncurry v) (Icc a c ×ˢ univ) :=
    (contDiffOn_adjoint_stationaryMehlerFTheta_column hX b x w).continuousOn.mono
      (prod_mono hI Subset.rfl)
  have hdv : ContinuousOn (Function.uncurry dv) (Icc a c ×ˢ univ) := by
    apply ((continuousOn_deriv_adjoint_stationaryMehlerFTheta_column hX b x w).mono
      (prod_mono hI Subset.rfl)).congr
    intro p hp
    exact (hvd p.1 (hI hp.1) p.2).deriv.symm
  have hPair : HasDerivAt (fun r => ∫ z, inner ℝ (u r z) (v r z))
      (∫ z, inner ℝ (du s z) (v s z) + inner ℝ (u s z) (dv s z)) s :=
    pairing_hasDerivAt_of_compact_support hK hSu hPDE
      (fun r hr => hvd r (hr.2.trans hcb)) hu hv hdu hdv hs
  have hsi := Ioo_subset_Icc_self hs
  have hvs := continuous_pairing_timeSlice hv hsi
  have hus : HasCompactSupport (u s) := HasCompactSupport.intro hK (hSu s hs)
  have hduS : HasCompactSupport (du s) := by
    refine HasCompactSupport.intro hK fun z hz => ?_
    have h0 : HasDerivAt (fun r => u r z) 0 s := by
      refine (hasDerivAt_const s (0 : OneFormVal E)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using hSu r hr z hz
    exact (hPDE s hs z).unique h0
  have hLuc := continuous_stationaryPhasedOpV X (hu₂ s hs)
  have hLus := hasCompactSupport_stationaryPhasedOpV X (hu₂ s hs) hus
  have hLu := integrable_inner_of_hasCompactSupport_left hLuc hLus hvs
  have hLvC : Continuous (stationaryPhasedOpV X (v s)) := by
    have heq : -(dv s) = stationaryPhasedOpV X (v s) := funext fun _ => neg_neg _
    rw [← heq]
    exact (continuous_pairing_timeSlice hdv hsi).neg
  have hLv := integrable_inner_of_hasCompactSupport_left
    (continuous_pairing_timeSlice hu hsi) hus hLvC
  have hduInt := integrable_inner_of_hasCompactSupport_left
    (continuous_pairing_timeSlice (u := du) hdu hsi) hduS hvs
  have hg : Integrable (fun z => inner ℝ (g s z) (v s z)) := by
    refine (hduInt.sub hLu).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply, du, inner_add_left, add_sub_cancel_left]
  have hv₂ : ContDiff ℝ 2 (v s) :=
    (contDiff_adjoint_stationaryMehlerFTheta_column hX (hs.2.trans hcb) x w).of_le (by simp)
  have hGreen := integral_inner_stationaryPhasedOpV_eq hX (hu₂ s hs) hus hv₂
  have hLG : Integrable (fun z => inner ℝ (stationaryPhasedOpV X (u s) z) (v s z)
      + inner ℝ (g s z) (v s z)) := hLu.add hg
  refine hPair.congr_deriv ?_
  simp only [du, dv, inner_add_left, inner_neg_right, ← sub_eq_add_neg]
  rw [integral_sub hLG hLv, integral_add hLu hg, hGreen, add_sub_cancel_left]

/-- The interval forcing integral is the difference of the one-sided traces of the actual
adjoint pairing. The regularity and support conditions are only required in the open window,
so the terminal endpoint may be the singular terminal time of the kernel. -/
theorem intervalIntegral_inner_adjoint_stationaryMehlerFTheta_eq_sub
    {u g : ℝ → (Fin 2 → ℝ) → OneFormVal E} {a c b : ℝ} (hac : a < c) (hcb : c ≤ b)
    {K : Set (Fin 2 → ℝ)} (hK : IsCompact K)
    (hSu : ∀ s ∈ Ioo a c, ∀ z ∉ K, u s z = 0)
    (hu₂ : ∀ s ∈ Ioo a c, ContDiff ℝ 2 (u s))
    (hu : ContinuousOn (Function.uncurry u) (Ioo a c ×ˢ univ))
    (hdu : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      stationaryPhasedOpV X (u p.1) p.2 + g p.1 p.2) (Ioo a c ×ˢ univ))
    (hPDE : ∀ s ∈ Ioo a c, ∀ z, HasDerivAt (fun r => u r z)
      (stationaryPhasedOpV X (u s) z + g s z) s)
    (x : Fin 2 → ℝ) (w : OneFormVal E) {Fa Fc : ℝ} :
    let v (r : ℝ) (z : Fin 2 → ℝ) := (stationaryMehlerFTheta X hX r z b x).adjoint w
    IntervalIntegrable (fun r => ∫ z, inner ℝ (g r z) (v r z)) volume a c →
    Tendsto (fun r => ∫ z, inner ℝ (u r z) (v r z)) (𝓝[>] a) (𝓝 Fa) →
    Tendsto (fun r => ∫ z, inner ℝ (u r z) (v r z)) (𝓝[<] c) (𝓝 Fc) →
    (∫ r in a..c, ∫ z, inner ℝ (g r z) (v r z)) = Fc - Fa := by
  intro v hint hFa hFc
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hac ?_ hint hFa hFc
  intro s hs
  let α := (a + s) / 2
  let β := (s + c) / 2
  have hα : a < α := by dsimp [α]; linarith [hs.1]
  have hβ : β < c := by dsimp [β]; linarith [hs.2]
  have hs' : s ∈ Ioo α β := by
    dsimp only [α, β]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcc : Icc α β ⊆ Ioo a c := fun _ hr => ⟨hα.trans_le hr.1, hr.2.trans_lt hβ⟩
  have hoo : Ioo α β ⊆ Ioo a c := Ioo_subset_Icc_self.trans hcc
  exact hasDerivAt_integral_inner_adjoint_stationaryMehlerFTheta hX (hβ.trans_le hcb)
    hK (fun r hr => hSu r (hoo hr)) (fun r hr => hu₂ r (hoo hr))
    (hu.mono (prod_mono hcc Subset.rfl)) (hdu.mono (prod_mono hcc Subset.rfl))
    (fun r hr => hPDE r (hoo hr)) x w hs'

end YangMillsGlobal
