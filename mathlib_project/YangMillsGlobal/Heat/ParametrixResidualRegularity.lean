/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.LocalizedRayTransport

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Heat.HigherCovariantCommutation

/-! # Joint regularity of the actual localized heat parametrix and its residual -/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace YangMillsGlobal

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The localized flat torus heat kernel applied to a vector and transported
along the actual Yang–Mills ray. -/
@[expose] noncomputable def localizedRayParametrix (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ)) (ψ χ : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ) (e : E)
    (t : ℝ) (x : Torus2) : E :=
  (torusHeatKernel (t - s) (x - torusProj y) * χ (centredCellLift y x - y)) •
    localizedRayTransportField act hSkew hB ψ y (t - s) e x

/-- The lift of the actual localized parametrix is smooth in time and space
throughout the open positive-lag slab. -/
theorem contDiffOn_localizedRayParametrix_torusProj
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) (e : E)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) =>
      localizedRayParametrix act hSkew hB.continuousOn ψ χ y e q.1 (torusProj q.2))
      (Ioo s T ×ˢ univ) := by
  let shift (q : ℝ × (Fin 2 → ℝ)) := (q.1 - s, q.2)
  have hshift : ContDiff ℝ (⊤ : ℕ∞) shift :=
    (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  have hshiftMaps : MapsTo shift (Ioo s T ×ˢ univ) (Ioo 0 (T - s) ×ˢ univ) := by
    intro q hq
    exact ⟨⟨sub_pos.mpr hq.1.1, sub_lt_sub_right hq.1.2 _⟩, mem_univ _⟩
  have hU := (contDiffOn_localizedRayTransportField_torusProj act hSkew hB y e hψ hρ hψρ)
  have hU' := hU.comp hshift.contDiffOn hshiftMaps
  let shiftHeat (q : ℝ × (Fin 2 → ℝ)) := (q.1 - s, q.2 - y)
  have hshiftHeat : ContDiff ℝ (⊤ : ℕ∞) shiftHeat :=
    (contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const)
  have hshiftHeatMaps : MapsTo shiftHeat (Ioo s T ×ˢ univ) (Ioi 0 ×ˢ univ) :=
    fun _ hq => ⟨sub_pos.mpr hq.1.1, mem_univ _⟩
  have hHeat := contDiffOn_torusHeatKernel_lift.comp hshiftHeat.contDiffOn hshiftHeatMaps
  have hSnd : ContDiff ℝ (⊤ : ℕ∞) (Prod.snd : ℝ × (Fin 2 → ℝ) → Fin 2 → ℝ) :=
    contDiff_snd
  have hCut := (contDiff_centredCellLiftCutoff_torusProj y hχs hχ).comp hSnd
  have hProj (z : Fin 2 → ℝ) : torusProj (z - y) = torusProj z - torusProj y := by
    funext j
    simp [torusProj]
  apply ((hHeat.mul hCut.contDiffOn).smul hU').congr
  intro q _
  change localizedRayParametrix act hSkew hB.continuousOn ψ χ y e q.1 (torusProj q.2) =
    (torusHeatKernel (q.1 - s) (torusProj (q.2 - y)) *
      χ (centredCellLift y (torusProj q.2) - y)) •
      localizedRayTransportField act hSkew hB.continuousOn ψ y (q.1 - s) e (torusProj q.2)
  rw [localizedRayParametrix, hProj]

/-- Joint continuity descends from the spatial lift to the torus on a time slab. -/
theorem continuousOn_torus_slab_of_lift {W : Type*} [TopologicalSpace W]
    {I : Set ℝ} {f : ℝ × Torus2 → W}
    (hf : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => f (q.1, torusProj q.2))
      (I ×ˢ univ)) : ContinuousOn f (I ×ˢ univ) := by
  let π : ℝ × (Fin 2 → ℝ) → ℝ × Torus2 := Prod.map id torusProj
  have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  rw [continuousOn_iff_continuous_domRestrict]
  exact (hπ.restrictPreimage (I ×ˢ univ)).continuous_comp_iff.mp
    (continuousOn_iff_continuous_domRestrict.mp hf)

/-- The lift of the actual localized parametrix is jointly continuous on every
closed slab `[a, T]` with `s < a`, including the final time `T`. -/
theorem continuousOn_localizedRayParametrix_torusProj_Icc
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) (e : E)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : Continuous ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    {a : ℝ} (hsa : s < a) :
    ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) =>
      localizedRayParametrix act hSkew hB.continuousOn ψ χ y e q.1 (torusProj q.2))
      (Icc a T ×ˢ univ) := by
  intro q hq
  have hsT : s < T := hsa.trans_le (hq.1.1.trans hq.1.2)
  let shift (z : ℝ × (Fin 2 → ℝ)) := (z.1 - s, z.2)
  have hshift : Continuous shift := (continuous_fst.sub continuous_const).prodMk continuous_snd
  have hshiftMaps : MapsTo shift (Icc a T ×ˢ univ) (Icc 0 (T - s) ×ˢ univ) := fun z hz =>
    ⟨⟨sub_nonneg.mpr (hsa.le.trans hz.1.1), sub_le_sub_right hz.1.2 _⟩, mem_univ _⟩
  have hU' := (continuousOn_localizedRayTransportField_torusProj_lagWalls act hSkew hB y hsT e
    hψ hρ hψρ).comp hshift.continuousOn hshiftMaps
  let shiftHeat (z : ℝ × (Fin 2 → ℝ)) := (z.1 - s, z.2 - y)
  have hshiftHeat : Continuous shiftHeat :=
    (continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const)
  have hshiftHeatMaps : MapsTo shiftHeat (Icc a T ×ˢ univ) (Ioi 0 ×ˢ univ) :=
    fun _ hz => ⟨sub_pos.mpr (hsa.trans_le hz.1.1), mem_univ _⟩
  have hHeat := contDiffOn_torusHeatKernel_lift.continuousOn.comp hshiftHeat.continuousOn
    hshiftHeatMaps
  have hCut : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) =>
      χ (centredCellLift y (torusProj z.2) - y)) (Icc a T ×ˢ univ) :=
    ((contDiff_centredCellLiftCutoff_torusProj y hχs hχ).continuous.comp
      continuous_snd).continuousOn
  have hProj (z : Fin 2 → ℝ) : torusProj (z - y) = torusProj z - torusProj y := by
    funext j
    simp [torusProj]
  refine ((hHeat.mul hCut).smul hU').congr ?_ q hq
  intro z _
  change localizedRayParametrix act hSkew hB.continuousOn ψ χ y e z.1 (torusProj z.2) =
    (torusHeatKernel (z.1 - s) (torusProj (z.2 - y)) *
      χ (centredCellLift y (torusProj z.2) - y)) •
      localizedRayTransportField act hSkew hB.continuousOn ψ y (z.1 - s) e (torusProj z.2)
  rw [localizedRayParametrix, hProj]

/-- Joint continuity of the covariant Laplacian of a lifted twice differentiable
field on an open slab. -/
theorem continuousOn_covLap_torus_of_contDiffOn_lift
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Ioo a b ×ˢ univ))
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Ioo a b ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × Torus2 => covLap act (B q.1) (u q.1) q.2)
      (Ioo a b ×ˢ univ) := by
  apply continuousOn_torus_slab_of_lift
  intro q hq
  let l := (a + q.1) / 2
  let r := (q.1 + b) / 2
  have hl : l < q.1 := by dsimp only [l]; linarith [hq.1.1]
  have hr : q.1 < r := by dsimp only [r]; linarith [hq.1.2]
  have hsub : Icc l r ×ˢ univ ⊆ Ioo a b ×ˢ (univ : Set (Fin 2 → ℝ)) := by
    intro z hz
    exact ⟨⟨(show a < l by dsimp only [l]; linarith [hq.1.1]).trans_le hz.1.1,
      hz.1.2.trans_lt (show r < b by dsimp only [r]; linarith [hq.1.2])⟩, mem_univ _⟩
  have hD (j : Fin 2) := Proofs.contDiffOn_covD_torusLift act (hl.trans hr) (hB.mono hsub)
    (u := u) (by simpa only [one_add_one_eq_two] using hu.mono hsub) j
  have hDD (j : Fin 2) : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) =>
      covD act (B z.1) j (covD act (B z.1) j (u z.1)) (torusProj z.2))
      (Icc l r ×ˢ univ) :=
    (Proofs.contDiffOn_covD_torusLift act (hl.trans hr) (m := 0)
      (u := fun t => covD act (B t) j (u t)) ((hB.mono hsub).of_le (by simp))
      (by simpa only [zero_add] using hD j) j).continuousOn
  have hLap : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) =>
      covLap act (B z.1) (u z.1) (torusProj z.2)) (Icc l r ×ˢ univ) :=
    continuousOn_finsetSum _ (fun j _ => hDD j)
  exact ((hLap q ⟨⟨hl.le, hr.le⟩, mem_univ _⟩).continuousAt
    (prod_mem_nhds (Icc_mem_nhds hl hr) univ_mem)).continuousWithinAt

/-- The residual for a jointly smooth lifted field is continuous on the open slab.
This supplies measurability for the covariant Duhamel integral. -/
theorem continuousOn_time_derivative_sub_covLap_of_contDiffOn_lift
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Ioo a b ×ˢ univ))
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Ioo a b ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × Torus2 => deriv (fun t => u t q.2) q.1 -
      covLap act (B q.1) (u q.1) q.2) (Ioo a b ×ˢ univ) := by
  have hDt : ContinuousOn (fun q : ℝ × Torus2 => deriv (fun t => u t q.2) q.1)
      (Ioo a b ×ˢ univ) := by
    apply continuousOn_torus_slab_of_lift
    let f (q : ℝ × (Fin 2 → ℝ)) := u q.1 (torusProj q.2)
    have hopen : IsOpen (Ioo a b ×ˢ (univ : Set (Fin 2 → ℝ))) := isOpen_Ioo.prod isOpen_univ
    have hF : ContinuousOn (fun q => fderiv ℝ f q (1, 0)) (Ioo a b ×ˢ univ) :=
      (hu.continuousOn_fderiv_of_isOpen hopen (by simp)).clm_apply continuousOn_const
    apply hF.congr
    intro q hq
    have hLine : HasDerivAt (fun t : ℝ => (t, q.2)) (1, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    have hd : DifferentiableAt ℝ f q :=
      (hu.contDiffAt (hopen.mem_nhds hq)).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp_hasDerivAt q.1 hLine).deriv
  exact hDt.sub (continuousOn_covLap_torus_of_contDiffOn_lift act hB hu)

end YangMillsGlobal

end
