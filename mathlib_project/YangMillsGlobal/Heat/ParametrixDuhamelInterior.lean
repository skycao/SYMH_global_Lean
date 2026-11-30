/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.ParametrixResidualRegularity
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.ActualParametrixResidualBounds
import YangMillsGlobal.Heat.BackwardKernelEquation
import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.Heat.KernelCurvatureDifference
import YangMillsGlobal.Heat.ParametrixGaussianConvolution
import YangMillsGlobal.Heat.ParametrixInitialTrace
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.ScalarClosedSourceKernel
import YangMillsGlobal.YMFlow.Curvature2d

/-! # The actual parametrix Duhamel pairing on interior time slabs -/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace YangMillsGlobal

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem integral_inner_residual_of_pairing_derivative
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤} {P u R : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hP : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => P q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hU : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hLP : Continuous (fun q : Icc a b × Torus2 => covLap act (B q.1) (P q.1) q.2))
    (hLU : Continuous (fun q : Icc a b × Torus2 => covLap act (B q.1) (u q.1) q.2))
    (hR : Continuous (fun q : Icc a b × Torus2 => R q.1 q.2))
    (hDiff : ∀ r ∈ interior (Icc a b), ∀ z : Torus2,
      HasDerivAt (fun v => inner ℝ (P v z) (u v z))
        (inner ℝ (-(covLap act (B r) (P r) z)) (u r z) +
          inner ℝ (P r z) (covLap act (B r) (u r) z + R r z)) r) :
    (∫ r in a..b, ∫ z, inner ℝ (P r z) (R r z)) =
      (∫ z, inner ℝ (P b z) (u b z)) - (∫ z, inner ℝ (P a z) (u a z)) := by
  let L (r : ℝ) := covLap act (B r)
  let F (r : ℝ) (z : Torus2) := inner ℝ (P r z) (u r z)
  let D (r : ℝ) (z : Torus2) :=
    inner ℝ (-(L r (P r) z)) (u r z) + inner ℝ (P r z) (L r (u r) z + R r z)
  have hP₀ := continuous_torusLift_slab (f := P) hP.continuousOn
  have hU₀ := continuous_torusLift_slab (f := u) hU.continuousOn
  have hD : Continuous (fun q : Icc a b × Torus2 => D q.1 q.2) :=
    (hLP.neg.inner hU₀).add (hP₀.inner (hLU.add hR))
  have hFc : ContinuousOn (fun r => ∫ z, F r z) (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : Icc a b => ∫ z, F r z)
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (hP₀.inner hU₀) (s := univ) isCompact_univ
  have hRc : ContinuousOn (fun r => ∫ z, inner ℝ (P r z) (R r z)) (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : Icc a b => ∫ z, inner ℝ (P r z) (R r z))
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (hP₀.inner hR) (s := univ) isCompact_univ
  have hFd (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt (fun v => ∫ z, F v z) (∫ z, inner ℝ (P r z) (R r z)) r := by
    have hi : r ∈ interior (Icc a b) := by rwa [interior_Icc]
    have h := Proofs.curvature_difference_integral_derivative (f := F) (df := D)
      (hP₀.inner hU₀) hD hDiff hi
    apply h.congr_deriv
    let slice (z : Torus2) : Icc a b × Torus2 := (⟨r, Ioo_subset_Icc_self hr⟩, z)
    have hslice : Continuous slice := continuous_const.prodMk continuous_id
    have h₁ : Integrable (fun z => inner ℝ (L r (P r) z) (u r z)) volume :=
      ((hLP.inner hU₀).comp hslice).integrable_of_hasCompactSupport (.of_compactSpace _)
    have h₂ : Integrable (fun z => inner ℝ (P r z) (L r (u r) z)) volume :=
      ((hP₀.inner hLU).comp hslice).integrable_of_hasCompactSupport (.of_compactSpace _)
    have h₃ : Integrable (fun z => inner ℝ (P r z) (R r z)) volume :=
      ((hP₀.inner hR).comp hslice).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hBs := contDiff_torusLift_slice (f := B) hB (Ioo_subset_Icc_self hr)
    have hPs := contDiff_torusLift_slice (f := P) hP (Ioo_subset_Icc_self hr)
    have hUs := contDiff_torusLift_slice (f := u) hU (Ioo_subset_Icc_self hr)
    have hcomm := Proofs.integral_inner_covLap_comm_difference act hSkew hBs hPs hUs
    change (∫ z, inner ℝ (L r (P r) z) (u r z)) =
      ∫ z, inner ℝ (P r z) (L r (u r) z) at hcomm
    calc
      _ = (∫ z, -inner ℝ (L r (P r) z) (u r z)) +
          ∫ z, (inner ℝ (P r z) (L r (u r) z) + inner ℝ (P r z) (R r z)) := by
        simpa only [D, inner_neg_left, inner_add_right, Pi.neg_apply, Pi.add_apply] using
          (integral_add h₁.neg (h₂.add h₃))
      _ = -(∫ z, inner ℝ (L r (P r) z) (u r z)) +
          ((∫ z, inner ℝ (P r z) (L r (u r) z)) + ∫ z, inner ℝ (P r z) (R r z)) := by
        rw [integral_neg]
        congr 1
        exact integral_add h₂ h₃
      _ = _ := by rw [hcomm]; ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hFc hFd
    (hRc.intervalIntegrable_of_Icc hab.le)

omit [FiniteDimensional ℝ 𝔤] in
/-- The adjoint kernel row is smooth in the source time and lifted source point. -/
theorem contDiffOn_adjoint_kernel_sourceRow
    {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hs : 0 ≤ s) (ht : t ≤ T) (hp : IsCovHeatKernel act T B p) (x : Torus2) (w : E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) =>
      (p q.1 (torusProj q.2) t x).adjoint w) (Ioo s t ×ˢ univ) := by
  have hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => p q.1 (torusProj q.2) t x) (Ioo s t ×ˢ univ) := by
    obtain ⟨ξ, hξ⟩ := torusProj_surjective x
    rw [← hξ]
    exact hp.1.comp (contDiff_fst.prodMk (contDiff_snd.prodMk
      (contDiff_const.prodMk contDiff_const))).contDiffOn
      (fun _ hr => ⟨hs.trans_lt hr.1.1, hr.1.2, ht⟩)
  let adj : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  exact ((ContinuousLinearMap.apply ℝ E w).contDiff.comp adj.contDiff).comp_contDiffOn hK

omit [FiniteDimensional ℝ E] in
private theorem hasDerivAt_time_of_contDiffOn_lift {s t r : ℝ} {u : ℝ → Torus2 → E}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Ioo s t ×ˢ univ)) (hr : r ∈ Ioo s t) (z : Torus2) :
    HasDerivAt (fun v => u v z) (deriv (fun v => u v z) r) r := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective z
  have hOpen : IsOpen (Ioo s t ×ˢ (univ : Set (Fin 2 → ℝ))) := isOpen_Ioo.prod isOpen_univ
  have hmem : (r, ξ) ∈ Ioo s t ×ˢ (univ : Set (Fin 2 → ℝ)) := ⟨hr, mem_univ ξ⟩
  have hf : DifferentiableAt ℝ (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2)) (r, ξ) :=
    (hu.contDiffAt (hOpen.mem_nhds hmem)).differentiableAt (by simp)
  have hLine : DifferentiableAt ℝ (fun v : ℝ => (v, ξ)) r :=
    ((hasDerivAt_id r).prodMk (hasDerivAt_const r ξ)).differentiableAt
  exact (hf.comp r hLine).hasDerivAt

/-- Testing a smooth field against the backward kernel row converts its time
derivative minus covariant Laplacian into the difference of the endpoint pairings. -/
theorem integral_inner_adjoint_kernel_residual_eq_sub
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s a b t T : ℝ} (hs : 0 ≤ s) (hsa : s < a) (hab : a < b) (hbt : b < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {u : ℝ → Torus2 → E}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Ioo s T ×ˢ univ)) (x : Torus2) (w : E) :
    let P (r : ℝ) (z : Torus2) := (p r z t x).adjoint w
    let R (r : ℝ) (z : Torus2) := deriv (fun v => u v z) r - covLap act (B r) (u r) z
    (∫ r in a..b, ∫ z, inner ℝ (P r z) (R r z)) =
      (∫ z, inner ℝ (P b z) (u b z)) - (∫ z, inner ℝ (P a z) (u a z)) := by
  intro P R
  let L (r : ℝ) := covLap act (B r)
  let F (r : ℝ) (z : Torus2) := inner ℝ (P r z) (u r z)
  let D (r : ℝ) (z : Torus2) :=
    inner ℝ (-(L r (P r) z)) (u r z) + inner ℝ (P r z) (L r (u r) z + R r z)
  have hSub : Icc a b ⊆ Ioo s t := fun _ hr =>
    ⟨hsa.trans_le hr.1, hr.2.trans_lt hbt⟩
  have hTime (r : ℝ) (hr : r ∈ Ioo s t) : r ∈ Ioo s T := ⟨hr.1, hr.2.trans_le ht⟩
  have hBopen : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Ioo s t ×ˢ univ) :=
    hB.mono fun q hq => ⟨Ioo_subset_Icc_self (hTime q.1 hq.1), hq.2⟩
  have hUopen : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2)) (Ioo s t ×ˢ univ) :=
    hu.mono fun q hq => ⟨hTime q.1 hq.1, hq.2⟩
  have hPopen : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => P q.1 (torusProj q.2)) (Ioo s t ×ˢ univ) :=
    contDiffOn_adjoint_kernel_sourceRow hs ht hp x w
  have hDomain : Icc a b ×ˢ univ ⊆ Ioo s t ×ˢ (univ : Set (Fin 2 → ℝ)) :=
    fun _ hq => ⟨hSub hq.1, hq.2⟩
  have hP := hPopen.mono hDomain
  have hU := hUopen.mono hDomain
  have hBslab := hBopen.mono hDomain
  let embed : Icc a b × Torus2 → ℝ × Torus2 := Prod.map Subtype.val id
  have hEmbed : Continuous embed := continuous_subtype_val.prodMap continuous_id
  have hMaps (q : Icc a b × Torus2) : embed q ∈ Ioo s t ×ˢ univ :=
    ⟨hSub q.1.property, mem_univ _⟩
  have hB₁ : ContDiffOn ℝ 1
      (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Ioo s t ×ˢ univ) :=
    hBopen.of_le (by simp)
  have hU₂ : ContDiffOn ℝ 2
      (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2)) (Ioo s t ×ˢ univ) :=
    hUopen.of_le (by simp)
  have hResidual := continuousOn_time_derivative_sub_covLap_of_contDiffOn_lift act
    (B := B) (u := u) hB₁ hU₂
  have hLP : Continuous (fun q : Icc a b × Torus2 => L q.1 (P q.1) q.2) :=
    Proofs.continuous_covLap_difference_slab act hab (B := B) (u := P)
      (hBslab.of_le (by simp)) (hP.of_le (by simp))
  have hLU : Continuous (fun q : Icc a b × Torus2 => L q.1 (u q.1) q.2) :=
    Proofs.continuous_covLap_difference_slab act hab (B := B) (u := u)
      (hBslab.of_le (by simp)) (hU.of_le (by simp))
  have hR : Continuous (fun q : Icc a b × Torus2 => R q.1 q.2) := by
    change Continuous ((fun q : ℝ × Torus2 => R q.1 q.2) ∘ embed)
    exact ContinuousOn.comp_continuous (f := embed)
      (g := fun q : ℝ × Torus2 => R q.1 q.2) hResidual hEmbed hMaps
  have hDiff (r : ℝ) (hr : r ∈ interior (Icc a b)) (z : Torus2) :
      HasDerivAt (fun v => F v z) (D r z) r := by
    have hr' := hSub (interior_subset hr)
    have hBr : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Icc r T ×ˢ univ) :=
      hB.mono fun _ hq => ⟨⟨hr'.1.le.trans hq.1.1, hq.1.2⟩, hq.2⟩
    have hPd : HasDerivAt (fun v => P v z) (-(L r (P r) z)) r :=
      Proofs.hasDerivAt_isCovHeatKernel_adjoint_source act hSkew hBr hp
        (hs.trans_lt hr'.1) hr'.2 ht z x w
    have hUd := hasDerivAt_time_of_contDiffOn_lift hUopen hr' z
    have hValue : L r (u r) z + R r z = deriv (fun v => u v z) r := by
      dsimp only [R, L]
      abel
    change HasDerivAt (fun v => F v z)
      (inner ℝ (-(L r (P r) z)) (u r z) + inner ℝ (P r z) (L r (u r) z + R r z)) r
    rw [hValue, add_comm]
    exact hPd.inner ℝ hUd
  exact integral_inner_residual_of_pairing_derivative act hSkew hab (B := B) (P := P) (u := u)
    (R := R)
    (hBslab.of_le (by simp)) (hP.of_le (by simp)) (hU.of_le (by simp)) hLP hLU hR hDiff

/-- The interior pairing identity for the actual localized parametrix
(TeX L5214–5233). The source and terminal limits are separate steps. -/
theorem integral_inner_adjoint_kernel_localizedRayParametrix_residual_eq_sub
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s a b t T : ℝ} (hs : 0 ≤ s) (hsa : s < a) (hab : a < b) (hbt : b < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    (y : Fin 2 → ℝ) (e : E) {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (x : Torus2) (w : E) :
    let U := localizedRayParametrix act hSkew hB.continuousOn ψ χ y e
    let P (r : ℝ) (z : Torus2) := (p r z t x).adjoint w
    let R (r : ℝ) (z : Torus2) := deriv (fun v => U v z) r - covLap act (B r) (U r) z
    (∫ r in a..b, ∫ z, inner ℝ (P r z) (R r z)) =
      (∫ z, inner ℝ (P b z) (U b z)) - (∫ z, inner ℝ (P a z) (U a z)) :=
  integral_inner_adjoint_kernel_residual_eq_sub act hSkew hs hsa hab hbt ht hB hp
    (contDiffOn_localizedRayParametrix_torusProj act hSkew hB y e hψ hρ hψρ hχs hχ) x w

private theorem tendsto_integral_inner_localizedRayParametrix_of_continuousOn
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s b T : ℝ} (hsb : s < b) (hsT : s < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ))
    {P : ℝ → Torus2 → E}
    (hP : Continuous (fun q : Icc s b × Torus2 => P q.1 q.2))
    (y : Fin 2 → ℝ) (e : E) {c ρ : ℝ} (hc : 0 < c)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1)
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1) :
    Tendsto (fun r => ∫ z, inner ℝ (P r z)
      (localizedRayParametrix act hSkew hB.continuousOn ψ χ y e r z))
      (𝓝[>] s) (𝓝 (inner ℝ (P s (torusProj y)) e)) := by
  let U := localizedRayParametrix act hSkew hB.continuousOn ψ χ y e
  obtain ⟨Q, hQ, hQeq⟩ := Proofs.exists_continuousMap_difference_extension hsb.le hP
  let f (lag : ℝ) := Q (s + lag)
  have hf : ContinuousAt f 0 := (hQ.comp (continuous_const.add continuous_id)).continuousAt
  have hTrace := tendsto_integral_inner_localizedRayParametrix_source_of_continuous_test
    act hSkew hsT hB y e hc hψ hρ hψρ hχs hχ hψχ hNear hχ₁ hf
  have hShift : Tendsto (fun r : ℝ => r - s) (𝓝[>] s) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun r : ℝ => r - s) (𝓝 s) (𝓝 (s - s)) :=
        (continuous_id.sub continuous_const).continuousAt
      simpa only [sub_self] using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_pos.2 hr
  have hLimit : inner ℝ (f 0 (torusProj y)) e = inner ℝ (P s (torusProj y)) e := by
    dsimp only [f]
    rw [add_zero, hQeq s ⟨le_rfl, hsb.le⟩]
  rw [← hLimit]
  apply (hTrace.comp hShift).congr'
  filter_upwards [Ioo_mem_nhdsGT hsb] with r hr
  change (∫ z, inner ℝ (Q (s + (r - s)) z) (U (s + (r - s)) z)) =
    ∫ z, inner ℝ (P r z) (U r z)
  rw [show s + (r - s) = r by ring]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    change inner ℝ (Q r z) (U r z) = inner ℝ (P r z) (U r z)
    rw [hQeq r (Ioo_subset_Icc_self hr) z])

/-- At a strictly positive source time, the varying adjoint row tests the weak
source trace of the parametrix and recovers the covariant kernel at its pole. -/
theorem tendsto_integral_inner_adjoint_kernel_localizedRayParametrix_source
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s t T : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    (y : Fin 2 → ℝ) (e : E) {c ρ : ℝ} (hc : 0 < c)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1)
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1)
    (x : Torus2) (w : E) :
    Tendsto (fun r => ∫ z, inner ℝ ((p r z t x).adjoint w)
      (localizedRayParametrix act hSkew hB.continuousOn ψ χ y e r z))
      (𝓝[>] s) (𝓝 (inner ℝ w (p s (torusProj y) t x e))) := by
  let b := (s + t) / 2
  have hsb : s < b := by dsimp only [b]; linarith
  have hbt : b < t := by dsimp only [b]; linarith
  have hSubset : Icc s b ×ˢ univ ⊆ Ioo 0 t ×ˢ (univ : Set (Fin 2 → ℝ)) :=
    fun _ hq => ⟨⟨hs.trans_le hq.1.1, hq.1.2.trans_lt hbt⟩, hq.2⟩
  have hP := continuous_torusLift_slab (f := fun r z => (p r z t x).adjoint w)
    ((contDiffOn_adjoint_kernel_sourceRow le_rfl ht hp x w).continuousOn.mono hSubset)
  simpa only [ContinuousLinearMap.adjoint_inner_left] using
    tendsto_integral_inner_localizedRayParametrix_of_continuousOn
      act hSkew hsb (hst.trans_le ht) hB (P := fun r z => (p r z t x).adjoint w)
      hP y e hc hψ hρ hψρ hχs hχ hψχ hNear hχ₁

/-- The terminal trace of the actual localized parametrix pairing, also when
the terminal time is the right endpoint of the background flow's slab. -/
theorem tendsto_integral_inner_adjoint_kernel_localizedRayParametrix_terminal
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s t T : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    (y : Fin 2 → ℝ) (e : E) {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (x : Torus2) (w : E) :
    let U := localizedRayParametrix act hSkew hB.continuousOn ψ χ y e
    Tendsto (fun r => ∫ z, inner ℝ ((p r z t x).adjoint w) (U r z))
      (𝓝[<] t) (𝓝 (inner ℝ w (U t x))) := by
  intro U
  let a := (s + t) / 2
  have hsa : s < a := by dsimp only [a]; linarith
  have hat : a < t := by dsimp only [a]; linarith
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Icc a t ×ˢ univ) :=
    hB.mono (prod_mono (Icc_subset_Icc hsa.le ht) Subset.rfl)
  have hUa := (continuousOn_localizedRayParametrix_torusProj_Icc act hSkew hB y e
    hψ.continuous hρ hψρ hχs hχ hsa).mono (prod_mono (Icc_subset_Icc_right ht) Subset.rfl)
  have hUi (r : ℝ) (hr : r ∈ Ioo a t) : ContDiff ℝ (⊤ : ℕ∞) (U r ∘ torusProj) :=
    contDiff_torusLift_slice (f := U)
      (contDiffOn_localizedRayParametrix_torusProj act hSkew hB y e hψ hρ hψρ hχs hχ)
      ⟨hsa.trans hr.1, hr.2.trans_le ht⟩
  exact Proofs.tendsto_integral_inner_adjoint_kernel_terminal_of_continuousOn act hSkew
    (hs.trans_lt hsa) hat ht hBa hp hUa hUi x w

private theorem intervalIntegral_eq_sub_of_interior_pairing {s t fs ft : ℝ}
    {F R : ℝ → ℝ} (hst : s < t) (hInt : IntervalIntegrable R volume s t)
    (hF : ∀ a ∈ Ioo s t, ∀ b ∈ Ioo s t, a < b → (∫ r in a..b, R r) = F b - F a)
    (hs : Tendsto F (𝓝[>] s) (𝓝 fs)) (ht : Tendsto F (𝓝[<] t) (𝓝 ft)) :
    (∫ r in s..t, R r) = ft - fs := by
  let J (b : ℝ) := ∫ r in s..b, R r
  have hJ : ContinuousOn J (Icc s t) := by
    simpa only [uIcc_of_le hst.le] using
      intervalIntegral.continuousOn_primitive_interval' hInt left_mem_uIcc
  have hSub (a b : ℝ) (hsa : s ≤ a) (hbt : b ≤ t) (hab : a ≤ b) :
      IntervalIntegrable R volume a b :=
    hInt.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le hst.le]
      exact Icc_subset_Icc hsa hbt)
  have hJs : Tendsto J (𝓝[>] s) (𝓝 0) := by
    have hWithin : 𝓝[>] s ≤ 𝓝[Icc s t] s := le_inf nhdsWithin_le_nhds <|
      le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsGT hst) Ioo_subset_Icc_self)
    simpa only [J, intervalIntegral.integral_same] using
      (hJ s ⟨le_rfl, hst.le⟩).tendsto.mono_left hWithin
  have hAt (b : ℝ) (hb : b ∈ Ioo s t) : J b - F b = -fs := by
    have hConst : Tendsto (fun a => J a - F a) (𝓝[>] s) (𝓝 (J b - F b)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT hb.1] with a ha
      have hab : a < b := ha.2
      have ha' : a ∈ Ioo s t := ⟨ha.1, hab.trans hb.2⟩
      have hAdd : J a + (∫ r in a..b, R r) = J b :=
        intervalIntegral.integral_add_adjacent_intervals
          (hSub s a le_rfl ha'.2.le ha.1.le) (hSub a b ha.1.le hb.2.le hab.le)
      rw [hF a ha' b hb hab] at hAdd
      linarith
    exact tendsto_nhds_unique hConst (by simpa only [zero_sub] using hJs.sub hs)
  have hJt : Tendsto J (𝓝[<] t) (𝓝 (J t)) :=
    (hJ t ⟨hst.le, le_rfl⟩).tendsto.mono_left <| le_inf nhdsWithin_le_nhds <|
      le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hst) Ioo_subset_Icc_self)
  have hConst : Tendsto (fun b => J b - F b) (𝓝[<] t) (𝓝 (-fs)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT hst] with b hb using (hAt b hb).symm
  have hEq := tendsto_nhds_unique (hJt.sub ht) hConst
  change J t = ft - fs
  linarith

/-- The full-interval Duhamel pairing once the actual scalar residual pairing is
integrable. The source and terminal terms are the actual kernel and localized
parametrix, respectively. -/
theorem integral_inner_adjoint_kernel_localizedRayParametrix_residual_eq_sub_of_intervalIntegrable
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s t T : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    (y : Fin 2 → ℝ) (e : E) {c ρ : ℝ} (hc : 0 < c)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1)
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1)
    (x : Torus2) (w : E) :
    let U := localizedRayParametrix act hSkew hB.continuousOn ψ χ y e
    let R (r : ℝ) (z : Torus2) := deriv (fun v => U v z) r - covLap act (B r) (U r) z
    let W (r : ℝ) := ∫ z, inner ℝ ((p r z t x).adjoint w) (R r z)
    IntervalIntegrable W volume s t →
      (∫ r in s..t, W r) = inner ℝ w (U t x) - inner ℝ w (p s (torusProj y) t x e) := by
  intro U R W hInt
  let F (r : ℝ) := ∫ z, inner ℝ ((p r z t x).adjoint w) (U r z)
  refine intervalIntegral_eq_sub_of_interior_pairing (F := F) hst hInt ?_ ?_ ?_
  · intro a ha b hb hab
    exact integral_inner_adjoint_kernel_localizedRayParametrix_residual_eq_sub
      act hSkew hs.le ha.1 hab hb.2 ht hB hp y e hψ hρ hψρ hχs hχ x w
  · exact tendsto_integral_inner_adjoint_kernel_localizedRayParametrix_source
      act hSkew hs hst ht hB hp y e hc hψ hρ hψρ hχs hχ hψχ hNear hχ₁ x w
  · exact tendsto_integral_inner_adjoint_kernel_localizedRayParametrix_terminal
      act hSkew hs.le hst ht hB hp y e hψ hρ hψρ hχs hχ x w

/-- At source time zero, the Duhamel identity uses the smooth closed-source
extension of the actual covariant kernel. The extension is determined by the
positive-source rows and gives the initial term in TeX L5214–5233. -/
theorem exists_integral_inner_adjoint_kernel_localizedRayParametrix_residual_eq_sub_at_zero
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {t T : ℝ} (ht₀ : 0 < t) (ht : t ≤ T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc 0 T ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    (y : Fin 2 → ℝ) (e : E) {c ρ : ℝ} (hc : 0 < c)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1)
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1) :
    ∃ K : ℝ → Torus2 → Torus2 → E →L[ℝ] E,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
          K q.1 (torusProj q.2.1) (torusProj q.2.2))
        (Icc 0 (t / 2) ×ˢ univ) ∧
      (∀ r ∈ Ioc 0 (t / 2), ∀ z x, K r z x = p r z t x) ∧
      ∀ (x : Torus2) (w : E),
        let U := localizedRayParametrix act hSkew hB.continuousOn ψ χ y e
        let R (r : ℝ) (z : Torus2) := deriv (fun v => U v z) r - covLap act (B r) (U r) z
        let W (r : ℝ) := ∫ z, inner ℝ ((p r z t x).adjoint w) (R r z)
        IntervalIntegrable W volume 0 t →
          (∫ r in 0..t, W r) = inner ℝ w (U t x) - inner ℝ w (K 0 (torusProj y) x e) := by
  have hHalf : 0 < t / 2 := half_pos ht₀
  have hHalft : t / 2 < t := half_lt_self ht₀
  have hBt := hB.mono (prod_mono (Icc_subset_Icc_right ht) Subset.rfl)
  obtain ⟨K, hK, hK_eq, -⟩ :=
    exists_covHeatKernel_closed_source_joint act hSkew hHalf hHalft ht hBt hp
  refine ⟨K, hK, hK_eq, ?_⟩
  intro x w U R W hInt
  let F (r : ℝ) := ∫ z, inner ℝ ((p r z t x).adjoint w) (U r z)
  refine intervalIntegral_eq_sub_of_interior_pairing (F := F) ht₀ hInt ?_ ?_ ?_
  · intro a ha b hb hab
    exact integral_inner_adjoint_kernel_localizedRayParametrix_residual_eq_sub
      act hSkew le_rfl ha.1 hab hb.2 ht hB hp y e hψ hρ hψρ hχs hχ x w
  · obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have hRow : ContinuousOn
        (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj q.2) (torusProj ξ))
        (Icc 0 (t / 2) ×ˢ univ) :=
      hK.continuousOn.comp (continuous_fst.prodMk (continuous_snd.prodMk
        continuous_const)).continuousOn (fun _ hq => ⟨hq.1, mem_univ _⟩)
    have hAdjointRow := continuous_torusLift_slab
      (f := fun r z => (K r z (torusProj ξ)).adjoint w)
      ((ContinuousLinearMap.adjoint.continuous.comp_continuousOn hRow).clm_apply continuousOn_const)
    have hSource := tendsto_integral_inner_localizedRayParametrix_of_continuousOn
      act hSkew hHalf (ht₀.trans_le ht) hB (P := fun r z => (K r z (torusProj ξ)).adjoint w)
      hAdjointRow y e hc hψ hρ hψρ hχs hχ
      hψχ hNear hχ₁
    rw [ContinuousLinearMap.adjoint_inner_left] at hSource
    apply hSource.congr'
    filter_upwards [Ioo_mem_nhdsGT hHalf] with r hr
    exact integral_congr_ae (Eventually.of_forall fun z => by
      change inner ℝ ((K r z (torusProj ξ)).adjoint w) (U r z) =
        inner ℝ ((p r z t (torusProj ξ)).adjoint w) (U r z)
      rw [hK_eq r ⟨hr.1, hr.2.le⟩])
  · exact tendsto_integral_inner_adjoint_kernel_localizedRayParametrix_terminal
      act hSkew le_rfl ht₀ ht hB hp y e hψ hρ hψρ hχs hχ x w

/-- Transfer an integrable time-lag row to the original time interval and rewrite its integral. -/
theorem intervalIntegrable_and_integral_eq_prod_of_lag {s t : ℝ}
    (hst : s ≤ t) {G : ℝ → Torus2 → ℝ}
    (hG : Integrable (fun q : ℝ × Torus2 => G (s + q.1) q.2)
      (((volume : Measure ℝ).restrict (Ioo 0 (t - s))).prod (volume : Measure Torus2))) :
    IntervalIntegrable (fun r => ∫ z, G r z) volume s t ∧
      (∫ r in s..t, ∫ z, G r z) =
        ∫ q : ℝ × Torus2, G (s + q.1) q.2
          ∂(((volume : Measure ℝ).restrict (Ioo 0 (t - s))).prod (volume : Measure Torus2)) := by
  let W (r : ℝ) := ∫ z, G r z
  have hLag : IntervalIntegrable (fun r => W (s + r)) volume 0 (t - s) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_nonneg.mpr hst)).2 hG.integral_prod_left
  refine ⟨(IntervalIntegrable.comp_add_left_iff (c := s)).1 ?_, ?_⟩
  · simpa only [sub_self] using hLag
  · calc
      _ = ∫ r in 0..(t - s), W (s + r) := by
        rw [intervalIntegral.integral_comp_add_left, add_zero, add_sub_cancel]
      _ = ∫ r in Ioo 0 (t - s), W (s + r) := by
        rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hst), integral_Ioc_eq_integral_Ioo]
      _ = _ := (integral_prod _ hG).symm

private theorem exists_integrable_and_integral_norm_le_of_parametrix_weights (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 0 < T → T ≤ 1 → ∀ (x y : Torus2)
      {G : ℝ × Torus2 → ℝ}, ContinuousOn G (Ioo 0 T ×ˢ univ) →
      ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      let μ := ((volume : Measure ℝ).restrict (Ioo 0 T)).prod (volume : Measure Torus2)
      let H := fun q : ℝ × Torus2 => torusHeatKernel (T - q.1) (x - q.2)
      let K := fun q : ℝ × Torus2 => torusHeatKernel q.1 (q.2 - y)
      (∀ q ∈ Ioo 0 T ×ˢ (univ : Set Torus2), ‖G q‖ ≤
        a * (H q * K q * (1 + ‖q.2 - y‖ / Real.sqrt q.1) ^ 2) +
          b * (H q * K q * (‖q.2 - y‖ / q.1)) +
          c * (H q * (q.1 ^ k * Real.exp (-‖q.2 - y‖ ^ 2 / (16 * q.1))))) →
      Integrable G μ ∧ (∫ q, ‖G q‖ ∂μ) ≤
        C * Real.exp (-‖x - y‖ ^ 2 / (64 * T)) *
          (a + b * Real.sqrt T / T + c * T ^ (k + 1)) := by
  obtain ⟨C₁, hC₁, hWeights⟩ := exists_parametrix_timeSpace_convolution_weights_le
  obtain ⟨C₂, hC₂, hSep⟩ := exists_parametrix_timeSpace_separated_gaussian_le k
  refine ⟨max C₁ C₂, hC₁.trans_le (le_max_left _ _), ?_⟩
  intro T hT hT₁ x y G hG a b c ha hb hc μ H K hBound
  let Q (q : ℝ × Torus2) := H q * K q * (1 + ‖q.2 - y‖ / Real.sqrt q.1) ^ 2
  let L (q : ℝ × Torus2) := H q * K q * (‖q.2 - y‖ / q.1)
  let S (q : ℝ × Torus2) := H q * (q.1 ^ k * Real.exp (-‖q.2 - y‖ ^ 2 / (16 * q.1)))
  let W (q : ℝ × Torus2) := a * Q q + b * L q + c * S q
  let e := Real.exp (-‖x - y‖ ^ 2 / (64 * T))
  obtain ⟨hQ, hL, hQB, hLB⟩ := hWeights hT hT₁ x y
  obtain ⟨hS, hSB⟩ := hSep hT hT₁ x y
  have hQa : Integrable (fun q => a * Q q) μ := hQ.const_mul a
  have hLb : Integrable (fun q => b * L q) μ := hL.const_mul b
  have hSc : Integrable (fun q => c * S q) μ := hS.const_mul c
  have hQL : Integrable (fun q => a * Q q + b * L q) μ := hQa.add hLb
  have hW : Integrable W μ := hQL.add hSc
  have hMeasure : μ = ((volume : Measure (ℝ × Torus2)).restrict (Ioo 0 T ×ˢ univ)) := by
    dsimp only [μ]
    rw [Measure.volume_eq_prod ℝ Torus2,
      ← Measure.restrict_univ (μ := (volume : Measure Torus2)), Measure.prod_restrict,
      Measure.restrict_univ]
  have hAES : AEStronglyMeasurable G μ :=
    hMeasure.symm ▸ hG.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  have hAE : ∀ᵐ q ∂μ, ‖G q‖ ≤ W q := by
    rw [hMeasure]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with q hq
    exact hBound q hq
  have hInt := hW.mono' hAES hAE
  refine ⟨hInt, (integral_mono_ae hInt.norm hW hAE).trans ?_⟩
  calc
    (∫ q, W q ∂μ) = a * (∫ q, Q q ∂μ) + b * (∫ q, L q ∂μ) + c * (∫ q, S q ∂μ) := by
      dsimp only [W]
      rw [integral_add hQL hSc, integral_add hQa hLb]
      simp only [integral_const_mul]
    _ ≤ a * (C₁ * e) + b * (C₁ * Real.sqrt T * e / T) + c * (C₂ * T ^ (k + 1) * e) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hQB ha)
        (mul_le_mul_of_nonneg_left hLB hb)) (mul_le_mul_of_nonneg_left hSB hc)
    _ ≤ max C₁ C₂ * e * (a + b * Real.sqrt T / T + c * T ^ (k + 1)) := by
      calc
        _ = C₁ * (e * (a + b * Real.sqrt T / T)) + C₂ * (e * (c * T ^ (k + 1))) := by ring
        _ ≤ max C₁ C₂ * (e * (a + b * Real.sqrt T / T)) +
            max C₁ C₂ * (e * (c * T ^ (k + 1))) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by dsimp only [e]; positivity))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by dsimp only [e]; positivity))
        _ = max C₁ C₂ * e * (a + b * Real.sqrt T / T + c * T ^ (k + 1)) := by ring

/-- Internal: the `√(3r)` displacement ratio is at most the `√r` one. -/
private theorem div_sqrt_three_mul_le_div_sqrt {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    x / Real.sqrt (3 * r) ≤ x / Real.sqrt r :=
  div_le_div_of_nonneg_left hx (Real.sqrt_pos.2 hr) (Real.sqrt_le_sqrt (by linarith))

/-- Internal: the transport factor is bounded by `2 (A + F) (1 + d/√r)`. -/
private theorem residual_transportFactor_le {r Ar Fr A F disp d : ℝ} (hr : 0 < r)
    (hA : 0 ≤ A) (hAr : Ar ≤ A) (hFr₀ : 0 ≤ Fr) (hFr : Fr ≤ F)
    (hdisp₀ : 0 ≤ disp) (hdisp : disp ≤ 2 * d) :
    Ar + disp / Real.sqrt r * Fr ≤ 2 * (A + F) * (1 + d / Real.sqrt r) := by
  have hs := Real.sqrt_pos.2 hr
  have hd : 0 ≤ d := by linarith
  have hF : 0 ≤ F := hFr₀.trans hFr
  have hu : 0 ≤ d / Real.sqrt r := by positivity
  have hq : disp / Real.sqrt r ≤ 2 * (d / Real.sqrt r) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hdisp hs.le
  calc Ar + disp / Real.sqrt r * Fr ≤ A + 2 * (d / Real.sqrt r) * F :=
        add_le_add hAr (mul_le_mul hq hFr hFr₀ (by positivity))
    _ ≤ 2 * (A + F) * (1 + d / Real.sqrt r) := by
        nlinarith [mul_nonneg hu hA, mul_nonneg hu hF]

/-- Internal: the covariant-Laplacian term, grouped into the quadratic and linear weights. -/
private theorem residual_lapBound_le_weights {r K Ar Fr A F disp d chi H eN : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) (hAr₀ : 0 ≤ Ar) (hAr : Ar ≤ A) (hFr₀ : 0 ≤ Fr) (hFr : Fr ≤ F)
    (hdisp₀ : 0 ≤ disp) (hdisp : disp ≤ 2 * d) (hchi : |chi| ≤ 1) (hH : 0 ≤ H)
    (heN : 0 ≤ eN) :
    H * |chi| * ((6 * K ^ 2 * (Ar + disp / Real.sqrt r * Fr) ^ 2 +
        K * disp * r⁻¹ * Ar) * eN) ≤
      (24 * K ^ 2 * (A + F) ^ 2 * (H * (1 + d / Real.sqrt r) ^ 2) +
        2 * K * A * (H * (d / r))) * eN := by
  have hA : 0 ≤ A := hAr₀.trans hAr
  have hX₀ : 0 ≤ Ar + disp / Real.sqrt r * Fr := by positivity
  have hsq : (Ar + disp / Real.sqrt r * Fr) ^ 2 ≤
      (2 * (A + F) * (1 + d / Real.sqrt r)) ^ 2 :=
    pow_le_pow_left₀ hX₀ (residual_transportFactor_le hr hA hAr hFr₀ hFr hdisp₀ hdisp) 2
  have hlin : K * disp * r⁻¹ * Ar ≤ 2 * K * A * (d / r) := by
    have hm : disp * Ar ≤ 2 * d * A := mul_le_mul hdisp hAr hAr₀ (by linarith)
    have hr' : 0 ≤ r⁻¹ := inv_nonneg.2 hr.le
    calc K * disp * r⁻¹ * Ar = K * r⁻¹ * (disp * Ar) := by ring
      _ ≤ K * r⁻¹ * (2 * d * A) := mul_le_mul_of_nonneg_left hm (mul_nonneg hK hr')
      _ = 2 * K * A * (d / r) := by rw [div_eq_mul_inv]; ring
  have hin₀ : 0 ≤ (6 * K ^ 2 * (Ar + disp / Real.sqrt r * Fr) ^ 2 +
      K * disp * r⁻¹ * Ar) * eN := by positivity
  calc _ ≤ H * 1 * ((6 * K ^ 2 * (Ar + disp / Real.sqrt r * Fr) ^ 2 +
          K * disp * r⁻¹ * Ar) * eN) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hchi hH) hin₀
    _ ≤ H * ((6 * K ^ 2 * (2 * (A + F) * (1 + d / Real.sqrt r)) ^ 2 +
          2 * K * A * (d / r)) * eN) := by
        rw [mul_one]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ heN) hH
        exact add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity)) hlin
    _ = _ := by ring

/-- Internal: the periodic-image term, absorbed into the quadratic weight. -/
private theorem residual_imageBound_le_weight {r τ P K Ar Fr A F disp d chi H eN : ℝ}
    (hr : 0 < r) (hrτ : r ≤ τ) (hP : 0 ≤ P) (hK : 0 ≤ K) (hAr₀ : 0 ≤ Ar) (hAr : Ar ≤ A)
    (hFr₀ : 0 ≤ Fr) (hFr : Fr ≤ F) (hdisp₀ : 0 ≤ disp) (hdisp : disp ≤ 2 * d)
    (hchi : |chi| ≤ 1) (hH : 0 ≤ H) (heN : 0 ≤ eN) :
    P * r ^ 10 * H * (K * (Ar + disp / Real.sqrt (3 * r) * Fr) * eN) * |chi| ≤
      2 * P * τ ^ 10 * K * (A + F) * (H * (1 + d / Real.sqrt r) ^ 2) * eN := by
  have hA : 0 ≤ A := hAr₀.trans hAr
  have hF : 0 ≤ F := hFr₀.trans hFr
  have hd : 0 ≤ d := by linarith
  have hu : 0 ≤ d / Real.sqrt r := by positivity
  have h3 : disp / Real.sqrt (3 * r) * Fr ≤ disp / Real.sqrt r * Fr :=
    mul_le_mul_of_nonneg_right (div_sqrt_three_mul_le_div_sqrt hr hdisp₀) hFr₀
  have hfac : Ar + disp / Real.sqrt (3 * r) * Fr ≤
      2 * (A + F) * (1 + d / Real.sqrt r) ^ 2 :=
    calc _ ≤ Ar + disp / Real.sqrt r * Fr := by linarith
      _ ≤ 2 * (A + F) * (1 + d / Real.sqrt r) :=
          residual_transportFactor_le hr hA hAr hFr₀ hFr hdisp₀ hdisp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hu hu]) (by positivity)
  have hpow : r ^ 10 ≤ τ ^ 10 := pow_le_pow_left₀ hr.le hrτ 10
  have hX₀ : 0 ≤ Ar + disp / Real.sqrt (3 * r) * Fr := by positivity
  calc _ ≤ P * r ^ 10 * H * (K * (Ar + disp / Real.sqrt (3 * r) * Fr) * eN) * 1 :=
        mul_le_mul_of_nonneg_left hchi (by positivity)
    _ ≤ P * τ ^ 10 * H * (K * (2 * (A + F) * (1 + d / Real.sqrt r) ^ 2) * eN) := by
        rw [mul_one]
        refine mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow hP) hH) ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hK) heN
    _ = _ := by ring

/-- Internal: the cutoff term at exponent `k + 1` loses one lag power to `Q`. -/
private theorem residual_cutoffBound_le_weight (k : ℕ)
    {r C K Ar Fr A F disp d Df lapc D eN : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1) (hC : 0 ≤ C) (hK : 0 ≤ K) (hAr₀ : 0 ≤ Ar) (hAr : Ar ≤ A)
    (hFr₀ : 0 ≤ Fr) (hFr : Fr ≤ F) (hdisp₀ : 0 ≤ disp) (hdisp : disp ≤ 2 * d)
    (hdπ : d ≤ Real.pi) (hDf : 0 ≤ Df) (hD : Df + |lapc| ≤ D) (heN : 0 ≤ eN) :
    C * r ^ (k + 1) * Real.exp (-d ^ 2 / (16 * r)) *
        ((2 * Df + |lapc|) * eN + 2 * Df * (K * (Ar + disp / Real.sqrt (3 * r) * Fr) * eN)) ≤
      2 * C * D * (1 + K * (A + 2 * Real.pi * F)) *
        (r ^ k * Real.exp (-d ^ 2 / (16 * r))) * eN := by
  have hl := abs_nonneg lapc
  have hD₀ : 0 ≤ D := by linarith
  have h2D : 2 * Df + |lapc| ≤ 2 * D := by linarith
  have hDfD : Df ≤ D := by linarith
  have hF : 0 ≤ F := hFr₀.trans hFr
  have hs3 : 0 < Real.sqrt (3 * r) := Real.sqrt_pos.2 (by linarith)
  have hr3 : r ≤ Real.sqrt (3 * r) :=
    (le_abs_self r).trans (Real.abs_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hr₁ hr.le]))
  have hq : r / Real.sqrt (3 * r) ≤ 1 := (div_le_one₀ hs3).2 hr3
  have hdispπ : disp * Fr ≤ 2 * Real.pi * F :=
    mul_le_mul (by linarith) hFr hFr₀ (by positivity)
  have hrX : r * (Ar + disp / Real.sqrt (3 * r) * Fr) ≤ A + 2 * Real.pi * F := by
    rw [mul_add]
    refine add_le_add ((mul_le_of_le_one_left hAr₀ hr₁).trans hAr) ?_
    calc r * (disp / Real.sqrt (3 * r) * Fr) = r / Real.sqrt (3 * r) * (disp * Fr) := by ring
      _ ≤ 1 * (disp * Fr) := mul_le_mul_of_nonneg_right hq (by positivity)
      _ ≤ _ := by rw [one_mul]; exact hdispπ
  have hI₁ : r * ((2 * Df + |lapc|) * eN) ≤ 2 * D * eN :=
    calc _ ≤ 1 * ((2 * Df + |lapc|) * eN) := mul_le_mul_of_nonneg_right hr₁ (by positivity)
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right h2D heN
  have hI₂ : r * (2 * Df * (K * (Ar + disp / Real.sqrt (3 * r) * Fr) * eN)) ≤
      2 * D * (K * (A + 2 * Real.pi * F)) * eN :=
    calc _ = 2 * Df * K * eN * (r * (Ar + disp / Real.sqrt (3 * r) * Fr)) := by ring
      _ ≤ 2 * D * K * eN * (A + 2 * Real.pi * F) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by linarith) hK) heN) hrX (by positivity) (by positivity)
      _ = _ := by ring
  calc _ = C * r ^ k * Real.exp (-d ^ 2 / (16 * r)) *
        (r * ((2 * Df + |lapc|) * eN +
          2 * Df * (K * (Ar + disp / Real.sqrt (3 * r) * Fr) * eN))) := by
        ring
    _ ≤ C * r ^ k * Real.exp (-d ^ 2 / (16 * r)) *
        (2 * D * eN + 2 * D * (K * (A + 2 * Real.pi * F)) * eN) :=
        mul_le_mul_of_nonneg_left (by rw [mul_add]; exact add_le_add hI₁ hI₂) (by positivity)
    _ = _ := by ring

/-- Internal algebra: group the three residual contributions (exponent `k + 1` in the
cutoff term) into the three convolution weights, with `‖e‖` kept outside. -/
private theorem actualParametrixResidualBound_le_weights (k : ℕ)
    {r τ C P K Ar Fr A F disp d Df lapc D chi H eN : ℝ}
    (hr : 0 < r) (hrτ : r ≤ τ) (hτ : τ ≤ 1) (hC : 0 ≤ C) (hP : 0 ≤ P) (hK : 0 ≤ K)
    (hAr₀ : 0 ≤ Ar) (hAr : Ar ≤ A) (hFr₀ : 0 ≤ Fr) (hFr : Fr ≤ F)
    (hdisp₀ : 0 ≤ disp) (hdisp : disp ≤ 2 * d) (hdπ : d ≤ Real.pi)
    (hDf : 0 ≤ Df) (hD : Df + |lapc| ≤ D) (hchi : |chi| ≤ 1) (hH : 0 ≤ H) (heN : 0 ≤ eN) :
    let Q := K * (Ar + disp / Real.sqrt (3 * r) * Fr) * eN
    C * r ^ (k + 1) * Real.exp (-d ^ 2 / (16 * r)) *
          ((2 * Df + |lapc|) * eN + 2 * Df * Q) +
        H * |chi| * ((6 * K ^ 2 * (Ar + disp / Real.sqrt r * Fr) ^ 2 +
          K * disp * r⁻¹ * Ar) * eN) +
        P * r ^ 10 * H * Q * |chi| ≤
      (2 * C * D * (1 + K * (A + 2 * Real.pi * F)) *
          (r ^ k * Real.exp (-d ^ 2 / (16 * r))) +
        (24 * K ^ 2 * (A + F) ^ 2 + 2 * P * τ ^ 10 * K * (A + F)) *
          (H * (1 + d / Real.sqrt r) ^ 2) +
        2 * K * A * (H * (d / r))) * eN := by
  intro Q
  have h₁ := residual_cutoffBound_le_weight k hr (hrτ.trans hτ) hC hK hAr₀ hAr hFr₀ hFr
    hdisp₀ hdisp hdπ hDf hD heN
  have h₂ := residual_lapBound_le_weights hr hK hAr₀ hAr hFr₀ hFr hdisp₀ hdisp hchi hH heN
  have h₃ := residual_imageBound_le_weight hr hrτ hP hK hAr₀ hAr hFr₀ hFr hdisp₀ hdisp
    hchi hH heN
  calc _ ≤ _ := add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by ring

/-- The actual localized residual has three spatial envelopes on a closed smooth slab.
The coefficients use the time derivative and curvature norms on the whole slab
(TeX L5224–5268). -/
theorem exists_norm_localizedRayParametrix_residual_le_weights_on_slab {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (k : ℕ) {c : ℝ} (hc : 0 < c) {χ : (Fin 2 → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ (S : YMHSetting n 𝔤 V)
      (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
      (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
      (_hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
        (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
          (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
      {s t T : ℝ} (_hst : s < t) (_ht : t ≤ T) (_hlag : t - s ≤ 1)
      {B : ℝ → Torus2 → OneFormVal 𝔤} (hYM : IsYMFlowOn S (Icc s T) B)
      (y : Fin 2 → ℝ) (e : E) {ψ : (Fin 2 → ℝ) → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      {ρ : ℝ} (_hρ : ρ < Real.pi) (_hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
      (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1)
      {a f : ℝ → ℝ} (_ha₀ : ∀ r ∈ Icc s t, 0 ≤ a r) (_hf₀ : ∀ r ∈ Icc s t, 0 ≤ f r)
      (_ha : IntervalIntegrable a volume s t) (_hf : IntervalIntegrable f volume s t)
      (_hf₂ : IntervalIntegrable (fun r => f r ^ 2) volume s t)
      (_hTime : ∀ r ∈ Ioo s t, ∀ x j, ‖deriv (fun u => B u x) r j‖ ≤ a r)
      (_hCurv : ∀ r ∈ Ioo s t, ∀ x i j, ‖curvature S (B r) x i j‖ ≤ f r),
      let U := localizedRayParametrix act hSkew hYM.1.continuousOn ψ χ y e
      let R (r : ℝ) (z : Torus2) := deriv (fun u => U u z) r - covLap act (B r) (U r) z
      let τ := t - s
      let A := ∫ r in s..t, a r
      let F := Real.sqrt (∫ r in s..t, f r ^ 2)
      let N := (1 + ‖act.toContinuousBilinearMap‖) ^ 2
      ∀ r ∈ Ioo 0 τ, ∀ z : Torus2, ‖R (s + r) z‖ ≤
        (M * N * (1 + A + F) * (r ^ k * Real.exp (-‖z - torusProj y‖ ^ 2 / (16 * r))) +
          M * N * ((A + F) ^ 2 + τ ^ 10 * (A + F)) * (torusHeatKernel r (z - torusProj y) *
            (1 + ‖z - torusProj y‖ / Real.sqrt r) ^ 2) +
          M * N * A * (torusHeatKernel r (z - torusProj y) * (‖z - torusProj y‖ / r))) * ‖e‖ := by
  obtain ⟨C₀, P, hC₀, hP, hResidual⟩ :=
    exists_hasDerivAt_actualLocalizedTransport_residual_norm_le (n := n) (𝔤 := 𝔤)
      (V := V) (E := E) (k + 1) hc
  obtain ⟨D, hD, hCutoff⟩ := exists_centredCellLiftCutoff_derivatives_le hχs hχ
  let M := max 24 (max (2 * P) (2 * C₀ * D * (1 + 2 * Real.pi)))
  have hM₂₄ : 24 ≤ M := le_max_left _ _
  have hM₂ : 2 ≤ M := (by norm_num : (2 : ℝ) ≤ 24).trans hM₂₄
  have hMP : 2 * P ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMC : 2 * C₀ * D * (1 + 2 * Real.pi) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) hM₂₄
  refine ⟨M, hM, ?_⟩
  intro S act hSkew hBracket s t T hst ht hlag B hYM y e ψ hψ ρ hρ hψρ
    hψχ a f ha₀ hf₀ ha hf hf₂ hTime hCurv U R τ A F N
  have hτ : 0 < τ := sub_pos.2 hst
  let K := ‖act.toContinuousBilinearMap‖
  have hK : 0 ≤ K := norm_nonneg act.toContinuousBilinearMap
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hst.le ha₀
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hN₁ : 1 ≤ N := by dsimp only [N]; nlinarith
  have hKN : K ≤ N := by dsimp only [N]; nlinarith
  have hK₂N : K ^ 2 ≤ N := by dsimp only [N]; nlinarith
  have hN : 0 ≤ N := sq_nonneg _
  let Cquad := 24 * K ^ 2 * (A + F) ^ 2 + 2 * P * τ ^ 10 * K * (A + F)
  let Clin := 2 * K * A
  let Ccut := 2 * C₀ * D * (1 + K * (A + 2 * Real.pi * F))
  have hQuad : Cquad ≤ M * N * ((A + F) ^ 2 + τ ^ 10 * (A + F)) := by
    dsimp only [Cquad]
    rw [mul_add (M * N)]
    refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul hM₂₄ hK₂N (sq_nonneg _) hM.le)
      (sq_nonneg _)) ?_
    calc
      _ = (2 * P * K) * (τ ^ 10 * (A + F)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hMP hKN hK hM.le) (by positivity)
  have hLin : Clin ≤ M * N * A :=
    mul_le_mul_of_nonneg_right (mul_le_mul hM₂ hKN hK hM.le) hA
  have hAF : A + 2 * Real.pi * F ≤ (1 + 2 * Real.pi) * (A + F) := by
    nlinarith [mul_nonneg Real.pi_pos.le hA]
  have hCutAux : 1 + K * (A + 2 * Real.pi * F) ≤ (1 + 2 * Real.pi) * (N * (1 + A + F)) := by
    have hOne : 1 ≤ (1 + 2 * Real.pi) * N :=
      hN₁.trans (le_mul_of_one_le_left hN (by linarith [Real.pi_pos]))
    calc
      _ ≤ 1 + N * ((1 + 2 * Real.pi) * (A + F)) :=
        add_le_add le_rfl (mul_le_mul hKN hAF (by positivity) hN)
      _ ≤ (1 + 2 * Real.pi) * N + N * ((1 + 2 * Real.pi) * (A + F)) := add_le_add hOne le_rfl
      _ = _ := by ring
  have hCut : Ccut ≤ M * N * (1 + A + F) := by
    calc
      _ ≤ (2 * C₀ * D) * ((1 + 2 * Real.pi) * (N * (1 + A + F))) :=
        mul_le_mul_of_nonneg_left hCutAux (by positivity)
      _ = (2 * C₀ * D * (1 + 2 * Real.pi)) * N * (1 + A + F) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMC hN) (by positivity)
  have hAux (r : ℝ) (hr : r ∈ Ioo 0 τ) : s + r ∈ Ioo s t := by
    constructor <;> dsimp only [τ] at hr <;> linarith [hr.1, hr.2]
  have hPoint (r : ℝ) (hr : r ∈ Ioo 0 τ) (z : Torus2) :
      ‖R (s + r) z‖ ≤
        (Ccut * (r ^ k * Real.exp (-‖z - torusProj y‖ ^ 2 / (16 * r))) +
          Cquad * (torusHeatKernel r (z - torusProj y) *
            (1 + ‖z - torusProj y‖ / Real.sqrt r) ^ 2) +
          Clin * (torusHeatKernel r (z - torusProj y) * (‖z - torusProj y‖ / r))) * ‖e‖ := by
    have hr' := hAux r hr
    have hsub : Icc s (s + r) ⊆ Icc s t := Icc_subset_Icc_right hr'.2.le
    have hsubInt (g : ℝ → ℝ) (hg : IntervalIntegrable g volume s t) :
        IntervalIntegrable g volume s (s + r) :=
      hg.mono_set (by rw [uIcc_of_le hr'.1.le, uIcc_of_le hst.le]; exact hsub)
    obtain ⟨dR, hdR, hRes⟩ := hResidual S act hSkew hBracket hYM y
      (show r ∈ Ioo 0 (T - s) from ⟨hr.1, (lt_sub_iff_add_lt.mpr
        (by simpa only [add_comm r s] using hr'.2.trans_le ht))⟩) (hr.2.le.trans hlag) e
      hψ hρ hψρ hψχ hχs hNear hχ (fun u hu => ha₀ u (hsub hu)) (fun u hu => hf₀ u (hsub hu))
      (hsubInt _ ha) (hsubInt _ hf) (hsubInt _ hf₂)
      (fun u hu => hTime u ⟨hu.1, hu.2.trans_lt hr'.2⟩)
      (fun u hu => hCurv u ⟨hu.1, hu.2.trans_lt hr'.2⟩) z
    let δ := centredCellLift y z - y
    let d := ‖z - torusProj y‖
    let Aᵣ := ∫ u in s..(s + r), a u
    let Fᵣ := Real.sqrt (∫ u in s..(s + r), f u ^ 2)
    have hAᵣ : 0 ≤ Aᵣ := intervalIntegral.integral_nonneg hr'.1.le (fun u hu => ha₀ u (hsub hu))
    have hAᵣA : Aᵣ ≤ A := intervalIntegral.integral_mono_interval le_rfl hr'.1.le hr'.2.le
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => ha₀ u (Ioc_subset_Icc_self hu)) ha
    have hFᵣF : Fᵣ ≤ F := Real.sqrt_le_sqrt
      (intervalIntegral.integral_mono_interval le_rfl hr'.1.le hr'.2.le
        (Eventually.of_forall fun u => sq_nonneg (f u)) hf₂)
    have hδ (i : Fin 2) : |δ i| ≤ d := calc
      _ = ‖δ i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖δ‖ := norm_le_pi_norm δ i
      _ = d := norm_centredCellLift_sub y z
    have hDisp : (∑ i : Fin 2, |δ i|) ≤ 2 * d := by
      rw [Fin.sum_univ_two]
      linarith [hδ 0, hδ 1]
    have hdπ : d ≤ Real.pi := (pi_norm_le_iff_of_nonneg Real.pi_pos.le).2 fun j => by
      have hj := AddCircle.norm_le_half_period (p := 2 * Real.pi) (x := (z - torusProj y) j)
        (by positivity)
      rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hj
      linarith
    have hRDeriv : HasDerivAt (fun u => U u z) dR (s + r) := hdR
    change ‖deriv (fun u => U u z) (s + r) - covLap act (B (s + r)) (U (s + r)) z‖ ≤ _
    rw [hRDeriv.deriv]
    exact hRes.trans (actualParametrixResidualBound_le_weights k hr.1 hr.2.le hlag
      hC₀.le hP hK hAᵣ hAᵣA (Real.sqrt_nonneg _) hFᵣF
      (Finset.sum_nonneg fun i _ => abs_nonneg (δ i)) hDisp hdπ
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hCutoff y z) (hχ₁ δ)
      (torusHeatKernel_pos hr.1 _).le (norm_nonneg e))
  intro r hr z
  have hHeat := (torusHeatKernel_pos hr.1 (z - torusProj y)).le
  refine (hPoint r hr z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right hCut
      (mul_nonneg (pow_nonneg hr.1.le _) (Real.exp_pos _).le))
      (mul_le_mul_of_nonneg_right hQuad (by positivity)))
    (mul_le_mul_of_nonneg_right hLin (mul_nonneg hHeat (div_nonneg (norm_nonneg _) hr.1.le)))

/-- The actual localized residual has three spatial envelopes on a positive slab.
The coefficients use the time derivative and curvature norms on the whole slab
(TeX L5224–5268). -/
theorem exists_norm_localizedRayParametrix_residual_le_weights {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (k : ℕ) {c : ℝ} (hc : 0 < c) {χ : (Fin 2 → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ (S : YMHSetting n 𝔤 V)
      (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
      (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
      (_hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
        (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
          (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
      {s t T : ℝ} (_hs : 0 < s) (_hst : s < t) (_ht : t ≤ T) (_hlag : t - s ≤ 1)
      {B : ℝ → Torus2 → OneFormVal 𝔤} (hYM : IsYMFlowOn S (Icc s T) B)
      (y : Fin 2 → ℝ) (e : E) {ψ : (Fin 2 → ℝ) → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      {ρ : ℝ} (_hρ : ρ < Real.pi) (_hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
      (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1)
      {a f : ℝ → ℝ} (_ha₀ : ∀ r ∈ Icc s t, 0 ≤ a r) (_hf₀ : ∀ r ∈ Icc s t, 0 ≤ f r)
      (_ha : IntervalIntegrable a volume s t) (_hf : IntervalIntegrable f volume s t)
      (_hf₂ : IntervalIntegrable (fun r => f r ^ 2) volume s t)
      (_hTime : ∀ r ∈ Ioo s t, ∀ x j, ‖deriv (fun u => B u x) r j‖ ≤ a r)
      (_hCurv : ∀ r ∈ Ioo s t, ∀ x i j, ‖curvature S (B r) x i j‖ ≤ f r),
      let U := localizedRayParametrix act hSkew hYM.1.continuousOn ψ χ y e
      let R (r : ℝ) (z : Torus2) := deriv (fun u => U u z) r - covLap act (B r) (U r) z
      let τ := t - s
      let A := ∫ r in s..t, a r
      let F := Real.sqrt (∫ r in s..t, f r ^ 2)
      let N := (1 + ‖act.toContinuousBilinearMap‖) ^ 2
      ∀ r ∈ Ioo 0 τ, ∀ z : Torus2, ‖R (s + r) z‖ ≤
        (M * N * (1 + A + F) * (r ^ k * Real.exp (-‖z - torusProj y‖ ^ 2 / (16 * r))) +
          M * N * ((A + F) ^ 2 + τ ^ 10 * (A + F)) * (torusHeatKernel r (z - torusProj y) *
            (1 + ‖z - torusProj y‖ / Real.sqrt r) ^ 2) +
          M * N * A * (torusHeatKernel r (z - torusProj y) * (‖z - torusProj y‖ / r))) * ‖e‖ := by
  obtain ⟨M, hM, hBound⟩ := exists_norm_localizedRayParametrix_residual_le_weights_on_slab
    (n := n) (𝔤 := 𝔤) (V := V) (E := E) k hc hχs hχ hNear hχ₁
  refine ⟨M, hM, ?_⟩
  intro S act hSkew hBracket s t T _ hst ht hlag B hYM y e ψ hψ ρ hρ hψρ hψχ
    a f ha₀ hf₀ ha hf hf₂ hTime hCurv
  exact hBound S act hSkew hBracket hst ht hlag hYM y e hψ hρ hψρ hψχ
    ha₀ hf₀ ha hf hf₂ hTime hCurv

/-- Zeroth-order Gaussian approximation of the actual scalar kernel by the
localized ray parametrix, with nonnegative time majorants for the background
time derivative and curvature (TeX L5224–5268). -/
private theorem exists_norm_sub_localizedRayParametrix_le_of_pairing {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (k : ℕ) {c : ℝ} (hc : 0 < c) {χ : (Fin 2 → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V)
      (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
      (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
      (_hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
        (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
          (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
      {s t T : ℝ} (_hs : 0 ≤ s) (_hst : s < t) (_ht : t ≤ T) (_hlag : t - s ≤ 1)
      {B : ℝ → Torus2 → OneFormVal 𝔤} (hYM : IsYMFlowOn S (Icc s T) B)
      {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (_hp : IsCovHeatKernel act T B p)
      (y : Fin 2 → ℝ) (e : E) {ψ : (Fin 2 → ℝ) → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      {ρ : ℝ} (_hρ : ρ < Real.pi) (_hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
      (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1)
      {a f : ℝ → ℝ} (_ha₀ : ∀ r ∈ Icc s t, 0 ≤ a r) (_hf₀ : ∀ r ∈ Icc s t, 0 ≤ f r)
      (_ha : IntervalIntegrable a volume s t) (_hf : IntervalIntegrable f volume s t)
      (_hf₂ : IntervalIntegrable (fun r => f r ^ 2) volume s t)
      (_hTime : ∀ r ∈ Ioo s t, ∀ x j, ‖deriv (fun u => B u x) r j‖ ≤ a r)
      (_hCurv : ∀ r ∈ Ioo s t, ∀ x i j, ‖curvature S (B r) x i j‖ ≤ f r)
      (x : Torus2) (v₀ : E),
      let U := localizedRayParametrix act hSkew hYM.1.continuousOn ψ χ y e
      let τ := t - s
      let A := ∫ r in s..t, a r
      let F := Real.sqrt (∫ r in s..t, f r ^ 2)
      (∀ w : E,
        let R (r : ℝ) (z : Torus2) := deriv (fun v => U v z) r - covLap act (B r) (U r) z
        let W (r : ℝ) := ∫ z, inner ℝ ((p r z t x).adjoint w) (R r z)
        IntervalIntegrable W volume s t →
          (∫ r in s..t, W r) = inner ℝ w (U t x) - inner ℝ w v₀) →
      ‖v₀ - U t x‖ ≤
        C * (1 + ‖act.toContinuousBilinearMap‖) ^ 2 * ‖e‖ *
          Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ)) *
          ((A + F) ^ 2 + A * Real.sqrt τ / τ + τ ^ 10 * (A + F) + τ ^ (k + 1) * (1 + A + F)) := by
  obtain ⟨M, hM, hResidual⟩
    := exists_norm_localizedRayParametrix_residual_le_weights_on_slab
    (n := n) (𝔤 := 𝔤) (V := V) (E := E) k hc hχs hχ hNear hχ₁
  obtain ⟨C₁, hC₁, hIntegrate⟩ := exists_integrable_and_integral_norm_le_of_parametrix_weights k
  refine ⟨C₁ * M, mul_pos hC₁ hM, ?_⟩
  intro S act hSkew hBracket s t T hs hst ht hlag B hYM p hp y e ψ hψ ρ hρ hψρ
    hψχ a f ha₀ hf₀ ha hf hf₂ hTime hCurv x v₀ U τ A F hPairing
  have hτ : 0 < τ := sub_pos.2 hst
  let N := (1 + ‖act.toContinuousBilinearMap‖) ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hst.le ha₀
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hPoint := hResidual S act hSkew hBracket hst ht hlag hYM y e hψ hρ hψρ
    hψχ ha₀ hf₀ ha hf hf₂ hTime hCurv
  let R (r : ℝ) (z : Torus2) := deriv (fun u => U u z) r - covLap act (B r) (U r) z
  let μ := ((volume : Measure ℝ).restrict (Ioo 0 τ)).prod (volume : Measure Torus2)
  let J := Ioo (0 : ℝ) τ ×ˢ (univ : Set Torus2)
  have hRestrict : Ioo s t ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioo s T ×ˢ univ :=
    prod_mono (Ioo_subset_Ioo_right ht) Subset.rfl
  have hLiftB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Ioo s t ×ˢ univ) :=
    hYM.1.mono (prod_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht)) Subset.rfl)
  have hR : ContinuousOn (fun q : ℝ × Torus2 => R q.1 q.2) (Ioo s t ×ˢ univ) :=
    continuousOn_time_derivative_sub_covLap_of_contDiffOn_lift act
      (hLiftB.of_le (by simp)) ((contDiffOn_localizedRayParametrix_torusProj act hSkew hYM.1
        y e hψ hρ hψρ hχs hχ).mono hRestrict |>.of_le (by simp))
  have hAux (r : ℝ) (hr : r ∈ Ioo 0 τ) : s + r ∈ Ioo s t := by
    constructor <;> dsimp only [τ] at hr <;> linarith [hr.1, hr.2]
  let bound : ℝ := C₁ * M * N * ‖e‖ * Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ)) *
    ((A + F) ^ 2 + A * Real.sqrt τ / τ + τ ^ 10 * (A + F) + τ ^ (k + 1) * (1 + A + F))
  have hPair (w : E) : ‖inner ℝ w (U t x - v₀)‖ ≤ ‖w‖ * bound := by
    let Prow (r : ℝ) (z : Torus2) := (p r z t x).adjoint w
    let G₀ (r : ℝ) (z : Torus2) := inner ℝ (Prow r z) (R r z)
    let G (q : ℝ × Torus2) := G₀ (s + q.1) q.2
    have hP : ContinuousOn (fun q : ℝ × Torus2 => Prow q.1 q.2) (Ioo s t ×ˢ univ) :=
      continuousOn_torus_slab_of_lift
        (contDiffOn_adjoint_kernel_sourceRow hs ht hp x w).continuousOn
    let shift (q : ℝ × Torus2) := (s + q.1, q.2)
    have hShift : Continuous shift := (continuous_const.add continuous_fst).prodMk continuous_snd
    have hG : ContinuousOn G J :=
      (hP.inner hR).comp hShift.continuousOn (fun _ hq => ⟨hAux _ hq.1, hq.2⟩)
    let Z := ‖w‖ * ‖e‖
    let Qcoef := M * N * ((A + F) ^ 2 + τ ^ 10 * (A + F)) * Z
    let Lcoef := M * N * A * Z
    let Scoef := M * N * (1 + A + F) * Z
    have hDom (q : ℝ × Torus2) (hq : q ∈ J) :
        let H := torusHeatKernel (τ - q.1) (x - q.2)
        let Klag := torusHeatKernel q.1 (q.2 - torusProj y)
        ‖G q‖ ≤ Qcoef * (H * Klag * (1 + ‖q.2 - torusProj y‖ / Real.sqrt q.1) ^ 2) +
          Lcoef * (H * Klag * (‖q.2 - torusProj y‖ / q.1)) +
          Scoef * (H * (q.1 ^ k * Real.exp (-‖q.2 - torusProj y‖ ^ 2 / (16 * q.1)))) := by
      intro H Klag
      let d := ‖q.2 - torusProj y‖
      let Q := Klag * (1 + d / Real.sqrt q.1) ^ 2
      let L := Klag * (d / q.1)
      let S := q.1 ^ k * Real.exp (-d ^ 2 / (16 * q.1))
      have hr := hq.1
      have hr' := hAux q.1 hr
      have hH : 0 ≤ H := (torusHeatKernel_pos (sub_pos.2 hr.2) _).le
      have hKlag : 0 ≤ Klag := (torusHeatKernel_pos hr.1 _).le
      have hd : 0 ≤ d := norm_nonneg _
      have hr₀ : 0 < q.1 := hr.1
      have hDmag := Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew act hSkew hp
        (hs.trans_lt hr'.1) hr'.2 ht
        (fun b hb => (contDiff_torusLift_slice (f := B) hLiftB ⟨hr'.1.trans hb.1, hb.2⟩)
          |>.of_le (by simp)) q.2 x
      rw [show t - (s + q.1) = τ - q.1 by dsimp only [τ]; ring] at hDmag
      have hRow : ‖Prow (s + q.1) q.2‖ ≤ H * ‖w‖ := by
        calc
          _ ≤ ‖(p (s + q.1) q.2 t x).adjoint‖ * ‖w‖ :=
            (p (s + q.1) q.2 t x).adjoint.le_opNorm w
          _ = ‖p (s + q.1) q.2 t x‖ * ‖w‖ := by
            rw [LinearIsometryEquiv.norm_map]
          _ ≤ _ := mul_le_mul_of_nonneg_right hDmag (norm_nonneg w)
      calc
        ‖G q‖ ≤ ‖Prow (s + q.1) q.2‖ * ‖R (s + q.1) q.2‖ := norm_inner_le_norm _ _
        _ ≤ H * ‖w‖ * ((M * N * (1 + A + F) * S +
            M * N * ((A + F) ^ 2 + τ ^ 10 * (A + F)) * Q + M * N * A * L) * ‖e‖) :=
          mul_le_mul hRow (hPoint q.1 hr q.2) (norm_nonneg _) (by positivity)
        _ = _ := by dsimp only [Q, L, S, d, Z, Qcoef, Lcoef, Scoef]; ring
    obtain ⟨hInt, hBound⟩ := hIntegrate hτ hlag x (torusProj y) hG
      (a := Qcoef) (b := Lcoef) (c := Scoef)
      (by dsimp only [Qcoef, Z]; positivity) (by dsimp only [Lcoef, Z]; positivity)
      (by dsimp only [Scoef, Z]; positivity) hDom
    obtain ⟨hInterval, hEq⟩ :=
      intervalIntegrable_and_integral_eq_prod_of_lag hst.le (G := G₀) hInt
    have hDiff := hPairing w hInterval
    rw [inner_sub_right, ← hDiff, hEq]
    calc
      _ ≤ ∫ q, ‖G q‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ _ := hBound.trans_eq (by dsimp only [Qcoef, Lcoef, Scoef, Z, bound]; ring)
  let v := U t x - v₀
  have hPos : 0 ≤ bound := by dsimp only [bound]; positivity
  have hV : ‖v‖ ≤ bound := by
    by_cases hv : v = 0
    · simpa only [hv, norm_zero] using hPos
    have hm := hPair v
    change ‖inner ℝ v v‖ ≤ _ at hm
    rw [real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _), pow_two,
      mul_comm ‖v‖ bound] at hm
    exact le_of_mul_le_mul_right hm (norm_pos_iff.mpr hv)
  exact (norm_sub_rev _ _).le.trans hV

/-- Zeroth-order Gaussian approximation of the actual scalar kernel by the
localized ray parametrix, with nonnegative time majorants for the background
time derivative and curvature (TeX L5224–5268). -/
theorem exists_norm_covHeatKernel_apply_sub_localizedRayParametrix_le {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (k : ℕ) {c : ℝ} (hc : 0 < c) {χ : (Fin 2 → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V)
      (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
      (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
      (_hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
        (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
          (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
      {s t T : ℝ} (_hs : 0 < s) (_hst : s < t) (_ht : t ≤ T) (_hlag : t - s ≤ 1)
      {B : ℝ → Torus2 → OneFormVal 𝔤} (hYM : IsYMFlowOn S (Icc s T) B)
      {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (_hp : IsCovHeatKernel act T B p)
      (y : Fin 2 → ℝ) (e : E) {ψ : (Fin 2 → ℝ) → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      {ρ : ℝ} (_hρ : ρ < Real.pi) (_hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
      (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1)
      {a f : ℝ → ℝ} (_ha₀ : ∀ r ∈ Icc s t, 0 ≤ a r) (_hf₀ : ∀ r ∈ Icc s t, 0 ≤ f r)
      (_ha : IntervalIntegrable a volume s t) (_hf : IntervalIntegrable f volume s t)
      (_hf₂ : IntervalIntegrable (fun r => f r ^ 2) volume s t)
      (_hTime : ∀ r ∈ Ioo s t, ∀ x j, ‖deriv (fun u => B u x) r j‖ ≤ a r)
      (_hCurv : ∀ r ∈ Ioo s t, ∀ x i j, ‖curvature S (B r) x i j‖ ≤ f r)
      (x : Torus2),
      let U := localizedRayParametrix act hSkew hYM.1.continuousOn ψ χ y e
      let τ := t - s
      let A := ∫ r in s..t, a r
      let F := Real.sqrt (∫ r in s..t, f r ^ 2)
      ‖p s (torusProj y) t x e - U t x‖ ≤
        C * (1 + ‖act.toContinuousBilinearMap‖) ^ 2 * ‖e‖ *
          Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ)) *
          ((A + F) ^ 2 + A * Real.sqrt τ / τ + τ ^ 10 * (A + F) + τ ^ (k + 1) * (1 + A + F)) := by
  obtain ⟨C, hC, hBound⟩ := exists_norm_sub_localizedRayParametrix_le_of_pairing
    (n := n) (𝔤 := 𝔤) (V := V) (E := E) k hc hχs hχ hNear hχ₁
  refine ⟨C, hC, ?_⟩
  intro S act hSkew hBracket s t T hs hst ht hlag B hYM p hp y e ψ hψ ρ hρ hψρ
    hψχ a f ha₀ hf₀ ha hf hf₂ hTime hCurv x
  exact hBound S act hSkew hBracket hs.le hst ht hlag hYM hp y e hψ hρ hψρ hψχ
    ha₀ hf₀ ha hf hf₂ hTime hCurv x (p s (torusProj y) t x e)
    (fun w =>
      integral_inner_adjoint_kernel_localizedRayParametrix_residual_eq_sub_of_intervalIntegrable
      act hSkew hs hst ht hYM.1 hp y e hc hψ hρ hψρ hχs hχ hψχ hNear hχ₁ x w)

/-- The scalar zeroth-order parametrix bound with the background norms in
TeX L5135–5147. The time derivative uses the Yang–Mills equation on the
interior, and both norm profiles extend to the ends of the time interval. -/
private theorem exists_norm_sub_localizedRayParametrix_le_of_isYMFlowOn_of_pairing
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {c : ℝ} (hc : 0 < c) {χ : (Fin 2 → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V)
      (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
      (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
      (_hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
        (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
          (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
      {s t T : ℝ} (_hs : 0 ≤ s) (_hst : s < t) (_ht : t ≤ T) (_hlag : t - s ≤ 1)
      {B : ℝ → Torus2 → OneFormVal 𝔤} (hYM : IsYMFlowOn S (Icc s T) B)
      {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (_hp : IsCovHeatKernel act T B p)
      (y : Fin 2 → ℝ) (e : E) {ψ : (Fin 2 → ℝ) → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      {ρ : ℝ} (_hρ : ρ < Real.pi) (_hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
      (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1) (x : Torus2) (v₀ : E),
      let U := localizedRayParametrix act hSkew hYM.1.continuousOn ψ χ y e
      let τ := t - s
      let A := ∫ r in s..t, ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
      let F := Real.sqrt (∫ r in s..t, (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2)
      let N := (Real.sqrt τ * (A + F)) ^ 2 + Real.sqrt τ * A + τ ^ 10 * (1 + F)
      (∀ w : E,
        let R (r : ℝ) (z : Torus2) := deriv (fun v => U v z) r - covLap act (B r) (U r) z
        let W (r : ℝ) := ∫ z, inner ℝ ((p r z t x).adjoint w) (R r z)
        IntervalIntegrable W volume s t →
          (∫ r in s..t, W r) = inner ℝ w (U t x) - inner ℝ w v₀) →
      ‖v₀ - U t x‖ ≤
        C * (1 + ‖act.toContinuousBilinearMap‖) ^ 2 * ‖e‖ *
          Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ)) * (N / τ) := by
  obtain ⟨C, hC, hApprox⟩ := exists_norm_sub_localizedRayParametrix_le_of_pairing
    (n := n) (V := V) (𝔤 := 𝔤) (E := E) 9 hc hχs hχ hNear hχ₁
  refine ⟨3 * C, by positivity, ?_⟩
  intro S act hSkew hBracket s t T hs hst ht hlag B hYM p hp y e ψ hψ ρ hρ hψρ hψχ x v₀ U τ A F N
    hPairing
  have hB : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s t ×ˢ univ) :=
    (hYM.1.mono (prod_mono (Icc_subset_Icc_right ht) Subset.rfl)).of_le (by simp)
  obtain ⟨ha, haBound⟩ := Proofs.continuousOn_sup_norm_and_bound
    (f := fun r z => covDivCurvature S (B r) z)
    (Proofs.continuous_backward_divergence S hst hB)
  obtain ⟨hf, hfBound⟩ := Proofs.continuousOn_sup_norm_and_bound
    (f := fun r z => curvature S (B r) z 0 1)
    (continuous_torusLift_slab (f := fun r z => curvature S (B r) z 0 1)
      (Proofs.backward_curvature_contDiff_one S hst hB 0 1).continuousOn)
  let a (r : ℝ) := ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
  let f (r : ℝ) := ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  have ha₀ (r : ℝ) : 0 ≤ a r := Real.iSup_nonneg fun _ => norm_nonneg _
  have hf₀ (r : ℝ) : 0 ≤ f r := Real.iSup_nonneg fun _ => norm_nonneg _
  have hTime (r : ℝ) (hr : r ∈ Ioo s t) (z : Torus2) (j : Fin 2) :
      ‖deriv (fun u => B u z) r j‖ ≤ a r := by
    have hr' : r ∈ interior (Icc s T) := by
      rw [interior_Icc]
      exact ⟨hr.1, hr.2.trans_le ht⟩
    rw [(hYM.2 r hr' z).deriv]
    exact (PiLp.norm_apply_le (-covDivCurvature S (B r) z) j).trans
      (by simpa only [norm_neg] using haBound r (Ioo_subset_Icc_self hr) z)
  have hCurv (r : ℝ) (hr : r ∈ Ioo s t) (z : Torus2) (i j : Fin 2) :
      ‖curvature S (B r) z i j‖ ≤ f r := by
    fin_cases i <;> fin_cases j
    · rw [curvature_self, norm_zero]; exact hf₀ r
    · exact hfBound r (Ioo_subset_Icc_self hr) z
    · change ‖curvature S (B r) z 1 0‖ ≤ f r
      rw [curvature_swap S (B r) z 0 1, norm_neg]
      exact hfBound r (Ioo_subset_Icc_self hr) z
    · rw [curvature_self, norm_zero]; exact hf₀ r
  refine (hApprox S act hSkew hBracket hs hst ht hlag hYM hp y e hψ hρ hψρ hψχ
    (a := a) (f := f) (fun r _ => ha₀ r) (fun r _ => hf₀ r)
    (ha.intervalIntegrable_of_Icc hst.le) (hf.intervalIntegrable_of_Icc hst.le)
    ((hf.pow 2).intervalIntegrable_of_Icc hst.le) hTime hCurv x v₀ hPairing).trans ?_
  have hτ : 0 < τ := sub_pos.2 hst
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg_of_forall hst.le ha₀
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hLagPow : τ ^ 10 ≤ τ ^ 9 := by
    rw [show (10 : ℕ) = 9 + 1 by decide, pow_succ]
    exact mul_le_of_le_one_right (by positivity) hlag
  have hLagSqrt : τ ^ 10 ≤ Real.sqrt τ / τ :=
    (pow_le_one₀ hτ.le hlag).trans ((le_div_iff₀ hτ).2 (by
      rw [one_mul]
      exact Real.le_sqrt_of_sq_le (by
        simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hlag hτ.le)))
  have hAN : τ ^ 10 * A ≤ A * Real.sqrt τ / τ := by
    rw [mul_comm (τ ^ 10) A, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hLagSqrt hA
  have hFN : τ ^ 10 * (1 + 2 * F) ≤ 2 * (τ ^ 9 * (1 + F)) := by
    refine (mul_le_mul_of_nonneg_right hLagPow (show 0 ≤ 1 + 2 * F by positivity)).trans ?_
    nlinarith [pow_nonneg hτ.le 9]
  have hN : N / τ = (A + F) ^ 2 + A * Real.sqrt τ / τ + τ ^ 9 * (1 + F) := by
    dsimp only [N]
    have hsqrt := Real.sq_sqrt hτ.le
    field_simp [hτ.ne']
    linear_combination (A + F) ^ 2 * hsqrt
  have hSum :
      (A + F) ^ 2 + A * Real.sqrt τ / τ + τ ^ 10 * (A + F) + τ ^ 10 * (1 + A + F) ≤
        3 * (N / τ) := by
    rw [hN]
    have hN₀ : 0 ≤ τ ^ 9 * (1 + F) := by positivity
    linarith only [hAN, hFN, hN₀, sq_nonneg (A + F)]
  let M := C * (1 + ‖act.toContinuousBilinearMap‖) ^ 2 * ‖e‖ *
    Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ))
  calc
    _ = M * ((A + F) ^ 2 + A * Real.sqrt τ / τ + τ ^ 10 * (A + F) + τ ^ 10 * (1 + A + F)) := rfl
    _ ≤ M * (3 * (N / τ)) := mul_le_mul_of_nonneg_left hSum (by dsimp only [M]; positivity)
    _ = _ := by dsimp only [M]; ring

/-- The scalar zeroth-order parametrix bound with the background norms in
TeX L5135–5147. The time derivative uses the Yang–Mills equation on the
interior, and both norm profiles extend to the ends of the time interval. -/
theorem exists_norm_covHeatKernel_apply_sub_localizedRayParametrix_le_of_isYMFlowOn
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {c : ℝ} (hc : 0 < c) {χ : (Fin 2 → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V)
      (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
      (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
      (_hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
        (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
          (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
      {s t T : ℝ} (_hs : 0 < s) (_hst : s < t) (_ht : t ≤ T) (_hlag : t - s ≤ 1)
      {B : ℝ → Torus2 → OneFormVal 𝔤} (hYM : IsYMFlowOn S (Icc s T) B)
      {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (_hp : IsCovHeatKernel act T B p)
      (y : Fin 2 → ℝ) (e : E) {ψ : (Fin 2 → ℝ) → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      {ρ : ℝ} (_hρ : ρ < Real.pi) (_hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
      (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1) (x : Torus2),
      let U := localizedRayParametrix act hSkew hYM.1.continuousOn ψ χ y e
      let τ := t - s
      let A := ∫ r in s..t, ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
      let F := Real.sqrt (∫ r in s..t, (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2)
      let N := (Real.sqrt τ * (A + F)) ^ 2 + Real.sqrt τ * A + τ ^ 10 * (1 + F)
      ‖p s (torusProj y) t x e - U t x‖ ≤
        C * (1 + ‖act.toContinuousBilinearMap‖) ^ 2 * ‖e‖ *
          Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ)) * (N / τ) := by
  obtain ⟨C, hC, hBound⟩ := exists_norm_sub_localizedRayParametrix_le_of_isYMFlowOn_of_pairing
    (n := n) (𝔤 := 𝔤) (V := V) (E := E) hc hχs hχ hNear hχ₁
  refine ⟨C, hC, ?_⟩
  intro S act hSkew hBracket s t T hs hst ht hlag B hYM p hp y e ψ hψ ρ hρ hψρ hψχ x
  exact hBound S act hSkew hBracket hs.le hst ht hlag hYM hp y e hψ hρ hψρ hψχ
    x (p s (torusProj y) t x e)
    (fun w =>
      integral_inner_adjoint_kernel_localizedRayParametrix_residual_eq_sub_of_intervalIntegrable
      act hSkew hs hst ht hYM.1 hp y e hc hψ hρ hψρ hχs hχ hψχ hNear hχ₁ x w)

/-- The scalar zeroth-order parametrix estimate at the closed time-zero source
(TeX L5132–5147). The smooth extension gives the initial kernel column. -/
theorem exists_norm_covHeatKernel_apply_sub_localizedRayParametrix_le_of_isYMFlowOn_at_zero
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {c : ℝ} (hc : 0 < c) {χ : (Fin 2 → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V)
      (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
      (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
      (_hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
        (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
          (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
      {t T : ℝ} (_ht₀ : 0 < t) (_ht : t ≤ T) (_ht₁ : t ≤ 1)
      {B : ℝ → Torus2 → OneFormVal 𝔤} (hYM : IsYMFlowOn S (Icc 0 T) B)
      {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (_hp : IsCovHeatKernel act T B p)
      (y : Fin 2 → ℝ) (e : E) {ψ : (Fin 2 → ℝ) → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      {ρ : ℝ} (_hρ : ρ < Real.pi) (_hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
      (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1),
      ∃ K : ℝ → Torus2 → Torus2 → E →L[ℝ] E,
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
            K q.1 (torusProj q.2.1) (torusProj q.2.2))
          (Icc 0 (t / 2) ×ˢ univ) ∧
        (∀ r ∈ Ioc 0 (t / 2), ∀ z x, K r z x = p r z t x) ∧
        ∀ x : Torus2,
        let U := localizedRayParametrix act hSkew hYM.1.continuousOn ψ χ y e
        let A := ∫ r in 0..t, ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
        let F := Real.sqrt (∫ r in 0..t, (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2)
        let N := (Real.sqrt t * (A + F)) ^ 2 + Real.sqrt t * A + t ^ 10 * (1 + F)
        ‖K 0 (torusProj y) x e - U t x‖ ≤
          C * (1 + ‖act.toContinuousBilinearMap‖) ^ 2 * ‖e‖ *
            Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * t)) * (N / t) := by
  obtain ⟨C, hC, hBound⟩ := exists_norm_sub_localizedRayParametrix_le_of_isYMFlowOn_of_pairing
    (n := n) (𝔤 := 𝔤) (V := V) (E := E) hc hχs hχ hNear hχ₁
  refine ⟨C, hC, ?_⟩
  intro S act hSkew hBracket t T ht₀ ht ht₁ B hYM p hp y e ψ hψ ρ hρ hψρ hψχ
  obtain ⟨K, hK, hK_eq, hPairing⟩ :=
    exists_integral_inner_adjoint_kernel_localizedRayParametrix_residual_eq_sub_at_zero
      act hSkew ht₀ ht hYM.1 hp y e hc hψ hρ hψρ hχs hχ hψχ hNear hχ₁
  refine ⟨K, hK, hK_eq, fun x => ?_⟩
  simpa only [sub_zero] using
    hBound S act hSkew hBracket le_rfl ht₀ ht (by simpa only [sub_zero] using ht₁)
      hYM hp y e hψ hρ hψρ hψχ x (K 0 (torusProj y) x e) (hPairing x)

end YangMillsGlobal

end
