module

public import YangMillsGlobal.Heat.ParametrixResidualRegularity
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.BackwardKernelEquation
import YangMillsGlobal.Heat.KernelCurvatureDifference
import YangMillsGlobal.Heat.ParametrixInitialTrace
import YangMillsGlobal.Heat.PositiveTimeEvolution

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
private theorem contDiffOn_adjoint_kernel_sourceRow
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
  let U := localizedRayParametrix act hSkew hB.continuousOn ψ χ y e
  let P (r : ℝ) (z : Torus2) := (p r z t x).adjoint w
  let b := (s + t) / 2
  have hsb : s < b := by dsimp only [b]; linarith
  have hbt : b < t := by dsimp only [b]; linarith
  have hSubset : Icc s b ×ˢ univ ⊆ Ioo 0 t ×ˢ (univ : Set (Fin 2 → ℝ)) :=
    fun _ hq => ⟨⟨hs.trans_le hq.1.1, hq.1.2.trans_lt hbt⟩, hq.2⟩
  have hP : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => P q.1 (torusProj q.2)) (Icc s b ×ˢ univ) :=
    (contDiffOn_adjoint_kernel_sourceRow le_rfl ht hp x w).mono hSubset
  have hPcont := continuous_torusLift_slab (f := P) hP.continuousOn
  obtain ⟨Q, hQ, hQeq⟩ := Proofs.exists_continuousMap_difference_extension hsb.le hPcont
  let f (lag : ℝ) := Q (s + lag)
  have hf : ContinuousAt f 0 := (hQ.comp (continuous_const.add continuous_id)).continuousAt
  have hTrace := tendsto_integral_inner_localizedRayParametrix_source_of_continuous_test
    act hSkew (hst.trans_le ht) hB y e hc hψ hρ hψρ hχs hχ hψχ hNear hχ₁ hf
  have hShift : Tendsto (fun r : ℝ => r - s) (𝓝[>] s) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun r : ℝ => r - s) (𝓝 s) (𝓝 (s - s)) :=
        (continuous_id.sub continuous_const).continuousAt
      simpa only [sub_self] using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_pos.2 hr
  have hLimit : inner ℝ (f 0 (torusProj y)) e = inner ℝ w (p s (torusProj y) t x e) := by
    dsimp only [f]
    rw [add_zero, hQeq s ⟨le_rfl, hsb.le⟩]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  rw [← hLimit]
  apply (hTrace.comp hShift).congr'
  filter_upwards [Ioo_mem_nhdsGT hsb] with r hr
  change (∫ z, inner ℝ (Q (s + (r - s)) z) (U (s + (r - s)) z)) =
    ∫ z, inner ℝ (P r z) (U r z)
  rw [show s + (r - s) = r by ring]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    change inner ℝ (Q r z) (U r z) = inner ℝ (P r z) (U r z)
    rw [hQeq r (Ioo_subset_Icc_self hr) z])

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

end YangMillsGlobal

end
