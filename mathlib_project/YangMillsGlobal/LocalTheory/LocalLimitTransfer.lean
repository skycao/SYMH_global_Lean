/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Initial.InitialClass
public import YangMillsGlobal.Frozen.Main.IsSYMHLimitOn
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Section5.IsHiggsDataSplit

import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatKernel
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatKernelCurv
import YangMillsGlobal.Frozen.Initial.IsInitialClassFlowUnique
import YangMillsGlobal.Frozen.SYMHEps.IsSYMHEpsSolUnique
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Stochastic.CylindricalDyadicReconstruction
import YangMillsGlobal.Stochastic.CylindricalKernelTerminalRegulator

/-!
# Transfer of convergence from one cutoff family

Uniqueness of the background, kernels, forcings, and cutoff solutions lets a single
convergent family witness the frozen limit predicate on `(0, T]`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal. Initial-class Higgs data admit a split with zero regular part. -/
theorem initialClass_allRoughSplit (S : YMHSetting n 𝔤 V) {κ T r : ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {H₀ : TestDual V}
    (h : InitialClass S κ T A₀ H₀) :
    IsHiggsDataSplit r H₀ (0 : Torus2 → V) H₀ := by
  refine ⟨MemLp.zero, ?_, h.2.1.1⟩
  intro φ
  simp

section

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal. The cutoff forcing depends only on the positive-gap values of the kernel. -/
theorem noiseApprox_congr_kernel {ρ : ℝ → ℝ} {ε T : ℝ} (hρ : ρ ∈ mollifierClass)
    (hε : 0 < ε) {K K' : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hK : ∀ s y t x, 0 < s → s < t → t ≤ T → K s y t x = K' s y t x)
    {w : ℝ → TestDual E} {ξ : ℝ → Torus2 → E}
    (h : IsNoiseApprox ρ ε T K w ξ) :
    IsNoiseApprox ρ ε T K' w ξ := by
  intro t ht x
  apply (h t ht x).congr'
  filter_upwards [Ioo_mem_nhdsGT ht.1] with r hr
  apply noisePathIntegral_congr_of_eqOn_Icc _ hr.2.le
  intro s hs
  funext y
  dsimp only
  rcases hs.2.lt_or_eq with hst | rfl
  · rw [hK s y t x (hr.1.trans_le hs.1) hst ht.2]
  · rw [sub_self, deriv_rhoEps_eq_zero_of_mem_Icc hρ hε ⟨le_rfl, sq_nonneg _⟩,
      zero_smul, zero_smul]

/-- Internal. For a fixed kernel and noise path, the cutoff forcing is unique on `(0, T]`. -/
theorem noiseApprox_eqOn {ρ : ℝ → ℝ} {ε T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    {w : ℝ → TestDual E} {ξ ξ' : ℝ → Torus2 → E}
    (h : IsNoiseApprox ρ ε T K w ξ) (h' : IsNoiseApprox ρ ε T K w ξ') :
    EqOn ξ ξ' (Ioc 0 T) := by
  intro t ht
  funext x
  exact tendsto_nhds_unique (h t ht x) (h' t ht x)

private theorem fundamental_congr {L L' : ℝ → (Torus2 → E) → Torus2 → E} {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hL : EqOn L L' (Ioc 0 T)) (hK : IsFundamentalSolOn L T K) :
    IsFundamentalSolOn L' T K := by
  refine ⟨hK.1, fun s hs φs hφs => ?_⟩
  obtain ⟨φ, hφ, hValue, hRep⟩ := hK.2 s hs φs hφs
  refine ⟨φ, ⟨hφ.1, fun t ht x => ?_⟩, hValue, hRep⟩
  have ht' := interior_subset ht
  have htPos : t ∈ Ioc (0 : ℝ) T := ⟨hs.1.trans_le ht'.1, ht'.2⟩
  simpa only [hL htPos] using hφ.2 t ht x

end

private theorem epsSol_congr (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {H₀ : TestDual V}
    {B B' ξ ξ' C : ℝ → Torus2 → OneFormVal 𝔤} {ζ ζ' H : ℝ → Torus2 → V}
    {CA : 𝔤 →ₗ[ℝ] 𝔤} {CH : V →ₗ[ℝ] V}
    (hB : EqOn B B' (Ioc 0 T)) (hξ : EqOn ξ ξ' (Ioc 0 T)) (hζ : EqOn ζ ζ' (Ioc 0 T))
    (h : IsSYMHEpsSol S κ T A₀ H₀ B CA CH ξ ζ C H) :
    IsSYMHEpsSol S κ T A₀ H₀ B' CA CH ξ' ζ' C H := by
  obtain ⟨hT, hC, hH, hEq, hTrC, hTrH, hBoundH, M, hBoundC⟩ := h
  refine ⟨hT, hC, hH, ?_, hTrC, hTrH, hBoundH, M, ?_⟩
  · intro t ht x
    have ht' : t ∈ Ioc 0 T := ⟨ht.1, ht.2.le⟩
    simpa only [hB ht', hξ ht', hζ ht'] using hEq t ht x
  · intro t ht x
    simpa only [hB ht] using hBoundC t ht x

/-- Internal (L1795–1814, `IsSYMHLimitOn`). One canonical family of dyadic cutoff solutions,
with representatives converging in `𝒞^{−κ}` uniformly on `(0, T]`, gives the frozen limit
predicate for every eligible background, kernel, forcing and solution. -/
theorem isSYMHLimitOn_of_canonicalFamily :
  ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ} {ρ : ℝ → ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {H₀ : TestDual V} {w : ℝ → TestDual (NoiseSpace 𝔤 V)}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    {A : ℝ → TestDual (OneFormVal 𝔤)} {H : ℝ → TestDual V}
    (ξ C : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (ζ h : ℕ → ℝ → Torus2 → V)
    (a : ℕ → ℝ → TestDual (OneFormVal 𝔤)) (b : ℕ → ℝ → TestDual V),
    let ε := fun k : ℕ => (2 : ℝ) ^ (-(k : ℤ))
    0 < κ → κ < 1 / 2 → ρ ∈ mollifierClass → IsInitialClassFlow S κ T A₀ B →
    IsCovHeatKernelCurv S S.bracket T B q → IsCovHeatKernel (higgsAct S) T B p →
    (∀ k, IsNoiseApprox ρ (ε k) T q (fun t => noiseConn (w t)) (ξ k) ∧
      IsNoiseApprox ρ (ε k) T p (fun t => noiseHiggs (w t)) (ζ k)) →
    (∀ k, IsSYMHEpsSol S κ T A₀ H₀ B (renormA S ρ (ε k)) (renormPhi S ρ (ε k))
      (ξ k) (ζ k) (C k) (h k)) →
    (∀ k t, t ∈ Ioc 0 T → IsRepresentedBy (a k t) (C k t) ∧
      IsRepresentedBy (b k t) (h k t)) →
    TendstoNegHolderUniformlyOn (-κ) (Ioc 0 T) a A atTop →
    TendstoNegHolderUniformlyOn (-κ) (Ioc 0 T) b H atTop →
    IsSYMHLimitOn S κ ρ T A₀ H₀ w A H := by
  intro S κ T ρ A₀ H₀ w B q p A H ξ C ζ h a b ε hκ hκ' hρ hB hq hp
    hNoise hSol hRep ha hb B' hB' q' hq' p' hp'
  have hBB : EqOn B' B (Ioc 0 T) := YangMillsGlobal.isInitialClassFlow_unique S hκ hκ' hB' hB
  have hqB : IsCovHeatKernelCurv S S.bracket T B q' :=
    fundamental_congr (fun _ ht => congrArg (covLapCurv S S.bracket) (hBB ht)) hq'
  have hpB : IsCovHeatKernel (higgsAct S) T B p' :=
    fundamental_congr (fun _ ht => congrArg (covLap (higgsAct S)) (hBB ht)) hp'
  have hqEq :=
    (YangMillsGlobal.existsUnique_isCovHeatKernelCurv S hB.1.1 hB.1.2.1).2 q q' hq hqB
  have hpEq := (YangMillsGlobal.existsUnique_isCovHeatKernel S hB.1.1 hB.1.2.1).2 p p' hp hpB
  have hε (k : ℕ) : 0 < ε k := by
    dsimp [ε]
    positivity
  have hNew (k : ℕ) :=
    And.intro (noiseApprox_congr_kernel hρ (hε k) hqEq (hNoise k).1)
      (noiseApprox_congr_kernel hρ (hε k) hpEq (hNoise k).2)
  refine ⟨fun k => ⟨ξ k, ζ k, hNew k⟩, ?_⟩
  intro ξ' ζ' hNoise'
  have hSol' (k : ℕ) :
      IsSYMHEpsSol S κ T A₀ H₀ B' (renormA S ρ (ε k)) (renormPhi S ρ (ε k))
        (ξ' k) (ζ' k) (C k) (h k) :=
    epsSol_congr S hBB.symm (noiseApprox_eqOn (hNew k).1 (hNoise' k).1)
      (noiseApprox_eqOn (hNew k).2 (hNoise' k).2) (hSol k)
  refine ⟨fun k => ⟨C k, h k, hSol' k⟩, ?_⟩
  intro C' h' hAll a' b' hRep'
  have hSolutionEq k := YangMillsGlobal.isSYMHEpsSol_unique S hκ hκ' hB' (hSol' k) (hAll k)
  constructor
  · exact ha.congr (fun k => by
      apply iSup_congr
      intro t
      apply iSup_congr
      intro ht
      have hE := (hSolutionEq k t ht).1
      rw [(hRep k t ht).1.testDual_eq (hE ▸ (hRep' k t ht).1)])
  · exact hb.congr (fun k => by
      apply iSup_congr
      intro t
      apply iSup_congr
      intro ht
      have hE := (hSolutionEq k t ht).2
      rw [(hRep k t ht).2.testDual_eq (hE ▸ (hRep' k t ht).2)])

end YangMillsGlobal.Proofs

end
