/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section8.LocalPropMain
public import YangMillsGlobal.Frozen.Section8.CutoffLinearSum
public import YangMillsGlobal.Frozen.Section8.LocalRemY
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.Section5.IsDeterministicBackground
public import YangMillsGlobal.Frozen.SYMHEps.IsSYMHEpsSol
public import YangMillsGlobal.Frozen.Renorm.RenormA
public import YangMillsGlobal.Frozen.Renorm.RenormPhi
public import YangMillsGlobal.LocalTheory.LocalMap

import YangMillsGlobal.LocalTheory.LocalCutoffAnsatzSupport
import YangMillsGlobal.LocalTheory.CutoffAnsatzQuadratic
import YangMillsGlobal.LocalTheory.LocalDeterministicReconstruction
import YangMillsGlobal.LocalTheory.LocalCutoffRecombinationThree
import YangMillsGlobal.LocalTheory.LocalCutoffClassicalTwo
import YangMillsGlobal.Heat.ParametrixResidualRegularity

/-!
# Recovery of the regularized solution from the guarded fixed point

The deterministic block sums and the closed remainder reconstruction identify the fields
in the mild identity with the fields used in the classical solution and its traces.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Y" => NoiseSpace 𝔤 V
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal. Recover the classical cutoff solution with the reconstructed remainders. -/
theorem isSYMHEpsSol_of_guardedCutoff_with_closedRemainder (S : YMHSetting n 𝔤 V) :
  ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
    ∀ {T : ℝ} {m : ℕ} {Rad : ℝ≥0∞} {ρ χ : ℝ → ℝ}
      {A₀ : TestDual Conn} {H₀ : TestDual V}
      {B C ξ : ℝ → Torus2 → Conn} {H v ζ : ℝ → Torus2 → V}
      {q p' : Kernel Conn} {p : Kernel V}
      (w : ℝ → TestDual Y) (u : LocalUnknowns 𝔤 V)
      (RA : C(Icc (0 : ℝ) T × Torus2, Conn)) (RH : C(Icc (0 : ℝ) T × Torus2, V)),
      let κ := kappaOf ϰ
      let ε := ((2 : ℝ) ^ m)⁻¹
      let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m
        (cutoffEnhancedAnsatz S B T χ ρ q p w m)
      let Sd := deterministicConnBlocks S B q χ C H
      let hd := deterministicHiggsBlocks S B p χ C H v
      let L := cutoffLinearSum T χ ρ q p w m
      0 < T → T ≤ 1 / 128 → χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass →
      IsInitialClassFlow S κ T A₀ B →
      IsDeterministicBackground S (roughDataWeightOf ϰ) T A₀ B →
      lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
      IsCovHeatKernelCurv S S.bracket T B q → IsCovHeatKernel (oneFormAct S.bracket) T B p' →
      IsCovHeatKernel (higgsAct S) T B p →
      IsDeterministicSystemSol S T B C H H₀ →
      deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ →
      deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ →
      (∃ h : ℝ → TestDual V, IsContNegHolderOn (-κ) (Icc 0 T) h ∧ h 0 = H₀ ∧
        ∀ t ∈ Ioc 0 T, IsRepresentedBy (h t) (H t)) →
      IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T B H₀ v →
      enhancedDataSize S B ϰ T D < ⊤ → detBlockSize S B T ϰ Sd hd < ⊤ →
      Rad < ⊤ → u ∈ localBall S B T ϰ Rad (1 / 16) →
      localMap S B T ϰ χ q p ρ m D Sd hd u = u →
      localMapGuards S B T ϰ χ q p ρ m D Sd hd u →
      IsClassicalSolOn (fun t l x => covLapCurv S S.bracket (B t) l x + ξ t x)
        (Ioc 0 T) (fun t x => (L t x).fst) →
      IsClassicalSolOn (fun t l x => covLap (higgsAct S) (B t) l x + ζ t x)
        (Ioc 0 T) (fun t x => (L t x).snd) →
      (∃ δ > 0, ∀ t ∈ Ioc 0 T, t < δ → L t = 0) →
      ContinuousOn (fun z : ℝ × Torus2 => (L z.1 z.2, fun i : Fin 2 => torusPartial i (L z.1) z.2))
        (Icc (ε ^ 2) T ×ˢ univ) →
      (∀ x (ht : (0 : ℝ) ∈ Icc 0 T), RA (⟨0, ht⟩, x) = 0 ∧ RH (⟨0, ht⟩, x) = 0) →
      (∀ z : Icc (0 : ℝ) T × Torus2, 0 < (z.1 : ℝ) →
        HasSum (fun j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} =>
          (localRemY D u j z.1 z.2).fst) (RA z) ∧
        HasSum (fun j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} =>
          (localRemY D u j z.1 z.2).snd) (RH z)) →
      ∃ (Aε : ℝ → Torus2 → Conn) (Hε : ℝ → Torus2 → V),
        IsSYMHEpsSol S κ T A₀ H₀ B (renormA S ρ ε) (renormPhi S ρ ε) ξ ζ Aε Hε ∧
        ∀ t (ht : t ∈ Ioc 0 T) x,
          Aε t x = B t x + C t x + (L t x).fst + RA (⟨t, Ioc_subset_Icc_self ht⟩, x) ∧
          Hε t x = H t x + (L t x).snd + RH (⟨t, Ioc_subset_Icc_self ht⟩, x) := by
  filter_upwards [cutoffMildIdentity_of_localMap_fixedPoint S] with C₀ hMild
  filter_upwards [hMild, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 64)] with ϰ hMild hϰ
  intro T m Rad ρ χ A₀ H₀ B C ξ H v ζ q p' p w u RA RH κ ε D Sd hd L
    hT hShort hχ hρ hInitial hBackground hLoss hq hp' hp hSol hNC hNH hTrace hv
    hSize hDet hRad hu hfix hguards hLA hLH hL₀ hJet hR₀ hRem
  let input := cutoffEnhancedAnsatz S B T χ ρ q p w m
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hκ' : κ < 1 / 4 := by
    have hle : κ ≤ ϰ := pow_le_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num)) (by decide)
    exact hle.trans_lt (hϰ.2.trans (by norm_num))
  have hDetSum := hasSum_localDetY_deterministicBlocks S hκ hκ' hT hShort hχ
    hInitial hBackground hq hp hSol hNC hNH hv
  have hB : ContinuousOn (Function.uncurry B) (Icc (ε ^ 2) T ×ˢ univ) := by
    refine (continuousOn_torus_slab_of_lift (f := Function.uncurry B)
      hInitial.1.2.1.1.continuousOn).mono ?_
    have hε : 0 < ε := by dsimp [ε]; positivity
    exact fun _ hz => ⟨⟨(sq_pos_of_pos hε).trans_le hz.1.1, hz.1.2⟩, hz.2⟩
  have hQuad := cutoffEnhancedAnsatz_quadratic_identity S B (ϰ := ϰ) q p' p w m
    hT hShort hχ hρ hq hp' hp hB hJet
  obtain ⟨hLc, hLh, _, _, _⟩ := cutoffEnhancedAnsatz_vanishesEarly S B T hχ ρ q p w m
  obtain ⟨hMild, hFirstJet, hEnvelope⟩ := hMild (m := m) (p' := p') input u
    hT hShort hχ hρ hInitial.1 hLoss hq hp' hp hSol hNC hNH hDetSum hQuad
    hLc hLh hSize hDet hRad hu hfix hguards
  have hL : linSum T (m + 1) D.ansatz.linear = L :=
    localAssembly_cappedLinear_eq S B ϰ T χ ρ q p' p w m
  simp only [show makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input = D from rfl,
    hL] at hMild hFirstJet hEnvelope
  let U (t : ℝ) (x : Torus2) := L t x + blockSum T (localW Sd hd D u) t x
  let R (t : ℝ) (x : Torus2) : Y :=
    yInl (RA (projIcc 0 T hT.le t, x)) + yInr (RH (projIcc 0 T hT.le t, x))
  have hR : ContinuousOn (Function.uncurry R) (Icc 0 T ×ˢ univ) := by
    have hproj : Continuous (fun z : ℝ × Torus2 => (projIcc 0 T hT.le z.1, z.2)) :=
      (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
    exact (((yInl : Conn →L[ℝ] Y).continuous.comp (RA.continuous.comp hproj)).add
      ((yInr : V →L[ℝ] Y).continuous.comp (RH.continuous.comp hproj))).continuousOn
  have hRzero (x : Torus2) : R 0 x = 0 := by
    simp only [R, projIcc_left, (hR₀ x _).1, (hR₀ x _).2, map_zero, add_zero]
  have hU (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      U t x = L t x + (yInl (C t x) + yInr (H t x)) + R t x := by
    let z : Icc (0 : ℝ) T × Torus2 := (⟨t, Ioc_subset_Icc_self ht⟩, x)
    obtain ⟨hA, hH⟩ := hRem z ht.1
    have hPair (v : Y) : yInl v.fst + yInr v.snd = v := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext (add_zero _) (zero_add _)
    have hSum := (hDetSum t ht x).add ((hA.mapL yInl).add (hH.mapL yInr))
    have hTotal : blockSum T (localW Sd hd D u) t x =
        (yInl (C t x) + yInr (H t x)) + R t x := by
      simpa only [z, hPair, localW, blockSum, R, projIcc_of_mem hT.le (Ioc_subset_Icc_self ht)]
        using hSum.tsum_eq
    simp only [U, hTotal, add_assoc]
  have hRecovered := isSYMHEpsSol_of_cutoffMildIdentity S L U R
    hϰ.1 hϰ.2 hT hShort hInitial hq hp hv hLA hLH hL₀ hSol hNC hNH hTrace
    hR hRzero hU hMild hFirstJet hEnvelope
  refine ⟨fun t x => B t x + (U t x).fst, fun t x => (U t x).snd, hRecovered, ?_⟩
  intro t ht x
  have hlf (a : Conn) : (yInl a : Y).fst = a := rfl
  have hrf (b : V) : (yInr b : Y).fst = 0 := rfl
  have hls (a : Conn) : (yInl a : Y).snd = 0 := rfl
  have hrs (b : V) : (yInr b : Y).snd = b := rfl
  constructor <;>
    simp only [hU t ht x, R, projIcc_of_mem hT.le (Ioc_subset_Icc_self ht), WithLp.add_fst,
      WithLp.add_snd, hlf, hrf, hls, hrs, add_zero, zero_add] <;> abel

end YangMillsGlobal.Proofs

end
