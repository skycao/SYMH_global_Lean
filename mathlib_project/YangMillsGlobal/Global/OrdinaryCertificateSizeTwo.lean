/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryCertificateSize

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Global.OrdinaryCertificate
import YangMillsGlobal.Global.OrdinaryRestartResponse
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.SchauderKernelRows
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.Stochastic.CutoffEnhancementRealizations
import YangMillsGlobal.Stochastic.CutoffPathwiseRegularity

/-! # Size observations and ordinary certificate sections -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology TensorProduct

namespace YangMillsGlobal.CertificateSize

variable {X : Type*} [mX : MeasurableSpace X]

local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
local notation "Path" => TestedWienerPath

section TerminalDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E]

local notation "Cover" => (Fin 2 → ℝ)
local notation "Source" => (ℝ × Torus2)

omit [CompleteSpace E] in
/-- Internal (#100; H13 concrete). A coordinate chart with a compact source has a
differentiable integral as soon as the terminal derivative is jointly continuous. -/
private theorem differentiableAt_integral_compact {D : Set Source} (hD : IsCompact D)
    {F F' : ℝ → Source → E}
    (hF : ContinuousOn (Function.uncurry F) (univ ×ˢ D))
    (hF' : ContinuousOn (Function.uncurry F') (univ ×ˢ D))
    (hd : ∀ a z, z ∈ D → HasDerivAt (fun u => F u z) (F' a z) a) :
    DifferentiableAt ℝ (fun a => ∫ z in D, F a z) 0 := by
  let S := Icc (-1 : ℝ) 1
  let μ := (volume : Measure Source).restrict D
  let : IsFiniteMeasure μ := ⟨by
    simpa [μ, Measure.restrict_apply_univ] using
      (hD.measure_lt_top (μ := (volume : Measure Source)))⟩
  have hCont (a : ℝ) : ContinuousOn (F a) D :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz => ⟨mem_univ _, hz⟩)
  have hCont' : ContinuousOn (F' 0) D :=
    hF'.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz => ⟨mem_univ _, hz⟩)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hD).bddAbove_image
    (hF'.mono (prod_mono (subset_univ S) Subset.rfl)).norm
  have hBound : ∀ᵐ z ∂μ, ∀ a ∈ S, ‖F' a z‖ ≤ M :=
    (ae_restrict_mem hD.measurableSet).mono fun z hz a ha =>
      hM (mem_image_of_mem _ (show (a, z) ∈ S ×ˢ D from ⟨ha, hz⟩))
  have hs : S ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    hs (Eventually.of_forall fun a => (hCont a).aestronglyMeasurable hD.measurableSet)
    ((hCont 0).integrableOn_compact hD)
    (hCont'.aestronglyMeasurable hD.measurableSet) hBound (integrable_const M)
    ((ae_restrict_mem hD.measurableSet).mono fun z hz a _ => hd a z hz)).2.differentiableAt

omit [CompleteSpace E] in
/-- Internal (#100; H13 concrete). At a fixed terminal time the dyadic cut removes the
moving diagonal, and a forcing vanishing near zero leaves a compact positive source slab. -/
private theorem differentiableAt_dyadicDuhamel_line
    {K : Kernel E} {U t a N : ℝ} (hK : Proofs.IsPositiveGapSmooth K U)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hN : 0 < N) (ha : 0 < a)
    (ht : t ≤ U) {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (Function.uncurry f) (Ioc 0 U ×ˢ univ))
    (hf₀ : ∀ s ≤ a, ∀ y, f s y = 0) (i : Fin 2) (x : Torus2) :
    DifferentiableAt ℝ (fun v : ℝ => dyadicDuhamel K χ N f t
      (x + Pi.single i (v : AddCircle (2 * Real.pi)))) 0 := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let c (v : ℝ) := ξ + v • Pi.single i (1 : ℝ)
  let w := dyadicCutoffN χ N
  let δ := (1 / 32 : ℝ) / N ^ 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let F (v : ℝ) (z : Source) := Proofs.zeroExtendedLagKernel K w t (torusProj (c v)) z.1 z.2
  let G (z : ℝ × ℝ × Cover) := F z.1 (z.2.1, torusProj z.2.2)
  let L : Set (ℝ × ℝ × Cover) := univ ×ˢ (Ioi 0 ×ˢ univ)
  have hw₀ (s : ℝ) (hs : s ∈ Icc 0 δ) : w s = 0 := by
    by_contra hn
    have h₁ := (hχ.2.2.1 hn).1
    have h₂ := (le_div_iff₀ (pow_pos hN 2)).mp hs.2
    rw [mul_comm] at h₂
    linarith
  have hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) G L := by
    let B : Set (ℝ × ℝ × Cover) := {z | z.2.1 < t}
    let C : Set (ℝ × ℝ × Cover) := {z | t - z.2.1 < δ}
    have hB : IsOpen B := isOpen_lt continuous_snd.fst continuous_const
    have hC : IsOpen C := isOpen_lt (continuous_const.sub continuous_snd.fst) continuous_const
    let j (z : ℝ × ℝ × Cover) := (z.2.1, z.2.2, t, c z.1)
    have hj : ContDiff ℝ (⊤ : ℕ∞) j := by dsimp [j, c]; fun_prop
    have hW : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ × Cover => w (t - z.2.1)) :=
      (hχ.1.comp (contDiff_const.mul contDiff_id)).comp (contDiff_const.sub contDiff_snd.fst)
    have hGB : ContDiffOn ℝ (⊤ : ℕ∞) G (L ∩ B) := by
      refine (hW.contDiffOn.smul (hK.comp hj.contDiffOn ?_)).congr ?_
      · exact fun z hz => ⟨hz.1.2.1, hz.2, ht⟩
      · exact fun z hz => ite_eq_left hz.2
    have hGC : ContDiffOn ℝ (⊤ : ℕ∞) G C := by
      refine (contDiffOn_const (c := (0 : E →L[ℝ] E))).congr fun z hz => ?_
      have hgap : t - z.2.1 < δ := hz
      by_cases hzt : z.2.1 < t
      · simp only [G, F, Proofs.zeroExtendedLagKernel, ite_eq_left hzt,
          hw₀ _ ⟨sub_nonneg.mpr hzt.le, hgap.le⟩, zero_smul]
      · simp only [G, F, Proofs.zeroExtendedLagKernel, ite_eq_right hzt]
    intro z hz
    by_cases hzB : z ∈ B
    · exact (hGB z ⟨hz, hzB⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hB.mem_nhds hzB)))
    · have hzC : z ∈ C := (sub_nonpos.mpr (le_of_not_gt hzB)).trans_lt hδ
      exact (hGC z hzC).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hC.mem_nhds hzC))
  have hL : IsOpen L := isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)
  let D : Set Source := Icc a U ×ˢ univ
  have hD : IsCompact D := isCompact_Icc.prod isCompact_univ
  let F' (v : ℝ) (z : Source) := deriv (fun v => F v z) v
  have hDer (v : ℝ) (s : ℝ) (y : Cover) (hs : 0 < s) :
      HasDerivAt (fun u => F u (s, torusProj y))
        (fderiv ℝ G (v, s, y) (1, 0, 0)) v := by
    have hz : (v, s, y) ∈ L := ⟨mem_univ _, hs, mem_univ _⟩
    have h := (hSmooth.differentiableOn (by simp) _ hz).differentiableAt (hL.mem_nhds hz)
    have hLine : HasDerivAt (fun u : ℝ => (u, s, y)) (1, 0, 0) v :=
      (hasDerivAt_id v).prodMk (hasDerivAt_const v (s, y))
    exact h.hasFDerivAt.comp_hasDerivAt v hLine
  have hFD : ∀ v z, z ∈ D → HasDerivAt (fun u => F u z) (F' v z) v := by
    intro v z hz
    obtain ⟨y, hy⟩ := torusProj_surjective z.2
    have h := hDer v z.1 y (ha.trans_le hz.1.1)
    simpa only [F', hy, Prod.eta] using h.differentiableAt.hasDerivAt
  let π : (ℝ × ℝ × Cover) → ℝ × Source := Prod.map id (Prod.map id torusProj)
  have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap
    (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap)
  have hDesc (A : ℝ → Source → E →L[ℝ] E)
      (h : ContinuousOn (Function.uncurry A ∘ π) (π ⁻¹' (univ ×ˢ D))) :
      ContinuousOn (Function.uncurry A) (univ ×ˢ D) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hπ.restrictPreimage _).continuous_comp_iff.mp
      (continuousOn_iff_continuous_domRestrict.mp h)
  have hSub : π ⁻¹' (univ ×ˢ D) ⊆ L := fun z hz =>
    ⟨mem_univ _, ha.trans_le hz.2.1.1, mem_univ _⟩
  have hCont := hDesc F (hSmooth.continuousOn.mono hSub)
  have hCont' : ContinuousOn (Function.uncurry F') (univ ×ˢ D) := by
    apply hDesc
    have hApply : ContinuousOn (fun z => fderiv ℝ G z (1, 0, 0)) L :=
      (hSmooth.continuousOn_fderiv_of_isOpen hL (by simp)).clm_apply
        (continuousOn_const (c := ((1, 0, 0) : ℝ × ℝ × Cover)))
    refine (hApply.mono hSub).congr ?_
    intro z hz
    exact (hDer z.1 z.2.1 z.2.2 (hSub hz).2.1).deriv
  have hFc : ContinuousOn (fun z : ℝ × Source => f z.2.1 z.2.2) (univ ×ˢ D) :=
    hf.comp continuous_snd.continuousOn fun z hz => ⟨⟨ha.trans_le hz.2.1.1, hz.2.1.2⟩, hz.2.2⟩
  have hdiff := differentiableAt_integral_compact hD
    (F := fun v z => F v z (f z.1 z.2)) (F' := fun v z => F' v z (f z.1 z.2))
    (hCont.clm_apply hFc)
    (hCont'.clm_apply hFc) (fun v z hz => by
      simpa only [ContinuousLinearMap.map_zero, add_zero] using
        (hFD v z hz).clm_apply (hasDerivAt_const v (f z.1 z.2)))
  convert hdiff using 1
  funext v
  have hcurve : torusProj (c v) = torusProj ξ + Pi.single i (v : AddCircle (2 * Real.pi)) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [c, torusProj]
    · simp [c, torusProj, hj]
  rw [← hcurve, dyadicDuhamel]
  let I := Ioo 0 t ×ˢ (univ : Set Torus2)
  have hI : MeasurableSet I := measurableSet_Ioo.prod MeasurableSet.univ
  calc
    _ = ∫ z in I, F v z (f z.1 z.2) := setIntegral_congr_fun hI fun z hz => by
      simp only [F, Proofs.zeroExtendedLagKernel, ite_eq_left hz.1.2, dyadicKernel, w]
    _ = ∫ z in I ∩ D, F v z (f z.1 z.2) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hI inter_subset_left
      intro z hz
      have hza : z.1 ≤ a := le_of_not_ge fun h =>
        hz.2 ⟨hz.1, ⟨⟨h, hz.1.1.2.le.trans ht⟩, mem_univ _⟩⟩
      rw [hf₀ _ hza, map_zero]
    _ = _ := by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet inter_subset_right
      intro z hz
      have hzt : ¬ z.1 < t := fun h =>
        hz.2 ⟨⟨⟨ha.trans_le hz.1.1.1, h⟩, mem_univ _⟩, hz.1⟩
      simp only [F, Proofs.zeroExtendedLagKernel, ite_eq_right hzt, zero_apply]

end TerminalDerivative

section Paracontrolled

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Noise₂" => (Noise ⊗[ℝ] Noise)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
/-- Internal (#100; H13 concrete). A direct sum is continuous in its component operators. -/
private theorem continuous_yEndSum :
    Continuous (fun ab : (Conn →L[ℝ] Conn) × (V →L[ℝ] V) => yEndSum ab.1 ab.2) := by
  let P := WithLp.prodContinuousLinearEquiv 2 ℝ Conn V
  let D := ContinuousLinearMap.prodMapL ℝ Conn Conn V V
  change Continuous (fun ab => P.symm.toContinuousLinearMap.comp
    ((D ab).comp P.toContinuousLinearMap))
  exact continuous_const.clm_comp (D.continuous.clm_comp continuous_const)

/-- Internal (#100; H13 concrete). A direct sum is measurable in its component operators. -/
private theorem measurable_yEndSum :
    Measurable[(borel (Conn →L[ℝ] Conn)).prod (borel (V →L[ℝ] V)), borel (Noise →L[ℝ] Noise)]
      (fun ab => yEndSum ab.1 ab.2) := by
  borelize (Conn →L[ℝ] Conn)
  borelize (V →L[ℝ] V)
  borelize (Noise →L[ℝ] Noise)
  let : Module.Finite ℝ (Conn →L[ℝ] Conn) := ContinuousLinearMap.finiteDimensional
  let : Module.Finite ℝ (V →L[ℝ] V) := ContinuousLinearMap.finiteDimensional
  exact continuous_yEndSum.measurable

/-- Internal (#100; H13 concrete). Apply the measurable direct sum to two kernel evaluations. -/
private theorem measurable_yEndSum_comp {A : Type*} [mA : MeasurableSpace A]
    (q : A → Conn →L[ℝ] Conn) (p : A → V →L[ℝ] V)
    (hq : Measurable[mA, borel (Conn →L[ℝ] Conn)] q)
    (hp : Measurable[mA, borel (V →L[ℝ] V)] p) :
    Measurable[mA, borel (Noise →L[ℝ] Noise)] (fun a => yEndSum (q a) (p a)) := by
  let C := Conn →L[ℝ] Conn
  let D := V →L[ℝ] V
  let mCD : MeasurableSpace (C × D) := (borel C).prod (borel D)
  let g (ab : C × D) : Noise →L[ℝ] Noise := yEndSum ab.1 ab.2
  let f (a : A) : C × D := (q a, p a)
  have hg : Measurable[mCD, borel (Noise →L[ℝ] Noise)] g := measurable_yEndSum
  have hf : Measurable[mA, mCD] f := hq.prodMk hp
  exact @Measurable.comp A (C × D) (Noise →L[ℝ] Noise) mA mCD _ g f hg hf

/-- Internal (#100; H13 concrete). The joint cutoff band uses the frozen upper index. -/
private noncomputable def jointBand (m k : ℕ)
    (A : Field X Noise Conn) (H : Field X Noise V) : Field X Noise Noise :=
  if k ≤ m + 1 then
    ((A.mapContinuous (yInl : Conn →L[ℝ] Noise) (yInl : Conn →L[ℝ] Noise).continuous).add
      (H.mapContinuous (yInr : V →L[ℝ] Noise) (yInr : V →L[ℝ] Noise).continuous))
  else Field.const 0

/-- Internal (#100; H13 concrete). Agreement of the component bands identifies the joint band. -/
private theorem jointBand_eq (S : YMHSetting n 𝔤 V) (ϰ T : ℝ) (χ ρ : ℝ → ℝ) (d : Prepared S)
    (w : ℝ → TestDual Noise) (m k : ℕ) (A : Field X Noise Conn) (H : Field X Noise V)
    {p : X × Path Noise} {t : ℝ}
    (hA : A.value p t = cutoffLinearConn d.q χ ρ w m k t)
    (hH : H.value p t = cutoffLinearHiggs d.p χ ρ w m k t) :
    (jointBand m k A H).value p t = (dataAt S ϰ T χ ρ d w m).ansatz.linear k t := by
  let a : Conn →L[ℝ] Noise := yInl
  let h : V →L[ℝ] Noise := yInr
  funext y
  change _ = a ((if k ≤ m + 1 then cutoffLinearConn d.q χ ρ w m k else 0) t y) +
    h ((if k ≤ m + 1 then cutoffLinearHiggs d.p χ ρ w m k else 0) t y)
  by_cases hk : k ≤ m + 1
  · simp only [jointBand, ite_eq_left hk, Field.add, Field.mapContinuous, Field.map, Field.zip,
      hA, hH]
    rfl
  · simp only [jointBand, ite_eq_right hk, Field.const, Field.deterministic, Pi.zero_apply,
      map_zero, add_zero]

/-- Internal (#100; H13 concrete). The capped band has a smooth spatial slice. -/
private theorem jointBand_slice (S : YMHSetting n 𝔤 V) (ϰ T : ℝ) (χ ρ : ℝ → ℝ) (d : Prepared S)
    (w : ℝ → TestDual Noise) (m k : ℕ) {t : ℝ}
    (ha : ContDiff ℝ 1 (cutoffLinearConn d.q χ ρ w m k t ∘ torusProj))
    (hh : ContDiff ℝ 1 (cutoffLinearHiggs d.p χ ρ w m k t ∘ torusProj)) :
    ContDiff ℝ 1 ((dataAt S ϰ T χ ρ d w m).ansatz.linear k t ∘ torusProj) := by
  let a : Conn →L[ℝ] Noise := yInl
  let h : V →L[ℝ] Noise := yInr
  change ContDiff ℝ 1 (fun y =>
    a ((if k ≤ m + 1 then cutoffLinearConn d.q χ ρ w m k else 0) t (torusProj y)) +
    h ((if k ≤ m + 1 then cutoffLinearHiggs d.p χ ρ w m k else 0) t (torusProj y)))
  by_cases hk : k ≤ m + 1
  · simp only [ite_eq_left hk]
    exact (a.contDiff.comp ha).add (h.contDiff.comp hh)
  · simp only [ite_eq_right hk, Pi.zero_apply, map_zero, add_zero]
    exact contDiff_const

/-- Internal (#100; H13 concrete). The capped linear sum is jointly continuous on the slab. -/
private theorem cutoffSum_continuous {U T : ℝ} {χ ρ : ℝ → ℝ} {q : Kernel Conn} {p : Kernel V}
    {w : ℝ → TestDual Noise} {m : ℕ}
    (ha : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      cutoffLinearConn q χ ρ w m k z.1 (torusProj z.2)) (Ioc 0 U ×ˢ univ))
    (hh : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      cutoffLinearHiggs p χ ρ w m k z.1 (torusProj z.2)) (Ioc 0 U ×ˢ univ)) :
    ContinuousOn (Function.uncurry (cutoffLinearSum T χ ρ q p w m)) (Ioc 0 U ×ˢ univ) := by
  apply continuousOn_torus_slab_of_lift
  change ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => ∑ k ∈ cappedScales T (m + 1),
    ((yInl : Conn →L[ℝ] Noise) (cutoffLinearConn q χ ρ w m k z.1 (torusProj z.2)) +
      (yInr : V →L[ℝ] Noise) (cutoffLinearHiggs p χ ρ w m k z.1 (torusProj z.2))))
    (Ioc 0 U ×ˢ univ)
  apply continuousOn_finsetSum
  intro k _
  exact ((yInl : Conn →L[ℝ] Noise).continuous.comp_continuousOn (ha k).continuousOn).add
    ((yInr : V →L[ℝ] Noise).continuous.comp_continuousOn (hh k).continuousOn)

/-- Internal (#100; H13 concrete). The renormalized resonant tensor of two observed gradients. -/
private noncomputable def paracontrolledField (ϰ T c : ℝ)
    (U V' : ℕ → Field X Noise Noise) : Field X Noise Noise₂ :=
  (Field.tsum fun v : resonant ϰ T => (U v.1.1).zipContinuous (fun u v => u ⊗ₜ[ℝ] v)
    TensorProduct.continuous_tmul (V' v.1.2)).sub (Field.const (c • noiseCovarianceTensor 𝔤 V))

/-- Internal (#100; H13 concrete). Terminal gradient observations identify the resonant tensor. -/
private theorem paracontrolledField_eq (S : YMHSetting n 𝔤 V) (ϰ T : ℝ) (χ ρ : ℝ → ℝ)
    (d : Prepared S) (w : ℝ → TestDual Noise) (m : ℕ) (i l : Fin 2)
    (U V' : ℕ → Field X Noise Noise) (x : X × Path Noise) (t : ℝ) (y : Torus2)
    (hU : ∀ k, (U k).value x t y = covD (yAct S) (d.B t) i
      (dyadicDuhamel (yKernel d.p' d.p) χ ((2 : ℝ) ^ k) (cutoffLinearSum T χ ρ d.q d.p w m) t) y)
    (hV : ∀ k, (V' k).value x t y = covD (yAct S) (d.B t) l
      ((dataAt S ϰ T χ ρ d w m).ansatz.linear k t) y) :
    let c := sigmaSq ρ ((2 : ℝ) ^ m)⁻¹ + cRho ρ ((2 : ℝ) ^ m)⁻¹
    (paracontrolledField ϰ T (if i = l then c / 4 else 0) U V').value x t y =
      (dataAt S ϰ T χ ρ d w m).paracontrolled i l t y := by
  intro c
  let D := dataAt S ϰ T χ ρ d w m
  have hsum : (fun t y => ∑ k ∈ cappedScales T (m + 1), D.ansatz.linear k t y) =
      cutoffLinearSum T χ ρ d.q d.p w m := by
    funext t' y'
    unfold cutoffLinearSum linSum
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ m + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    simp only [D, dataAt, makeEnhancedData, cutoffEnhancedAnsatz,
      EnhancedAnsatz.linear, ite_eq_left hk']
  change ((∑' v : resonant ϰ T, (U v.1.1).value x t y ⊗ₜ[ℝ] (V' v.1.2).value x t y) -
    (if i = l then c / 4 else 0) • noiseCovarianceTensor 𝔤 V) = D.paracontrolled i l t y
  simp only [hU, hV, ← hsum]
  rfl

/-- Internal (#100; H13 concrete). Spatial differences identify the terminal Duhamel gradient. -/
private theorem observedDuhamelGradient_eq (S : YMHSetting n 𝔤 V)
    (K : X → Kernel Noise)
    (hK : Measurable[_, borel (Noise →L[ℝ] Noise)]
      (fun p : X × ℝ × Torus2 × ℝ × Torus2 => K p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (χ : ℝ → ℝ) (hχ : χ ∈ dyadicCutoffClass) (k : ℕ)
    (B : Field X Noise Conn) (U : Field X Noise Noise) {x : X × Path Noise} {T a : ℝ}
    {b : ℝ → Torus2 → Conn} {u : ℝ → Torus2 → Noise}
    (hB : EqOn (B.value x) b (Ioc 0 T)) (hU : EqOn (U.value x) u (Ioc 0 T))
    (hk : Proofs.IsPositiveGapSmooth (K x.1) T)
    (hu : ContinuousOn (Function.uncurry u) (Ioc 0 T ×ˢ univ))
    (ha : 0 < a) (h₀ : ∀ t ≤ a, ∀ y, u t y = 0)
    (i : Fin 2) {t : ℝ} (ht : t ∈ Ioc 0 T) (y : Torus2) :
    (Field.covariant (yAct S) B i
      (U.duhamel K hK χ hχ.1.continuous.measurable ((2 : ℝ) ^ k))).value x t y =
      covD (yAct S) (b t) i (dyadicDuhamel (K x.1) χ ((2 : ℝ) ^ k) u t) y := by
  exact Field.covariant_eq (yAct S) B _ (hB ht)
    (Field.duhamel_eq _ hK χ hχ.1.continuous.measurable _ _ hU ht) i y
    (differentiableAt_dyadicDuhamel_line hk hχ (by positivity) ha ht.2 hu h₀ i y)

/-- Internal (#100; H13 concrete). The regulated linear sum is zero on the initial strip. -/
private theorem cutoffSum_zero_before_cutoff {T : ℝ} {χ ρ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (q : Kernel Conn) (p : Kernel V) (w : ℝ → TestDual Noise)
    (m : ℕ) (t : ℝ) (ht : t ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2) (y : Torus2) :
    cutoffLinearSum T χ ρ q p w m t y = 0 := by
  unfold cutoffLinearSum linSum
  exact Finset.sum_eq_zero fun j _ => by simp only [cutoffLinearConn, cutoffLinearHiggs,
    Proofs.CutoffEnhancement.cutoffLinearBlock_eq_zero_of_early _ _ hρ m j ht y, map_zero,
    add_zero]

/-- Internal (#100; H13 concrete). The terminal derivatives in the paracontrolled field
are measured by differences of the curvature-free direct-sum Duhamel integrals. -/
theorem exists_measurable_causal_cutoffParacontrolled_internal
    (S : YMHSetting n 𝔤 V) (ϰ : ℝ) (hκ : kappaOf ϰ < 1) {χ ρ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (cap : X → ℝ≥0) (hcap : Measurable[mX, NNReal.measurableSpace] cap)
    (hShort : ∀ b, 0 < cap b ∧ (cap b : ℝ) ≤ 1 / 128)
    (z : X → Split 𝔤 V) (d : X → Prepared S) (hPrep : ∀ b, IsPrepared S ϰ (cap b) (z b) (d b))
    (hBm : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => (d p.1).B p.2.1 p.2.2))
    (hqm : Measurable[_, borel (Conn →L[ℝ] Conn)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).q p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (hq'm : Measurable[_, borel (Conn →L[ℝ] Conn)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).p' p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (hpm : Measurable[_, borel (V →L[ℝ] V)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).p p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :
    ∃ F : ℝ → ℕ → Fin 2 → Fin 2 → Field X Noise Noise₂,
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}, IsCylindricalWiener 𝓕 P W →
        ∀ b, ∀ᵐ sample ∂P, ∀ T : ℝ, ∀ m i l,
          EqOn ((F T m i l).value (b, testedWienerPath W sample))
            ((dataAt S ϰ T χ ρ (d b) (W sample) m).paracontrolled i l)
            (Ioc 0 (cap b : ℝ)) := by
  obtain ⟨A, H, hBand⟩ :=
    exists_measurable_causal_cutoffBands_internal S ϰ hκ hχ hρ cap hcap hShort z d hPrep hqm hpm
  let K (b : X) : Kernel Noise := yKernel (d b).p' (d b).p
  have hK : Measurable[_, borel (Noise →L[ℝ] Noise)]
      (fun p : X × ℝ × Torus2 × ℝ × Torus2 => K p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
    simp only [K, yKernel]
    exact measurable_yEndSum_comp
      (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
        (d p.1).p' p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
        (d p.1).p p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) hq'm hpm
  let B : Field X Noise Conn := Field.deterministic (fun b => (d b).B) hBm
  let U (T : ℝ) (m : ℕ) := cutoffSum T m (A m) (H m)
  let a (m k : ℕ) := jointBand m k (A m k) (H m k)
  have hχm : Measurable[borel ℝ, borel ℝ] χ := hχ.1.continuous.measurable
  let V₁ (T : ℝ) (m : ℕ) (i : Fin 2) (k : ℕ) :=
    Field.covariant (yAct S) B i ((U T m).duhamel K hK χ hχm ((2 : ℝ) ^ k))
  let V₂ (m : ℕ) (l : Fin 2) (k : ℕ) := Field.covariant (yAct S) B l (a m k)
  let c (m : ℕ) := sigmaSq ρ ((2 : ℝ) ^ m)⁻¹ + cRho ρ ((2 : ℝ) ^ m)⁻¹
  refine ⟨fun T m i l => paracontrolledField ϰ T (if i = l then c m / 4 else 0)
    (V₁ T m i) (V₂ m l), ?_⟩
  intro Ω mΩ P hProb 𝓕 W hW b
  filter_upwards [hBand hW b] with sample hb
  intro T m i l
  let x := (b, testedWienerPath W sample)
  let D := dataAt S ϰ T χ ρ (d b) (W sample) m
  let I := Ioc 0 (cap b : ℝ)
  let u := cutoffLinearSum T χ ρ (d b).q (d b).p (W sample) m
  have hu : EqOn ((U T m).value x) u I :=
    cutoffSum_eq (A m) (H m) (fun k => (hb m k).1) (fun k => (hb m k).2.1)
  have huc : ContinuousOn (Function.uncurry u) (I ×ˢ univ) :=
    cutoffSum_continuous (fun k => (hb m k).2.2.1) (fun k => (hb m k).2.2.2)
  have hKernel : Proofs.IsPositiveGapSmooth (K b) (cap b) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp', hp⟩ := hPrep b
    exact Proofs.isPositiveGapSmooth_yKernel hp'.1 hp.1
  intro t ht
  funext y
  have h₁ (k : ℕ) : (V₁ T m i k).value x t y =
      covD (yAct S) ((d b).B t) i (dyadicDuhamel (K b) χ ((2 : ℝ) ^ k) u t) y :=
    observedDuhamelGradient_eq S K hK χ hχ k B (U T m) (fun _ _ => rfl) hu hKernel huc
      (a := (((2 : ℝ) ^ m)⁻¹) ^ 2) (by positivity)
      (cutoffSum_zero_before_cutoff hρ (d b).q (d b).p (W sample) m) i ht y
  have h₂ (k : ℕ) : (V₂ m l k).value x t y =
      covD (yAct S) ((d b).B t) l (D.ansatz.linear k t) y := by
    have hEq : (a m k).value x t = D.ansatz.linear k t :=
      jointBand_eq S ϰ T χ ρ (d b) (W sample) m k _ _ ((hb m k).1 ht) ((hb m k).2.1 ht)
    have hc : ContDiff ℝ 1 (cutoffLinearConn (d b).q χ ρ (W sample) m k t ∘ torusProj) :=
      (contDiff_torusLift_slice (hb m k).2.2.1 ht).of_le (by simp)
    have hh : ContDiff ℝ 1 (cutoffLinearHiggs (d b).p χ ρ (W sample) m k t ∘ torusProj) :=
      (contDiff_torusLift_slice (hb m k).2.2.2 ht).of_le (by simp)
    apply Field.covariant_eq (yAct S) B _ rfl hEq
    exact differentiableAt_torusLine (jointBand_slice S ϰ T χ ρ (d b) (W sample) m k hc hh) l y
  exact paracontrolledField_eq S ϰ T χ ρ (d b) (W sample) m i l _ _ x t y h₁ h₂

end Paracontrolled

end YangMillsGlobal.CertificateSize

namespace YangMillsGlobal.CertificateSize

variable {X Y : Type*} [mX : MeasurableSpace X]
variable {𝔤 E : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Conn" => OneFormVal 𝔤
local notation "XP" => (X × TestedWienerPath Y)
local notation "mXP" => (MeasurableSpace.prod mX MeasurableSpace.pi)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Internal (#100; H13 concrete). A measured field has measurable fixed-time evaluations. -/
private theorem measurable_field_eval (F : Field X Y E) (t : ℝ) (x : Torus2) :
    Measurable[mXP, borel E] (fun p => F.value p t x) :=
  F.measured.comp (measurable_id.prodMk (measurable_const (a := (t, x))))

/-- Internal (#100; H13 concrete). Observed fields have measurable negative temporal norms. -/
private theorem measurable_fieldTimeReg
    {T a ϰ : ℝ} (hT : 0 < T) (ha₁ : -1 ≤ a) (ha₂ : a < 0) (hr : 0 < rOf ϰ)
    (F : Field X Y E) :
    Measurable[mXP, borel ℝ≥0∞]
      (fun p => timeRegLrENorm T a (ENNReal.ofReal (rOf ϰ)) (F.value p)) :=
  measurable_certificateTimeRegLrENorm_internal hT ha₁ ha₂
    (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top F.value F.measured

/-- Internal (#100; H13 concrete). Countably sampled words recover the solution-block norm
on its order-ten class, on any field agreeing with the observed values there. -/
private theorem exists_measurable_fieldSolBlock
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : X → ℝ → Torus2 → Conn)
    (hB : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2))
    (F : Field X Y E) (T α η N : ℝ) :
    ∃ O : XP → ℝ≥0∞, Measurable[mXP, borel ℝ≥0∞] O ∧
      ∀ p : XP, ∀ f : ℝ → Torus2 → E, EqOn (F.value p) f (Ioc 0 T) →
        IsParabolicC10On act (B p.1) T f → O p = solBlockNorm act (B p.1) T α η N f := by
  let B₀ : Field X Y Conn := Field.deterministic B hB
  let J (w : List (Option (Fin 2))) := (Field.word act B₀ F w).value
  obtain ⟨U, hU, hEq⟩ := exists_measurable_certificateSolBlockNorm_internal
    act (fun p : XP => B p.1) T α η N F.value J fun w t x =>
      measurable_field_eval (Field.word act B₀ F w) t x
  refine ⟨U, hU, fun p f hf hReg => ?_⟩
  have hr : IsParabolicC10On act (B p.1) T (F.value p) :=
    (isParabolicC10On_congr_Ioc hf).mpr hReg
  refine (hEq p hr fun w hw t ht x => ?_).trans (solBlockNorm_congr_Ioc α η N hf)
  exact congrFun (Field.word_eq act B₀ F (fun _ _ => rfl)
    (fun _ _ => rfl) hr w hw ht) x

/-- Internal (#100; H13 concrete). The rational exponents and measured derivative words
recover the modified solution-block norm on the order-ten class. -/
private theorem exists_measurable_fieldModSolBlock
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : X → ℝ → Torus2 → Conn)
    (hB : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2))
    (F : Field X Y E) (ϰ : ℝ) {T α N : ℝ}
    (hT : 0 < T) (hα₁ : -1 < α) (hα : α < 0) (hN : 0 < N)
    (hr : 0 < rOf ϰ) :
    ∃ O : XP → ℝ≥0∞, Measurable[mXP, borel ℝ≥0∞] O ∧
      ∀ p : XP, ∀ f : ℝ → Torus2 → E, EqOn (F.value p) f (Ioc 0 T) →
        IsParabolicC10On act (B p.1) T f → O p = modSolBlockNorm act (B p.1) ϰ T α N f := by
  obtain ⟨V, hV, hEq⟩ := exists_measurable_fieldSolBlock act B hB F T α 0 N
  let B₀ : Field X Y Conn := Field.deterministic B hB
  let J (w : List (Option (Fin 2))) := Field.word act B₀ F w
  let r := ENNReal.ofReal (rOf ϰ)
  let M (a : ℚ) (m : Fin 11) (p : XP) :=
    ENNReal.ofReal (N ^ (-(a : ℝ) + α - (m : ℕ))) *
      ((spaceTimeWords m).map fun w => timeRegLrENorm T ((a : ℝ) / 2) r ((J w).value p)).sum
  have hA {a : ℚ} (ha : (a : ℝ) ∈ Icc (-1 : ℝ) α) :
      -1 ≤ (a : ℝ) / 2 ∧ (a : ℝ) / 2 < 0 := by
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hList (a : ℚ) (ha : (a : ℝ) ∈ Icc (-1 : ℝ) α) (l : List (List (Option (Fin 2)))) :
      Measurable[mXP, borel ℝ≥0∞]
        (fun p => (l.map fun w => timeRegLrENorm T ((a : ℝ) / 2) r ((J w).value p)).sum) := by
    induction l with
    | nil => exact measurable_const
    | cons w l ih =>
      exact (measurable_certificateTimeRegLrENorm_internal hT (hA ha).1 (hA ha).2
        (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top (J w).value (J w).measured).add ih
  refine ⟨fun p => V p + ⨆ a : ℚ, ⨆ (_ : (a : ℝ) ∈ Icc (-1 : ℝ) α), ⨆ m : Fin 11, M a m p,
    hV.add (Measurable.iSup fun a => Measurable.iSup fun ha =>
      Measurable.iSup fun m => measurable_const.mul (hList a ha (spaceTimeWords m))), ?_⟩
  intro p f hp hf
  change V p + (⨆ a : ℚ, ⨆ (_ : (a : ℝ) ∈ Icc (-1 : ℝ) α), ⨆ m : Fin 11, M a m p) = _
  rw [modSolBlockNorm_eq_rational_internal act (B p.1) ϰ T hα₁ hα hN f, hEq p f hp hf]
  congr 1
  refine iSup_congr fun a => iSup_congr fun ha => iSup_congr fun m => congrArg (_ * ·) ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  have hw' := (((mem_spaceTimeWords_iff m w).mp hw).le.trans (Nat.le_of_lt_succ m.isLt))
  exact timeRegLrENorm_congr_of_neg r (hA ha).2
    (Field.word_eq act B₀ F (fun _ _ => rfl) hp hf w hw')

/-- Internal (#100; H13 concrete). The solution-norm supremum reads precisely the admitted
dyadic bands. Finite norm supplies the regularity guard for those bands. -/
private theorem exists_measurable_fieldSolNorm
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : X → ℝ → Torus2 → Conn)
    (hB : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2))
    (F : ℕ → Field X Y E) (T α η : ℝ) :
    ∃ O : XP → ℝ≥0∞, Measurable[mXP, borel ℝ≥0∞] O ∧
      ∀ p : XP, ∀ f : ℕ → ℝ → Torus2 → E, (∀ j, EqOn ((F j).value p) (f j) (Ioc 0 T)) →
        solNorm act (B p.1) T α η f < ⊤ → O p = solNorm act (B p.1) T α η f := by
  choose U hUm hU using fun j : ℕ =>
    exists_measurable_fieldSolBlock act B hB (F j) T α η ((2 : ℝ) ^ j)
  refine ⟨fun p => ⨆ j : ℕ, ⨆ (_ : lowDyadicScale T ≤ (2 : ℝ) ^ j), U j p,
    Measurable.iSup fun j => Measurable.iSup fun _ => hUm j, ?_⟩
  intro p f hf h
  unfold solNorm
  refine iSup_congr fun j => iSup_congr fun hj => hU j p (f j) (hf j) ?_
  exact isParabolicC10On_of_solBlockNorm_ne_top
    (((solNorm_le_iff α η f).mp le_rfl j hj).trans_lt h).ne

/-- Internal (#100; H13 concrete). The modified solution norm reads the admitted bands
and their negative temporal norms. -/
private theorem exists_measurable_fieldModSolNorm
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : X → ℝ → Torus2 → Conn)
    (hB : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2))
    (F : ℕ → Field X Y E) (ϰ : ℝ) {T α : ℝ}
    (hT : 0 < T) (hα₁ : -1 < α) (hα : α < 0) (hr : 0 < rOf ϰ) :
    ∃ O : XP → ℝ≥0∞, Measurable[mXP, borel ℝ≥0∞] O ∧
      ∀ p : XP, ∀ f : ℕ → ℝ → Torus2 → E, (∀ j, EqOn ((F j).value p) (f j) (Ioc 0 T)) →
        modSolNorm act (B p.1) ϰ T α f < ⊤ → O p = modSolNorm act (B p.1) ϰ T α f := by
  choose U hUm hU using fun j : ℕ => exists_measurable_fieldModSolBlock act B hB (F j) ϰ
    (N := (2 : ℝ) ^ j) hT hα₁ hα (by positivity) hr
  refine ⟨fun p => ⨆ j : ℕ, ⨆ (_ : lowDyadicScale T ≤ (2 : ℝ) ^ j), U j p,
    Measurable.iSup fun j => Measurable.iSup fun _ => hUm j, ?_⟩
  intro p f hf h
  unfold modSolNorm
  refine iSup_congr fun j => iSup_congr fun hj => hU j p (f j) (hf j) ?_
  have hl := ((modSolNorm_le_iff ϰ α f).mp le_rfl j hj).trans_lt h
  have hle : solBlockNorm act (B p.1) T α 0 ((2 : ℝ) ^ j) (f j) ≤
      modSolBlockNorm act (B p.1) ϰ T α ((2 : ℝ) ^ j) (f j) := by
    unfold modSolBlockNorm
    exact le_self_add
  exact isParabolicC10On_of_solBlockNorm_ne_top (hle.trans_lt hl).ne

section Enhancement

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

local notation "Noise" => NoiseSpace 𝔤 V
local notation "Noise₂" => (Noise ⊗[ℝ] Noise)
local notation "Noise₃" => (Noise₂ ⊗[ℝ] Noise)
local notation "Input" => (X × TestedWienerPath Noise)

/-- Internal (#100; H13 concrete). Measure the frozen enhancement size once its component
fields have been observed, including both of the time primitives and the modified blocks. -/
private theorem exists_measurable_enhancementSize_internal
    (S : YMHSetting n 𝔤 V) (B : X → ℝ → Torus2 → Conn)
    (hB : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2))
    (L : ℕ → Field X Noise Noise) (Q J : ℕ → Field X Noise Conn) (M : ℕ → Field X Noise V)
    (F : DerivativeFields X 𝔤 V) (P : Fin 2 → Fin 2 → Field X Noise Noise₂)
    (F₂ : Field X Noise Noise₂) (F₃ : Field X Noise Noise₃)
    (ϰ : ℝ) {T : ℝ} (hT : 0 < T) (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (hθ : 0 < thetaOf ϰ) (hθ' : thetaOf ϰ ≤ 1) (hr : 0 < rOf ϰ) :
    ∃ O : Input → ℝ≥0∞, Measurable[mXP, borel ℝ≥0∞] O ∧
      ∀ p : Input, ∀ D : EnhancedData 𝔤 V,
        (∀ j, EqOn ((L j).value p) (D.ansatz.linear j) (Ioc 0 T)) →
        (∀ j, EqOn ((Q j).value p) (D.ansatz.quadraticConn j) (Ioc 0 T)) →
        (∀ j, EqOn ((J j).value p) (D.ansatz.quadraticHiggsCurrent j) (Ioc 0 T)) →
        (∀ j, EqOn ((M j).value p) (D.ansatz.quadraticMixed j) (Ioc 0 T)) →
        EnhancedDerivative.agreesOn (F.atInput p) D.derivative (Ioc 0 T) →
        (∀ i l, EqOn ((P i l).value p) (D.paracontrolled i l) (Ioc 0 T)) →
        EqOn (F₂.value p) D.powerTwo (Ioc 0 T) → EqOn (F₃.value p) D.powerThree (Ioc 0 T) →
        enhancedDataSize S (B p.1) ϰ T D < ⊤ → O p = enhancedDataSize S (B p.1) ϰ T D := by
  let κ := kappaOf ϰ
  let θ := thetaOf ϰ
  let r := ENNReal.ofReal (rOf ϰ)
  let A := oneFormAct S.bracket
  let H := higgsAct S
  obtain ⟨oL, hmL, heL⟩ := exists_measurable_fieldModSolNorm (yAct S) B hB L ϰ
    (α := -κ) hT (by linarith) (neg_lt_zero.mpr hκ) hr
  obtain ⟨oQ, hmQ, heQ⟩ := exists_measurable_fieldSolNorm A B hB Q T (1 - 2 * κ) 0
  obtain ⟨oJ, hmJ, heJ⟩ := exists_measurable_fieldSolNorm A B hB J T (1 - 2 * κ) 0
  obtain ⟨oM, hmM, heM⟩ := exists_measurable_fieldSolNorm H B hB M T (1 - 2 * κ) 0
  let f₁ (p : Input) := timeRegLrENorm T (-θ) r (F.connBracket.value p)
  let f₂ (p : Input) := timeRegLrENorm T (-θ) r (F.higgsCurrentBracket.value p)
  let f₃ (p : Input) := timeRegLrENorm T (-θ) r (F.mixedCurrent.value p)
  let f₄ (p : Input) := timeRegLrENorm T (-θ) r (F.connHiggs.value p)
  let f₅ (p : Input) := timeRegLrENorm T (-θ) r (F.higgsCurrentHiggs.value p)
  let f₆ (p : Input) := timeRegLrENorm T (-θ) r (F.divConnMixed.value p)
  let g (i l : Fin 2) (p : Input) := timeRegLrENorm T (-θ) r ((P i l).value p)
  let w₂ (p : Input) := timeRegLrENorm T (-κ) r (F₂.value p)
  let w₃ (p : Input) := timeRegLrENorm T (-3 * κ / 2) r (F₃.value p)
  refine ⟨fun p => oL p + (oQ p) ^ (1 / 2 : ℝ) + (oJ p) ^ (1 / 2 : ℝ) +
    (oM p) ^ (1 / 2 : ℝ) + (f₁ p + f₂ p + f₃ p + f₄ p + f₅ p + f₆ p) ^ (1 / 3 : ℝ) +
    (∑ i : Fin 2, ∑ l : Fin 2, g i l p) ^ (1 / 2 : ℝ) +
    (w₂ p) ^ (1 / 2 : ℝ) + (w₃ p) ^ (1 / 3 : ℝ), ?_, ?_⟩
  · have hθ₁ : -1 ≤ -θ := by linarith
    have hθ₂ : -θ < 0 := neg_lt_zero.mpr hθ
    have hf₁ : Measurable[mXP, borel ℝ≥0∞] f₁ :=
      measurable_fieldTimeReg hT hθ₁ hθ₂ hr F.connBracket
    have hf₂ : Measurable[mXP, borel ℝ≥0∞] f₂ :=
      measurable_fieldTimeReg hT hθ₁ hθ₂ hr F.higgsCurrentBracket
    have hf₃ : Measurable[mXP, borel ℝ≥0∞] f₃ :=
      measurable_fieldTimeReg hT hθ₁ hθ₂ hr F.mixedCurrent
    have hf₄ : Measurable[mXP, borel ℝ≥0∞] f₄ :=
      measurable_fieldTimeReg hT hθ₁ hθ₂ hr F.connHiggs
    have hf₅ : Measurable[mXP, borel ℝ≥0∞] f₅ :=
      measurable_fieldTimeReg hT hθ₁ hθ₂ hr F.higgsCurrentHiggs
    have hf₆ : Measurable[mXP, borel ℝ≥0∞] f₆ :=
      measurable_fieldTimeReg hT hθ₁ hθ₂ hr F.divConnMixed
    have hf := ((((hf₁.add hf₂).add hf₃).add hf₄).add hf₅).add hf₆
    have hw₂ : Measurable[mXP, borel ℝ≥0∞] w₂ :=
      measurable_fieldTimeReg hT (by linarith) (neg_lt_zero.mpr hκ) hr F₂
    have hw₃ : Measurable[mXP, borel ℝ≥0∞] w₃ :=
      measurable_fieldTimeReg hT (by linarith) (by linarith) hr F₃
    have hg := Finset.measurable_sum (Finset.univ : Finset (Fin 2)) fun i _ =>
      Finset.measurable_sum (Finset.univ : Finset (Fin 2)) fun l _ =>
        measurable_fieldTimeReg hT hθ₁ hθ₂ hr (P i l)
    have hq := ((hmL.add (hmQ.pow_const (1 / 2 : ℝ))).add (hmJ.pow_const (1 / 2 : ℝ))).add
      (hmM.pow_const (1 / 2 : ℝ))
    exact (((hq.add (hf.pow_const _)).add (hg.pow_const _)).add (hw₂.pow_const _)).add
      (hw₃.pow_const _)
  · intro p D hL hQ hJ hM hF hP h₂ h₃ hFin
    have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
    have hthird : 0 < (1 / 3 : ℝ) := by norm_num
    simp only [enhancedDataSize, ENNReal.add_lt_top, ENNReal.rpow_lt_top_iff_of_pos hhalf,
      ENNReal.rpow_lt_top_iff_of_pos hthird] at hFin
    obtain ⟨⟨⟨⟨⟨⟨⟨hLfin, hQfin⟩, hJfin⟩, hMfin⟩, _⟩, _⟩, _⟩, _⟩ := hFin
    obtain ⟨h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆⟩ := hF
    simp only [DerivativeFields.atInput] at h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆
    have hθneg : -θ < 0 := neg_lt_zero.mpr hθ
    have hp (i l : Fin 2) : g i l p = timeRegLrENorm T (-θ) r (D.paracontrolled i l) :=
      timeRegLrENorm_congr_of_neg r hθneg (hP i l)
    simp only [heL p _ hL hLfin, heQ p _ hQ hQfin, heJ p _ hJ hJfin, heM p _ hM hMfin,
      f₁, f₂, f₃, f₄, f₅, f₆, w₂, w₃, hp,
      timeRegLrENorm_congr_of_neg r hθneg h₁₁, timeRegLrENorm_congr_of_neg r hθneg h₁₂,
      timeRegLrENorm_congr_of_neg r hθneg h₁₃, timeRegLrENorm_congr_of_neg r hθneg h₁₄,
      timeRegLrENorm_congr_of_neg r hθneg h₁₅, timeRegLrENorm_congr_of_neg r hθneg h₁₆,
      timeRegLrENorm_congr_of_neg r (show -κ < 0 from neg_lt_zero.mpr hκ) h₂,
      timeRegLrENorm_congr_of_neg r (show -3 * κ / 2 < 0 by linarith) h₃]
    rfl

/-- Internal (#100; H13 concrete). The certificate exponents keep all temporal powers
in the negative primitive range. -/
private theorem size_exponents {ϰ : ℝ} (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2) :
    0 < thetaOf ϰ ∧ thetaOf ϰ ≤ 1 ∧ 0 < rOf ϰ := by
  have hϰ : ϰ ≠ 0 := fun h => by simp [kappaOf, h] at hκ
  have ha : 0 < |ϰ| := abs_pos.mpr hϰ
  have h₁ : |ϰ| < 1 := by
    by_contra! hn
    have h := one_le_pow₀ hn (n := 64)
    rw [(show Even (64 : ℕ) by decide).pow_abs] at h
    exact (not_le_of_gt (hκ'.trans (by norm_num))) h
  refine ⟨?_, ?_, ?_⟩
  · rw [thetaOf, ← (show Even (16 : ℕ) by decide).pow_abs]
    exact pow_pos ha _
  · rw [thetaOf, ← (show Even (16 : ℕ) by decide).pow_abs]
    exact (pow_lt_one₀ ha.le h₁ (by decide)).le
  · rw [rOf, ← (show Even (-128 : ℤ) by decide).zpow_abs]
    exact zpow_pos ha _

/-- Internal (#100; H13 concrete). Clip at the horizon before reading any measured field. -/
private noncomputable def clipInput (T : ℝ≥0) (p : Input) : Input :=
  (p.1, restartResponseClip T p.2)

/-- Internal (#100; H13 concrete). The clipping map itself is measurable. -/
private theorem measurable_clipInput (T : ℝ≥0) :
    Measurable[mXP, mXP] (clipInput (X := X) (𝔤 := 𝔤) (V := V) T) :=
  measurable_fst.prodMk (measurable_restartResponseClip.comp
    (measurable_const.prodMk measurable_snd))

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
/-- Internal (#100; H13 concrete). Clipping a tested path does not change any field
observations on the positive slab up to that horizon. -/
private theorem field_agrees_clipped {Y' : Type*} [TopologicalSpace Y']
    (F : Field X Noise Y') (T : ℝ≥0) {p : Input} {cap : ℝ} (hT : (T : ℝ) ≤ cap)
    {f : ℝ → Torus2 → Y'} (hf : EqOn (F.value p) f (Ioc 0 cap)) :
    EqOn (F.value (clipInput T p)) f (Ioc 0 (T : ℝ)) := by
  intro t ht
  refine (F.causal p.1 _ p.2 T (fun i hi => ?_) ht).trans (hf ⟨ht.1, ht.2.trans hT⟩)
  exact ite_eq_left hi

/-- Internal (#100; H13 concrete). The measured size is causal at every horizon and
agrees with the frozen size at all positive horizons up to a cap of finite size. -/
theorem exists_measurable_causal_ordinarySize_internal
    (S : YMHSetting n 𝔤 V) (ϰ : ℝ) (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (cap : X → ℝ≥0) (hcap : Measurable[mX, NNReal.measurableSpace] cap)
    (hShort : ∀ b, 0 < cap b ∧ (cap b : ℝ) ≤ 1 / 128)
    (z : X → Split 𝔤 V) (d : X → Prepared S) (hPrep : ∀ b, IsPrepared S ϰ (cap b) (z b) (d b))
    (hBm : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => (d p.1).B p.2.1 p.2.2))
    (hqm : Measurable[_, borel (Conn →L[ℝ] Conn)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).q p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (hq'm : Measurable[_, borel (Conn →L[ℝ] Conn)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).p' p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (hpm : Measurable[_, borel (V →L[ℝ] V)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).p p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :
    ∃ N : ℝ≥0 → Input → ℝ≥0∞, (∀ T, Measurable[mXP, borel ℝ≥0∞] (N T)) ∧
      (∀ b (x x' : TestedWienerPath Noise) (T : ℝ≥0),
        (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ T → x i = x' i) →
        N T (b, x) = N T (b, x')) ∧
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}, IsCylindricalWiener 𝓕 P W →
        ∀ b, ∀ᵐ sample ∂P, sizeAt S ϰ (cap b) χ ρ (d b) (W sample) < ⊤ →
          ∀ T : ℝ≥0, 0 < T → T ≤ cap b →
            N T (b, testedWienerPath W sample) = sizeAt S ϰ T χ ρ (d b) (W sample) := by
  have hκ₁ : kappaOf ϰ < 1 := hκ'.trans (by norm_num)
  obtain ⟨hθ, hθ', hr⟩ := size_exponents hκ hκ'
  obtain ⟨A, H, hBand⟩ :=
    exists_measurable_causal_cutoffBands_internal S ϰ hκ₁ hχ hρ cap hcap hShort z d hPrep hqm hpm
  obtain ⟨Q, J, M, hQuadratic⟩ :=
    exists_measurable_causal_cutoffQuadratics_internal S ϰ hκ₁ hχ hρ cap hcap hShort z d hPrep
      hBm hqm hpm
  obtain ⟨F, hDerivative⟩ :=
    exists_measurable_causal_cutoffDerivative_internal S ϰ hκ₁ hχ hρ cap hcap hShort z d hPrep
      hBm hqm hpm
  obtain ⟨R, hPara⟩ :=
    exists_measurable_causal_cutoffParacontrolled_internal S ϰ hκ₁ hχ hρ cap hcap hShort z d hPrep
      hBm hqm hq'm hpm
  obtain ⟨F₂, F₃, hPower⟩ :=
    exists_measurable_causal_cutoffPowers_internal S ϰ hκ₁ hχ hρ cap hcap hShort z d hPrep hqm hpm
  let L (m j : ℕ) := jointBand m j (A m j) (H m j)
  choose O hOm hO using fun (T : {t : ℝ≥0 // 0 < t}) (m : ℕ) =>
    exists_measurable_enhancementSize_internal S (fun b => (d b).B) hBm (L m)
      (Q T m) (J T m) (M T m) (F T m) (R T m) (F₂ T m) (F₃ T m)
      ϰ (NNReal.coe_pos.mpr T.2) hκ hκ' hθ hθ' hr
  let N (T : ℝ≥0) (p : Input) :=
    if hT : 0 < T then ⨆ m, O ⟨T, hT⟩ m (clipInput T p) else 0
  refine ⟨N, ?_, ?_, ?_⟩
  · intro T
    by_cases hT : 0 < T
    · simpa only [N, dite_eq_left hT, Function.comp_def] using
        (Measurable.iSup fun m => (hOm ⟨T, hT⟩ m).comp (measurable_clipInput T))
    · simpa only [N, dite_eq_right hT] using
        (measurable_const : Measurable[mXP, borel ℝ≥0∞] (fun _ : Input => 0))
  · intro b x x' T he
    have h : clipInput T (b, x) = clipInput T (b, x') :=
      congrArg (Prod.mk b) (restartResponseClip_congr he)
    simp only [N, h]
  · intro Ω mΩ P hProb 𝓕 W hW b
    filter_upwards [hBand hW b, hQuadratic hW b, hDerivative hW b, hPara hW b, hPower hW b]
      with sample hb hq hd hp hw
    intro hFinite T hT hTC
    have ht := NNReal.coe_pos.mpr hT
    have htc := NNReal.coe_le_coe.mpr hTC
    let p : Input := (b, testedWienerPath W sample)
    change N T p = _
    simp only [N, dite_eq_left hT, sizeAt]
    apply iSup_congr
    intro m
    let D := dataAt S ϰ T χ ρ (d b) (W sample) m
    have hF : enhancedDataSize S (d b).B ϰ T D < ⊤ :=
      (((enhancedData_size_distance_restrict_internal_thm S) (d b) (W sample) hκ hθ
        ht htc (hShort b).2 hχ).1 m).trans_lt
          ((le_iSup (fun j => enhancedDataSize S (d b).B ϰ (cap b)
            (dataAt S ϰ (cap b) χ ρ (d b) (W sample) j)) m).trans_lt hFinite)
    have hL (j : ℕ) : EqOn ((L m j).value p) (D.ansatz.linear j) (Ioc 0 (cap b : ℝ)) := by
      intro t htime
      exact jointBand_eq S ϰ T χ ρ (d b) (W sample) m j _ _ ((hb m j).1 htime) ((hb m j).2.1 htime)
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hd T m
    have hD : EnhancedDerivative.agreesOn ((F T m).atInput (clipInput T p)) D.derivative
        (Ioc 0 (T : ℝ)) :=
      ⟨field_agrees_clipped _ T htc h₁, field_agrees_clipped _ T htc h₂,
        field_agrees_clipped _ T htc h₃, field_agrees_clipped _ T htc h₄,
        field_agrees_clipped _ T htc h₅, field_agrees_clipped _ T htc h₆⟩
    exact hO ⟨T, hT⟩ m (clipInput T p) D (fun j => field_agrees_clipped _ T htc (hL j))
      (fun j => field_agrees_clipped _ T htc (hq T m j).1)
      (fun j => field_agrees_clipped _ T htc (hq T m j).2.1)
      (fun j => field_agrees_clipped _ T htc (hq T m j).2.2) hD
      (fun i l => field_agrees_clipped _ T htc (hp T m i l))
      (field_agrees_clipped _ T htc (hw T m).1) (field_agrees_clipped _ T htc (hw T m).2) hF

end Enhancement

section Certificate

universe u

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

local notation "Noise" => NoiseSpace 𝔤 V

/-- Internal (#100; H13 concrete). Under the ordinary short-cap data assumptions,
the rational sections, lifetime, and adapted versions come from the actual certificate.
The time-zero null-set convention gives exact adaptedness and the original stopping time. -/
theorem exists_measurable_causal_ordinaryCertificate_internal
    (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128),
      ∀ {X : Type*} [mX : MeasurableSpace X]
        (cap : X → ℝ≥0) (_hcap : Measurable[mX, NNReal.measurableSpace] cap)
        (_hShort : ∀ b, (cap b : ℝ) ≤ T₀)
        (z : X → Split 𝔤 V) (d : X → Prepared S)
        (_hPrep : ∀ b, IsPrepared S ϰ (cap b) (z b) (d b))
        (Bext : X → ℝ → Torus2 → Conn)
        (_hBext : ∀ b, IsInitialClassFlow S (kappaOf ϰ) (2 * (cap b : ℝ)) (d b).A₀ (Bext b))
        (_hLoss : ∀ b, lossFactor S C₀ ϰ (cap b) (d b).B ≤
          ENNReal.ofReal ((cap b : ℝ) ^ (-deltaLossOf ϰ)))
        (_hBm : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => (d p.1).B p.2.1 p.2.2))
        (_hBextm : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => Bext p.1 p.2.1 p.2.2))
        (_hqm : Measurable[_, borel (Conn →L[ℝ] Conn)]
          (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
            (d p.1).q p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
        (_hq'm : Measurable[_, borel (Conn →L[ℝ] Conn)]
          (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
            (d p.1).p' p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
        (_hpm : Measurable[_, borel (V →L[ℝ] V)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
          (d p.1).p p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
        (ρ : ℝ → ℝ), ρ ∈ mollifierClass →
      let Path := TestedWienerPath Noise
      let mInput : MeasurableSpace (X × Path) := MeasurableSpace.prod mX MeasurableSpace.pi
      ∃ (G : ℚ → Set (X × Path)) (D : X × Path → ℝ≥0),
        (∀ q, MeasurableSet[mInput] (G q)) ∧
        Measurable[mInput, NNReal.measurableSpace] D ∧
        (∀ b (x x' : Path) (r : ℝ≥0),
          (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ r → x i = x' i) →
          ∀ q : ℚ, 0 < q → (q : ℝ) ≤ r → ((b, x) ∈ G q ↔ (b, x') ∈ G q)) ∧
        (∀ b (x x' : Path) (r : ℝ≥0),
          (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ r → x i = x' i) →
          D (b, x) < r → D (b, x') < r) ∧
        ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise},
          IsCylindricalWiener 𝓕 P W → ∀ b,
          (∀ᵐ sample ∂P, ∀ q : ℚ, 0 < q → (q : ℝ) ≤ cap b →
            ((b, testedWienerPath W sample) ∈ G q ↔
              certifiedAt S ϰ (cap b) (Real.toNNReal q) χ ρ (d b) (Bext b) (W sample))) ∧
          ((fun sample => D (b, testedWienerPath W sample)) =ᵐ[P]
            (fun sample => ordinaryLifetime S ϰ (cap b) χ ρ (d b) (Bext b) (W sample))) ∧
          (∀ [𝓕.IsRightContinuous],
            IsStoppingTime 𝓕 (fun sample => (D (b, testedWienerPath W sample) : WithTop ℝ≥0)) ∧
            (∀ T : ℝ≥0, 0 < T → T ≤ cap b →
              ∃ E : Set Ω, MeasurableSet[𝓕 T] E ∧
                E =ᵐ[P] {sample | certifiedAt S ϰ (cap b) T χ ρ (d b) (Bext b) (W sample)}) ∧
            ((∀ s : Set Ω, P s = 0 → MeasurableSet[𝓕 0] s) →
              (∀ T : ℝ≥0, 0 < T → T ≤ cap b →
                MeasurableSet[𝓕 T]
                  {sample | certifiedAt S ϰ (cap b) T χ ρ (d b) (Bext b) (W sample)}) ∧
              IsStoppingTime 𝓕 (fun sample =>
                (ordinaryLifetime S ϰ (cap b) χ ρ (d b) (Bext b) (W sample) : WithTop ℝ≥0)))) := by
  have hNear : ∀ᶠ ϰ : ℝ in 𝓝 (0 : ℝ), ϰ < 1 / 2 := Iio_mem_nhds (by norm_num)
  have hPos : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), 0 < ϰ := self_mem_nhdsWithin
  have hSmall := hPos.and (hNear.filter_mono nhdsWithin_le_nhds)
  filter_upwards [ae_ordinaryCertificate_capEvent_internal S hχ] with C₀ hc
  filter_upwards [hc, hSmall] with ϰ hEvent hϰ
  obtain ⟨T₀, hT₀, hEvent⟩ := hEvent
  refine ⟨T₀, hT₀, ?_⟩
  intro X mX cap hcap hShort z d hPrep Bext hBext hLoss hBm hBextm hqm hq'm hpm ρ hρ
  have hT (b : X) : 0 < cap b ∧ (cap b : ℝ) ≤ 1 / 128 := by
    obtain ⟨_, _, _, _, _, _, _, _, hf, _⟩ := hPrep b
    exact ⟨NNReal.coe_pos.mp hf.1.1, (hShort b).trans hT₀.2⟩
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ' : kappaOf ϰ < 1 / 2 := by
    exact (pow_le_pow_left₀ hϰ.1.le hϰ.2.le (64 : ℕ)).trans_lt (by norm_num)
  obtain ⟨N, hNm, hNc, hNe⟩ := exists_measurable_causal_ordinarySize_internal S ϰ hκ hκ' hχ hρ
    cap hcap hT z d hPrep hBm hqm hq'm hpm
  obtain ⟨NA, NH, hM, hC, hL⟩ := exists_measurable_causal_ordinaryLinearTests_internal S ϰ
    hχ hρ hκ hκ' cap hcap hT z d hPrep Bext (fun b => (hBext b).1.2.1) hBextm hqm hpm
  obtain ⟨G, hGm, hGc, hGe⟩ := exists_rationalCertificate_of_observations_internal S ϰ hχ
    cap hcap (fun b => (hT b).2) z d hPrep Bext N NA NH (fun T => ⟨hNm T, hM T⟩)
    (fun b x x' T he => ⟨hNc b x x' T he, hC b x x' T he⟩)
  have hRep {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
      (hW : IsCylindricalWiener 𝓕 P W) (b : X) :
      ∀ᵐ sample ∂P, ∀ q : ℚ, 0 < q → (q : ℝ) ≤ cap b →
        ((b, testedWienerPath W sample) ∈ G q ↔
          certifiedAt S ϰ (cap b) (Real.toNNReal q) χ ρ (d b) (Bext b) (W sample)) := by
    apply hGe hW b _ ((hL hW b).mono fun _ h => h.2)
      (hEvent hW (hT b).1 (hShort b) hρ (hPrep b) (hLoss b))
    exact (hNe hW b).mono fun _ h hFin q hq hqc =>
      h hFin (Real.toNNReal q) (Real.toNNReal_pos.mpr (by exact_mod_cast hq))
        (Real.toNNReal_le_iff_le_coe.mpr hqc)
  obtain ⟨D, hDm, hDc, hDe⟩ := exists_measurable_causal_ordinaryLifetime_of_sections_internal
    S ϰ cap z d Bext hcap (fun b => (hT b).2) hχ hPrep G hGm hGc hRep
  refine ⟨G, D, hGm, hDm, hGc, hDc, ?_⟩
  intro Ω mΩ P hProb 𝓕 W hW b
  refine ⟨hRep hW b, hDe hW b, ?_⟩
  intro _hRight
  exact ordinaryCertificate_adapted_of_causalLifetime_internal hW S (d b) (Bext b) (hT b).2
    hχ (hPrep b) (hBext b) b D hDm (hDc b) (hDe hW b)
    (hEvent hW (hT b).1 (hShort b) hρ (hPrep b) (hLoss b))

end Certificate

end YangMillsGlobal.CertificateSize

end
