/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.LargeHiggsExistence

import YangMillsGlobal.Deterministic.SystemNormTransfer
import YangMillsGlobal.Deterministic.SystemPositiveSlab
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Deterministic.SystemShortTimeRegularity
import YangMillsGlobal.Heat.IteratedCovariantKernelGradients
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.DeTurck.ClassicalMild
import YangMillsGlobal.YMFlow.Gauge.ChartRestart
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
import YangMillsGlobal.YMFlow.RoughBackgroundWeightedCovariantHessian
import YangMillsGlobal.YMFlow.RoughBackgroundWeightedSecondJetTrace
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Continuation of the large Higgs field

Positive-slab first-jet bounds and restarts for the scalar equation with a prescribed
connection correction in `Yang-Mills_Global.tex`, L6745–6749 and L7033–7035.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "D" => (Fin 2 → ℝ)

private noncomputable local instance continuationJetSpace (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedSpace ℝ (torusC1Submodule E) :=
  instNormedSpaceTorusC1

private abbrev HiggsSlabCoefficients (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (Fin 2 → E →L[ℝ] E) × (E →L[ℝ] E)

private noncomputable def higgsSlabCoefficients (S : YMHSetting n 𝔤 V)
    (B C : ℝ → Torus2 → OneFormVal 𝔤) (t : ℝ) (x : Torus2) : HiggsSlabCoefficients V :=
  let act := S.ρStar.toContinuousLinearMap
  (fun j => covLapFirstOrder act (B t + C t) j x,
    covLapZerothOrder act (B t + C t) x - act (backgroundCovDivergence S (B t) (C t) x))

private noncomputable def higgsSlabForce (z : HiggsSlabCoefficients V × (V × (D →L[ℝ] V))) : V :=
  (∑ j, z.1.1 j (z.2.2 (Pi.single j 1))) + z.1.2 z.2.1 -
    inner ℝ z.2.1 z.2.1 • z.2.1

omit [FiniteDimensional ℝ V] in
private theorem contDiff_higgsSlabForce :
    ContDiff ℝ ∞ (higgsSlabForce (V := V)) := by
  unfold higgsSlabForce
  refine ((ContDiff.sum fun j _ => ?_).add (by fun_prop)).sub
    ((contDiff_snd.fst.inner ℝ contDiff_snd.fst).smul contDiff_snd.fst)
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => V →L[ℝ] V) j).contDiff.comp
    (contDiff_fst.fst)).clm_apply (by fun_prop)

private theorem contDiffOn_higgsSlabCoefficients (S : YMHSetting n 𝔤 V) {a b : ℝ}
    (hab : a < b) {B C : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × D => B z.1 (torusProj z.2)) (Icc a b ×ˢ univ))
    (hC : ContDiffOn ℝ ∞ (fun z : ℝ × D => C z.1 (torusProj z.2)) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × D => higgsSlabCoefficients S B C z.1 (torusProj z.2))
      (Icc a b ×ˢ univ) := by
  let I := Icc a b ×ˢ (univ : Set D)
  let act := S.ρStar.toContinuousLinearMap
  have hpart {F : ℝ → Torus2 → OneFormVal 𝔤}
      (hF : ContDiffOn ℝ ∞ (fun z : ℝ × D => F z.1 (torusProj z.2)) I) (j : Fin 2) :
      ContDiffOn ℝ ∞ (fun z : ℝ × D => F z.1 (torusProj z.2) j) I :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hF
  have hD {F : ℝ → Torus2 → OneFormVal 𝔤}
      (hF : ContDiffOn ℝ ∞ (fun z : ℝ × D => F z.1 (torusProj z.2)) I) (j : Fin 2) :
      ContDiffOn ℝ ∞ (fun z : ℝ × D =>
        torusPartial j (fun y => F z.1 y j) (torusProj z.2)) I :=
    contDiffOn_torusPartial_lift (f := fun t x => F t x j) hab (m := (⊤ : ℕ∞))
      (by simpa only [ENat.coe_top_add_one] using hpart hF j) j
  have hA : ContDiffOn ℝ ∞ (fun z : ℝ × D => (B z.1 + C z.1) (torusProj z.2)) I := hB.add hC
  have hbr (j : Fin 2) := (S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn
    (hpart hB j)).clm_apply (hpart hC j)
  have hdiv : ContDiffOn ℝ ∞ (fun z : ℝ × D =>
      backgroundCovDivergence S (B z.1) (C z.1) (torusProj z.2)) I := by
    unfold backgroundCovDivergence
    exact ContDiffOn.sum fun j _ => (hD hC j).add (hbr j)
  have hAct (j : Fin 2) := act.contDiff.comp_contDiffOn
    (hpart (F := fun t => B t + C t) hA j)
  unfold higgsSlabCoefficients covLapFirstOrder covLapZerothOrder
  refine (contDiffOn_pi.mpr fun j =>
    (contDiffOn_const (c := (2 : ℝ))).smul (hAct j)).prodMk ?_
  refine (ContDiffOn.sum fun j _ =>
    (act.contDiff.comp_contDiffOn (hD (F := fun t => B t + C t) hA j)).add ?_).sub
    (act.contDiff.comp_contDiffOn hdiv)
  exact (hAct j).clm_comp (hAct j)

private theorem higgsSlabForce_eq (S : YMHSetting n 𝔤 V)
    (B C : ℝ → Torus2 → OneFormVal 𝔤) (t : ℝ) (J : torusC1Submodule V)
    (hA : ContDiff ℝ 1 ((B t + C t) ∘ torusProj))
    (hJ : ContDiff ℝ 2 (J.1.1 ∘ torusProj)) (x : Torus2) :
    deterministicHiggsOperator S (B t) (C t) J.1.1 x - higgsCube (J.1.1 x) =
      flatLap J.1.1 x + higgsSlabForce (higgsSlabCoefficients S B C t x, J.1.1 x, J.1.2 x) := by
  have hlap := covLap_eq_sum_torusPartial_add S.ρStar.toContinuousLinearMap hA hJ x
  change covLap (higgsAct S) (B t + C t) J.1.1 x = _ at hlap
  rw [deterministicHiggsOperator, hlap]
  simp only [flatLap, higgsSlabForce, higgsSlabCoefficients, higgsCube, real_inner_self_eq_norm_sq,
    sub_apply, LinearMap.coe_toContinuousLinearMap',
    torusPartial_eq_torusC1Submodule_snd, Fin.sum_univ_two]
  abel

section FlatSlab

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def higgsSlabShift {a b r T : ℝ} (hr : a ≤ r) (hT : r + T ≤ b) :
    C(Icc 0 T, Icc a b) :=
  ⟨fun t => ⟨r + t, by have := t.2.1; linarith, by have := t.2.2; linarith⟩,
    (continuous_const.add continuous_subtype_val).subtype_mk _⟩

private noncomputable def higgsSlabDuhamel (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) : C(Icc 0 T, C(Torus2, E)) →L[ℝ] C(Icc 0 T, torusC1Submodule E) :=
  duhamelTimeCLM (X := C(Torus2, E)) (Y := torusC1Submodule E)
    hT (flatHeatSmoothing E) (integrableOn_flatHeatSmoothing E T)

private theorem higgsSlabDuhamel_eq_rough {T : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1)
    (f : C(Icc 0 T, C(Torus2, E))) (t : Icc 0 T) :
    higgsSlabDuhamel E hT f t = roughFlatJetDuhamel hT 0 f t := by
  have hval := duhamelTimeCLM_value hT f t
  change (higgsSlabDuhamel E hT f t).1.1 = _ at hval
  apply torusC1_ext_value
  intro x
  rw [hval]
  rcases t.2.1.eq_or_lt with hz | ht
  · simp only [← hz, intervalIntegral.integral_same, roughFlatJetDuhamel]
    rfl
  · rw [roughFlatJetDuhamel_value_eq_integral hT hT₁ zero_lt_one f ⟨ht, t.2.2⟩]
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le ht.le
    intro s hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
    change flatHeatOperator ((t : ℝ) - s) (f (projIcc 0 T hT s)) =
      flatHeatOperator ((t : ℝ) - s) (s ^ (-(0 : ℝ)) • IccExtend hT f s)
    rw [projIcc_of_mem hT hs', neg_zero, Real.rpow_zero, one_smul, IccExtend_of_mem hT f hs']

private theorem higgsSlab_heatC1_restart {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (j k : torusC1Submodule E) :
    flatHeatC1 (r + t) j + flatHeatC1 t k = flatHeatC1 t (flatHeatC1 r j + k) := by
  apply torusC1ValueCLM_injective
  simp only [map_add, torusC1ValueCLM_apply, flatHeatC1_value]
  change flatHeatOperator (r + t) j.1.1 + flatHeatOperator t k.1.1 =
    flatHeatOperator t (flatHeatOperator r j.1.1 + k.1.1)
  rw [map_add]
  congr 1
  simp only [flatHeatOperator]
  rw [← flatHeatEvolution_add, Real.toNNReal_add_toNNReal ht hr, add_comm t r]

private theorem higgsSlab_positiveMild {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ E]
    {T : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1)
    (Ψ : P × (E × (D →L[ℝ] E)) → E) (bg : ℝ → Torus2 → P)
    (w : torusC1Submodule E) (J : C(Icc 0 T, torusC1Submodule E))
    (f : C(Icc 0 T, C(Torus2, E)))
    (hf : ∀ t x, f t x = Ψ (bg t x, (J t).1.1 x, (J t).1.2 x))
    (hJ : ∀ t : Icc 0 T, J t = flatHeatC1 t w + higgsSlabDuhamel E hT f t) :
    IsPositiveJetMild Ψ univ (fun t => bg t) (positiveSlabRestrict J) := by
  refine ⟨fun _ _ => mem_univ _, ?_⟩
  intro r l hr hl _ hrl
  obtain ⟨g, hg, hG⟩ := exists_roughFlatJetDuhamel_restart_shift hT hT₁ zero_lt_one f hr hl hrl
  let i := higgsSlabShift hr.le hrl
  refine ⟨g, ?_, ?_⟩
  · intro s x
    have hs : (r + (s : ℝ)) ∈ Icc 0 T := (i s).2
    rw [hg s]
    change ((r + (s : ℝ)) ^ (-(0 : ℝ)) • IccExtend hT f (r + (s : ℝ))) x = _
    rw [neg_zero, Real.rpow_zero, one_smul, IccExtend_of_mem hT f hs]
    exact hf (i s) x
  · intro s
    let s₀ : Icc 0 l := ⟨0, le_rfl, hl⟩
    let r₀ : Icc 0 T := ⟨r, hr.le, by linarith⟩
    have hr₀ : i s₀ = r₀ := Subtype.ext (add_zero r)
    have hD (t : Icc 0 T) : J t = flatHeatC1 t w + roughFlatJetDuhamel hT 0 f t :=
      (hJ t).trans (congrArg _ (higgsSlabDuhamel_eq_rough hT hT₁ f t))
    change J (i s) = flatHeatC1 s (J (i s₀)) + roughFlatJetDuhamel hl 0 g s
    rw [hr₀, hD (i s), hD r₀]
    change flatHeatC1 (r + (s : ℝ)) w + roughFlatJetDuhamel hT 0 f (r + (s : ℝ)) =
      flatHeatC1 s (flatHeatC1 r w + roughFlatJetDuhamel hT 0 f r) + _
    rw [hG s, ← add_assoc, higgsSlab_heatC1_restart hr.le s.2.1]

universe u

private theorem higgsSlab_classical_of_mild
    {X P : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {T : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1) {Ψ : P × (X × (D →L[ℝ] X)) → X}
    (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) {bg : ℝ → Torus2 → P}
    (hBg : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => bg q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ))
    (J : C(Icc 0 T, torusC1Submodule X))
    (hM : IsPositiveJetMild Ψ univ (fun t => bg t) (positiveSlabRestrict J)) :
    let K (s : ℝ) := J (projIcc 0 T hT.le s)
    IsClassicalSolOn (fun t v x => flatLap v x + Ψ (bg t x, (K t).1.1 x, (K t).1.2 x))
      (Ioc 0 T) (fun t => (K t).1.1) := by
  intro K
  let Pj := positiveSlabRestrict J
  have hJ (s : Ioc 0 T) : Pj s = K s := by
    change J ⟨s, s.2.1.le, s.2.2⟩ = J (projIcc 0 T hT.le s)
    rw [projIcc_of_mem hT.le ⟨s.2.1.le, s.2.2⟩]
  have hSmooth := hM.contDiffOn_infty_positiveSlab hT₁ isOpen_univ hΨ.contDiffOn hBg
    (v := fun t => (K t).1.1) (fun t => congrArg (fun w : torusC1Submodule X =>
      (w.1.1 : Torus2 → X)) (hJ t))
  refine ⟨hSmooth, ?_⟩
  obtain ⟨Bg, hJB⟩ := exists_torusFirstJetPath_of_contDiffOn_Ioc
    (hBg.of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp))
  have hM' : IsPositiveJetMild Ψ univ (fun t x => (Bg t).1.1 x) Pj := by
    rw [show (fun t x => (Bg t).1.1 x) = (fun t : Ioc (0 : ℝ) T => bg t) from
      funext (fun t => funext (hJB t))]
    exact hM
  obtain ⟨W, hW⟩ := hM'.exists_firstJetPartials isOpen_univ
    ((hΨ.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).contDiffOn) Bg Pj
  intro t ht x
  rw [interior_Ioc] at ht
  let r := t / 2
  have hr : 0 < r := half_pos ht.1
  have hrt : r < t := half_lt_self ht.1
  have hrT : r ≤ T := hrt.le.trans ht.2.le
  have hl : T - r ≤ 1 := by linarith
  let τ : Icc r T := ⟨t, hrt.le, ht.2.le⟩
  obtain ⟨F, hF, hD⟩ := hM.exists_window_derivative W hW hr hrT le_rfl hl
  let tₚ : Ioc 0 T := ⟨t, ht.1, ht.2.le⟩
  have hEval := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivWithinAt t (hD τ)
  have hLap := flatLaplacianMap_eq_sum_of_firstJets (Pj tₚ) (fun j => W j tₚ)
    (fun j => hW j tₚ) (contDiff_two_of_torusFirstJet_partials _ _ (fun j => hW j tₚ))
  have hLap' : (∑ j, torusFirstJetPartialCLM j (W j tₚ)) x = flatLap (K t).1.1 x := by
    rw [← hLap]
    change flatLap (Pj tₚ).1.1 x = _
    rw [hJ tₚ]
  have hF' : F τ x = Ψ (bg t x, (K t).1.1 x, (K t).1.2 x) :=
    (hF τ x).trans (congrArg (fun z : torusC1Submodule X => Ψ (bg t x, z.1.1 x, z.1.2 x))
      (hJ tₚ))
  change HasDerivWithinAt _ ((∑ j, torusFirstJetPartialCLM j (W j tₚ)) x + F τ x)
    (Icc r T) t at hEval
  rw [hLap', hF'] at hEval
  apply (hEval.hasDerivAt (mem_of_superset (Ioo_mem_nhds hrt ht.2) Ioo_subset_Icc_self))
    |>.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hrt ht.2] with s hs
  have hs' := Ioo_subset_Icc_self hs
  change (K s).1.1 x = (Pj ⟨(projIcc r T hrT s : ℝ),
    hr.trans_le (projIcc r T hrT s).2.1, (projIcc r T hrT s).2.2⟩).1.1 x
  rw [projIcc_of_mem hrT hs']
  exact congrArg (fun z : torusC1Submodule X => z.1.1 x) (hJ ⟨s, hr.trans hs.1, hs.2.le⟩).symm


private theorem higgsSlab_classical_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {L : ℝ → (Torus2 → E) → Torus2 → E} {u : ℝ → Torus2 → E}
    (hu : IsClassicalSolOn (fun s => L (a + s)) (Ioc 0 (b - a)) u) :
    IsClassicalSolOn L (Ioc a b) (fun t => u (t - a)) := by
  refine ⟨hu.1.comp (f := fun q : ℝ × (Fin 2 → ℝ) => (q.1 - a, q.2)) ?_ ?_, ?_⟩
  · exact ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffOn
  · intro q hq
    exact ⟨⟨sub_pos.mpr hq.1.1, sub_le_sub_right hq.1.2 a⟩, hq.2⟩
  · intro t ht x
    rw [interior_Ioc] at ht
    have ht' : t - a ∈ interior (Ioc 0 (b - a)) := by
      rw [interior_Ioc]
      exact ⟨sub_pos.mpr ht.1, sub_lt_sub_right ht.2 a⟩
    have h := HasDerivAt.comp_sub_const t a (hu.2 (t - a) ht' x)
    change HasDerivAt (fun r => u (r - a) x) (L (a + (t - a)) (u (t - a)) x) t at h
    have he : a + (t - a) = t := by ring
    rw [he] at h
    exact h

end FlatSlab

omit [FiniteDimensional ℝ V] in
private theorem higgsSlab_evalJet_le (J : torusC1Submodule V) (x : Torus2) :
    ‖(J.1.1 x, J.1.2 x)‖ ≤ ‖J‖ :=
  max_le_max (J.1.1.norm_coe_le_norm x) (J.1.2.norm_coe_le_norm x)

omit [FiniteDimensional ℝ V] in
private theorem continuous_higgsSlab_evalJet :
    Continuous (fun q : torusC1Submodule V × Torus2 => (q.1.1.1 q.2, q.1.1.2 q.2)) := by
  have h := continuous_subtype_val.comp (continuous_fst :
    Continuous (Prod.fst : torusC1Submodule V × Torus2 → torusC1Submodule V))
  exact (h.fst.eval continuous_snd).prodMk (h.snd.eval continuous_snd)

private theorem exists_higgsSlab_mild {l R K : ℝ} (hl : 0 ≤ l) (hR : 1 ≤ R) (hK : 0 ≤ K)
    (bg : ℝ → Torus2 → HiggsSlabCoefficients V)
    (hc : Continuous (fun q : Icc 0 l × Torus2 => bg q.1 q.2))
    (hbg : ∀ t ∈ Icc 0 l, ∀ x, ‖bg t x‖ ≤ R)
    (hlip : LipschitzOnWith ⟨K, hK⟩ (higgsSlabForce (V := V))
      (Metric.closedBall 0 R))
    (w : torusC1Submodule V) (hw : ‖w‖ + 1 ≤ R)
    (hsmall : (∫ s in Ioc 0 l, ‖flatHeatSmoothing V s‖) * (K * R) < 1) :
    ∃ (J : C(Icc 0 l, torusC1Submodule V)) (F : C(Icc 0 l, C(Torus2, V))),
      (∀ t : Icc 0 l, J t = flatHeatC1 t w + higgsSlabDuhamel V hl F t) ∧
      ∀ t : Icc 0 l, ∀ x, F t x = higgsSlabForce (bg t x, (J t).1.1 x, (J t).1.2 x) := by
  let I := Icc (0 : ℝ) l
  let W := torusC1Submodule V
  let f (q : (I × W) × Torus2) : V :=
    higgsSlabForce (bg q.1.1 q.2, q.1.2.1.1 q.2, q.1.2.1.2 q.2)
  have hf : Continuous f := contDiff_higgsSlabForce.continuous.comp
    ((hc.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
      (continuous_higgsSlab_evalJet.comp (continuous_fst.snd.prodMk continuous_snd)))
  let N : C(I × W, C(Torus2, V)) := (⟨f, hf⟩ : C((I × W) × Torus2, V)).curry
  have hN₀ (t : I) : N (t, 0) = 0 := by
    ext x
    change higgsSlabForce (bg t x, 0, 0) = 0
    simp [higgsSlabForce]
  have hmem (t : I) (x : Torus2) (z : W) (hz : ‖z‖ ≤ R) :
      (bg t x, z.1.1 x, z.1.2 x) ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (hbg t t.2 x) ((higgsSlab_evalJet_le z x).trans hz)
  have hN (t : I) (u v : W) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
      ‖N (t, u) - N (t, v)‖ ≤ K * ‖u - v‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hK (norm_nonneg _))).mpr
    intro x
    have h := hlip.dist_le_mul _ (hmem t x u hu) _ (hmem t x v hv)
    rw [dist_eq_norm, dist_eq_norm, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero,
      max_eq_right (norm_nonneg _)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (higgsSlab_evalJet_le (u - v) x) hK)
  let Q := higgsSlabDuhamel V hl
  let A : C(I, W) := ⟨fun t => flatHeatC1 t w,
    (continuousOn_flatHeatC1 w).comp_continuous continuous_subtype_val (fun t => t.2.1)⟩
  have hA : ‖A‖ ≤ ‖w‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => norm_flatHeatC1_le t w
  have hQ : ‖Q‖ ≤ ∫ s in Ioc 0 l, ‖flatHeatSmoothing V s‖ := norm_duhamelTimeCLM_le _ _ _
  have hQR : (‖Q‖ * K) * R < 1 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right hQ (mul_nonneg hK (zero_le_one.trans hR))).trans_lt hsmall
  have hball : ‖A‖ + (‖Q‖ * K) * R ≤ R :=
    (add_le_add hA hQR.le).trans hw
  have hcontr : ‖Q‖ * K < 1 :=
    (le_mul_of_one_le_right (mul_nonneg (norm_nonneg Q) hK) hR).trans_lt hQR
  obtain ⟨J, ⟨_, hJ⟩, _⟩ := existsUnique_slabMildPath_of_lipschitz
    (zero_le_one.trans hR) hK Q A N hN₀ hN hball hcontr
  refine ⟨J, N.comp ((ContinuousMap.id _).prodMk J), fun t => ?_, fun _ _ => rfl⟩
  exact ContinuousMap.congr_fun hJ t

private theorem exists_largeHiggs_restart_window (S : YMHSetting n 𝔤 V)
    {d T : ℝ} (hd : 0 < d) (hdT : d < T) (hT₁ : T ≤ 1)
    {B C : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × D => B z.1 (torusProj z.2)) (Icc d T ×ˢ univ))
    (hC : ContDiffOn ℝ ∞ (fun z : ℝ × D => C z.1 (torusProj z.2)) (Icc d T ×ˢ univ))
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ Ico d T, ∀ w : torusC1Submodule V, ‖w‖ ≤ M →
      let b := min T (a + ε)
      ∃ u : ℝ → Torus2 → V,
        IsClassicalSolOn (fun t v x =>
          deterministicHiggsOperator S (B t) (C t) v x - higgsCube (v x)) (Ioc a b) u ∧
        ContinuousOn (fun z : ℝ × D => u z.1 (torusProj z.2)) (Icc a b ×ˢ univ) ∧
        u a = w.1.1 := by
  let bg := higgsSlabCoefficients S B C
  have hbg := contDiffOn_higgsSlabCoefficients S hdT hB hC
  obtain ⟨Mbg, _, hMbg⟩ := exists_bound_torusLift_slab hbg.continuousOn
  let R := max Mbg (M + 1)
  have hR : 1 ≤ R := (by linarith : 1 ≤ M + 1).trans (le_max_right _ _)
  obtain ⟨K, hK⟩ := contDiff_higgsSlabForce.contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall (0 : HiggsSlabCoefficients V × (V × (D →L[ℝ] V))) R)
    (isCompact_closedBall _ _)
  have hs : ∀ᶠ l in 𝓝[>] (0 : ℝ), (∫ s in Ioc 0 l, ‖flatHeatSmoothing V s‖) * (K * R) < 1 := by
    have hlim := (tendsto_integral_flatHeatSmoothing_norm (E := V)).mul_const ((K : ℝ) * R)
    rw [zero_mul] at hlim
    exact hlim.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨δ, hδ, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro a ha w hw
  let b := min T (a + δ / 2)
  let l := b - a
  have hab : a < b := lt_min ha.2 (lt_add_of_pos_right _ (half_pos hδ))
  have hl : 0 < l := sub_pos.mpr hab
  have hbT : b ≤ T := min_le_left _ _
  have hl₁ : l ≤ 1 := by dsimp [l]; linarith [hd.trans_le ha.1]
  have hld : l < δ := by dsimp [l]; linarith [min_le_right T (a + δ / 2)]
  have hmap {s : ℝ} (hs : s ∈ Icc 0 l) : a + s ∈ Icc d T :=
    ⟨ha.1.trans (le_add_of_nonneg_right hs.1), by dsimp [l] at hs; linarith [hs.2]⟩
  let bg' (s : ℝ) := bg (a + s)
  have hbg' : ContDiffOn ℝ ∞ (fun z : ℝ × D => bg' z.1 (torusProj z.2)) (Icc 0 l ×ˢ univ) :=
    hbg.comp (f := fun z : ℝ × D => (a + z.1, z.2))
      ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun z hz => ⟨hmap hz.1, hz.2⟩)
  obtain ⟨J, F, hJ, hF⟩ := exists_higgsSlab_mild hl.le hR K.2 bg'
    (continuous_torusLift_slab hbg'.continuousOn)
    (fun t ht x => (hMbg _ (hmap ht) x).trans (le_max_left _ _)) hK w
    ((add_le_add hw le_rfl).trans (le_max_right _ _)) (hsmall ⟨hl, hld⟩)
  let A (s : ℝ) := J (projIcc 0 l hl.le s)
  let u (s : ℝ) : Torus2 → V := (A s).1.1
  have hPos := higgsSlab_positiveMild hl.le hl₁ higgsSlabForce bg' w J F hF hJ
  have hFlat := higgsSlab_classical_of_mild hl hl₁ contDiff_higgsSlabForce
    (hbg'.mono (prod_mono Ioc_subset_Icc_self Subset.rfl)) J hPos
  change IsClassicalSolOn (fun s v x =>
    flatLap v x + higgsSlabForce (bg' s x, (A s).1.1 x, (A s).1.2 x)) (Ioc 0 l) u at hFlat
  have hsol : IsClassicalSolOn (fun s v x =>
      deterministicHiggsOperator S (B (a + s)) (C (a + s)) v x - higgsCube (v x))
      (Ioc 0 l) u := by
    refine ⟨hFlat.1, fun s hs x => ?_⟩
    have hs' := interior_subset hs
    have hA : ContDiff ℝ 1 ((B (a + s) + C (a + s)) ∘ torusProj) :=
      ((contDiff_torusLift_slice hB (hmap (Ioc_subset_Icc_self hs'))).add
        (contDiff_torusLift_slice hC (hmap (Ioc_subset_Icc_self hs')))).of_le (by simp)
    have hslice : ContDiff ℝ 2 (u s ∘ torusProj) :=
      (contDiff_torusLift_slice (f := u) hFlat.1 hs').of_le (by simp)
    change HasDerivAt (fun r => u r x)
      (deterministicHiggsOperator S (B (a + s)) (C (a + s)) (A s).1.1 x -
        higgsCube ((A s).1.1 x)) s
    rw [higgsSlabForce_eq S B C (a + s) (A s) hA hslice]
    exact hFlat.2 s hs x
  refine ⟨fun t => u (t - a), higgsSlab_classical_translate hsol, ?_, ?_⟩
  · have hc : Continuous (fun s : ℝ => (A s).1.1) :=
      (continuous_fst.comp continuous_subtype_val).comp
        (J.continuous.comp (continuous_projIcc (h := hl.le)))
    exact ((hc.comp (continuous_fst.sub continuous_const)).eval
      (torusProj_isOpenQuotientMap.continuous.comp continuous_snd)).continuousOn
  · let o : Icc 0 l := ⟨0, le_rfl, hl.le⟩
    have hzero : J o = w := by
      rw [hJ o]
      change flatHeatC1 0 w + _ = w
      have hD := duhamelTimeCLM_value hl.le F o
      apply torusC1ValueCLM_injective
      simp only [map_add, torusC1ValueCLM_apply, flatHeatC1_zero]
      change (higgsSlabDuhamel V hl.le F o).1.1 = _ at hD
      rw [hD]
      change w.1.1 + (∫ s in (0 : ℝ)..0, _) = w.1.1
      rw [intervalIntegral.integral_same, add_zero]
    change ((A (a - a)).1.1 : Torus2 → V) = w.1.1
    rw [sub_self]
    have ho : projIcc 0 l hl.le 0 = o := projIcc_of_mem hl.le o.2
    exact congrArg (fun Z : torusC1Submodule V => (Z.1.1 : Torus2 → V))
      ((congrArg J ho).trans hzero)

omit [FiniteDimensional ℝ V] in
private theorem norm_higgsSlabForce_le {K M : ℝ} (hK : 0 ≤ K)
    (p : HiggsSlabCoefficients V) (J : torusC1Submodule V) (x : Torus2)
    (hp : ‖p‖ ≤ K) (hv : ‖J.1.1 x‖ ≤ M) :
    ‖higgsSlabForce (p, J.1.1 x, J.1.2 x)‖ ≤ (2 * K) * ‖J‖ + (K * M + M ^ 3) := by
  have hterm (j : Fin 2) : ‖p.1 j (J.1.2 x (Pi.single j 1))‖ ≤ K * ‖J‖ := by
    have hleft : ‖p.1 j‖ ≤ K :=
      ((norm_le_pi_norm _ _).trans (le_max_left _ _)).trans hp
    have hright := (J.1.2 x).le_opNorm (Pi.single j (1 : ℝ))
    rw [Pi.norm_single, norm_one, mul_one] at hright
    have hright' : ‖J.1.2 x (Pi.single j 1)‖ ≤ ‖J‖ :=
      hright.trans ((J.1.2.norm_coe_le_norm x).trans (le_max_right _ _))
    exact ((p.1 j).le_opNorm _).trans (mul_le_mul hleft hright' (norm_nonneg _) hK)
  have hzero : ‖p.2 (J.1.1 x)‖ ≤ K * M :=
    (p.2.le_opNorm _).trans (mul_le_mul ((le_max_right _ _).trans hp) hv (norm_nonneg _) hK)
  have hcube : ‖inner ℝ (J.1.1 x) (J.1.1 x) • J.1.1 x‖ ≤ M ^ 3 := by
    rw [norm_smul, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ M ^ 2 * M :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hv _) hv (norm_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hdrift : ‖∑ j, p.1 j (J.1.2 x (Pi.single j 1))‖ ≤ (2 * K) * ‖J‖ := by
    calc
      _ ≤ ∑ j : Fin 2, ‖p.1 j (J.1.2 x (Pi.single j 1))‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 2, K * ‖J‖ := Finset.sum_le_sum fun j _ => hterm j
      _ = _ := by simp [mul_assoc]
  unfold higgsSlabForce
  calc
    _ ≤ ‖(∑ j, p.1 j (J.1.2 x (Pi.single j 1))) + p.2 (J.1.1 x)‖ +
        ‖inner ℝ (J.1.1 x) (J.1.1 x) • J.1.1 x‖ := norm_sub_le _ _
    _ ≤ ((2 * K) * ‖J‖ + K * M) + M ^ 3 :=
      add_le_add ((norm_add_le _ _).trans (add_le_add hdrift hzero)) hcube
    _ = _ := add_assoc _ _ _

private theorem exists_largeHiggs_uniform_firstJet_bound (S : YMHSetting n 𝔤 V)
    {d T M : ℝ} (hd : 0 < d) (hdT : d < T) (hT₁ : T ≤ 1) (hM : 0 ≤ M)
    {B C : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × D => B z.1 (torusProj z.2)) (Icc (d / 2) T ×ˢ univ))
    (hC : ContDiffOn ℝ ∞ (fun z : ℝ × D => C z.1 (torusProj z.2)) (Icc (d / 2) T ×ˢ univ)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {U t : ℝ}, U ≤ T → t ∈ Icc d U →
      ∀ {u : ℝ → Torus2 → V},
      IsClassicalSolOn (fun s v x =>
        deterministicHiggsOperator S (B s) (C s) v x - higgsCube (v x)) (Ioc 0 U) u →
      (∀ s ∈ Icc (d / 2) U, ∀ x, ‖u s x‖ ≤ M) →
      ∀ h : ContDiff ℝ 1 (u t ∘ torusProj), ‖torusFirstJet (u t) h‖ ≤ R := by
  let bg := higgsSlabCoefficients S B C
  have hbg := contDiffOn_higgsSlabCoefficients S ((half_lt_self hd).trans hdT) hB hC
  obtain ⟨K, hK, hbound⟩ := exists_bound_torusLift_slab hbg.continuousOn
  obtain ⟨H, hH, hGain⟩ := exists_norm_firstJet_terminal_le_of_value_restart (E := V)
  let L := 2 * K
  let N := K * M + M ^ 3
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hs : ∀ᶠ l in 𝓝[>] (0 : ℝ), H * l ^ (1 / 2 : ℝ) * L < 1 / 2 := by
    have hlim := ((Real.continuous_rpow_const
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).const_mul H).mul_const L |>.tendsto (0 : ℝ)
    rw [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero, zero_mul] at hlim
    exact (hlim.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds (by norm_num))
  have hLen : ∀ᶠ l in 𝓝[>] (0 : ℝ), l ∈ Ioc 0 (d / 2) := Ioc_mem_nhdsGT (half_pos hd)
  obtain ⟨l, hl, hsmall⟩ := (hLen.and hs).exists
  have hl₁ : l ≤ 1 := hl.2.trans ((half_le_self hd.le).trans (hdT.le.trans hT₁))
  have hw : 0 < l ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hl.1 _
  have hl₀ : 0 ≤ l := hl.1.le
  refine ⟨2 * H * (M + l * N) / l ^ (1 / 2 : ℝ), by positivity, ?_⟩
  intro U t hUT ht u hu hval h
  let a := t - l
  have ha : d / 2 ≤ a := by dsimp [a]; linarith [ht.1, hl.2]
  have hat : a + l = t := sub_add_cancel _ _
  have hmap {s : ℝ} (hs : s ∈ Icc 0 l) : a + s ∈ Icc (d / 2) U :=
    ⟨ha.trans (le_add_of_nonneg_right hs.1), (add_le_add le_rfl hs.2).trans (hat.le.trans ht.2)⟩
  let i (z : ℝ × D) := (a + z.1, z.2)
  have hi : ContDiff ℝ ∞ i := (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have hsub (z : ℝ × D) (hz : z ∈ Icc 0 l ×ˢ univ) : i z ∈ Ioc 0 U ×ˢ univ :=
    ⟨⟨(half_pos hd).trans_le (hmap hz.1).1, (hmap hz.1).2⟩, hz.2⟩
  let v (s : ℝ) := u (a + s)
  have hv : ContDiffOn ℝ ∞ (fun z : ℝ × D => v z.1 (torusProj z.2)) (Icc 0 l ×ˢ univ) :=
    hu.1.comp hi.contDiffOn hsub
  obtain ⟨J, hJ⟩ := exists_torusC1Path_of_contDiffOn hl.1 hv
  let W : C(Icc 0 l, C(Torus2, V)) := ⟨fun s => (J s).1.1,
    (continuous_fst.comp continuous_subtype_val).comp J.continuous⟩
  let φ (p : Icc 0 l × Torus2) :=
    higgsSlabForce (bg (a + p.1) p.2, (J p.1).1.1 p.2, (J p.1).1.2 p.2)
  have hshift : Continuous (fun p : Icc 0 l × Torus2 =>
      ((⟨a + (p.1 : ℝ), (hmap p.1.2).1, (hmap p.1.2).2.trans hUT⟩ : Icc (d / 2) T), p.2)) :=
    ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      continuous_snd
  have hφ : Continuous φ := contDiff_higgsSlabForce.continuous.comp
    (((continuous_torusLift_slab hbg.continuousOn).comp hshift).prodMk
      (continuous_higgsSlab_evalJet.comp
        ((J.continuous.comp continuous_fst).prodMk continuous_snd)))
  let F : C(Icc 0 l, C(Torus2, V)) := (⟨φ, hφ⟩ : C(Icc 0 l × Torus2, V)).curry
  have hF (s : Icc 0 l) : ‖F s‖ ≤ L * ‖J s‖ + N := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
    have hs := hmap s.2
    exact norm_higgsSlabForce_le hK _ _ x (hbound _ ⟨hs.1, hs.2.trans hUT⟩ x)
      (by rw [← hJ s]; exact hval _ hs x)
  have hD (s : Ioo 0 l) (x : Torus2) :
      HasDerivAt (fun q => v q x) (flatLap (v s) x + F ⟨s, Ioo_subset_Icc_self s.2⟩ x) s := by
    let p : Icc 0 l := ⟨s, Ioo_subset_Icc_self s.2⟩
    have hs := hmap p.2
    have hs' : a + (s : ℝ) ∈ interior (Ioc 0 U) := by
      rw [interior_Ioc]
      exact ⟨(half_pos hd).trans_le hs.1, (add_lt_add_of_le_of_lt le_rfl s.2.2).trans_le
        (hat.le.trans ht.2)⟩
    have hcoef : ContDiff ℝ 1 ((B (a + s) + C (a + s)) ∘ torusProj) :=
      ((contDiff_torusLift_slice hB ⟨hs.1, hs.2.trans hUT⟩).add
        (contDiff_torusLift_slice hC ⟨hs.1, hs.2.trans hUT⟩)).of_le (by simp)
    have hslice : ContDiff ℝ 2 ((J p).1.1 ∘ torusProj) := by
      rw [← hJ p]
      exact (contDiff_torusLift_slice hv p.2).of_le (by simp)
    have heq := higgsSlabForce_eq S B C (a + s) (J p) hcoef hslice x
    rw [← hJ p] at heq
    change HasDerivAt (fun q => u (a + q) x)
      (flatLap (v s) x + higgsSlabForce (bg (a + s) x, (J p).1.1 x, (J p).1.2 x)) s
    rw [← hJ p, ← heq]
    simpa only [one_smul, Function.comp_def] using
      (hu.2 (a + s) hs' x).scomp (s : ℝ) ((hasDerivAt_id (s : ℝ)).const_add a)
  let o : Icc 0 l := ⟨0, le_rfl, hl.1.le⟩
  let e : Icc 0 l := ⟨l, hl.1.le, le_rfl⟩
  have hleft : ‖(J o).1.1‖ ≤ M := (ContinuousMap.norm_le _ hM).mpr fun x => by
    rw [← hJ o]
    exact hval _ (hmap o.2) x
  have he : J e = torusFirstJet (u t) h := by
    apply torusC1_ext_value
    intro x
    rw [← hJ e]
    exact congrFun (congrArg u hat) x
  have hg := hGain hl.1 hl₁ hL hN hsmall.le J F hF fun s => by
    simpa only [W, ContinuousMap.coe_mk, sub_zero] using
      shortTime_flatDuhamel_of_classical hl.1 W F (fun p => (hJ p).symm)
        (hv.of_le (by simp)) hD s
  apply (le_div_iff₀ hw).mpr
  rw [mul_comm, ← he]
  exact hg.trans (mul_le_mul_of_nonneg_left (add_le_add hleft le_rfl) (by positivity))

/-- Finiteness persists when the added positive slab is smooth. -/
private theorem higgsSlab_continuityNorm_lt_top_of_prefix
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {U b α : ℝ} (hU : 0 < U) (hUb : U < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 b ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 b ×ˢ univ)) (hfin : deterministicContinuityNorm act B U α u < ⊤) :
    deterministicContinuityNorm act B b α u < ⊤ := by
  let jet (j : Fin 3) (t : ℝ) (x : Torus2) :=
    t ^ ((((j : ℕ) : ℝ) + α) / 2) * deterministicForceJetSize act (B t) (u t) x j
  let P (s : ℝ) := ⨆ (j : Fin 3) (t ∈ Ioc 0 s) (x : Torus2), ENNReal.ofReal (jet j t x)
  have hsub : Ioc 0 U ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 b ×ˢ univ :=
    prod_mono (Ioc_subset_Ioc_right hUb.le) Subset.rfl
  have hP : P U < ⊤ := ((deterministicContinuityNorm_compare_pointwise_jets (a := α) act
    hU (hB.mono hsub) (hu.mono hsub)).1).trans_lt hfin
  have hslab : Icc U b ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 b ×ˢ univ :=
    prod_mono (fun _ ht => ⟨hU.trans_le ht.1, ht.2⟩) Subset.rfl
  have hbounded (j : Fin 3) : ∃ R : ℝ, ∀ t ∈ Icc U b, ∀ x, jet j t x ≤ R := by
    have hc : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => jet j z.1 (torusProj z.2))
        (Icc U b ×ˢ univ) := by
      unfold jet deterministicForceJetSize
      refine (continuousOn_fst.rpow_const (s := Icc U b ×ˢ (univ : Set (Fin 2 → ℝ)))
        (fun z hz => Or.inl (hU.trans_le hz.1.1).ne')).mul ?_
      generalize covariantDerivativeWords (j : ℕ) = words
      induction words with
      | nil => exact continuousOn_const
      | cons w ws ih =>
        have hw := contDiffOn_covariantDerivativeWord act hUb (hB.mono hslab) (hu.mono hslab) w
        exact hw.continuousOn.norm.add ih
    obtain ⟨R, _, hR⟩ := exists_bound_torusLift_slab hc
    exact ⟨R, fun t ht x => (le_abs_self _).trans (hR t ht x)⟩
  have hPb : P b < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    unfold P
    refine iSup_ne_top fun j => ?_
    obtain ⟨R, hR⟩ := hbounded j
    refine (lt_of_le_of_lt ?_ (max_lt hP (ENNReal.ofReal_lt_top (r := R)))).ne
    refine iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_
    by_cases htU : t ≤ U
    · have hpoint : ENNReal.ofReal (jet j t x) ≤ P U :=
        le_iSup_of_le j (le_iSup_of_le t (le_iSup_of_le (show t ∈ Ioc 0 U from
          ⟨ht.1, htU⟩) (le_iSup (fun y => ENNReal.ofReal (jet j t y)) x)))
      exact hpoint.trans (le_max_left _ _)
    · exact (ENNReal.ofReal_le_ofReal (hR t ⟨(le_of_not_ge htU), ht.2⟩ x)).trans
        (le_max_right _ _)
  exact (deterministicContinuityNorm_compare_pointwise_jets (a := α) act
    (hU.trans hUb) hB hu).2.trans_lt (ENNReal.mul_lt_top (by norm_num) hPb)

/-- Agreement on the two slabs gives one classical equation through the overlap. -/
private theorem higgsSlab_classical_of_agreeing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a U b : ℝ}
    (haU : a < U)
    {L : ℝ → (Torus2 → E) → Torus2 → E} {u u₁ u₂ : ℝ → Torus2 → E}
    (h₁ : IsClassicalSolOn L (Ioc 0 U) u₁) (h₂ : IsClassicalSolOn L (Ioc a b) u₂)
    (hu₁ : EqOn u u₁ (Ioc 0 U)) (hu₂ : EqOn u u₂ (Ioc a b)) :
    IsClassicalSolOn L (Ioc 0 b) u := by
  constructor
  · apply contDiffOn_of_locally_contDiffOn
    intro z hz
    by_cases hzU : z.1 < U
    · refine ⟨Iio U ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨hzU, mem_univ _⟩, ?_⟩
      exact h₁.1.congr_mono
        (fun y hy => congrFun (hu₁ ⟨hy.1.1.1, hy.2.1.le⟩) (torusProj y.2))
        (fun y hy => ⟨⟨hy.1.1.1, hy.2.1.le⟩, hy.1.2⟩)
    · have haz : a < z.1 := haU.trans_le (le_of_not_gt hzU)
      refine ⟨Ioi a ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨haz, mem_univ _⟩, ?_⟩
      exact h₂.1.congr_mono (fun y hy => congrFun (hu₂ ⟨hy.2.1, hy.1.1.2⟩) (torusProj y.2))
        (fun y hy => ⟨⟨hy.2.1, hy.1.1.2⟩, hy.1.2⟩)
  · intro t ht x
    rw [interior_Ioc] at ht
    by_cases htU : t < U
    · have ht₁ : t ∈ Ioo 0 U := ⟨ht.1, htU⟩
      rw [hu₁ (Ioo_subset_Ioc_self ht₁)]
      refine (h₁.2 t (by simpa only [interior_Ioc] using ht₁) x).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht₁.1 ht₁.2] with s hs
      exact congrFun (hu₁ (Ioo_subset_Ioc_self hs)) x
    · have ht₂ : t ∈ Ioo a b := ⟨haU.trans_le (le_of_not_gt htU), ht.2⟩
      rw [hu₂ (Ioo_subset_Ioc_self ht₂)]
      refine (h₂.2 t (by simpa only [interior_Ioc] using ht₂) x).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht₂.1 ht₂.2] with s hs
      exact congrFun (hu₂ (Ioo_subset_Ioc_self hs)) x

/-- Internal (L6748–6749). Construct the large Higgs driven by the given correction. -/
theorem exists_largeHiggs_of_finite_connectionContinuityNorm (S : YMHSetting n 𝔤 V)
    {κ r T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
    {D₀ : TestDual V} {h₀ : Torus2 → V} {Lreg : ℝ → Torus2 → V}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hr : 4 ≤ r) (hκr : 1 / r < κ / 2)
    (hT : 0 < T) (hT₁ : T ≤ 1) (hB : IsDeterministicBackground S κ T B₀ B)
    (hC : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => C z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hM : deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤)
    (hL : IsCovHeatPropagation (higgsAct S) κ T B D₀ Lreg)
    (hreg : IsRegularLinearHiggs S r T B h₀ Lreg)
    (hLfin : deterministicContinuityNorm (higgsAct S) B T κ Lreg < ⊤) :
    ∃ h : ℝ → Torus2 → V, h 0 = h₀ ∧ IsLargeHiggs S r T B C h₀ h ∧
      deterministicContinuityNorm (higgsAct S) B T κ h < ⊤ := by
  classical
  have hr₀ : 0 < r := by linarith
  have hr₂ : 2 ≤ r := by
    have h := (div_lt_iff₀ hr₀).mp hκr
    have h' := mul_le_mul_of_nonneg_right (show κ / 2 ≤ 1 / 4 by linarith) hr₀.le
    linarith
  have hlinear : IsRegularLinearHiggs S r T B h₀ Lreg := ⟨hL.1, hreg.2⟩
  obtain ⟨U₀, hU₀, h, hzero, hsol, hfin⟩ :=
    exists_largeHiggs_shortTime_finite S hκ hκ' (by linarith) hT hT₁ hB hC hM hlinear hLfin
  let prefixes : Set ℝ := {U | U ∈ Ioc 0 T ∧
    ∃ u : ℝ → Torus2 → V, u 0 = h₀ ∧ IsLargeHiggs S r U B C h₀ u ∧
      deterministicContinuityNorm (higgsAct S) B U κ u < ⊤}
  have hmem₀ : U₀ ∈ prefixes := ⟨hU₀, h, hzero, hsol, hfin⟩
  suffices hterminal : T ∈ prefixes from hterminal.2
  by_contra hmissing
  let d := U₀ / 2
  have hd : 0 < d := half_pos hU₀.1
  have hdU₀ : d < U₀ := half_lt_self hU₀.1
  have hdT := hdU₀.trans_le hU₀.2
  have hBs := hB.1.2.1.1
  have hsub {s : ℝ} (hs : 0 < s) {b : ℝ} (hb : b ≤ T) :
      Icc s b ×ˢ (univ : Set D) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (fun _ h => ⟨hs.trans_le h.1, h.2.trans hb⟩) Subset.rfl
  obtain ⟨M, hM₀, hval⟩ :=
    exists_largeHiggs_awayZero_value_bound S hr₂ (half_pos hd) hT₁ hBs hC hreg.2.1
  obtain ⟨R, hR, hjet⟩ := exists_largeHiggs_uniform_firstJet_bound S hd hdT hT₁ hM₀
    (hBs.mono (hsub (half_pos hd) le_rfl)) (hC.mono (hsub (half_pos hd) le_rfl))
  obtain ⟨ε, hε, hrestart⟩ := exists_largeHiggs_restart_window S hd hdT hT₁
    (hBs.mono (hsub hd le_rfl)) (hC.mono (hsub hd le_rfl)) hR
  have hbounded : BddAbove prefixes := ⟨T, fun _ h => h.1.2⟩
  let Umax := sSup prefixes
  have hnear : max d (Umax - ε / 2) < Umax :=
    max_lt (hdU₀.trans_le (le_csSup hbounded hmem₀)) (by linarith)
  obtain ⟨U, hprefix, hnearU⟩ := exists_lt_of_lt_csSup ⟨U₀, hmem₀⟩ hnear
  have hUUmax := le_csSup hbounded hprefix
  have hUT : U < T := hprefix.1.2.lt_of_ne fun he => hmissing (he ▸ hprefix)
  obtain ⟨hU, u, hu₀, hu, huFin⟩ := hprefix
  obtain ⟨a, hneara, haU⟩ := exists_between hnearU
  have hda := (le_max_left _ _).trans_lt hneara
  have h0a := hd.trans hda
  have haε : Umax < a + ε := by
    have h := (le_max_right d (Umax - ε / 2)).trans_lt hneara
    linarith
  let b := min T (a + ε)
  have hbT : b ≤ T := min_le_left _ _
  have hUb : U < b := lt_min hUT (hUUmax.trans_lt haε)
  have haSlice : ContDiff ℝ 1 (u a ∘ torusProj) :=
    (contDiff_torusLift_slice hu.1.1 (show a ∈ Ioc 0 U from ⟨h0a, haU.le⟩)).of_le (by simp)
  obtain ⟨v, hv, hvCont, hva⟩ := hrestart a ⟨hda.le, haU.trans hUT⟩
    (torusFirstJet (u a) haSlice) (hjet hU.2 ⟨hda.le, haU.le⟩ hu.1 (hval U hU hu) haSlice)
  change IsClassicalSolOn _ (Ioc a b) v at hv
  have hAU (t : ℝ) (ht : t ∈ Ioo a U) : ContDiff ℝ 1 ((B t + C t) ∘ torusProj) := by
    have ht' : t ∈ Ioc 0 T := ⟨h0a.trans ht.1, ht.2.le.trans hU.2⟩
    exact ((contDiff_torusLift_slice hBs ht').add (contDiff_torusLift_slice hC ht')).of_le (by simp)
  have hsub₁ : Ioc a U ⊆ Ioc 0 U := Ioc_subset_Ioc_left h0a.le
  have hsub₂ : Ioc a U ⊆ Ioc a b := Ioc_subset_Ioc_right hUb.le
  have huCont : ContinuousOn (fun z : ℝ × D => u z.1 (torusProj z.2)) (Icc a U ×ˢ univ) :=
    hu.1.1.continuousOn.mono (prod_mono (fun _ ht => ⟨h0a.trans_le ht.1, ht.2⟩) Subset.rfl)
  have hagree := largeHiggs_eqOn_of_eq_left S haU hAU
    ⟨hu.1.1.mono (prod_mono hsub₁ Subset.rfl), fun t ht => hu.1.2 t (interior_mono hsub₁ ht)⟩
    ⟨hv.1.mono (prod_mono hsub₂ Subset.rfl), fun t ht => hv.2 t (interior_mono hsub₂ ht)⟩
    (huCont.sub (hvCont.mono (prod_mono (Icc_subset_Icc_right hUb.le) Subset.rfl))) hva.symm
  let w (t : ℝ) := if t ≤ a then u t else v t
  have hw₁ : EqOn w u (Ioc 0 U) := by
    intro t ht
    by_cases hta : t ≤ a
    · exact ite_eq_left hta
    · exact (ite_eq_right hta).trans (hagree ⟨(le_of_not_ge hta), ht.2⟩).symm
  have hw₂ : EqOn w v (Ioc a b) := fun t ht => ite_eq_right ht.1.not_ge
  have hw := higgsSlab_classical_of_agreeing haU hu.1 hv hw₁ hw₂
  have h0b := hU.1.trans hUb
  have hwTrace : HasLpInitialTrace r b w h₀ := by
    refine ⟨hu.2.1, ?_⟩
    rw [nhdsWithin_Ioc_eq_nhdsGT h0b, ← nhdsWithin_Ioc_eq_nhdsGT hU.1]
    refine hu.2.2.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin (s := Ioc 0 U)] with t ht
    rw [hw₁ ht]
  have hwFin := higgsSlab_continuityNorm_lt_top_of_prefix (higgsAct S) hU.1 hUb
    (hBs.mono (prod_mono (Ioc_subset_Ioc_right hbT) Subset.rfl)) hw.1 (α := κ)
    (by rwa [deterministicContinuityNorm_congr_of_eqOn _ _ _ hw₁])
  have hbmem : b ∈ prefixes :=
    ⟨⟨h0b, hbT⟩, w, (ite_eq_left h0a.le).trans hu₀, ⟨hw, hwTrace⟩, hwFin⟩
  have hbUmax := le_csSup hbounded hbmem
  have hTε : T ≤ a + ε := by
    by_contra hlt
    change min T (a + ε) ≤ Umax at hbUmax
    rw [min_eq_right (le_of_not_ge hlt)] at hbUmax
    exact haε.not_ge hbUmax
  exact hmissing (by simpa only [b, min_eq_left hTε] using hbmem)

end YangMillsGlobal.Proofs

end
