/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.IterationSystemBounds
public import YangMillsGlobal.Frozen.Section5.DeterministicDecrease
public import YangMillsGlobal.Frozen.SmoothData.CovEnergy

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import YangMillsGlobal.Deterministic.DecreaseEnergy
import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.Deterministic.IterationCurrentAbsorption
import YangMillsGlobal.Deterministic.IterationCurvatureExpansion
import YangMillsGlobal.Deterministic.IterationHiggsPairing
import YangMillsGlobal.Deterministic.LargeHiggsTraceEstimates
import YangMillsGlobal.Frozen.Section5.HiggsNormRetention
import YangMillsGlobal.Frozen.Section5.LargeHiggsDecrease
import YangMillsGlobal.Heat.CurvaturePotentialWordLeibniz
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundHeatLpBounds

/-! # One-step energy bounds on the §5.3 iteration path -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable abbrev torusMass : ℝ := (2 * Real.pi) ^ 2

private theorem one_le_torusMass : 1 ≤ torusMass := by
  unfold torusMass
  nlinarith [Real.pi_gt_three]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem pairing_four_le_of_exponent {f : Torus2 → V} {p : ℝ≥0∞}
    (hp : 4 ≤ p) (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 4 volume ≤ ENNReal.ofReal torusMass * eLpNorm f p volume := by
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hf).trans ?_
  rw [torus_volume_univ, mul_comm (ENNReal.ofReal torusMass),
    ENNReal.ofReal_rpow_of_pos (zero_lt_one.trans_le one_le_torusMass)]
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
    ((Real.rpow_le_rpow_of_exponent_le one_le_torusMass ?_).trans_eq (Real.rpow_one _)))
  norm_num
  linarith [inv_nonneg.mpr (ENNReal.toReal_nonneg (a := p))]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem pairing_continuous_memLp {f : Torus2 → V} (hf : Continuous f) (q : ℝ≥0∞) :
    MemLp f q volume :=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem pairing_mixed_le_iff (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {t e : ℝ} (ht : 0 < t)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u : ℝ → Torus2 → V}
    (hu : Continuous (fun z : Ioc (0 : ℝ) t × Torus2 => u z.1 z.2)) {M : ℝ≥0∞} :
    weightedDerivativeMixedNorm act B t ⊤ p (fun s => s ^ e) u 0 ≤ M ↔
      ∀ s ∈ Ioc 0 t, ENNReal.ofReal (s ^ e) * eLpNorm (u s) p volume ≤ M := by
  have hw : Continuous (fun z : Ioc (0 : ℝ) t × Torus2 => (z.1 : ℝ) ^ e) :=
    (continuous_subtype_val.comp continuous_fst).rpow_const fun z => Or.inl z.1.property.1.ne'
  simp only [weightedDerivativeMixedNorm, covariantDerivativeWords, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  refine (roughHeatLp_weightedWordMixedNorm_le_iff act B ht hp []
    (fun s => s ^ e) u (hw.smul hu)).trans ?_
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  change eLpNorm (s ^ e • u s) p volume ≤ M ↔ _
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg (Real.rpow_nonneg hs.1.le _)]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem pairing_unweight {t e M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    {f : Torus2 → V} {p : ℝ≥0∞}
    (hLe : ENNReal.ofReal (t ^ e) * eLpNorm f p volume ≤ ENNReal.ofReal M) :
    lpNorm f p volume ≤ M * t ^ (-e) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLe
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _),
    ENNReal.toReal_ofReal hM, toReal_eLpNorm] at h
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).mpr (by simpa [mul_comm] using h)

private theorem iteration_curvature_continuous (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ ∞ (A ∘ torusProj)) :
    Continuous (fun x => curvature S A x 0 1) :=
  continuous_of_continuous_comp_torusProj
    (contDiff_curvature S (m := 0) (hA.of_le (by simp)) 0 1).continuous

private theorem iteration_energy_real (S : YMHSetting n 𝔤 V) {r γ : ℝ} (hγ : 0 ≤ γ)
    {A : Torus2 → OneFormVal 𝔤} {f : Torus2 → V}
    (hA : Continuous (fun x => curvature S A x 0 1))
    (h₄ : MemLp f 4 volume) (hr : MemLp f (ENNReal.ofReal r) volume) :
    covEnergy S r γ 3 A f < ⊤ ∧
      (covEnergy S r γ 3 A f).toReal =
        (∫ x, ‖curvature S A x 0 1‖ ^ 2) + (eLpNorm f 4 volume).toReal ^ γ +
          (eLpNorm f (ENNReal.ofReal r) volume).toReal ^ (3 : ℝ) + 10 := by
  have h₄fin := ENNReal.rpow_ne_top_of_nonneg hγ h₄.eLpNorm_ne_top
  have hrfin := ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) hr.eLpNorm_ne_top
  have hI : 0 ≤ ∫ x, ‖curvature S A x 0 1‖ ^ 2 :=
    integral_nonneg (fun x => sq_nonneg ‖curvature S A x 0 1‖)
  rw [covEnergy, eLpNorm_twoFormNorm_curvature_sq S (hA.norm.pow 2)]
  have hcurvfin : ENNReal.ofReal (∫ x, ‖curvature S A x 0 1‖ ^ 2) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  have hsum := ENNReal.add_ne_top.mpr ⟨hcurvfin, h₄fin⟩
  have hsum' := ENNReal.add_ne_top.mpr ⟨hsum, hrfin⟩
  refine ⟨lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨hsum', by norm_num⟩), ?_⟩
  rw [ENNReal.toReal_add hsum' (by norm_num), ENNReal.toReal_add hsum hrfin,
    ENNReal.toReal_add ENNReal.ofReal_ne_top h₄fin, ENNReal.toReal_ofReal hI,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow]
  norm_num

private theorem iteration_integral_le_const {f : Torus2 → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ x, f x ≤ M) : (∫ x, f x) ≤ torusMass * M := by
  have h := integral_mono (integrable_torus_of_continuous hf)
    (integrable_const M) hM
  rwa [integral_const, measureReal_def, torus_volume_univ, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul] at h

private theorem iteration_rough_crude (S : YMHSetting n 𝔤 V)
    {γ₀ γ₁ a ϰ KB T t : ℝ} (hp : IterationParameterBounds γ₀ γ₁ a ϰ)
    (hKB : 0 ≤ KB) (hT : T ≤ 1) (ht : t ∈ Ioc 0 T)
    {C₀ : ℝ} {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤}
    (hBg : IterationBackgroundBounds S (kappaOf ϰ) C₀ a T KB Bs B U L)
    (hBs : ContDiff ℝ ∞ (Bs t ∘ torusProj)) (hL : ContDiff ℝ ∞ (L t ∘ torusProj)) :
    let β := ‖S.bracket.toContinuousBilinearMap‖
    let F := fun x => curvature S (Bs t) x 0 1
    let J := covariantCurl S (Bs t) (L t)
    let R := fun x => S.bracket (L t x 0) (L t x 1)
    (∫ x, ‖J x‖ ^ 2) + 2 * (∫ x, inner ℝ (F x) (J x)) + 2 * (∫ x, inner ℝ (F x) (R x)) ≤
      (torusMass * ((2 * KB) ^ 2 + 2 * (KB * (2 * KB)) + 2 * (KB * (β * KB ^ 2)))) *
        t ^ (-(7 / 4 : ℝ)) := by
  intro β F J R
  let κ := kappaOf ϰ
  let p (b : ℝ) := t ^ b
  let f := -1 - a / 10
  let u := -2 * a - κ / 2
  let v := -2 * a - (κ + 1) / 2
  have pn (b : ℝ) : 0 ≤ p b := Real.rpow_nonneg ht.1.le _
  have pm (b c : ℝ) : p b * p c = p (b + c) := (Real.rpow_add ht.1 _ _).symm
  have ph {b c : ℝ} (h : b ≤ c) : p c ≤ p b :=
    Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans hT) h
  have hβ : 0 ≤ β := norm_nonneg S.bracket.toContinuousBilinearMap
  have hpf : 0 ≤ KB * p f := mul_nonneg hKB (pn _)
  have hpu : 0 ≤ KB * p u := mul_nonneg hKB (pn _)
  have hf (x : Torus2) : ‖F x‖ ≤ KB * p f :=
    (le_add_of_nonneg_right (norm_nonneg (curvature S (B t) x 0 1))).trans
      (hBg.curvature_sup t ht x)
  have hu (x : Torus2) : ‖L t x‖ ≤ KB * p u := by
    have h := hBg.rough_jets t ht [] (by simp) x
    simp only [List.length_nil, Nat.cast_zero, add_zero, covariantDerivativeWord] at h
    exact (le_add_of_nonneg_left (norm_nonneg (U t x))).trans h
  have hv (j i : Fin 2) (x : Torus2) :
      ‖covD S.bracket (Bs t) j (fun y => L t y i) x‖ ≤ KB * p v := by
    rw [← show covariantDerivativeWord (oneFormAct S.bracket) (Bs t) (L t) [j] x i =
      covD S.bracket (Bs t) j (fun y => L t y i) x from
      covariantDerivativeWord_oneFormAct_apply S.bracket hBs hL [j] x i]
    have h := hBg.rough_jets t ht [j] (by simp) x
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.cast_one] at h
    exact (PiLp.norm_apply_le _ i).trans
      ((le_add_of_nonneg_left (norm_nonneg (_ : OneFormVal 𝔤))).trans h)
  have hj (x : Torus2) : ‖J x‖ ≤ (2 * KB) * p v := by
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ KB * p v + KB * p v := add_le_add (hv 0 1 x) (hv 1 0 x)
      _ = _ := by ring
  have hbr (x : Torus2) : ‖R x‖ ≤ (β * KB ^ 2) * p (u + u) := by
    refine (S.bracket.toContinuousBilinearMap.le_opNorm₂ _ _).trans ?_
    calc
      _ ≤ β * (KB * p u) * (KB * p u) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ 0).trans (hu x)) hβ)
          ((PiLp.norm_apply_le _ 1).trans (hu x)) (norm_nonneg _) (mul_nonneg hβ hpu)
      _ = _ := by rw [← pm]; ring
  have hcomponent (i : Fin 2) : ContDiff ℝ 1 ((fun x => L t x i) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp (hL.of_le (by simp))
  have hJ : Continuous J :=
    (continuous_covD_bracket S (hBs.of_le (by simp)) (hcomponent 1) 0).sub
      (continuous_covD_bracket S (hBs.of_le (by simp)) (hcomponent 0) 1)
  have hF : Continuous F := iteration_curvature_continuous S hBs
  have hLc (i : Fin 2) : Continuous (fun x => L t x i) :=
    continuous_of_continuous_comp_torusProj (hcomponent i).continuous
  have hR : Continuous R :=
    (S.bracket.toContinuousBilinearMap.continuous.comp (hLc 0)).clm_apply (hLc 1)
  have hsq : p (v + v) ≤ p (-(7 / 4)) := ph (by
    dsimp only [v, κ]
    linarith [hp.kappa_le_a, hp.crude_curl_square])
  have hfj : p (f + v) ≤ p (-(7 / 4)) := ph (by
    dsimp only [f, v, κ]
    linarith [hp.crude_curl_pairing, hp.a_pos])
  have hfr : p (f + (u + u)) ≤ p (-(7 / 4)) := ph (by
    dsimp only [f, u, κ]
    linarith [hp.crude_bracket_pairing, hp.a_pos])
  have h1 := iteration_integral_le_const (hJ.norm.pow 2) (fun x => calc
    ‖J x‖ ^ 2 ≤ ((2 * KB) * p v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hj x) _
    _ = (2 * KB) ^ 2 * p (v + v) := by rw [mul_pow, pow_two (p v), pm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (sq_nonneg _))
  have h2 := iteration_integral_le_const (hF.inner hJ) (fun x => calc
    inner ℝ (F x) (J x) ≤ ‖F x‖ * ‖J x‖ := real_inner_le_norm _ _
    _ ≤ (KB * p f) * ((2 * KB) * p v) :=
      mul_le_mul (hf x) (hj x) (norm_nonneg _) hpf
    _ = (KB * (2 * KB)) * p (f + v) := by rw [← pm f v]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfj (by positivity))
  have h3 := iteration_integral_le_const (hF.inner hR) (fun x => calc
    inner ℝ (F x) (R x) ≤ ‖F x‖ * ‖R x‖ := real_inner_le_norm _ _
    _ ≤ (KB * p f) * ((β * KB ^ 2) * p (u + u)) :=
      mul_le_mul (hf x) (hbr x) (norm_nonneg _) hpf
    _ = (KB * (β * KB ^ 2)) * p (f + (u + u)) := by rw [← pm f (u + u)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfr (by positivity))
  change (∫ x, ‖J x‖ ^ 2) ≤ _ at h1
  refine (add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left h2 zero_le_two))
    (mul_le_mul_of_nonneg_left h3 zero_le_two)).trans_eq ?_
  change _ = _ * p (-(7 / 4))
  ring

private theorem iteration_reference_pairing_crude (S : YMHSetting n 𝔤 V)
    {γ₀ γ₁ a ϰ T t : ℝ} (hp : IterationParameterBounds γ₀ γ₁ a ϰ)
    (ht : t ∈ Ioc 0 T) (hT : T ≤ 1)
    {Bs : ℝ → Torus2 → OneFormVal 𝔤} {Q₀ : TestDual V} {P Q : ℝ → Torus2 → V}
    {h₀ : Torus2 → V} (h₀r : MemLp h₀ (ENNReal.ofReal (rOf ϰ)) volume)
    (hP : Continuous (P t))
    (hQ : IsCovHeatPropagation (higgsAct S) (kappaOf ϰ) T Bs Q₀ Q)
    (hPfour : eLpNorm (P t) 4 volume ≤ eLpNorm h₀ 4 volume)
    (hBudget : ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * eLpNorm h₀ (ENNReal.ofReal (rOf ϰ)) volume ≤
      ENNReal.ofReal (T ^ ((γ₀ - 2) / 100)))
    (hQBudget : weightedDerivativeMixedNorm (higgsAct S) Bs T ⊤ 4
      (fun s => s ^ (kappaOf ϰ / 2)) Q 0 ≤ ENNReal.ofReal (T ^ (-a))) :
    (eLpNorm h₀ 4 volume).toReal ^ (γ₁ - 4) *
        |∫ x, ‖P t x‖ ^ 2 * inner ℝ (P t x) (Q t x)| ≤
      torusMass ^ (γ₁ - 1) * t ^ (-(7 / 4 : ℝ)) := by
  let κ := kappaOf ϰ
  let b := (γ₀ - 2) / 100 - 1 / 2
  let X := (eLpNorm h₀ 4 volume).toReal
  have hTpos := ht.1.trans_le ht.2
  have ht₁ := ht.2.trans hT
  have hmass : 0 ≤ torusMass := zero_le_one.trans one_le_torusMass
  have hX : 0 ≤ X := ENNReal.toReal_nonneg
  have hγ := hp.gammaOne_gt
  have hQcont := continuous_torusLift_slab (f := Q) hQ.1.1.continuousOn
  have hQpoint := (pairing_mixed_le_iff (higgsAct S) Bs hTpos
    (by norm_num : (1 : ℝ≥0∞) ≤ 4) hQcont).1 hQBudget t ht
  have hQ4 : lpNorm (Q t) 4 volume ≤ t ^ (-(κ / 2) - a) := by
    have h := pairing_unweight ht.1 (Real.rpow_nonneg hTpos.le _) hQpoint
    rw [sub_eq_add_neg, Real.rpow_add ht.1, mul_comm (t ^ (-(κ / 2)))]
    exact h.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos ht.1 ht.2 (neg_nonpos.mpr hp.a_pos.le))
      (Real.rpow_nonneg ht.1.le _))
  have hr4 : (4 : ℝ≥0∞) ≤ ENNReal.ofReal (rOf ϰ) := by
    simpa using ENNReal.ofReal_le_ofReal hp.r_ge_four
  have hEmbed := pairing_four_le_of_exponent hr4 h₀r.aestronglyMeasurable
  have h₀4 : MemLp h₀ 4 volume := h₀r.mono_exponent hr4
  have hXR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₀r.eLpNorm_ne_top)
    hEmbed
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hmass] at hXR
  have hb : b ≤ 0 := by
    have hgain' := hp.jet_second_term
    have hdiv := hp.inv_r_lt
    have ha := hp.a_pos
    rw [show 2 / rOf ϰ = 2 * (1 / rOf ϰ) from (mul_one_div _ _).symm] at hgain'
    dsimp only [b]
    linarith
  have hR := pairing_unweight hTpos (Real.rpow_nonneg hTpos.le _) hBudget
  rw [← Real.rpow_add hTpos] at hR
  have hXbound : X ≤ torusMass * t ^ b :=
    hXR.trans (mul_le_mul_of_nonneg_left
      (hR.trans (Real.rpow_le_rpow_of_nonpos ht.1 ht.2 hb)) hmass)
  have hP4 : lpNorm (P t) 4 volume ≤ X := ENNReal.toReal_mono h₀4.eLpNorm_ne_top hPfour
  have hQc : Continuous (Q t) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hQ.1.1 ht).continuous
  have hQmem := pairing_continuous_memLp hQc 4
  have hPair : |∫ x, ‖P t x‖ ^ 2 * inner ℝ (P t x) (Q t x)| ≤
      lpNorm (P t) 4 volume ^ 3 * lpNorm (Q t) 4 volume := by
    have h := abs_integral_higgsCubicPairing_sub_le_L4
      (pairing_continuous_memLp hP 4)
      (pairing_continuous_memLp (continuous_zero : Continuous (0 : Torus2 → V)) 4) hQmem hQmem
    dsimp only at h
    simpa only [Pi.zero_apply, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul,
      integral_zero, sub_zero, lpNorm_zero, add_zero, pow_succ, pow_one, mul_assoc] using h
  have hγexp : 0 ≤ γ₁ - 1 := by linarith
  calc
    _ ≤ X ^ (γ₁ - 4) * (X ^ 3 * t ^ (-(κ / 2) - a)) := by
      refine mul_le_mul_of_nonneg_left (hPair.trans ?_) (Real.rpow_nonneg hX _)
      exact mul_le_mul (pow_le_pow_left₀ lpNorm_nonneg hP4 _) hQ4 lpNorm_nonneg (pow_nonneg hX _)
    _ = X ^ (γ₁ - 1) * t ^ (-(κ / 2) - a) := by
      have he : γ₁ - 4 + (↑(3 : ℕ) : ℝ) = γ₁ - 1 := by push_cast; ring
      have he' : γ₁ - 4 + (↑(3 : ℕ) : ℝ) ≠ 0 := by rw [he]; linarith
      rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add' hX he', he]
    _ ≤ (torusMass * t ^ b) ^ (γ₁ - 1) * t ^ (-(κ / 2) - a) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hX hXbound hγexp) (Real.rpow_nonneg ht.1.le _)
    _ = torusMass ^ (γ₁ - 1) * t ^ (b * (γ₁ - 1) + (-(κ / 2) - a)) := by
      rw [Real.mul_rpow hmass (Real.rpow_nonneg ht.1.le _), ← Real.rpow_mul ht.1.le, mul_assoc,
        ← Real.rpow_add ht.1]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge ht.1 ht₁ ?_) (Real.rpow_nonneg hmass _)
      have he : b * (γ₁ - 1) = -((1 / 2 - (γ₀ - 2) / 100) * (γ₁ - 1)) := by
        dsimp [b]
        ring
      rw [he]
      dsimp only [κ]
      linarith [hp.crude_higgs_pairing, hp.a_pos]

/-- Internal (#103, TeX L7251–7287). The energy estimate, both crude bounds, and the
reference decrease comparison on the given deterministic path. -/
theorem iterationEnergyBounds_of_path_internal (S : YMHSetting n 𝔤 V) :
    ∃ c : ℝ → ℝ → ℝ, (∀ γ p, 0 < γ → 2 ≤ p → 0 < c γ p) ∧
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] (2 : ℝ), ∀ᶠ γ₁ : ℝ in 𝓝[>] (4 : ℝ),
    ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∀ {Krough K₂ : ℝ}, 0 < Krough → 0 < K₂ →
      ∃ T₀ ∈ Ioc (0 : ℝ) 1, ∃ K > (0 : ℝ),
        ∀ {T : ℝ}, T ∈ Ioc 0 T₀ →
        ∀ {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤} {u₀ : TestDual (OneFormVal 𝔤)}
          {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G},
        IsSmoothYMFlowFrom S (Bs 0) Bs → u₀ ∈ negHolderSpace (-κ) →
        gronwallPertLoss S C₀ T Bs 100 ≤ ENNReal.ofReal (T ^ (-a)) →
        covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal (T ^ (-2 * a)) →
        (RoughAdmissibleWitness S κ C₀ T (T ^ (-2 * a)) Krough Bs u₀ B U L g g₀ ∧
          RoughSameGaugeHeatBounds S κ C₀ T (T ^ (-2 * a)) Krough Bs B g g₀) →
        ∀ {H₀ Hrough₀ P₀ Q₀ : TestDual V} {h₀ : Torus2 → V} {P Q : ℝ → Torus2 → V},
        IsHiggsDataSplit r H₀ h₀ Hrough₀ →
        IsGaugeActionHiggs S κ g₀ Q₀ Hrough₀ →
        IsGaugeActionHiggs S κ g₀ P₀ (H₀ - Hrough₀) →
        IsCovHeatPropagation (higgsAct S) κ T Bs Q₀ Q →
        IsCovHeatPropagation (higgsAct S) κ T Bs P₀ P →
        ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * eLpNorm h₀ (ENNReal.ofReal r) volume ≤
          ENNReal.ofReal (T ^ ((γ₀ - 2) / 100)) →
        weightedDerivativeMixedNorm (higgsAct S) Bs T ⊤ 4 (fun s => s ^ (κ / 2)) Q 0 ≤
          ENNReal.ofReal (T ^ (-a)) →
        covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀ ≤ ENNReal.ofReal (T ^ (-2 * a)) →
        ∀ {C : ℝ → Torus2 → OneFormVal 𝔤} {H h Rlin Plin : ℝ → Torus2 → V},
        (IsDeterministicSystemSol S T B C H H₀ ∧ IsLargeHiggs S r T B C h₀ h ∧ h 0 = h₀ ∧
          deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
          deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ ∧
          IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ Rlin ∧
          IsCovHeatPropagation (higgsAct S) κ T B (H₀ - Hrough₀) Plin ∧
          IsRegularLinearHiggs S r T B h₀ Plin ∧
          weightedDerivativeMixedNorm (higgsAct S) B T ⊤ ⊤
            (fun s => s ^ (κ / 2 + 2 * a)) Rlin 0 ≤ 1 ∧
          weightedDerivativeMixedNorm (higgsAct S) B T ⊤ ⊤
            (fun s => s ^ (-(γ₁ - 4))) (H - Rlin - h) 0 ≤ ENNReal.ofReal K₂ ∧
          ∀ t ∈ Ioc 0 T,
            let N := fun (p : ℝ≥0∞) (b : ℝ) (u : ℝ → Torus2 → V) =>
              weightedDerivativeMixedNorm (oneFormAct S.bracket) B t p 2 (fun s => s ^ b)
                (fun s => deterministicHiggsCurrent S ((B + C) s) (u s)) 0
            deterministicSmallness S C₀ κ r t B h₀ Hrough₀ ≤
              ENNReal.ofReal (K₂ * t ^ (γ₁ - 4)) ∧
            connectionEnergyNorm S t B C ≤
              ENNReal.ofReal (K₂ * t ^ (-(11 / 10 : ℝ) * a)) * higgsCurrentForceNorm S t B C H ∧
            (∀ w : List (Fin 2), w.length ≤ 2 → ∀ x : Torus2,
              ‖covariantDerivativeWord (oneFormAct S.bracket) (B t) (C t) w x‖ ≤
                K₂ * t ^ (-(1 / 2 : ℝ) + (γ₀ - 2) / 50 - 2 * a - 2 / r - (w.length : ℝ) / 2)) ∧
            higgsRemainderNorm S t B (H - Rlin - h) ≤ ENNReal.ofReal (K₂ * t ^ (γ₁ - 4)) ∧
            (∀ (p : ℝ≥0∞) (b : ℝ), (p = 1 ∧ b = 0) ∨ (p = 2 ∧ b = 1 / 2) →
              N p b H ≤ N p b h + ENNReal.ofReal (K₂ * t ^ ((γ₁ - 4) / 2))) ∧
            weightedDerivativeMixedNorm (higgsAct S) B t ⊤ 4 (fun _ => 1) (h - Plin) 0 ≤
              ENNReal.ofReal (K₂ * t ^ (γ₁ - 4)) * eLpNorm h₀ 4 volume) →
        ∀ t ∈ Ioc 0 T,
        let E₀ := (covEnergy S r γ₁ 3 (Bs 0) h₀).toReal
        let E := (covEnergy S r γ₁ 3 ((B + C) t) (H t)).toReal
        let D := deterministicDecrease S r γ₁ (c γ₁ 4) (c 3 r) t Bs (B + C) h₀ h
        let F := fun x => curvature S (Bs t) x 0 1
        let J := covariantCurl S (Bs t) (L t)
        let R := fun x => S.bracket (L t x 0) (L t x 1)
        let X := (eLpNorm h₀ 4 volume).toReal
        covEnergy S r γ₁ 3 (Bs 0) h₀ < ⊤ ∧ covEnergy S r γ₁ 3 ((B + C) t) (H t) < ⊤ ∧
        E ≤ E₀ - (1 / 2 : ℝ) * D + K * t ^ (-1 + κ) +
          (∫ x, ‖J x‖ ^ 2) + 2 * (∫ x, inner ℝ (F x) (J x)) +
          2 * (∫ x, inner ℝ (F x) (R x)) +
          K * X ^ (γ₁ - 4) * |∫ x, ‖P t x‖ ^ 2 * inner ℝ (P t x) (Q t x)| ∧
        E ≤ E₀ + K * t ^ (-(7 / 4 : ℝ)) ∧
        E ≤ E₀ - (1 / 2 : ℝ) * D + K * t ^ (-(7 / 4 : ℝ)) ∧
        0 ≤ D ∧ D ≤ E₀ - (covEnergy S r γ₁ 3 (Bs t) (h t)).toReal := by
  obtain ⟨c, hc, hDrop⟩ := YangMillsGlobal.largeHiggs_drops_and_deterministicDecrease_le S
  refine ⟨c, hc, ?_⟩
  filter_upwards [hDrop, YangMillsGlobal.deterministicHiggs_retains_norm_drop S,
    iteration_higgsPairing_transfer_internal S, eventually_ge_atTop (0 : ℝ)]
    with C₀ hDrop hRetain hPairing hC₀
  filter_upwards [eventually_iterationParameterBounds_internal] with γ₀ hParameters
  filter_upwards [hParameters, hRetain] with γ₁ hParameters hRetain
  filter_upwards [hParameters, hRetain] with a hParameters hRetain
  filter_upwards [hParameters, hDrop, hRetain, hPairing] with ϰ hp hDrop hRetain hPairing
  intro κ r Krough K₂ hKrough hK₂
  have hγ := hp.gammaOne_gt
  have hr := hp.r_ge_four
  have hκ := hp.kappa_pos
  obtain ⟨KB, hKB, hBackground⟩ :=
    exists_iterationBackgroundBounds_of_admissible_witness_internal S hC₀ hp hKrough
  obtain ⟨C₁, hC₁, hCurvature⟩ := iteration_curvature_expansion_internal S hC₀ hp hKB hKrough hK₂
  obtain ⟨d₃, hd₃, hDrop⟩ := hDrop
  obtain ⟨d₇, hd₇, hRetain⟩ := hRetain
  obtain ⟨C₂, hC₂, hRetain⟩ := hRetain K₂ hK₂.le
  obtain ⟨ε, hε, hAssemble⟩ := iteration_energy_assembly_core hC₁.le hC₂.le
  have hGain := hp.current_gamma_gain
  obtain ⟨C₄, hC₄, hCurrent⟩ := exists_iterationCurrentAbsorption_of_prefixBounds_internal
    S hγ hp.a_pos.le hκ.le (by linarith) hp.current_small_case
    (by linarith [hp.current_error_gain]) hε hK₂.le
  obtain ⟨T₅, hT₅, hPairing⟩ := hPairing hp hKrough hK₂
  obtain ⟨C₅, hC₅, hPairing⟩ := hPairing ε hε
  obtain ⟨M, hM, hAssemble⟩ := hAssemble C₂ C₄ C₅ hC₂.le hC₄.le hC₅.le
  obtain ⟨Tsmall, hTsmall, hSmall⟩ := exists_iteration_cutoff_internal
    (fun _ : Fin 1 => γ₁ - 4) (fun _ => K₂) (fun _ => min d₃ d₇)
    (fun _ => sub_pos.mpr hγ) (fun _ => hK₂.le) (fun _ => lt_min hd₃.1 hd₇.1)
  let T₀ := min T₅ Tsmall
  let β := ‖S.bracket.toContinuousBilinearMap‖
  let Kcurv := torusMass * ((2 * KB) ^ 2 + 2 * (KB * (2 * KB)) + 2 * (KB * (β * KB ^ 2)))
  let Khiggs := torusMass ^ (γ₁ - 1)
  let K := 1 + M + Kcurv + M * Khiggs
  have hmass : 0 ≤ torusMass := zero_le_one.trans one_le_torusMass
  have hβ : 0 ≤ β := norm_nonneg S.bracket.toContinuousBilinearMap
  have hKcurv : 0 ≤ Kcurv := by dsimp only [Kcurv]; positivity
  have hKhiggs : 0 ≤ Khiggs := Real.rpow_nonneg hmass _
  have hMK : M ≤ K := by dsimp only [K]; nlinarith [mul_nonneg hM hKhiggs]
  have hK : 0 < K := by dsimp only [K]; positivity
  have hTcap : T₀ ≤ 1 / 128 := (min_le_left _ _).trans hT₅.2
  refine ⟨T₀, ⟨lt_min hT₅.1 hTsmall.1, hTcap.trans (by norm_num)⟩, K, hK, ?_⟩
  intro T hT Bs B U L u₀ g g₀ hSmooth hu₀ hLoss hDatum hWitness
    H₀ Hrough₀ P₀ Q₀ h₀ P Q hSplit hActQ hActP hQ hP hBudget hQBudget hRough C H h Rlin Plin hPath
  obtain ⟨hSol, hh, hzero, hCfin, hHfin, hRlin, hPlin, hPlinReg, hRbound, hRemainder, hPre⟩ :=
    hPath
  have hT128 : T ∈ Ioc (0 : ℝ) (1 / 128) := ⟨hT.1, hT.2.trans hTcap⟩
  have hT₁ : T ≤ 1 := hT128.2.trans (by norm_num)
  have hBg := hBackground hT128 hSmooth hu₀ hLoss hDatum hWitness
  obtain ⟨B₀, hB₀⟩ := hBg.background
  have hSmallness : deterministicSmallness S C₀ κ r T B h₀ Hrough₀ ≤
      ENNReal.ofReal (min d₃ d₇) :=
    (hPre T ⟨hT.1, le_rfl⟩).1.trans
      (ENNReal.ofReal_le_ofReal (hSmall T ⟨hT.1, hT.2.trans (min_le_right _ _)⟩ 0))
  obtain ⟨_, ⟨hIntegrable, hDiss⟩, hDecrease⟩ :=
    hDrop hT.1 hT₁ hB₀ hSol hSplit hh hzero
      (hSmallness.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  have hNorm := hRetain hT.1 hT₁ hB₀ hSol hSplit hh hRlin
    (hSmallness.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) hRbound hRemainder
  have hCurv := hCurvature hT128 hSmooth hu₀ hLoss hDatum hWitness hBg hSol hCfin hHfin
    (fun t ht => (hPre t ht).2.1) (fun t ht => (hPre t ht).2.2.1)
  have hPair := hPairing ⟨hT.1, hT.2.trans (min_le_left _ _)⟩ hSmooth hu₀ hLoss hDatum
    hWitness hBg hSplit hActQ hActP hQ hP hBudget hQBudget hRough hSol hh hzero hRlin hPlin
    hPlinReg hRbound (fun t ht => (hPre t ht).1) (fun t ht => (hPre t ht).2.2.2.2.2)
  have hPfour := eLpNorm_four_referencePropagation_le_internal S hκ hp.kappa_lt_half hr hp.inv_r_lt
    ⟨hT.1, hT₁⟩ hSmooth hActP hP hPlin hPlinReg
  have hBs : IsYMFlowOn S (Icc 0 T) Bs := hSmooth.1.mono fun _ hs => hs.1
  have hB := hB₀.1.2.1.1
  have hC := hSol.2.1.1
  have hA : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => (B + C) z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := hB.add hC
  have hr4 : (4 : ℝ≥0∞) ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  have hh₀r := hSplit.1
  have hh₀4 := hh₀r.mono_exponent hr4
  obtain ⟨_, _, hBound⟩ := exists_largeHiggs_bounds_of_lp_trace S
    ((by norm_num : (2 : ℝ) ≤ 4).trans hr)
  have hFields : ∀ A ∈ ({B, C} : Set (ℝ → Torus2 → OneFormVal 𝔤)),
      ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => A z.1 (torusProj z.2))
        (Ioc 0 T ×ˢ univ) := by
    intro A hmem
    rcases mem_insert_iff.mp hmem with rfl | hmem
    · exact hB
    · obtain rfl := mem_singleton_iff.mp hmem
      exact hC
  have hContract := (hBound hT.1 hT₁ hFields hh).1
  intro t ht E₀ E D F J R X
  have htClosed := Ioc_subset_Icc_self ht
  have ht₁ := ht.2.trans hT₁
  have htPow (b : ℝ) : 0 ≤ t ^ b := Real.rpow_nonneg ht.1.le b
  have hSub : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hA' := contDiff_torusLift_slice hA ht
  have hH' := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hSol.2.2.1.1 ht).continuous
  have hBs₀ := contDiff_torusLift_slice hBs.1 (left_mem_Icc.mpr hT.1.le)
  have hBs' := contDiff_torusLift_slice hBs.1 htClosed
  obtain ⟨hE₀fin, hE₀⟩ := iteration_energy_real S (by linarith : 0 ≤ γ₁)
    (iteration_curvature_continuous S hBs₀) hh₀4 hh₀r
  obtain ⟨hEfin, hE⟩ := iteration_energy_real S (by linarith : 0 ≤ γ₁)
    (iteration_curvature_continuous S hA') (pairing_continuous_memLp hH' 4)
    (pairing_continuous_memLp hH' (ENNReal.ofReal r))
  have hhr := hContract (ENNReal.ofReal r)
    (by simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ r by linarith)) hh₀r t ht
  have hh4 := hContract 4 (by norm_num) hh₀4 t ht
  let G := higgsFourDissipation S t (B + C) h
  let Xt := (eLpNorm (h t) 4 volume).toReal
  let R₀ := (eLpNorm h₀ (ENNReal.ofReal r) volume).toReal
  let Rt := (eLpNorm (h t) (ENNReal.ofReal r) volume).toReal
  let Δ₄ := X ^ γ₁ - Xt ^ γ₁
  let Δr := R₀ ^ (3 : ℝ) - Rt ^ (3 : ℝ)
  have hΔ₄ : 0 ≤ Δ₄ := sub_nonneg.mpr (Real.rpow_le_rpow ENNReal.toReal_nonneg
    (ENNReal.toReal_mono hh₀4.eLpNorm_ne_top hh4) (by linarith))
  have hΔr : 0 ≤ Δr := sub_nonneg.mpr (Real.rpow_le_rpow ENNReal.toReal_nonneg
    (ENNReal.toReal_mono hh₀r.eLpNorm_ne_top hhr) (by norm_num))
  have hDissγ : γ₁ * Xt ^ (γ₁ - 4) * G ≤ Δ₄ := by
    simpa [G, Xt, Δ₄, X, hzero] using hDiss γ₁ hγ.le t htClosed
  have hDiss4 : 4 * G ≤ X ^ (4 : ℝ) := by
    have h := hDiss 4 le_rfl t htClosed
    simp only [hzero, ENNReal.ofReal_ofNat, sub_self, Real.rpow_zero, mul_one] at h
    exact h.trans (sub_le_self _ (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  have hForce := (hCurrent ⟨ht.1, ht₁⟩ ((hA.mono (prod_mono_left hSub)).of_le (by simp))
    ((hh.1.1.mono (prod_mono_left hSub)).of_le (by simp)) hh₀4.eLpNorm_lt_top hh4
    (hIntegrable.mono_set hSub) hDissγ hDiss4 (hPre t ht).2.2.2.2.1).2.2
  simp only [Real.rpow_zero] at hForce
  let d := ∫ s in Ioc 0 t, ∫ x, ‖covDivCurvature S (Bs s) x‖ ^ 2
  have hd : 0 ≤ d := setIntegral_nonneg measurableSet_Ioc fun _ _ =>
    integral_nonneg fun _ => sq_nonneg _
  have hIdentity := IsYMFlowOn.curvature_energy_identity S ht.1.le
    (hBs.mono (Icc_subset_Icc_right ht.2))
  rw [intervalIntegral.integral_of_le ht.1.le] at hIdentity
  have hDcompare := hDecrease γ₁ hγ.le hSmooth t htClosed
  have hht := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hh.1.1 ht).continuous
  obtain ⟨_, hEh⟩ := iteration_energy_real S (by linarith : 0 ≤ γ₁)
    (iteration_curvature_continuous S hBs') (pairing_continuous_memLp hht 4)
    (pairing_continuous_memLp hht (ENNReal.ofReal r))
  have hDle : D ≤ 2 * d + Δr + Δ₄ := by
    have h := hDcompare.2
    rw [hE₀, hEh] at h
    dsimp only [Δr, Δ₄, R₀, Rt, X, Xt, d]
    linarith only [h, hIdentity]
  let p := t ^ (-1 + κ)
  let Pair := X ^ (γ₁ - 4) * |∫ x, ‖h t x‖ ^ 2 * inner ℝ (h t x) (Rlin t x)|
  let Pair₀ := X ^ (γ₁ - 4) * |∫ x, ‖P t x‖ ^ 2 * inner ℝ (P t x) (Q t x)|
  let Corr := (∫ x, ‖J x‖ ^ 2) + 2 * (∫ x, inner ℝ (F x) (J x)) +
    2 * (∫ x, inner ℝ (F x) (R x))
  have hPair₀ : 0 ≤ Pair₀ := mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (abs_nonneg _)
  have hCurv' := hCurv t ht
  dsimp only at hCurv'
  rw [intervalIntegral.integral_of_le ht.1.le, mul_assoc] at hCurv'
  obtain ⟨hY, hZ⟩ := hNorm t ht
  have hY' : (eLpNorm (H t) 4 volume).toReal ^ γ₁ ≤
      X ^ γ₁ - (3 / 4 : ℝ) * Δ₄ + C₂ * p + C₂ * Pair := by
    simpa only [Δ₄, X, Xt, p, Pair, mul_assoc] using hY
  -- Apply the scalar assembly to the full Higgs drops, then use S3 for the printed decrease.
  have hFinal := hAssemble p (∫ x, ‖curvature S (Bs 0) x 0 1‖ ^ 2)
    (∫ x, ‖F x‖ ^ 2) (∫ x, ‖curvature S ((B + C) t) x 0 1‖ ^ 2) (2 * d) d _ Corr
    (X ^ γ₁) (Xt ^ γ₁) _ Pair Pair₀ (R₀ ^ (3 : ℝ)) (Rt ^ (3 : ℝ)) _ Δ₄ Δr
    (htPow _) hPair₀ (by linarith only [hIdentity]) (by positivity) (by linarith)
    hCurv' hForce hY' (hPair t ht) hZ hΔ₄ le_rfl hΔr le_rfl
  have hEnergy : E ≤ E₀ - (1 / 2 : ℝ) * D + M * p + Corr + M * Pair₀ := by
    change (covEnergy S r γ₁ 3 ((B + C) t) (H t)).toReal ≤
      (covEnergy S r γ₁ 3 (Bs 0) h₀).toReal - _ + _ + _ + _
    rw [hE, hE₀]
    linarith only [hFinal, hDle]
  have hDetailed : E ≤ E₀ - (1 / 2 : ℝ) * D + K * p + Corr + K * Pair₀ := by
    have hpK := mul_le_mul_of_nonneg_right hMK (htPow (-1 + κ))
    have hPK := mul_le_mul_of_nonneg_right hMK hPair₀
    linarith only [hEnergy, hpK, hPK]
  obtain ⟨_, _, _, _, _, _, _, _, hL, _, _, _⟩ := hWitness.1
  have hCorr := iteration_rough_crude S hp hKB.le hT₁ ht hBg hBs'
    (contDiff_torusLift_slice hL.1.1 ht)
  have hPcont := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hP.1.1 ht).continuous
  have hPairCrude := iteration_reference_pairing_crude S hp ht hT₁ hh₀r hPcont hQ
    (hPfour t ht) hBudget hQBudget
  let q := t ^ (-(7 / 4 : ℝ))
  have hpq : p ≤ q := Real.rpow_le_rpow_of_exponent_ge ht.1 ht₁ (by linarith)
  have hCrude : E ≤ E₀ - (1 / 2 : ℝ) * D + K * q := by
    have hMp := mul_le_mul_of_nonneg_left hpq hM
    have hMPair := mul_le_mul_of_nonneg_left hPairCrude hM
    have hCorr' : Corr ≤ Kcurv * q := hCorr
    have hKq : M * q + Kcurv * q + M * (Khiggs * q) ≤ K * q := by
      dsimp only [K]
      nlinarith only [htPow (-(7 / 4 : ℝ))]
    linarith only [hEnergy, hMp, hMPair, hCorr', hKq]
  refine ⟨hE₀fin, hEfin, ?_, ?_, hCrude, hDcompare.1, hDcompare.2⟩
  · dsimp only [Corr, Pair₀, p] at hDetailed
    linarith only [hDetailed]
  · linarith only [hCrude, hDcompare.1]

end YangMillsGlobal.Proofs

end
