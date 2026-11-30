/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.SolNorm
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Section5.DeterministicConnectionForce
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import YangMillsGlobal.Deterministic.ConnectionCorrectionJets
import YangMillsGlobal.Deterministic.SystemNormTransfer
import YangMillsGlobal.Frozen.Section7.SolDifferentRegularitiesWeights
import YangMillsGlobal.Frozen.Section7.WeightedCovariantSchauderOne
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.SolutionNorms

/-! # Deterministic connection blocks

Bound the dyadic Duhamel blocks of the deterministic connection correction by the weighted
continuity norms of the connection correction and Higgs field in `Yang-Mills_Global.tex`
(L9435–9506, L7903–7914).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ 𝔤] in
private theorem connection_solBlockNorm_le_nlBlockNorm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (Q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ) (T ν N : ℝ)
    (F : ℝ → Torus2 → E) :
    solBlockNorm act B T 2 ν N (dyadicDuhamel Q χ N F) ≤ nlBlockNorm act B Q χ T 0 ν N F := by
  by_cases h : nlBlockNorm act B Q χ T 0 ν N F = ⊤
  · rw [h]
    exact le_top
  · rw [nlBlockNorm_eq_of_integrableOn Q χ 0 ν N (integrableOn_of_nlBlockNorm_ne_top h),
      zero_add]

private theorem connection_eLpNorm_top_le {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : ℝ × Torus2 → E} {M : ℝ≥0∞}
    (hf : ContinuousOn f (Ioc 0 T ×ˢ univ))
    (h : ∀ t ∈ Ioc 0 T, ∀ x : Torus2, ‖f (t, x)‖ₑ ≤ M) :
    eLpNorm f ⊤ ((volume.restrict (Ioc 0 T)).prod volume) ≤ M := by
  rw [← Measure.restrict_univ (μ := (volume : Measure Torus2)), Measure.prod_restrict]
  rw [eLpNorm_exponent_top (hf.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ))]
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with z hz
  exact h z.1 hz.1 z.2

private theorem connection_contDiffOn_force (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hC : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => C z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => H z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      deterministicConnectionForce S (B z.1) (C z.1) (H z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := by
  apply contDiffOn_of_locally_contDiffOn
  intro z hz
  let a := z.1 / 2
  have ha : a < z.1 := half_lt_self hz.1.1
  have hsub : Icc a T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (fun _ ht => ⟨(half_pos hz.1.1).trans_le ht.1, ht.2⟩) Subset.rfl
  refine ⟨Ioi a ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨ha, mem_univ _⟩, ?_⟩
  refine ContDiffOn.mono (s := Icc a T ×ˢ univ) ?_
    (fun _ ht => ⟨⟨ht.2.1.le, ht.1.1.2⟩, ht.1.2⟩)
  have hCj (j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => C p.1 (torusProj p.2) j) (Icc a T ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn (hC.mono hsub)
  have hD (j i : Fin 2) := contDiffOn_covD_torusLift S.bracket (ha.trans_le hz.1.2)
    (m := (⊤ : ℕ∞)) (u := fun t x => C t x i) (hB.mono hsub) (by simpa using hCj i) j
  have hbr {f g : ℝ × (Fin 2 → ℝ) → 𝔤}
      (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Icc a T ×ˢ univ))
      (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Icc a T ×ˢ univ)) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => S.bracket (f p) (g p)) (Icc a T ×ˢ univ) :=
    (S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn hf).clm_apply hg
  have hSelf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      backgroundDeturckForce S (B p.1) (C p.1) (torusProj p.2)) (Icc a T ×ˢ univ) := by
    apply contDiffOn_piLp'
    intro i
    exact ContDiffOn.sum (s := Finset.univ) fun j _ =>
      (((hbr (hCj j) (hD j i)).const_smul (2 : ℝ)).sub (hbr (hCj j) (hD i j))).add
        (hbr (hCj j) (hbr (hCj j) (hCj i)))
  have hCurrent : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      deterministicHiggsCurrent S (B p.1 + C p.1) (H p.1) (torusProj p.2))
      (Icc a T ×ˢ univ) := by
    apply contDiffOn_piLp'
    intro i
    have hDH := contDiffOn_covD_torusLift (higgsAct S) (ha.trans_le hz.1.2)
      (m := (⊤ : ℕ∞)) (B := B + C) ((hB.mono hsub).add (hC.mono hsub))
      (u := H) (by simpa using hH.mono hsub) i
    let bilinear := ((TensorProduct.mk ℝ V V).compr₂ (bil S)).toContinuousBilinearMap
    exact (bilinear.contDiff.comp_contDiffOn (hH.mono hsub)).clm_apply hDH
  exact hSelf.add hCurrent

omit [FiniteDimensional ℝ 𝔤] in
private theorem connection_forceJetSize_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : Torus2 → OneFormVal 𝔤) (u : Torus2 → E) (x : Torus2) :
    deterministicForceJetSize act B u x 0 = ‖u x‖ := by
  simp [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord]

omit [FiniteDimensional ℝ 𝔤] in
private theorem connection_forceJetSize_nonneg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : Torus2 → OneFormVal 𝔤) (u : Torus2 → E)
    (x : Torus2) (j : ℕ) : 0 ≤ deterministicForceJetSize act B u x j := by
  apply List.sum_nonneg
  rintro _ hy
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
  exact norm_nonneg _

private theorem exists_connection_eLpNorm_force_le (S : YMHSetting n 𝔤 V) :
    ∃ D : ℝ, 0 < D ∧
      ∀ {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
        {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V} {H₀ : TestDual V},
        0 ≤ κ → 0 < T → IsYMFlowFrom S κ T A₀ B → IsDeterministicSystemSol S T B C H H₀ →
        let NS := deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C
        let Nh := deterministicContinuityNorm (higgsAct S) B T κ H
        eLpNorm (fun z : ℝ × Torus2 => z.1 ^ (1 / 2 + κ) •
          yInl (V := V) (deterministicConnectionForce S (B z.1) (C z.1) (H z.1) z.2))
          ⊤ ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) ≤
          ENNReal.ofReal D * (ENNReal.ofReal (T ^ κ) * NS ^ 2 +
            ENNReal.ofReal (T ^ (1 / 2 + κ)) * NS ^ 3 + Nh ^ 2 +
            ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * NS * Nh ^ 2) := by
  obtain ⟨D, hD, hForce⟩ := exists_deterministicForces_jetSize_le S
  refine ⟨D, hD, ?_⟩
  intro κ T A₀ B C H H₀ hκ hT hFlow hSol NS Nh
  let F := fun t => deterministicConnectionForce S (B t) (C t) (H t)
  have hB := hFlow.2.1.1
  have hC := hSol.2.1.1
  have hH := hSol.2.2.1.1
  apply connection_eLpNorm_top_le
  · rw [continuousOn_iff_continuous_domRestrict]
    have hFc := continuous_torusLift_slab (I := Ioc 0 T) (f := F)
      (connection_contDiffOn_force S hB hC hH).continuousOn
    let lift : ↥(Ioc 0 T ×ˢ (univ : Set Torus2)) → Ioc 0 T × Torus2 :=
      fun z => (⟨z.1.1, z.2.1⟩, z.1.2)
    have hLift : Continuous lift :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
    have hTime : Continuous (fun z : Ioc 0 T × Torus2 => (z.1 : ℝ) ^ (1 / 2 + κ)) :=
      continuous_iff_continuousAt.mpr fun z =>
        (continuous_subtype_val.comp continuous_fst).continuousAt.rpow_const (.inl z.1.2.1.ne')
    exact (hTime.smul ((yInl (𝔤 := 𝔤) (V := V)).continuous.comp hFc)).comp hLift
  · intro t ht x
    let b := deterministicForceJetSize (oneFormAct S.bracket) (B t) (C t) x
    let h := deterministicForceJetSize (higgsAct S) (B t) (H t) x
    let w (a : ℝ) := ENNReal.ofReal (t ^ a)
    have hAdd (a b : ℝ) : w (a + b) = w a * w b := by
      dsimp only [w]
      rw [Real.rpow_add ht.1, ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
    have hb (j : Fin 3) :
        w ((j : ℕ) / 2) * ENNReal.ofReal (b j) ≤ NS := by
      have hcmp := (deterministicContinuityNorm_compare_pointwise_jets
        (a := 0) (oneFormAct S.bracket) hT hB hC).1
      simpa only [w, b, add_zero, ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)] using
        (le_iSup_of_le j (le_iSup_of_le t (le_iSup_of_le ht (le_iSup _ x)))).trans hcmp
    have hh (j : Fin 3) :
        w (((j : ℕ) + κ) / 2) * ENNReal.ofReal (h j) ≤ Nh := by
      have hcmp := (deterministicContinuityNorm_compare_pointwise_jets
        (a := κ) (higgsAct S) hT hB hH).1
      simpa only [w, h, ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)] using
        (le_iSup_of_le j (le_iSup_of_le t (le_iSup_of_le ht (le_iSup _ x)))).trans hcmp
    have hb₀ : ENNReal.ofReal (b 0) ≤ NS := by
      simpa [w] using hb 0
    have hb₁ : w (1 / 2) * ENNReal.ofReal (b 1) ≤ NS := by simpa using hb 1
    have hh₀ : w (κ / 2) * ENNReal.ofReal (h 0) ≤ Nh := by simpa using hh 0
    have hh₁ : w ((1 + κ) / 2) * ENNReal.ofReal (h 1) ≤ Nh := by simpa using hh 1
    have hKin : ‖(yInl (V := V)) (F t x)‖ₑ = ‖F t x‖ₑ := by
      change ‖WithLp.toLp 2 (F t x, (0 : V))‖ₑ = ‖F t x‖ₑ
      simp only [enorm_eq_nnnorm, WithLp.nnnorm_toLp_inl]
    have hsize : ‖F t x‖ ≤ D * (b 0 * b 1 + b 0 ^ 3 + h 0 * h 1 + b 0 * h 0 ^ 2) := by
      have hpoint := (hForce
        (contDiff_torusLift_slice (hB.of_le (by simp)) ht)
        (contDiff_torusLift_slice (hC.of_le (by simp)) ht)
        (contDiff_torusLift_slice (hH.of_le (by simp)) ht) x).1
      simpa only [connection_forceJetSize_zero, F, b, h, higgsAct] using hpoint
    have hb₀' : 0 ≤ b 0 := connection_forceJetSize_nonneg _ _ _ _ _
    have hh₀' : 0 ≤ h 0 := connection_forceJetSize_nonneg _ _ _ _ _
    have hcast : ‖F t x‖ₑ ≤ ENNReal.ofReal D * (ENNReal.ofReal (b 0) * ENNReal.ofReal (b 1) +
        ENNReal.ofReal (b 0) ^ 3 + ENNReal.ofReal (h 0) * ENNReal.ofReal (h 1) +
        ENNReal.ofReal (b 0) * ENNReal.ofReal (h 0) ^ 2) := by
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal hsize).trans ?_
      rw [ENNReal.ofReal_mul hD.le]
      gcongr
      refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
      · refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
        · refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
          · rw [ENNReal.ofReal_mul hb₀']
          · rw [ENNReal.ofReal_pow hb₀']
        · rw [ENNReal.ofReal_mul hh₀']
      · rw [ENNReal.ofReal_mul hb₀', ENNReal.ofReal_pow hh₀']
    have hSplit : w (1 / 2 + κ) = w κ * w (1 / 2) := by rw [add_comm, hAdd]
    have hPair : w (1 / 2 + κ) = w (κ / 2) * w ((1 + κ) / 2) := by
      rw [← hAdd]
      congr 1
      ring
    have hSquare : w κ = w (κ / 2) ^ 2 := by
      rw [pow_two, ← hAdd]
      congr 1
      ring
    have hWeight (a : ℝ) (ha : 0 ≤ a) : w a ≤ ENNReal.ofReal (T ^ a) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht.1.le ht.2 ha)
    change ‖t ^ (1 / 2 + κ) • yInl (V := V) (F t x)‖ₑ ≤ _
    rw [enorm_smul, ← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), hKin]
    calc
      _ ≤ w (1 / 2 + κ) * (ENNReal.ofReal D *
          (ENNReal.ofReal (b 0) * ENNReal.ofReal (b 1) + ENNReal.ofReal (b 0) ^ 3 +
            ENNReal.ofReal (h 0) * ENNReal.ofReal (h 1) +
            ENNReal.ofReal (b 0) * ENNReal.ofReal (h 0) ^ 2)) := mul_le_mul_right hcast _
      _ = ENNReal.ofReal D * (w κ * (ENNReal.ofReal (b 0) *
            (w (1 / 2) * ENNReal.ofReal (b 1))) + w (1 / 2 + κ) * ENNReal.ofReal (b 0) ^ 3 +
          (w (κ / 2) * ENNReal.ofReal (h 0)) * (w ((1 + κ) / 2) * ENNReal.ofReal (h 1)) +
          w (1 / 2) * ENNReal.ofReal (b 0) * (w (κ / 2) * ENNReal.ofReal (h 0)) ^ 2) := by
        rw [mul_left_comm (w (1 / 2 + κ)) (ENNReal.ofReal D)]
        congr 1
        simp only [mul_add, mul_pow]
        rw [mul_mul_mul_comm (w (κ / 2)) _ (w ((1 + κ) / 2)), ← hPair, ← hSquare, hSplit]
        ring
      _ ≤ _ := by
        have hConnection : ENNReal.ofReal (b 0) * (w (1 / 2) * ENNReal.ofReal (b 1)) ≤ NS ^ 2 :=
          (mul_le_mul' hb₀ hb₁).trans_eq (pow_two NS).symm
        have hHiggs : (w (κ / 2) * ENNReal.ofReal (h 0)) *
            (w ((1 + κ) / 2) * ENNReal.ofReal (h 1)) ≤ Nh ^ 2 :=
          (mul_le_mul' hh₀ hh₁).trans_eq (pow_two Nh).symm
        have hLinear := mul_le_mul' (hWeight κ hκ) hConnection
        have hCubic := mul_le_mul' (hWeight (1 / 2 + κ) (by positivity))
          (pow_le_pow_left' hb₀ 3)
        have hMixed := mul_le_mul'
          (mul_le_mul' (hWeight (1 / 2) (by norm_num)) hb₀) (pow_le_pow_left' hh₀ 2)
        exact mul_le_mul_right
          (add_le_add (add_le_add (add_le_add hLinear hCubic) hHiggs) hMixed) _

/-- Internal (L9435–9506, Step 2). The connection blocks `Duh^F_{B,N}(RHS of L6708)` in
`S^{α,η}` for `α ∈ [0,2]`, `η ≤ 0`, `α + η ≤ 1 − 2κ`, in terms of `N_S`, `N_h`. Route: the case
split at `α = 1 − 2κ` (η-shift and A-019 to `(2, −1−2κ)`), A-021 one (`yInl`,
`ν = η' = −1−2κ`), and the pointwise force bound
`|F_S| ≲ |C||∇_B C| + |C|³ + |H||∇_B H| + |C||H|²`. -/
theorem solNorm_dyadicDuhamel_connectionForce_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∀ α η : ℝ, α ∈ Icc (0 : ℝ) 2 → η ≤ 0 → α + η ≤ 1 - 2 * kappaOf ϰ → ∃ K : ℝ, 0 < K ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V} {H₀ : TestDual V}
          {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
          0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel (higgsAct S) T B p →
          IsDeterministicSystemSol S T B C H H₀ →
          let NS := deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C
          let Nh := deterministicContinuityNorm (higgsAct S) B T (kappaOf ϰ) H
          solNorm (oneFormAct S.bracket) B T α η
              (fun j : ℕ => dyadicDuhamel q χ ((2 : ℝ) ^ j)
                (fun t => deterministicConnectionForce S (B t) (C t) (H t))) ≤
            ENNReal.ofReal K * lossFactor S C₀ ϰ T B *
              ENNReal.ofReal (T ^ ((1 - α - η - 2 * kappaOf ϰ) / 2)) *
              (ENNReal.ofReal (T ^ kappaOf ϰ) * NS ^ 2 +
                ENNReal.ofReal (T ^ (1 / 2 + kappaOf ϰ)) * NS ^ 3 + Nh ^ 2 +
                ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * NS * Nh ^ 2) := by
  obtain ⟨D, hD, hForce⟩ := exists_connection_eLpNorm_force_le S
  have hSmall : ∀ᶠ ϰ : ℝ in 𝓝 (0 : ℝ), kappaOf ϰ < 1 / 2 := by
    have hCont : ContinuousAt kappaOf 0 := by
      unfold kappaOf
      fun_prop
    exact hCont.tendsto (Iio_mem_nhds (by norm_num [kappaOf]))
  filter_upwards [Section7Draft.weighted_covariant_schauder_one S] with C₀ hSchauder
  filter_upwards [hSchauder, self_mem_nhdsWithin, hSmall.filter_mono nhdsWithin_le_nhds] with
    ϰ hSchauder hϰ hSmall
  let κ := kappaOf ϰ
  let ν := -1 - 2 * κ
  have hκ : 0 ≤ κ := pow_nonneg (show 0 < ϰ from hϰ).le _
  have hν : -2 < ν := by dsimp [ν, κ]; linarith
  have hν₀ : ν ≤ 0 := by dsimp [ν]; linarith
  intro χ hχ α η hα hη hsum
  obtain ⟨A, hSchauder⟩ := hSchauder 0 ν ν hν hν₀ hν hν₀ χ hχ
  -- The minimum encodes the two cases in the time-weight shift of L9435–9447.
  let η' := min 0 (1 - 2 * κ - α)
  have hη' : η ≤ η' := le_min hη (by dsimp [κ]; linarith)
  have hsum' : α + η' ≤ 2 + ν := by
    have := min_le_right (0 : ℝ) (1 - 2 * κ - α)
    dsimp [η', ν]
    linarith
  have hνη' : ν ≤ η' := le_min hν₀ (by dsimp [ν]; linarith only [hα.2])
  obtain ⟨W, hWeights⟩ := Section7Draft.sol_different_regularities_weights
    (𝔤 := 𝔤) (E := OneFormVal 𝔤) (min_le_left _ _) hν₀ hsum' hνη'
    (by norm_num : 0 < (1 / 16 : ℝ))
  refine ⟨max W 1 * max A 1 * D, by positivity, ?_⟩
  intro T A₀ B C H H₀ q p hT hT' hB hq hp hSol NS Nh
  let F := fun t => deterministicConnectionForce S (B t) (C t) (H t)
  let P := ENNReal.ofReal (T ^ κ) * NS ^ 2 + ENNReal.ofReal (T ^ (1 / 2 + κ)) * NS ^ 3 +
    Nh ^ 2 + ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * NS * Nh ^ 2
  let L := lossFactor S C₀ ϰ T B
  have hF := hForce hκ hT hB hSol
  refine (solNorm_le_iff α η _).2 fun j hj => ?_
  let N := (2 : ℝ) ^ j
  let U := dyadicDuhamel q χ N F
  have hSupport (t : ℝ) (_ : t ∈ Ioc 0 T) (ht : t < (1 / 16 : ℝ) / N ^ 2) :
      U t = 0 := by
    funext x
    exact dyadicDuhamel_eq_zero_of_le hχ q N F (by simpa only [div_div] using ht.le) x
  have hShift := solBlockNorm_le_rpow_mul_of_eta_le
    (act := oneFormAct S.bracket) (B := B) hT hη' α N U
  have hReg := hWeights (oneFormAct S.bracket) B T j U hT hT' hj hSupport
  have hSc := ((hSchauder (j := j) (φ := fun t x => yInl (V := V) (F t x))
    hT hT' hB hp hj).1 q hq).1 (by linarith)
  simp only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul, sub_self, max_self,
    mul_one, nlBlockNorm_yInl] at hSc
  have hExponent : -ν / 2 = 1 / 2 + κ := by dsimp [ν]; ring
  rw [hExponent] at hSc
  have hDuhamel : solBlockNorm (oneFormAct S.bracket) B T 2 ν N U ≤
      ENNReal.ofReal (max A 1) * L * (ENNReal.ofReal D * P) := by
    refine (connection_solBlockNorm_le_nlBlockNorm (oneFormAct S.bracket) B q χ T ν N F).trans
      (hSc.trans ?_)
    exact mul_le_mul' (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left A 1)) L) hF
  have hPower : ENNReal.ofReal (T ^ ((η' - η) / 2)) *
      ENNReal.ofReal (T ^ ((2 + ν - (α + η')) / 2)) =
      ENNReal.ofReal (T ^ ((1 - α - η - 2 * κ) / 2)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT]
    congr 2
    dsimp [ν]
    ring
  change solBlockNorm (oneFormAct S.bracket) B T α η N U ≤
    ENNReal.ofReal (max W 1 * max A 1 * D) * L *
      ENNReal.ofReal (T ^ ((1 - α - η - 2 * κ) / 2)) * P
  calc
    solBlockNorm (oneFormAct S.bracket) B T α η N U ≤ _ := hShift
    _ ≤ ENNReal.ofReal (T ^ ((η' - η) / 2)) *
        (ENNReal.ofReal (max W 1) * ENNReal.ofReal (T ^ ((2 + ν - (α + η')) / 2)) *
          (ENNReal.ofReal (max A 1) * L * (ENNReal.ofReal D * P))) := by
      refine mul_le_mul_right (hReg.trans ?_) _
      exact mul_le_mul'
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left W 1)) _) hDuhamel
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ max W 1 * max A 1),
        ENNReal.ofReal_mul (by positivity : 0 ≤ max W 1), ← hPower]
      ac_rfl

end YangMillsGlobal.Proofs

end
