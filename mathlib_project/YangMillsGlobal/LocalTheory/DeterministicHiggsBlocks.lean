/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.SolNorm
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.DeterministicHiggsOperator
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Section5.HiggsCube
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Deterministic.ConnectionCorrectionJets
import YangMillsGlobal.Deterministic.System
import YangMillsGlobal.Deterministic.SystemNormTransfer
import YangMillsGlobal.Frozen.Section7.SolDifferentRegularitiesWeights
import YangMillsGlobal.Frozen.Section7.WeightedCovariantSchauderOne
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.SolutionNorms

/-! # Deterministic Higgs Duhamel blocks

Bound the nonlinear Higgs blocks in the solution norm using the deterministic continuity
norms and the weighted covariant Schauder estimate.
Source `Yang-Mills_Global.tex` L9384–9434 and L7903–7914.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ 𝔤] in
private theorem higgs_solBlockNorm_le_nlBlockNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (χ : ℝ → ℝ) (T α ν M : ℝ)
    (F : ℝ → Torus2 → E) :
    solBlockNorm act B T (α + 2) ν M (dyadicDuhamel p χ M F) ≤
      nlBlockNorm act B p χ T α ν M F := by
  by_cases h : nlBlockNorm act B p χ T α ν M F = ⊤
  · rw [h]
    exact le_top
  · rw [nlBlockNorm_eq_of_integrableOn p χ α ν M (integrableOn_of_nlBlockNorm_ne_top h)]

private theorem higgs_eLpNorm_top_le_of_pointwise
    {E : Type*} [NormedAddCommGroup E] {T : ℝ} {f : ℝ × Torus2 → E} {A : ℝ≥0∞}
    (hf : ContinuousOn f (Ioc (0 : ℝ) T ×ˢ univ))
    (hA : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2, ‖f (t, x)‖ₑ ≤ A) :
    eLpNorm f ⊤ ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) ≤ A := by
  rw [Measure.restrict_prod_eq_prod_univ,
    eLpNorm_exponent_top (hf.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ))]
  exact eLpNormEssSup_le_of_ae_enorm_bound
    ((ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono
      fun z hz => hA z.1 hz.1 z.2)

private theorem higgs_contDiffOn_force_lift (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hC : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => C z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => H z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      deterministicHiggsForce S (B z.1) (C z.1) (H z.1) (torusProj z.2))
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
  have hρ (j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => S.ρStar (C p.1 (torusProj p.2) j)) (Icc a T ×ˢ univ) := by
    let ρj := S.ρStar.toContinuousLinearMap.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j)
    exact ρj.contDiff.comp_contDiffOn (hC.mono hsub)
  have hD (j : Fin 2) := contDiffOn_covD_torusLift (higgsAct S) (ha.trans_le hz.1.2)
    (m := (⊤ : ℕ∞)) (hB.mono hsub) (hH.mono hsub) j
  have hCube : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      ‖H p.1 (torusProj p.2)‖ ^ 2 • H p.1 (torusProj p.2)) (Icc a T ×ˢ univ) := by
    simpa only [real_inner_self_eq_norm_sq] using
      ((hH.mono hsub).inner ℝ (hH.mono hsub)).fun_smul (hH.mono hsub)
  unfold deterministicHiggsForce
  exact
    ((ContDiffOn.sum (s := Finset.univ)
      (fun j _ => ((hρ j).clm_apply (hD j)).const_smul (2 : ℝ))).add
      (ContDiffOn.sum (s := Finset.univ)
        (fun j _ => (hρ j).clm_apply ((hρ j).clm_apply (hH.mono hsub))))).sub hCube

private theorem higgs_exists_weighted_force_le (S : YMHSetting n 𝔤 V) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {T κ : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {H₀ : TestDual V}
        {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V},
        κ ≤ 1 / 2 → IsYMFlowFrom S κ T A₀ B → IsDeterministicSystemSol S T B C H H₀ →
        let NS := deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C
        let Nh := deterministicContinuityNorm (higgsAct S) B T κ H
        eLpNorm (fun z : ℝ × Torus2 => z.1 ^ ((1 + κ) / 2) •
            yInr (𝔤 := 𝔤) (deterministicHiggsForce S (B z.1) (C z.1) (H z.1) z.2)) ⊤
          ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) ≤
          ENNReal.ofReal K * (NS * Nh + ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * NS ^ 2 * Nh +
            ENNReal.ofReal (T ^ (1 / 2 - κ)) * Nh ^ 3) := by
  obtain ⟨K, hK, hJet⟩ := exists_deterministicForces_jetSize_le S
  refine ⟨K, hK, ?_⟩
  intro T κ A₀ H₀ B C H hκ hFlow hSol NS Nh
  have hB := hFlow.2.1.1
  have hC := hSol.2.1.1
  have hH := hSol.2.2.1.1
  have hF := higgs_contDiffOn_force_lift S hB hC hH
  refine higgs_eLpNorm_top_le_of_pointwise ?_ ?_
  · let f : ℝ × Torus2 → V := fun z => deterministicHiggsForce S (B z.1) (C z.1) (H z.1) z.2
    rw [continuousOn_iff_continuous_domRestrict]
    have hc := continuous_torusLift_slab (f := fun t x => f (t, x)) hF.continuousOn
    have hproj : Continuous (fun z : (Ioc (0 : ℝ) T ×ˢ (univ : Set Torus2)) =>
        ((⟨z.1.1, z.2.1⟩ : Ioc (0 : ℝ) T), z.1.2)) :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk fun z => z.2.1).prodMk
        (continuous_snd.comp continuous_subtype_val)
    have hw : Continuous (fun z : (Ioc (0 : ℝ) T ×ˢ (univ : Set Torus2)) =>
        z.1.1 ^ ((1 + κ) / 2)) :=
      (continuous_fst.comp continuous_subtype_val).rpow_const (fun z => .inl z.2.1.1.ne')
    exact hw.smul ((yInr (𝔤 := 𝔤)).continuous.comp (hc.comp hproj))
  · intro t ht x
    let b := deterministicForceJetSize (oneFormAct S.bracket) (B t) (C t) x
    let h := deterministicForceJetSize (higgsAct S) (B t) (H t) x
    let F := deterministicHiggsForce S (B t) (C t) (H t) x
    let w (a : ℝ) := ENNReal.ofReal (t ^ a)
    have hAdd (a c : ℝ) : w (a + c) = w a * w c := by
      exact (congrArg ENNReal.ofReal (Real.rpow_add ht.1 a c)).trans
        (ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _))
    have hPow : w (3 * (κ / 2)) = w (κ / 2) ^ 3 := by
      rw [show 3 * (κ / 2) = κ / 2 + κ / 2 + κ / 2 by ring,
        hAdd, hAdd, pow_succ, pow_two]
    have hExp2 : w ((1 + κ) / 2) = w (1 / 2) * w (κ / 2) := by
      rw [show (1 + κ) / 2 = 1 / 2 + κ / 2 by ring, hAdd]
    have hExp3 : w ((1 + κ) / 2) = w (1 / 2 - κ) * w (κ / 2) ^ 3 := by
      rw [← hPow, ← hAdd]
      congr 1
      ring
    have hbN := (deterministicContinuityNorm_compare_pointwise_jets
      (oneFormAct S.bracket) (a := 0) hFlow.1 hB hC).1
    have hhN := (deterministicContinuityNorm_compare_pointwise_jets
      (higgsAct S) (a := κ) hFlow.1 hB hH).1
    have hb : ENNReal.ofReal (b 0) ≤ NS := by
      have hb0 := (le_iSup_of_le (0 : Fin 3) (le_iSup_of_le t
        (le_iSup_of_le ht (le_iSup_of_le x le_rfl)))).trans hbN
      simpa only [Fin.val_zero, Nat.cast_zero, add_zero, zero_div, Real.rpow_zero, one_mul]
        using hb0
    have hh0 : w (κ / 2) * ENNReal.ofReal (h 0) ≤ Nh := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
      have hh0 := (le_iSup_of_le (0 : Fin 3) (le_iSup_of_le t
        (le_iSup_of_le ht (le_iSup_of_le x le_rfl)))).trans hhN
      simpa only [Fin.val_zero, Nat.cast_zero, zero_add] using hh0
    have hh1 : w ((1 + κ) / 2) * ENNReal.ofReal (h 1) ≤ Nh := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
      have hh1 := (le_iSup_of_le (1 : Fin 3) (le_iSup_of_le t
        (le_iSup_of_le ht (le_iSup_of_le x le_rfl)))).trans hhN
      simpa only [Fin.val_one, Nat.cast_one] using hh1
    have hForce := (hJet (B := B t) (C := C t) (H := H t)
      ((contDiff_torusLift_slice hB ht).of_le (WithTop.coe_le_coe.mpr le_top))
      ((contDiff_torusLift_slice hC ht).of_le (WithTop.coe_le_coe.mpr le_top))
      ((contDiff_torusLift_slice hH ht).of_le (WithTop.coe_le_coe.mpr le_top)) x).2.2.1
    change deterministicForceJetSize (higgsAct S) (B t)
        (deterministicHiggsForce S (B t) (C t) (H t)) x 0 ≤
      K * (b 0 * h 1 + b 0 ^ 2 * h 0 + h 0 ^ 3) at hForce
    have hZero : deterministicForceJetSize (higgsAct S) (B t)
        (deterministicHiggsForce S (B t) (C t) (H t)) x 0 = ‖F‖ := by
      simp [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord, F]
    rw [hZero] at hForce
    have hbnonneg : 0 ≤ b 0 := List.sum_nonneg (by
      intro y hy
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
      exact norm_nonneg _)
    have hhnonneg (i : ℕ) : 0 ≤ h i := List.sum_nonneg (by
      intro y hy
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
      exact norm_nonneg _)
    have hLift := ENNReal.ofReal_le_ofReal hForce
    rw [ofReal_norm, ENNReal.ofReal_mul hK.le,
      ENNReal.ofReal_add (add_nonneg (mul_nonneg hbnonneg (hhnonneg 1))
        (mul_nonneg (pow_nonneg hbnonneg _) (hhnonneg 0))) (pow_nonneg (hhnonneg 0) _),
      ENNReal.ofReal_add (mul_nonneg hbnonneg (hhnonneg 1))
        (mul_nonneg (pow_nonneg hbnonneg _) (hhnonneg 0)),
      ENNReal.ofReal_mul hbnonneg, ENNReal.ofReal_mul (pow_nonneg hbnonneg _),
      ENNReal.ofReal_pow hbnonneg, ENNReal.ofReal_pow (hhnonneg 0)] at hLift
    have hwT (a : ℝ) (ha : 0 ≤ a) : w a ≤ ENNReal.ofReal (T ^ a) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht.1.le ht.2 ha)
    have hEnorm : ‖yInr (𝔤 := 𝔤) F‖ₑ = ‖F‖ₑ := by
      change ‖WithLp.toLp 2 ((0 : OneFormVal 𝔤), F)‖ₑ = ‖F‖ₑ
      simp only [enorm_eq_nnnorm, WithLp.nnnorm_toLp_inr]
    change ‖t ^ ((1 + κ) / 2) • yInr (𝔤 := 𝔤) F‖ₑ ≤ _
    rw [enorm_smul, ← ofReal_norm, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg ht.1.le _), hEnorm]
    change w ((1 + κ) / 2) * ‖F‖ₑ ≤ _
    refine (mul_le_mul' le_rfl hLift).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul' le_rfl
    rw [mul_add, mul_add]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · rw [mul_left_comm]
      exact mul_le_mul' hb hh1
    · rw [hExp2]
      calc
        _ = w (1 / 2) * ENNReal.ofReal (b 0) ^ 2 *
            (w (κ / 2) * ENNReal.ofReal (h 0)) := by ac_rfl
        _ ≤ _ := mul_le_mul' (mul_le_mul' (hwT _ (by norm_num)) (pow_le_pow_left' hb _)) hh0
    · rw [hExp3, mul_assoc, ← mul_pow]
      exact mul_le_mul' (hwT _ (sub_nonneg.mpr hκ)) (pow_le_pow_left' hh0 _)

/-- Internal (L9384–9434, Step 1). The Duhamel part of the Higgs blocks, with the forcing
of the main statement (`Δ_{B+C}H − ρ(∇_B·C)H − Δ_B H − |H|²H`), in `S^{α,η}` for `α ∈ [0,2]`,
`η ≤ 0`, `α + η ≤ −κ`, in terms of the §5 norms `N_S = N(T;0)` of `C` and `N_h = N(T;κ)` of
`H`. Route: η-shift to `−α−κ`, A-019 to `(2, −2−κ)`, η-shift to `(2, −1−κ)` (factor `T^{1/2}`),
A-021 one (`yInr`, `ν = η' = −1−κ`), and the pointwise force bound
`|F_h| ≲ |C||∇_B H| + |C|²|H| + |H|³` with the weights of `N_S`, `N_h`. -/
theorem solNorm_dyadicDuhamel_higgsForce_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∀ α η : ℝ, α ∈ Icc (0 : ℝ) 2 → η ≤ 0 → α + η ≤ -kappaOf ϰ → ∃ K : ℝ, 0 < K ∧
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
          solNorm (higgsAct S) B T α η
              (fun (j : ℕ) (t : ℝ) (x : Torus2) =>
                dyadicDuhamel p χ ((2 : ℝ) ^ j) (fun s y =>
                  deterministicHiggsOperator S (B s) (C s) (H s) y -
                    covLap (higgsAct S) (B s) (H s) y - higgsCube (H s y)) t x) ≤
            ENNReal.ofReal K * lossFactor S C₀ ϰ T B *
              ENNReal.ofReal (T ^ (-(α + η + kappaOf ϰ) / 2)) * ENNReal.ofReal (T ^ (1 / 2 : ℝ)) *
              (NS * Nh + ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * NS ^ 2 * Nh +
                ENNReal.ofReal (T ^ (1 / 2 - kappaOf ϰ)) * Nh ^ 3) := by
  obtain ⟨Kforce, hKforce, hForce⟩ := higgs_exists_weighted_force_le S
  filter_upwards [Section7Draft.weighted_covariant_schauder_one S] with C₀ hSchauder
  filter_upwards [hSchauder, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)]
    with ϰ hSchauder hϰ
  let κ := kappaOf ϰ
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hκsmall : κ ≤ 1 / 2 := by
    have hpow := pow_le_pow_of_le_one hϰ.1.le
      (show ϰ ≤ 1 by linarith only [hϰ.2]) (m := 1) (n := 64) (by decide)
    have hk : κ ≤ ϰ := by simpa only [κ, kappaOf, pow_one] using hpow
    exact hk.trans hϰ.2.le
  intro χ hχ α η hα _hη hαη
  let ν : ℝ := -1 - κ
  have hνlo : -2 < ν := by dsimp [ν]; linarith only [hκsmall]
  have hνhi : ν ≤ 0 := by dsimp [ν]; linarith only [hκ]
  obtain ⟨Ks, hKs⟩ := hSchauder 0 ν ν hνlo hνhi hνlo hνhi χ hχ
  have hη₁ : -α - κ ≤ 0 := by linarith only [hα.1, hκ]
  have hη₂ : -2 - κ ≤ 0 := by linarith only [hκ]
  have hαη' : α + (-α - κ) = (2 : ℝ) + (-2 - κ) := by ring
  have hη' : -2 - κ ≤ -α - κ := by linarith only [hα.2]
  obtain ⟨Kr, hKr⟩ := Section7Draft.sol_different_regularities_weights
    (𝔤 := 𝔤) (E := V) hη₁ hη₂ hαη'.le hη' (c := 1 / 16) (by norm_num)
  refine ⟨max Kr 1 * max Ks 1 * Kforce, ?_, ?_⟩
  · have hpos (k : ℝ) : 0 < max k 1 := zero_lt_one.trans_le (le_max_right k 1)
    exact mul_pos (mul_pos (hpos Kr) (hpos Ks)) hKforce
  intro T A₀ B C H H₀ q p hT hTmax hFlow hq hp hSol NS Nh
  let F : ℝ → Torus2 → V := fun s => deterministicHiggsForce S (B s) (C s) (H s)
  let expanded : ℝ → Torus2 → V := fun s y =>
    deterministicHiggsOperator S (B s) (C s) (H s) y -
      covLap (higgsAct S) (B s) (H s) y - higgsCube (H s y)
  let P := NS * Nh + ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * NS ^ 2 * Nh +
    ENNReal.ofReal (T ^ (1 / 2 - κ)) * Nh ^ 3
  have hF (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) : expanded t = F t := by
    funext x
    have h := deterministicHiggsOperator_sub_higgsCube_eq S
      ((contDiff_torusLift_slice hFlow.2.1.1 ht).of_le (WithTop.coe_le_coe.mpr le_top))
      ((contDiff_torusLift_slice hSol.2.1.1 ht).of_le (WithTop.coe_le_coe.mpr le_top))
      ((contDiff_torusLift_slice hSol.2.2.1.1 ht).of_le (WithTop.coe_le_coe.mpr le_top)) x
    change _ - _ - _ = deterministicHiggsForce S (B t) (C t) (H t) x
    rw [sub_right_comm, h, add_comm, add_sub_cancel_right]
  change solNorm (higgsAct S) B T α η (fun j => dyadicDuhamel p χ ((2 : ℝ) ^ j) expanded) ≤ _
  refine (solNorm_le_iff α η _).2 fun j hj => ?_
  have hBlockEq : solBlockNorm (higgsAct S) B T α η ((2 : ℝ) ^ j)
      (dyadicDuhamel p χ ((2 : ℝ) ^ j) expanded) =
      solBlockNorm (higgsAct S) B T α η ((2 : ℝ) ^ j) (dyadicDuhamel p χ ((2 : ℝ) ^ j) F) := by
    apply solBlockNorm_congr_Ioc
    intro t ht
    funext x
    exact dyadicDuhamel_congr_Ioo p χ _ (fun s hs => hF s ⟨hs.1, hs.2.le.trans ht.2⟩) x
  rw [hBlockEq]
  let M : ℝ := (2 : ℝ) ^ j
  let block := dyadicDuhamel p χ M F
  have hsupport (t : ℝ) (_ht : t ∈ Ioc (0 : ℝ) T) (hs : t < (1 / 16 : ℝ) / M ^ 2) :
      block t = 0 := by
    have ht' : t ≤ 1 / (16 * M ^ 2) := by
      simpa only [div_div] using hs.le
    funext x
    exact dyadicDuhamel_eq_zero_of_le hχ p M F ht' x
  have hreg : solBlockNorm (higgsAct S) B T α (-α - κ) M block ≤
      ENNReal.ofReal (max Kr 1) * solBlockNorm (higgsAct S) B T 2 (-2 - κ) M block := by
    have h := hKr (higgsAct S) B T j block hT hTmax hj hsupport
    rw [hαη', sub_self, zero_div, Real.rpow_zero, ENNReal.ofReal_one, mul_one] at h
    exact h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
  have hS := ((hKs (φ := fun t x => yInr (F t x)) hT hTmax hFlow hp hj).1 q hq).1
    (by dsimp [ν]; linarith only [hκsmall])
  simp only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul, sub_self, max_self,
    mul_one, nlBlockNorm_yInr] at hS
  have hwt : -ν / 2 = (1 + κ) / 2 := by dsimp [ν]; ring
  rw [hwt] at hS
  have hD : solBlockNorm (higgsAct S) B T 2 ν M block ≤
      ENNReal.ofReal (max Ks 1) * lossFactor S C₀ ϰ T B * (ENNReal.ofReal Kforce * P) := by
    have h := higgs_solBlockNorm_le_nlBlockNorm (higgsAct S) B p χ T 0 ν M F
    rw [zero_add] at h
    refine h.trans (hS.trans ?_)
    exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
      (hForce hκsmall hFlow hSol)
  have hShift₁ : (-α - κ - η) / 2 = -(α + η + κ) / 2 := by ring
  have hShift₂ : (ν - (-2 - κ)) / 2 = 1 / 2 := by dsimp [ν]; ring
  let w₁ := ENNReal.ofReal (T ^ (-(α + η + κ) / 2))
  let w₂ := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
  change solBlockNorm (higgsAct S) B T α η M block ≤
    ENNReal.ofReal (max Kr 1 * max Ks 1 * Kforce) * lossFactor S C₀ ϰ T B * w₁ * w₂ * P
  calc
    _ ≤ w₁ * solBlockNorm (higgsAct S) B T α (-α - κ) M block := by
      have h := solBlockNorm_le_rpow_mul_of_eta_le (act := higgsAct S) (B := B)
        hT (show η ≤ -α - κ by linarith only [hαη]) α M block
      simpa only [hShift₁] using h
    _ ≤ w₁ * (ENNReal.ofReal (max Kr 1) *
        solBlockNorm (higgsAct S) B T 2 (-2 - κ) M block) := mul_le_mul' le_rfl hreg
    _ ≤ w₁ * (ENNReal.ofReal (max Kr 1) *
        (w₂ * solBlockNorm (higgsAct S) B T 2 ν M block)) := by
      have h := solBlockNorm_le_rpow_mul_of_eta_le (act := higgsAct S) (B := B)
        hT (show -2 - κ ≤ ν by dsimp [ν]; linarith) 2 M block
      rw [hShift₂] at h
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl h)
    _ ≤ w₁ * (ENNReal.ofReal (max Kr 1) * (w₂ *
        (ENNReal.ofReal (max Ks 1) * lossFactor S C₀ ϰ T B * (ENNReal.ofReal Kforce * P)))) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hD))
    _ = _ := by
      have hn (k : ℝ) : 0 ≤ max k 1 := zero_le_one.trans (le_max_right k 1)
      rw [ENNReal.ofReal_mul (mul_nonneg (hn Kr) (hn Ks)), ENNReal.ofReal_mul (hn Kr)]
      ac_rfl

end YangMillsGlobal.Proofs

end
