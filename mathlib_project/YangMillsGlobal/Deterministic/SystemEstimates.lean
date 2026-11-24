module

public import YangMillsGlobal.Deterministic.System

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import YangMillsGlobal.Deterministic.ConnectionCorrectionJets
import YangMillsGlobal.Deterministic.ConnectionTerminalWords
import YangMillsGlobal.Deterministic.RestartEstimates
import YangMillsGlobal.Deterministic.SystemInitialTrace
import YangMillsGlobal.Deterministic.SystemNormTransfer
import YangMillsGlobal.Gauge.FourierDensity
import YangMillsGlobal.Heat.CurvatureMidpointRestart
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.SYMHEps.CoefficientGrowth
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison

/-! # Continuity estimate for the deterministic connection correction

Bound the actual connection correction in the weighted continuity norm by the integrated
nonlinear force in §5 of `Yang-Mills_Global.tex` (L6849–6874).
-/

public section

open Filter Set
open scoped ContDiff ENNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem contDiffOn_deterministicConnectionForce (S : YMHSetting n 𝔤 V)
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

private theorem deterministicJet_le_of_continuityNorm_ne_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T a : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hNorm : deterministicContinuityNorm act B T a u ≠ ⊤)
    {j : ℕ} (hj : j ≤ 2) {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    deterministicForceJetSize act (B t) (u t) x j ≤
      (deterministicContinuityNorm act B T a u).toReal * t ^ (-((j : ℝ) + a) / 2) := by
  let k : Fin 3 := ⟨j, by omega⟩
  let jet (i : Fin 3) (s : ℝ) (y : Torus2) := ENNReal.ofReal
    (s ^ ((((i : ℕ) : ℝ) + a) / 2) * deterministicForceJetSize act (B s) (u s) y i)
  have hCmp := (deterministicContinuityNorm_compare_pointwise_jets (a := a) act hT hB hu).1
  have hPoint : jet k t x ≤ deterministicContinuityNorm act B T a u :=
    (le_iSup_of_le k (le_iSup_of_le t (le_iSup_of_le ht (le_iSup (jet k t) x)))).trans hCmp
  have hReal := (ENNReal.ofReal_le_iff_le_toReal hNorm).mp hPoint
  change t ^ (((j : ℝ) + a) / 2) * deterministicForceJetSize act (B t) (u t) x j ≤ _ at hReal
  rw [neg_div, Real.rpow_neg ht.1.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ht.1 _)).mpr (by rwa [mul_comm])

/-- Internal (L6849–6874). Apply the zero-trace terminal words to the actual
connection force, using its integrated polynomial profile. -/
theorem eventually_exists_deterministicConnectionContinuityNorm_le
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ : ℝ}, 0 < κ → κ < 1 / 2 →
      ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V} {H₀ : TestDual V},
      IsYMFlowOn S (Ioc 0 T) B → IsDeterministicSystemSol S T B C H H₀ →
      gronwallPertLoss S C₀ T B 2 < ⊤ →
      let M := deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C
      let P := deterministicContinuityNorm (higgsAct S) B T κ H
      M ≤ ENNReal.ofReal K * gronwallPertLoss S C₀ T B 2 *
        (ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * M ^ 2 + ENNReal.ofReal T * M ^ 3 +
          ENNReal.ofReal (T ^ (1 / 2 - κ)) * P ^ 2 *
            (1 + ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * M)) := by
  filter_upwards [eventually_exists_connection_zeroTrace_terminal_words_le S] with C₀ hWords
  intro κ hκ hκ'
  obtain ⟨Kword, hKword, hWords⟩ := hWords
  obtain ⟨Kforce, hKforce, hForce⟩ := exists_deterministicTerminalForces_le S hκ hκ'
  refine ⟨4 * Kword * Kforce, by positivity, ?_⟩
  intro T hT hT₁ B C H H₀ hB hSol hLoss M P
  let L := gronwallPertLoss S C₀ T B 2
  let R := ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * M ^ 2 + ENNReal.ofReal T * M ^ 3 +
    ENNReal.ofReal (T ^ (1 / 2 - κ)) * P ^ 2 * (1 + ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * M)
  change M ≤ ENNReal.ofReal (4 * Kword * Kforce) * L * R
  have hCoeff : ENNReal.ofReal (4 * Kword * Kforce) * L ≠ 0 := by
    refine mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ?_
    unfold L gronwallPertLoss gronwallFactor
    exact mul_ne_zero (ennrealExpMul_ne_zero _ _) (pow_ne_zero _ (by positivity))
  -- Each infinite norm contributes an infinite term with a positive coefficient.
  by_cases hM : M = ⊤
  · have hR : R = ⊤ := by
      simp [R, hM, ENNReal.top_pow (show (2 : ℕ) ≠ 0 by decide),
        ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hT _))]
    rw [hR, ENNReal.mul_top hCoeff]
    exact le_top
  by_cases hP : P = ⊤
  · have hR : R = ⊤ := by
      simp [R, hP, ENNReal.top_pow (show (2 : ℕ) ≠ 0 by decide),
        ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hT _))]
    rw [hR, ENNReal.mul_top hCoeff]
    exact le_top
  obtain ⟨_, hC, hH, hTrace, _⟩ := hSol
  let act := oneFormAct S.bracket
  let G (t : ℝ) := deterministicConnectionForce S (B t) (C t) (H t)
  have hClassical : IsClassicalSolOn (fun t f x => covLapCurv S S.bracket (B t) f x + G t x)
      (Ioc 0 T) C := ⟨hC.1, hC.2⟩
  have hTerminal := hWords hT hT₁ hB hClassical
    (contDiffOn_deterministicConnectionForce S hB.1 hC.1 hH.1)
    (by simpa only [HasUniformZeroInitialTrace, ofReal_norm] using hTrace) hLoss
  have hEnv (j : ℕ) (hj : j ≤ 2) (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      deterministicForceJetSize act (B t) (C t) x j ≤ M.toReal * t ^ (-(j : ℝ) / 2) ∧
        deterministicForceJetSize (higgsAct S) (B t) (H t) x j ≤
          P.toReal * t ^ (-((j : ℝ) + κ) / 2) := by
    exact ⟨by simpa only [add_zero] using
      deterministicJet_le_of_continuityNorm_ne_top act hT hB.1 hC.1 hM hj ht x,
      deterministicJet_le_of_continuityNorm_ne_top (higgsAct S) hT hB.1 hH.1 hP hj ht x⟩
  let profile (t : ℝ) := t ^ (1 / 2 : ℝ) * M.toReal ^ 2 + t * M.toReal ^ 3 +
    t ^ (1 / 2 - κ) * P.toReal ^ 2 * (1 + t ^ (1 / 2 : ℝ) * M.toReal)
  have hR : ENNReal.ofReal (profile T) = R := by
    simp (disch := positivity) only [profile, R, ENNReal.ofReal_mul, ENNReal.ofReal_add,
      ENNReal.ofReal_pow, ENNReal.ofReal_toReal hM, ENNReal.ofReal_toReal hP, ENNReal.ofReal_one]
  have hForcing (b : ℝ) (hb : b ∈ Ioc 0 T) :
      terminalForcingNorm act B G 0 b 2 ≤ ENNReal.ofReal Kforce * R := by
    have hSlab (t : ℝ) (ht : t ∈ Ioo 0 b) : t ∈ Ioc 0 T := ⟨ht.1, ht.2.le.trans hb.2⟩
    have hs (t : ℝ) (ht : t ∈ Ioo 0 b) : ContDiff ℝ 1 (B t ∘ torusProj) ∧
        ContDiff ℝ 2 (C t ∘ torusProj) ∧ ContDiff ℝ 2 (H t ∘ torusProj) :=
      ⟨contDiff_torusLift_slice (hB.1.of_le (by simp)) (hSlab t ht),
        contDiff_torusLift_slice (hC.1.of_le (by simp)) (hSlab t ht),
        contDiff_torusLift_slice (hH.1.of_le (by simp)) (hSlab t ht)⟩
    have hBound := (hForce (a := 0) (b := b) (M := M.toReal) (P := P.toReal) le_rfl hb.1
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg hs
      (fun j hj t ht x => hEnv j hj t (hSlab t ht) x)).1
    have hPower : b ^ (1 - κ) = b ^ (1 / 2 - κ) * b ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hb.1]
      congr 1
      ring
    rw [← hR]
    refine hBound.trans ?_
    rw [hPower, ENNReal.ofReal_mul hKforce.le]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ = profile b := by dsimp only [profile]; ring
      _ ≤ profile T := by
        have hb₀ : 0 < b := hb.1
        have hbT : b ≤ T := hb.2
        have hHalf := Real.rpow_le_rpow hb.1.le hb.2 (show 0 ≤ (1 / 2 : ℝ) by norm_num)
        have hKappa := Real.rpow_le_rpow hb.1.le hb.2 (sub_nonneg.mpr hκ'.le)
        dsimp only [profile]
        gcongr
  have hCmp := (deterministicContinuityNorm_compare_pointwise_jets (a := 0) act hT hB.1 hC.1).2
  have hPoint : (⨆ (j : Fin 3) (b ∈ Ioc 0 T) (x : Torus2),
      ENNReal.ofReal (b ^ ((((j : ℕ) : ℝ) + 0) / 2) *
        deterministicForceJetSize act (B b) (C b) x j)) ≤
      ENNReal.ofReal Kword * L * (ENNReal.ofReal Kforce * R) := by
    refine iSup_le fun j => iSup_le fun b => iSup_le fun hb => iSup_le fun x => ?_
    simpa only [add_zero] using (hTerminal b hb j (Nat.le_of_lt_succ j.isLt) x).trans
      (mul_le_mul' le_rfl (hForcing b hb))
  refine hCmp.trans ((mul_le_mul' le_rfl hPoint).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Kword),
    ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)), ENNReal.ofReal_ofNat]
  ac_rfl

section RegularHiggs

open MeasureTheory

private theorem le_rpow_unweight {t a y c : ℝ} (ht : 0 < t) (h : t ^ a * y ≤ c) :
    y ≤ c * t ^ (-a) := by
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).mpr (by rwa [mul_comm])

private theorem contDiffOn_deterministicHiggsForce (S : YMHSetting n 𝔤 V)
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

private theorem weakTrace_of_higgsPropagation (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {v₀ : TestDual V} {v : ℝ → Torus2 → V}
    (hv : IsCovHeatPropagation (higgsAct S) κ T B v₀ v) : HasWeakInitialTrace T v v₀ := by
  obtain ⟨w, hw, hw₀, hrep⟩ := hv.2.1
  intro φ
  have hN := (hw.2 0 ⟨le_rfl, hT.le⟩).mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
  have hFinite : ∀ᶠ s in 𝓝[Ioc 0 T] (0 : ℝ), negHolderNorm (-κ) (w s - w 0) ≠ ⊤ :=
    (hN.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < ⊤ by simp))).mono fun _ hs => hs.ne
  have hReal : Tendsto (fun s => (negHolderNorm (-κ) (w s - w 0)).toReal)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hN
  have hEval : Tendsto (fun s => (w s - w 0) φ) (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun s =>
      negNormOrderConst * (negHolderNorm (-κ) (w s - w 0)).toReal * cNorm 6 φ)
    · exact hFinite.mono fun s hs => norm_apply_le_negHolderNorm_mul_cNorm hκ hκ₂ hs φ
    · simpa only [mul_zero, zero_mul] using (hReal.const_mul negNormOrderConst).mul_const
        (cNorm 6 (φ : Torus2 → ℝ))
  have hLimit := hEval.add (tendsto_const_nhds (x := w 0 φ))
  rw [zero_add] at hLimit
  rw [← hw₀]
  refine hLimit.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [LinearMap.sub_apply, sub_add_cancel, hrep s hs φ]

omit [FiniteDimensional ℝ V] in
private theorem weakTrace_higgs_sub {T : ℝ} {u v : ℝ → Torus2 → V} {u₀ v₀ : TestDual V}
    (hu : HasWeakInitialTrace T u u₀) (hv : HasWeakInitialTrace T v v₀)
    (huSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hvSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => v z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) : HasWeakInitialTrace T (u - v) (u₀ - v₀) := by
  intro φ
  have hφLift : ContDiff ℝ (⊤ : ℕ∞) ((φ : Torus2 → ℝ) ∘ torusProj) := φ.2
  have hφ := continuous_of_continuous_comp_torusProj hφLift.continuous
  have hInt {f : ℝ → Torus2 → V}
      (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
        (Ioc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ioc 0 T) :
      Integrable (fun x => (φ : Torus2 → ℝ) x • f t x) :=
    (hφ.smul (continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hf ht).continuous)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  refine ((hu φ).sub (hv φ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [Pi.sub_apply, smul_sub] using
    (integral_sub (hInt huSmooth ht) (hInt hvSmooth ht)).symm

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem uniformZeroTrace_of_higgsDecay {T K γ : ℝ} (hγ : 0 < γ)
    {u : ℝ → Torus2 → V} (h : ∀ t ∈ Ioc 0 T, ∀ x, ‖u t x‖ ≤ K * t ^ γ) :
    HasUniformZeroInitialTrace T u := by
  have hPow : Tendsto (fun t : ℝ => t ^ γ) (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow hγ.ne'] using
      (Real.continuousAt_rpow_const 0 γ (.inr hγ.le)).tendsto.mono_left nhdsWithin_le_nhds
  have hLim : Tendsto (fun t : ℝ => ENNReal.ofReal (K * t ^ γ))
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero, mul_zero] using
      (ENNReal.continuous_ofReal.continuousAt (x := 0)).tendsto.comp (by
        simpa only [mul_zero] using hPow.const_mul K)
  refine tendsto_order.2 ⟨fun a ha => (not_lt_zero ha).elim, fun a ha => ?_⟩
  filter_upwards [self_mem_nhdsWithin, (tendsto_order.1 hLim).2 a ha] with t ht hta
  refine lt_of_le_of_lt (iSup_le fun x => ?_) hta
  simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (h t ht x)

private theorem exists_background_weighted_covDiv_le (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsDeterministicBackground S κ T B₀ B) :
    ∃ D : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ D := by
  let Q (i : Fin 2) := ⨆ t ∈ Ioc 0 T, ⨆ x : Torus2,
    ENNReal.ofReal (t ^ (1 + κ / 2)) *
      ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ₑ
  have hQ (i : Fin 2) : Q i ≠ ⊤ :=
    ((Finset.single_le_sum (f := Q) (fun _ _ => zero_le) (Finset.mem_univ i)).trans_lt
      hB.2.2).ne
  refine ⟨(Q 1).toReal + (Q 0).toReal, fun t ht x => ?_⟩
  have hD (i : Fin 2) : t ^ (1 + κ / 2) *
      ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ ≤ (Q i).toReal := by
    refine (ENNReal.ofReal_le_iff_le_toReal (hQ i)).mp ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm]
    exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup (fun y =>
      ENNReal.ofReal (t ^ (1 + κ / 2)) *
        ‖covD S.bracket (B t) i (fun z => curvature S (B t) z 0 1) y‖ₑ) x))
  rw [show (2 + κ) / 2 = 1 + κ / 2 by ring]
  refine (mul_le_mul_of_nonneg_left (norm_oneFormVal_le _) (Real.rpow_nonneg ht.1.le _)).trans ?_
  rw [mul_add, covDivCurvature_apply_zero, covDivCurvature_apply_one, norm_neg]
  exact add_le_add (hD 1) (hD 0)

private theorem background_curvNorm_one_lt_top (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsDeterministicBackground S κ T B₀ B) :
    curvNorm S B (fun t => curvature S (B t)) 0 T 1 < ⊤ := by
  let F := fun t => curvature S (B t)
  let Q := ⨆ t ∈ Ioc 0 T, ⨆ x : Torus2,
    ENNReal.ofReal (t ^ ((1 + κ) / 2)) * ‖F t x 0 1‖ₑ
  have hQ : Q ≠ ⊤ := hB.2.1.ne
  have hF (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      ‖F t x 0 1‖ ≤ Q.toReal * t ^ (-((1 + κ) / 2)) := by
    apply le_rpow_unweight ht.1
    refine (ENNReal.ofReal_le_iff_le_toReal hQ).mp ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm]
    exact le_iSup_of_le t (le_iSup_of_le ht
      (le_iSup (fun y => ENNReal.ofReal (t ^ ((1 + κ) / 2)) * ‖F t y 0 1‖ₑ) x))
  have hInt (a d : ℝ) (ha : -1 < a) (hd : 0 ≤ d) :
      (∫⁻ t in Ioc 0 T, ENNReal.ofReal (d * t ^ a)) ≠ ⊤ := by
    have hi : IntegrableOn (fun t : ℝ => d * t ^ a) (Ioc 0 T) := by
      simpa only [uIoc_of_le hT.le] using
        ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) ha).const_mul d).1
    exact ((hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioc
      fun t ht => mul_nonneg hd (Real.rpow_nonneg ht.1.le _))).1 hi.2).ne
  have hW (a t : ℝ) (ht : t ∈ Ioc 0 T) :
      weightedTwoFormSup S B F [] a 0 t ≤
        ENNReal.ofReal (Q.toReal * t ^ (a - (1 + κ) / 2)) := by
    simp only [weightedTwoFormSup, sub_zero, ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
    dsimp only [F]
    rw [twoFormNorm_twoFormDerivativeWord_curvature, covariantDerivativeWord]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left (hF t ht x) (Real.rpow_nonneg ht.1.le _)).trans_eq ?_
    rw [sub_eq_add_neg, Real.rpow_add ht.1]
    ring
  have hZero : curvNorm S B F 0 T 0 ≠ ⊤ := by
    rw [curvNorm_eq_Ioc]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, zero_div, covariantDerivativeWords,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ENNReal.add_ne_top]
    constructor
    · refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top
        (hInt (-κ) (Q.toReal ^ 2) (by linarith) (sq_nonneg _)) ?_)
      refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
      refine (ENNReal.rpow_le_rpow (hW (1 / 2) t ht) (by norm_num)).trans_eq ?_
      rw [show (1 : ℝ) / 2 - (1 + κ) / 2 = -κ / 2 by ring, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ht.1.le _)),
        mul_pow, ← Real.rpow_mul_natCast ht.1.le]
      norm_num
    · exact ne_top_of_le_ne_top
        (hInt (-((1 + κ) / 2)) Q.toReal (by linarith) ENNReal.toReal_nonneg)
        (setLIntegral_mono' measurableSet_Ioc fun t ht => by simpa only [zero_sub] using hW 0 t ht)
  obtain ⟨D, _, hD⟩ := exists_curvNorm_curvature_succ_le S 0
  have hOneAdd : 1 + curvNorm S B F 0 T 0 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hZero⟩
  exact (hD hT hT₁ hB.1.2.1).trans_lt (by
    simpa only [Nat.zero_add, pow_one] using
      (ENNReal.add_ne_top.2 ⟨hZero, ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hOneAdd) hZero⟩).lt_top)

private theorem forcedHiggs_sub_propagation (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {u v G : ℝ → Torus2 → V}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hu : IsClassicalSolOn (fun t f x => covLap (higgsAct S) (B t) f x + G t x) (Ioc 0 T) u)
    (hv : IsClassicalSolOn (fun t => covLap (higgsAct S) (B t)) (Ioc 0 T) v) :
    IsClassicalSolOn (fun t f x => covLap (higgsAct S) (B t) f x + G t x) (Ioc 0 T) (u - v) := by
  refine ⟨hu.1.sub hv.1, fun t ht x => ?_⟩
  have ht' : t ∈ Ioc 0 T := interior_subset ht
  have hLap := covLap_sub_of_contDiff (higgsAct S)
    (contDiff_torusLift_slice (hB.1.of_le (by simp)) ht')
    (contDiff_torusLift_slice (hu.1.of_le (by simp)) ht')
    (contDiff_torusLift_slice (hv.1.of_le (by simp)) ht')
  refine ((hu.2 t ht x).sub (hv.2 t ht x)).congr_deriv ?_
  change covLap (higgsAct S) (B t) (u t) x + G t x - covLap (higgsAct S) (B t) (v t) x =
    covLap (higgsAct S) (B t) (u t - v t) x + G t x
  rw [hLap, Pi.sub_apply]
  abel

omit [FiniteDimensional ℝ 𝔤] in
private theorem forceJetSize_at_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : Torus2 → OneFormVal 𝔤) (u : Torus2 → E) (x : Torus2) :
    deterministicForceJetSize act B u x 0 = ‖u x‖ := by
  simp [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord]

private theorem exists_higgsForce_size_le (S : YMHSetting n 𝔤 V)
    {κ T M P : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT₁ : T ≤ 1)
    (hM : 0 ≤ M) (hP : 0 ≤ P)
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V}
    (hSmooth : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (B t ∘ torusProj) ∧
      ContDiff ℝ 2 (C t ∘ torusProj) ∧ ContDiff ℝ 2 (H t ∘ torusProj))
    (hJets : ∀ j : ℕ, j ≤ 2 → ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      deterministicForceJetSize (oneFormAct S.bracket) (B t) (C t) x j ≤ M * t ^ (-(j : ℝ) / 2) ∧
      deterministicForceJetSize (higgsAct S) (B t) (H t) x j ≤ P * t ^ (-((j : ℝ) + κ) / 2)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      ‖deterministicHiggsForce S (B t) (C t) (H t) x‖ ≤ A * t ^ (-((1 + κ) / 2)) := by
  obtain ⟨D, hD, hForce⟩ := exists_deterministicForces_jetSize_le S
  refine ⟨D * (M * P + M ^ 2 * P + P ^ 3), by positivity, fun t ht x => ?_⟩
  have hJ : 0 ≤ deterministicForceJetSize (higgsAct S) (B t) (H t) x 1 := by
    apply List.sum_nonneg
    intro y hy
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hy
    exact norm_nonneg _
  obtain ⟨hBt, hCt, hHt⟩ := hSmooth t ht
  have h := (hForce hBt hCt hHt x).2.2.1
  simp only [forceJetSize_at_zero] at h
  have hC₀ := (hJets 0 (by decide) t ht x).1
  have hH₀ := (hJets 0 (by decide) t ht x).2
  have hH₁ := (hJets 1 (by decide) t ht x).2
  simp only [forceJetSize_at_zero, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one]
    at hC₀
  simp only [forceJetSize_at_zero, Nat.cast_zero, zero_add, neg_div] at hH₀
  simp only [Nat.cast_one, neg_div] at hH₁
  have hSq : t ^ (-(κ / 2)) ≤ t ^ (-((1 + κ) / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans hT₁) (by linarith)
  have hCube : (t ^ (-(κ / 2))) ^ 3 ≤ t ^ (-((1 + κ) / 2)) := by
    rw [← Real.rpow_mul_natCast ht.1.le]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans hT₁) (by norm_num; linarith)
  refine h.trans ?_
  calc
    _ ≤ D * (M * (P * t ^ (-((1 + κ) / 2))) + M ^ 2 * (P * t ^ (-(κ / 2))) +
        (P * t ^ (-(κ / 2))) ^ 3) := by gcongr
    _ = D * (M * P * t ^ (-((1 + κ) / 2)) + M ^ 2 * P * t ^ (-(κ / 2)) +
        P ^ 3 * (t ^ (-(κ / 2))) ^ 3) := by ring
    _ ≤ D * (M * P * t ^ (-((1 + κ) / 2)) + M ^ 2 * P * t ^ (-((1 + κ) / 2)) +
        P ^ 3 * t ^ (-((1 + κ) / 2))) := by gcongr
    _ = _ := by ring

private theorem continuityNorm_le_four_mul_linearHiggsNorm (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → V}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) :
    deterministicContinuityNorm (higgsAct S) B T κ u ≤
      4 * deterministicLinearHiggsNorm S B T κ u := by
  refine ((deterministicContinuityNorm_compare_pointwise_jets (a := κ)
    (higgsAct S) hT hB.1 hu).2).trans (mul_le_mul' le_rfl ?_)
  refine iSup_le fun j => iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_
  let p := t ^ ((((j : ℕ) : ℝ) + κ) / 2)
  have hp : 0 ≤ p := Real.rpow_nonneg ht.1.le _
  let N (w : List (Fin 2)) := ‖covariantDerivativeWord (higgsAct S) (B t) (u t) w x‖
  let W (w : List (Fin 2)) := ⨆ s ∈ Ioc (0 : ℝ) T,
    ENNReal.ofReal (s ^ ((((j : ℕ) : ℝ) + κ) / 2)) *
      ⨆ y : Torus2, ‖covariantDerivativeWord (higgsAct S) (B s) (u s) w y‖ₑ
  have hW (w : List (Fin 2)) : ENNReal.ofReal (p * N w) ≤ W w := by
    rw [ENNReal.ofReal_mul hp, show ENNReal.ofReal (N w) = _ from ofReal_norm _]
    exact le_iSup_of_le t (le_iSup_of_le ht (mul_le_mul' le_rfl
      (le_iSup (fun y => ‖covariantDerivativeWord (higgsAct S) (B t) (u t) w y‖ₑ) x)))
  have hSum (words : List (List (Fin 2))) :
      ENNReal.ofReal (p * (words.map N).sum) ≤ (words.map W).sum := by
    induction words with
    | nil => simp
    | cons w words ih =>
      have hn : 0 ≤ (words.map N).sum := List.sum_nonneg (by
        intro y hy
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
        exact norm_nonneg _)
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [ENNReal.ofReal_add (mul_nonneg hp (show 0 ≤ N w from norm_nonneg _)) (mul_nonneg hp hn)]
      exact add_le_add (hW w) ih
  exact (hSum (covariantDerivativeWords j)).trans (le_iSup
    (fun i : Fin 3 => ((covariantDerivativeWords (i : ℕ)).map fun w =>
      ⨆ s ∈ Ioc (0 : ℝ) T, ENNReal.ofReal (s ^ ((((i : ℕ) : ℝ) + κ) / 2)) *
        ⨆ y : Torus2, ‖covariantDerivativeWord (higgsAct S) (B s) (u s) w y‖ₑ).sum) j)

private theorem linearHiggsNorm_le_four_mul_of_jet_bound (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → V} {D : ℝ≥0∞}
    (h : ∀ (j : Fin 3) (t : ℝ), t ∈ Ioc 0 T → ∀ x : Torus2,
      ENNReal.ofReal (t ^ ((((j : ℕ) : ℝ) + κ) / 2) *
        deterministicForceJetSize (higgsAct S) (B t) (u t) x j) ≤ D) :
    deterministicLinearHiggsNorm S B T κ u ≤ 4 * D := by
  unfold deterministicLinearHiggsNorm
  refine iSup_le fun j => (List.sum_le_sum (g := fun _ => D) fun w hw => ?_).trans ?_
  · refine iSup_le fun t => iSup_le fun ht => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
      (Real.rpow_nonneg ht.1.le _))).trans (h j t ht x)
    apply List.single_le_sum _ _ (List.mem_map_of_mem hw)
    intro y hy
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    exact norm_nonneg _
  · have hLength : (covariantDerivativeWords (j : ℕ)).length ≤ 4 := by
      fin_cases j <;> decide
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    exact mul_le_mul' (by exact_mod_cast hLength) le_rfl

/-- Internal (L6877–6915). Subtract the two homogeneous Higgs propagations,
bound the resulting forcing by its terminal profile, and add the regular propagation. -/
theorem exists_regularHiggsContinuityNorm_le (S : YMHSetting n 𝔤 V) {κ r : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hr : 1 ≤ r) (hκr : 1 / r ≤ κ / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
        {H L Lreg : ℝ → Torus2 → V} {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
      IsDeterministicBackground S κ T B₀ B → IsDeterministicSystemSol S T B C H H₀ →
      IsHiggsDataSplit r H₀ h₀ Hrough₀ →
      IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ L →
      IsCovHeatPropagation (higgsAct S) κ T B (H₀ - Hrough₀) Lreg →
      deterministicContinuityNorm (higgsAct S) B T κ L < ⊤ →
      let F := fun t => curvature S (B t)
      let M := deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C
      let P := deterministicContinuityNorm (higgsAct S) B T κ H
      M < ⊤ → P < ⊤ →
      deterministicContinuityNorm (higgsAct S) B T κ (regularHiggs H L) ≤
        ENNReal.ofReal K * (1 + curvNorm S B F 0 T 1) ^ 2 *
          (ENNReal.ofReal (T ^ (κ / 2 - 1 / r)) * eLpNorm h₀ (ENNReal.ofReal r) volume +
            P * ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * M *
              (1 + ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * M) +
            ENNReal.ofReal (T ^ (1 - κ)) * P ^ 3) := by
  obtain ⟨Kreg, hKreg, hRegular⟩ := exists_deterministicLinearHiggsNorm_regular_le S
  obtain ⟨Kword, hKword, hWords⟩ := exists_scalar_zeroTrace_terminal_words_le S
  obtain ⟨Kforce, hKforce, hForce⟩ := exists_deterministicTerminalForces_le S hκ hκ'
  let K := 4 * (Kreg + 4 * (Kword * Kforce))
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro T hT hT₁ B₀ B C H L Lreg H₀ Hrough₀ h₀ hB hSol hSplit hL hLreg _ F M P hM hP
  have hFlow := hB.1.2.1
  obtain ⟨_, hC, hH, _, hHtrace⟩ := (isDeterministicSystemSol_iff_isExpanded S hFlow).mp hSol
  let act := higgsAct S
  let G (t : ℝ) := deterministicHiggsForce S (B t) (C t) (H t)
  let u := regularHiggs H L - Lreg
  have hR := forcedHiggs_sub_propagation S hFlow (G := G) hH hL.1
  have hu := forcedHiggs_sub_propagation S hFlow hR hLreg.1
  have hUsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ) := hu.1
  have hG := contDiffOn_deterministicHiggsForce S hFlow.1 hC.1 hH.1
  have hκ₂ : κ ≤ 2 := by linarith
  have huTrace : HasWeakInitialTrace T u (0 : TestDual V) := by
    have hTrace := weakTrace_higgs_sub (weakTrace_higgs_sub hHtrace
      (weakTrace_of_higgsPropagation S hκ hκ₂ hT hL) hH.1 hL.1.1)
      (weakTrace_of_higgsPropagation S hκ hκ₂ hT hLreg) hR.1 hLreg.1.1
    simpa only [u, regularHiggs, sub_self] using hTrace
  have hSmooth (t : ℝ) (ht : t ∈ Ioc 0 T) : ContDiff ℝ 1 (B t ∘ torusProj) ∧
      ContDiff ℝ 2 (C t ∘ torusProj) ∧ ContDiff ℝ 2 (H t ∘ torusProj) :=
    ⟨contDiff_torusLift_slice (hFlow.1.of_le (by simp)) ht,
      contDiff_torusLift_slice (hC.1.of_le (by simp)) ht,
      contDiff_torusLift_slice (hH.1.of_le (by simp)) ht⟩
  have hJets (j : ℕ) (hj : j ≤ 2) (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      deterministicForceJetSize (oneFormAct S.bracket) (B t) (C t) x j ≤
        M.toReal * t ^ (-(j : ℝ) / 2) ∧
      deterministicForceJetSize act (B t) (H t) x j ≤ P.toReal * t ^ (-((j : ℝ) + κ) / 2) := by
    refine ⟨?_, deterministicJet_le_of_continuityNorm_ne_top act hT hFlow.1 hH.1 hP.ne hj ht x⟩
    simpa only [add_zero] using
      deterministicJet_le_of_continuityNorm_ne_top (oneFormAct S.bracket) hT hFlow.1 hC.1
        hM.ne hj ht x
  have huSize : ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Ioc 0 T, ∀ x, ‖u t x‖ ≤ D * t ^ (-(κ / 2)) := by
    obtain ⟨A, hA⟩ := hL.2.2
    obtain ⟨D, hD⟩ := hLreg.2.2
    refine ⟨P.toReal + (max A 0 + max D 0), by positivity, fun t ht x => ?_⟩
    have hHt : ‖H t x‖ ≤ P.toReal * t ^ (-(κ / 2)) := by
      simpa only [Nat.cast_zero, zero_add, neg_div, forceJetSize_at_zero] using
        (hJets 0 (by decide) t ht x).2
    have hLt := le_rpow_unweight ht.1 ((hA t ht x).trans (le_max_left A 0))
    have hLrt := le_rpow_unweight ht.1 ((hD t ht x).trans (le_max_left D 0))
    exact ((norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add hHt hLt)) hLrt)).trans_eq (by ring)
  obtain ⟨D, hD, hSize⟩ := huSize
  obtain ⟨A, hA, hGsize⟩ := exists_higgsForce_size_le S hκ hκ' hT₁
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hSmooth hJets
  obtain ⟨E, _, hDecay⟩ := exists_deterministicForcedHiggs_uniformDecay_of_weakZero S
    hκ hκ' hT hT₁ (β := (1 + κ) / 2) (by linarith) (by linarith) hD hA
    hB hu hG huTrace hSize hGsize
  have huZero := uniformZeroTrace_of_higgsDecay (lt_min (by linarith) (by linarith)) hDecay
  have hTerminal := hWords hT hT₁ hFlow hu hG huZero
    (background_curvNorm_one_lt_top S hκ' hT hT₁ hB)
  let Q := (1 + curvNorm S B F 0 T 1) ^ 2
  let Rreg := ENNReal.ofReal (T ^ (κ / 2 - 1 / r)) * eLpNorm h₀ (ENNReal.ofReal r) volume
  let Rforce := P * ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * M *
      (1 + ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * M) + ENNReal.ofReal (T ^ (1 - κ)) * P ^ 3
  have hForcing (b : ℝ) (hb : b ∈ Ioc 0 T) :
      ENNReal.ofReal (b ^ (κ / 2)) * terminalForcingNorm act B G 0 b 2 ≤
        ENNReal.ofReal Kforce * Rforce := by
    have hb₀ := hb.1
    have hSlab : Ioo (0 : ℝ) b ⊆ Ioc 0 T := fun _ ht => ⟨ht.1, ht.2.le.trans hb.2⟩
    have hBound := (hForce (a := 0) (b := b) (M := M.toReal) (P := P.toReal) le_rfl hb₀
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg (fun t ht => hSmooth t (hSlab ht))
      (fun j hj t ht x => hJets j hj t (hSlab ht) x)).2
    let profile (t : ℝ) := P.toReal * t ^ (1 / 2 : ℝ) * M.toReal *
      (1 + t ^ (1 / 2 : ℝ) * M.toReal) + t ^ (1 - κ) * P.toReal ^ 3
    have hProfile : ENNReal.ofReal (profile T) = Rforce := by
      simp (disch := positivity) only [profile, Rforce, ENNReal.ofReal_mul, ENNReal.ofReal_add,
        ENNReal.ofReal_pow, ENNReal.ofReal_toReal hM.ne, ENNReal.ofReal_toReal hP.ne,
        ENNReal.ofReal_one]
    refine (mul_le_mul' le_rfl hBound).trans ?_
    rw [← hProfile, ENNReal.ofReal_mul hKforce.le, ← mul_left_comm,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hb₀.le _)]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have hHalf : b ^ (κ / 2) * b ^ ((1 - κ) / 2) = b ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hb₀, show κ / 2 + (1 - κ) / 2 = 1 / 2 by ring]
    have hOne : b ^ (κ / 2) * b ^ (1 - κ / 2) = b := by
      rw [← Real.rpow_add hb₀, show κ / 2 + (1 - κ / 2) = 1 by ring, Real.rpow_one]
    have hCubic : b ^ (κ / 2) * b ^ (1 - 3 * κ / 2) = b ^ (1 - κ) := by
      rw [← Real.rpow_add hb₀, show κ / 2 + (1 - 3 * κ / 2) = 1 - κ by ring]
    have hSquare : b ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) = b := by
      rw [← Real.rpow_add hb₀, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    calc
      _ = profile b := by
        dsimp only [profile]
        linear_combination
          M.toReal * P.toReal * hHalf + M.toReal ^ 2 * P.toReal * (hOne - hSquare) +
            P.toReal ^ 3 * hCubic
      _ ≤ profile T := by
        have hp := Real.rpow_le_rpow hb₀.le hb.2 (show 0 ≤ (1 / 2 : ℝ) by norm_num)
        have hq := Real.rpow_le_rpow hb₀.le hb.2 (show 0 ≤ 1 - κ by linarith)
        dsimp only [profile]
        gcongr
  have hRemainder : deterministicLinearHiggsNorm S B T κ u ≤
      4 * (ENNReal.ofReal Kword * Q * (ENNReal.ofReal Kforce * Rforce)) := by
    refine linearHiggsNorm_le_four_mul_of_jet_bound S fun j b hb x => ?_
    have hj := hTerminal b hb 2 (by decide) j (Nat.le_of_lt_succ j.isLt) x
    rw [add_div, Real.rpow_add hb.1, mul_comm (b ^ (((j : ℕ) : ℝ) / 2)) (b ^ (κ / 2)),
      mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg hb.1.le (κ / 2))]
    calc
      _ ≤ ENNReal.ofReal (b ^ (κ / 2)) *
          (ENNReal.ofReal Kword * Q * terminalForcingNorm act B G 0 b 2) :=
        mul_le_mul' le_rfl hj
      _ = ENNReal.ofReal Kword * Q *
          (ENNReal.ofReal (b ^ (κ / 2)) * terminalForcingNorm act B G 0 b 2) := by ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl (hForcing b hb)
  have hRegBound : deterministicLinearHiggsNorm S B T κ Lreg ≤ ENNReal.ofReal Kreg * Q * Rreg := by
    have he := hRegular hκ hκ' hT hT₁ hr hκr hFlow (exists_background_weighted_covDiv_le S hB)
      hSplit.1 hSplit.2.1 hLreg
    refine he.trans_eq ?_
    rw [ENNReal.ofReal_mul hKreg.le]
    dsimp only [Q, Rreg]
    ac_rfl
  have hAdd := deterministicLinearHiggsNorm_add_le (κ := κ) S hT hFlow hLreg.1.1 hUsmooth
  have hEq : Lreg + u = regularHiggs H L := by dsimp only [u]; abel
  rw [hEq] at hAdd
  simp only [add_assoc]
  change deterministicContinuityNorm act B T κ (regularHiggs H L) ≤
    ENNReal.ofReal K * Q * (Rreg + Rforce)
  calc
    _ ≤ 4 * deterministicLinearHiggsNorm S B T κ (regularHiggs H L) :=
      continuityNorm_le_four_mul_linearHiggsNorm S hT hFlow hR.1
    _ ≤ 4 * (ENNReal.ofReal Kreg * Q * Rreg +
        4 * (ENNReal.ofReal Kword * Q * (ENNReal.ofReal Kforce * Rforce))) :=
      mul_le_mul' le_rfl (hAdd.trans (add_le_add hRegBound hRemainder))
    _ ≤ _ := by
      simp (disch := positivity) only [K, ENNReal.ofReal_mul, ENNReal.ofReal_add,
        ENNReal.ofReal_ofNat]
      calc
        _ = 4 * (Q * (ENNReal.ofReal Kreg * Rreg +
            (4 * (ENNReal.ofReal Kword * ENNReal.ofReal Kforce)) * Rforce)) := by ring
        _ ≤ 4 * (Q * ((ENNReal.ofReal Kreg + 4 *
            (ENNReal.ofReal Kword * ENNReal.ofReal Kforce)) * (Rreg + Rforce))) := by
          refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
          rw [mul_add _ Rreg Rforce]
          exact add_le_add (mul_le_mul' le_self_add le_rfl) (mul_le_mul' le_add_self le_rfl)
        _ = _ := by ring

end RegularHiggs

end YangMillsGlobal.Proofs

end
