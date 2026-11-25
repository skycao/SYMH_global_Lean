module

public import YangMillsGlobal.LocalTheory.LocalDataDifference
public import YangMillsGlobal.LocalTheory.LocalFixedPoint

import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.LocalTheory.DeterministicConnectionBlocks
import YangMillsGlobal.LocalTheory.DeterministicHiggsBlocks
import YangMillsGlobal.LocalTheory.DeterministicLinearBlock
import YangMillsGlobal.LocalTheory.DeterministicWitness
import YangMillsGlobal.LocalTheory.FixedPoint
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.WeightedSpaces

/-!
# Convergence of the local fixed points

Cutoff fixed points with a common §8.2 deterministic pair are Cauchy on the supported
§8.5 ball. Their four reconstructed components converge in the sequence norms, and
the remainders have uniform sequence and reconstruction bounds, conditional on the
three G7 row bounds. See `Yang-Mills_Global.tex` L9218–9235 and L10575–10652.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem localMain_timePower_add {T : ℝ} (hT : 0 < T) (a b : ℝ) :
    ENNReal.ofReal (T ^ (a + b)) = ENNReal.ofReal (T ^ a) * ENNReal.ofReal (T ^ b) := by
  rw [Real.rpow_add hT, ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)]

private theorem localMain_timePower_le {T a b : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1)
    (hab : b ≤ a) : ENNReal.ofReal (T ^ a) ≤ ENNReal.ofReal (T ^ b) :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT hT₁ hab)


private theorem localMain_exponent_closure {g ϰ K Cs Cc : ℝ}
    (hϰ : 0 < ϰ) (hϰg : ϰ < g) (hgap : 4 * ϰ < 1 / 2 - g)
    (hl : lambda1Of ϰ ≤ ϰ / 16) (hd : 3 * deltaLossOf ϰ ≤ ϰ / 16)
    (hK : 0 ≤ K) (hCs : 0 < Cs) (hCc : 0 < Cc) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ T : ℝ, 0 < T → T ≤ τ →
      ∀ ξ h R R' Y : ℝ≥0∞,
        ξ ≤ ENNReal.ofReal (T ^ (-lambda1Of ϰ)) →
        h ≤ ENNReal.ofReal K * ENNReal.ofReal (T ^ (-g - 3 * deltaLossOf ϰ)) →
        R ≤ 8 * ENNReal.ofReal (T ^ (-g - ϰ)) →
        R' ≤ 8 * ENNReal.ofReal (T ^ (-g - ϰ)) →
        Y ≤ 2 * ENNReal.ofReal (T ^ (-g - ϰ)) →
        ENNReal.ofReal Cs * mainSelfMapBound T ϰ ξ h R Y ≤
            ENNReal.ofReal (T ^ (-g - ϰ)) ∧
          ENNReal.ofReal Cc * contractionFactor T ϰ ξ h R R' ≤ ENNReal.ofReal (1 / 2) := by
  have timePowerSmall {e M a : ℝ} (he : 0 < e) (hM : 0 < M)
      (ha : 0 < a) : ∃ τ : ℝ, 0 < τ ∧ ∀ T : ℝ, 0 < T → T ≤ τ →
        ENNReal.ofReal M * ENNReal.ofReal (T ^ e) ≤ ENNReal.ofReal a := by
    refine ⟨(a / M) ^ e⁻¹, by positivity, fun T hT hτ => ?_⟩
    rw [← ENNReal.ofReal_mul hM.le]
    apply ENNReal.ofReal_le_ofReal
    have hp := (Real.rpow_le_rpow hT.le hτ he.le).trans_eq
      (Real.rpow_inv_rpow (div_nonneg ha.le hM.le) he.ne')
    exact (mul_le_mul_of_nonneg_left hp hM.le).trans_eq (mul_div_cancel₀ a hM.ne')
  let l := lambda1Of ϰ
  let d := 3 * deltaLossOf ϰ
  let b := -g - ϰ
  let e := ϰ / 2
  -- The self-map terms gain e relative to the radius, and the contraction terms gain e.
  let M := K + 20
  have hM : 0 < M := by dsimp [M]; positivity
  let Ks := 1 + M + 8 * M + 9 * M ^ 2 + M + M
  let Kc := 1 + M + 3 * M ^ 2 + 1 + 1
  obtain ⟨τs, hτs, hs⟩ := timePowerSmall (e := e)
    (M := Cs * Ks) (a := 1) (half_pos hϰ) (by dsimp [Ks]; positivity) zero_lt_one
  obtain ⟨τc, hτc, hc⟩ := timePowerSmall (e := e)
    (M := Cc * Kc) (a := 1 / 2) (half_pos hϰ) (by dsimp [Kc]; positivity) (by norm_num)
  refine ⟨min 1 (min τs τc), lt_min zero_lt_one (lt_min hτs hτc), ?_⟩
  intro T hT hτ ξ h R R' Y hξ hh hR hR' hY
  have hT₁ := hτ.trans (min_le_left _ _)
  let P (a : ℝ) := ENNReal.ofReal (T ^ a)
  have hP (a b : ℝ) : P (a + b) = P a * P b := localMain_timePower_add hT a b
  have hmono {a b : ℝ} (hab : b ≤ a) : P a ≤ P b :=
    localMain_timePower_le hT hT₁ hab
  have hzero : P 0 = 1 := by simp [P]
  have hl₀ : 0 ≤ l := sq_nonneg ϰ
  have hd₀ : 0 ≤ d := mul_nonneg (by norm_num) (pow_nonneg hϰ.le _)
  have hweight : P (1 / 2) * P b ≤ 1 := by
    rw [← hP, ← hzero]
    exact hmono (by dsimp [b]; linarith)
  have hR₁ : P (1 / 2) * R ≤ 8 := by
    calc
      _ ≤ P (1 / 2) * (8 * P b) := mul_le_mul_right hR _
      _ = 8 * (P (1 / 2) * P b) := by ring
      _ ≤ 8 := by simpa using mul_le_mul_right hweight (8 : ℝ≥0∞)
  have hR₂ : P (1 / 2) * R' ≤ 8 := by
    calc
      _ ≤ P (1 / 2) * (8 * P b) := mul_le_mul_right hR' _
      _ = 8 * (P (1 / 2) * P b) := by ring
      _ ≤ 8 := by simpa using mul_le_mul_right hweight (8 : ℝ≥0∞)
  have hY₁ : P (1 / 2) * Y ≤ 2 := by
    calc
      _ ≤ P (1 / 2) * (2 * P b) := mul_le_mul_right hY _
      _ = 2 * (P (1 / 2) * P b) := by ring
      _ ≤ 2 := by simpa using mul_le_mul_right hweight (2 : ℝ≥0∞)
  have hone : 1 ≤ P (-g - d) := by
    rw [← hzero]
    exact hmono (by linarith)
  have hξg : ξ ≤ P (-g - d) := hξ.trans (hmono (by linarith))
  have hMrep : ENNReal.ofReal M = ENNReal.ofReal K + 20 := by
    rw [show M = K + 20 from rfl, ENNReal.ofReal_add hK (by norm_num)]
    norm_num
  let m := ENNReal.ofReal M
  have hgroup {x : ℝ≥0∞} (hx : x ≤ 20) : h + x ≤ m * P (-g - d) := by
    change _ ≤ ENNReal.ofReal M * _
    rw [hMrep, add_mul]
    exact add_le_add hh (hx.trans (by simpa using mul_le_mul_right hone (20 : ℝ≥0∞)))
  have hhR : h + P (1 / 2) * R ≤ m * P (-g - d) := hgroup (hR₁.trans (by norm_num))
  have hhRY : h + P (1 / 2) * R + P (1 / 2) * Y ≤ m * P (-g - d) := by
    rw [add_assoc]
    exact hgroup ((add_le_add hR₁ hY₁).trans (by norm_num))
  have hξR : ξ + P (1 / 2) * R ≤ 9 * P (-l) := by
    have h := hmono (a := 0) (b := -l) (neg_nonpos.mpr hl₀)
    rw [hzero] at h
    calc
      _ ≤ P (-l) + 8 * P (-l) :=
        add_le_add hξ (hR₁.trans (by simpa using mul_le_mul_right h (8 : ℝ≥0∞)))
      _ = _ := by ring
  have hhξRR : h + ξ + P (1 / 2) * (R + R') ≤ m * P (-g - d) := by
    rw [mul_add, add_assoc]
    change _ ≤ ENNReal.ofReal M * _
    rw [hMrep, add_mul]
    refine add_le_add hh ((add_le_add hξg le_rfl).trans ?_)
    have h16 : P (1 / 2) * R + P (1 / 2) * R' ≤ 16 :=
      (add_le_add hR₁ hR₂).trans (by norm_num)
    calc
      P (-g - d) + (P (1 / 2) * R + P (1 / 2) * R') ≤
          P (-g - d) + 16 * P (-g - d) :=
        add_le_add le_rfl (h16.trans (by simpa using mul_le_mul_right hone (16 : ℝ≥0∞)))
      _ ≤ 20 * P (-g - d) := by
        calc
          _ = (1 + 16) * P (-g - d) := by ring
          _ ≤ _ := mul_le_mul_left (by norm_num) _
  have hhξR : h + ξ + P (1 / 2) * R ≤ m * P (-g - d) :=
    (add_le_add le_rfl (mul_le_mul_right (le_self_add : R ≤ R + R') _)).trans hhξRR
  have hhRR : h + P (1 / 2) * (R + R') ≤ m * P (-g - d) :=
    (add_le_add (le_self_add : h ≤ h + ξ) le_rfl).trans hhξRR
  let a : ℝ := 1 / 2 - l
  have hs₁ : P a * ξ ^ 3 ≤ P (b + e) := by
    calc
      _ ≤ P a * P (-l) ^ 3 := by gcongr
      _ = P (a + -l + -l + -l) := by simp only [hP]; ring
      _ ≤ _ := hmono (by dsimp only [a, b, e]; linarith)
  have hs₂ : P (-l) * ξ * (h + P (1 / 2) * R + P (1 / 2) * Y) ≤ m * P (b + e) := by
    calc
      _ ≤ P (-l) * P (-l) * (m * P (-g - d)) := by gcongr
      _ = m * P (-l + -l + (-g - d)) := by simp only [hP]; ring
      _ ≤ _ := mul_le_mul_right (hmono (by dsimp only [b, e]; linarith)) _
  have hs₃ : P a * R * (h + P (1 / 2) * R) ≤ 8 * m * P (b + e) := by
    calc
      _ ≤ P a * (8 * P b) * (m * P (-g - d)) := by gcongr
      _ = 8 * m * P (a + b + (-g - d)) := by simp only [hP]; ring
      _ ≤ _ := mul_le_mul_right (hmono (by dsimp only [a, b, e]; linarith)) _
  have hs₄ : P a * (ξ + P (1 / 2) * R) * (h + ξ + P (1 / 2) * R) ^ 2 ≤
      9 * m ^ 2 * P (b + e) := by
    calc
      _ ≤ P a * (9 * P (-l)) * (m * P (-g - d)) ^ 2 := by gcongr
      _ = 9 * m ^ 2 * P (a + -l + (-g - d) + (-g - d)) := by simp only [hP]; ring
      _ ≤ _ := mul_le_mul_right (hmono (by dsimp only [a, b, e]; linarith)) _
  have hs₅ : P a * (h + ξ + P (1 / 2) * R) ≤ m * P (b + e) := by
    calc
      _ ≤ P a * (m * P (-g - d)) := by gcongr
      _ = m * P (a + (-g - d)) := by simp only [hP]; ring
      _ ≤ _ := mul_le_mul_right (hmono (by dsimp only [a, b, e]; linarith)) _
  have hs₆ : P a * ξ ^ 2 * (h + P (1 / 2) * R) ≤ m * P (b + e) := by
    calc
      _ ≤ P a * P (-l) ^ 2 * (m * P (-g - d)) := by gcongr
      _ = m * P (a + -l + -l + (-g - d)) := by simp only [hP]; ring
      _ ≤ _ := mul_le_mul_right (hmono (by dsimp only [a, b, e]; linarith)) _
  have hc₁ : P (-l) * ξ * P (1 / 2) ≤ P e := by
    calc
      _ ≤ P (-l) * P (-l) * P (1 / 2) := by gcongr
      _ = P (-l + -l + 1 / 2) := by simp only [hP]
      _ ≤ _ := hmono (by dsimp only [e]; linarith)
  have hc₂ : P a * (h + P (1 / 2) * (R + R')) ≤ m * P e := by
    calc
      _ ≤ P a * (m * P (-g - d)) := by gcongr
      _ = m * P (a + (-g - d)) := by simp only [hP]; ring
      _ ≤ _ := mul_le_mul_right (hmono (by dsimp only [a, e]; linarith)) _
  have hc₃ : 3 * P a * P (1 / 2) * (h + ξ + P (1 / 2) * (R + R')) ^ 2 ≤
      3 * m ^ 2 * P e := by
    calc
      _ ≤ 3 * P a * P (1 / 2) * (m * P (-g - d)) ^ 2 := by gcongr
      _ = 3 * m ^ 2 * P (a + 1 / 2 + (-g - d) + (-g - d)) := by simp only [hP]; ring
      _ ≤ _ := mul_le_mul_right (hmono (by dsimp only [a, e]; linarith)) _
  have hc₄ : P a * P (1 / 2) ≤ P e := by
    rw [← hP]
    exact hmono (by dsimp only [a, e]; linarith)
  have hc₅ : P a * ξ ^ 2 * P (1 / 2) ≤ P e := by
    calc
      _ ≤ P a * P (-l) ^ 2 * P (1 / 2) := by gcongr
      _ = P (a + -l + -l + 1 / 2) := by simp only [hP]; ring
      _ ≤ _ := hmono (by dsimp only [a, e]; linarith)
  have hs' : ENNReal.ofReal (Cs * Ks) * P e ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using
      hs T hT (hτ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hc' : ENNReal.ofReal (Cc * Kc) * P e ≤ ENNReal.ofReal (1 / 2) :=
    hc T hT (hτ.trans ((min_le_right _ _).trans (min_le_right _ _)))
  constructor
  · calc
      _ ≤ ENNReal.ofReal Cs *
          (P (b + e) + m * P (b + e) + 8 * m * P (b + e) +
            9 * m ^ 2 * P (b + e) + m * P (b + e) + m * P (b + e)) :=
        mul_le_mul_right (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          hs₁ hs₂) hs₃) hs₄) hs₅) hs₆) _
      _ = P b * (ENNReal.ofReal (Cs * Ks) * P e) := by
        simp (disch := positivity) only [Ks, m, ENNReal.ofReal_mul, ENNReal.ofReal_add,
          ENNReal.ofReal_pow, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, hP]
        ring
      _ ≤ P b := by simpa using mul_le_mul_right hs' (P b)
  · calc
      _ ≤ ENNReal.ofReal Cc * (P e + m * P e + 3 * m ^ 2 * P e + P e + P e) :=
        mul_le_mul_right
          (add_le_add (add_le_add (add_le_add (add_le_add hc₁ hc₂) hc₃) hc₄) hc₅) _
      _ = ENNReal.ofReal (Cc * Kc) * P e := by
        simp (disch := positivity) only [Kc, m, ENNReal.ofReal_mul, ENNReal.ofReal_add,
          ENNReal.ofReal_pow, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        ring
      _ ≤ _ := hc'

private theorem localMain_eventually_small {g : ℝ} (hg : 0 < g) (hg' : g < 1 / 2) :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), 0 < ϰ ∧ ϰ < 1 / 64 ∧ ϰ < g ∧
      4 * ϰ < 1 / 2 - g := by
  have h : (0 : ℝ) < min (1 / 64) (min g ((1 / 2 - g) / 4)) :=
    lt_min (by norm_num) (lt_min hg (by linarith))
  filter_upwards [Ioo_mem_nhdsGT h] with ϰ hϰ
  obtain ⟨h₁, h₂, h₃⟩ := lt_min_iff.mp hϰ.2 |>.imp_right lt_min_iff.mp
  exact ⟨hϰ.1, h₁, h₂, by linarith⟩

omit [FiniteDimensional ℝ 𝔤] in
private theorem localMain_solNorm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤) {T α α' η η' : ℝ}
    (hT : T ≤ 1) (hα : α ≤ α') (hη : η ≤ η') (φ : ℕ → ℝ → Torus2 → E) :
    solNorm act B T α η φ ≤ solNorm act B T α' η' φ := by
  refine (solNorm_le_iff α η φ).mpr fun j hj => ?_
  calc
    _ ≤ solBlockNorm act B T α' η ((2 : ℝ) ^ j) (φ j) :=
      solBlockNorm_mono_alpha η _ _ hα (one_le_pow₀ (by norm_num))
    _ ≤ solBlockNorm act B T α' η' ((2 : ℝ) ^ j) (φ j) :=
      solBlockNorm_mono_eta α' _ _ hη hT
    _ ≤ _ := (solNorm_le_iff α' η' φ).mp le_rfl j hj

private theorem localMain_quadratic_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (D : EnhancedData 𝔤 V) :
    let α := 1 - 2 * kappaOf ϰ
    let ξ := enhancedDataSize S B ϰ T D
    solNorm (oneFormAct S.bracket) B T α 0 D.ansatz.quadraticConn ≤ ξ ^ 2 ∧
      solNorm (oneFormAct S.bracket) B T α 0 D.ansatz.quadraticHiggsCurrent ≤ ξ ^ 2 ∧
      solNorm (higgsAct S) B T α 0 D.ansatz.quadraticMixed ≤ ξ ^ 2 := by
  intro α ξ
  have hQuad (x : ℝ≥0∞) (hx : x ^ (1 / 2 : ℝ) ≤ ξ) : x ≤ ξ ^ 2 := by
    have h := pow_le_pow_left' hx 2
    rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at h
  refine ⟨hQuad _ ?_, hQuad _ ?_, hQuad _ ?_⟩ <;> dsimp [ξ, α, enhancedDataSize]
  · exact (le_add_left le_rfl).trans (le_self_add.trans (le_self_add.trans
      (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))))
  · exact (le_add_left le_rfl).trans (le_self_add.trans
      (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))))
  · exact (le_add_left le_rfl).trans
      (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))

-- This is the deterministic part of T6, chosen before any cutoff or enhanced data.
private theorem localMain_deterministic_witness (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ in 𝓝[>] (2 : ℝ), ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ χ ∈ dyadicCutoffClass, ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ K : ℝ, 0 < K ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V}
          {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
          0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q → IsCovHeatKernel (higgsAct S) T B p →
          IsHiggsDataSplit (rOf ϰ) H₀ h₀ Hrough₀ →
          let κ := kappaOf ϰ
          let A := eLpNorm h₀ (ENNReal.ofReal (rOf ϰ)) volume
          let Rr := covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀
          max A Rr ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)) →
          ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V),
            IsDeterministicSystemSol S T B C H H₀ ∧
            deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
            deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ ∧
            (∃ v : ℝ → Torus2 → V,
              IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T B H₀ v) ∧
            ∀ v : ℝ → Torus2 → V,
              IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T B H₀ v →
              detBlockSize S B T ϰ (deterministicConnBlocks S B q χ C H)
                  (deterministicHiggsBlocks S B p χ C H v) ≤
                ENNReal.ofReal (14 * K) * ENNReal.ofReal (T ^ (-3 * deltaLossOf ϰ)) * (A + Rr) := by
  have absorbForces {T κ δ g K a : ℝ}
      (hT : 0 < T) (hT₁ : T ≤ 1) (hδ : 0 ≤ δ) (hpar : 0 ≤ 1 - κ - 3 * δ - 2 * g)
      (hK : 0 ≤ K) (ha : 0 ≤ a) (hdata : a ≤ 2 * T ^ (-g)) :
      let b := T ^ (-δ)
      let s := K * b * T ^ (1 / 2 - κ) * a ^ 2
      let h := K * b * a
      (T ^ (1 / 2 : ℝ) *
          (s * h + T ^ (1 / 2 : ℝ) * s ^ 2 * h + T ^ (1 / 2 - κ) * h ^ 3) ≤
        (4 * K ^ 2 + 20 * K ^ 3) * a) ∧
      (T ^ κ * s ^ 2 + T ^ (1 / 2 + κ) * s ^ 3 + h ^ 2 + T ^ (1 / 2 : ℝ) * s * h ^ 2 ≤
        (5 * K ^ 2 + 20 * K ^ 3) * (b ^ 2 * a ^ 2)) := by
    intro b s h
    have hp (e : ℝ) : 0 ≤ T ^ e := Real.rpow_nonneg hT.le _
    have hb : 1 ≤ b := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT hT₁ (neg_nonpos.mpr hδ)
    have hb₀ : 0 ≤ b := zero_le_one.trans hb
    have hs : 0 ≤ s := by dsimp [s]; positivity
    have hh : 0 ≤ h := by dsimp [h]; positivity
    have hmul (e : ℝ) (m : ℕ) : (T ^ e) ^ m = T ^ (e * m) := by
      rw [Real.rpow_mul hT.le, Real.rpow_natCast]
    have hhalf : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 - κ) = T ^ (1 - κ) := by
      rw [← Real.rpow_add hT]
      congr 1
      ring
    have hsq : T ^ κ * (T ^ (1 / 2 - κ)) ^ 2 = T ^ (1 - κ) := by
      rw [hmul, ← Real.rpow_add hT]
      congr 1
      push_cast
      ring
    let z := T ^ (1 - κ) * a ^ 2
    have hz : 0 ≤ z := by dsimp [z]; positivity
    have hz₃ : z * b ^ 3 ≤ 4 := by
      calc
        z * b ^ 3 ≤ (T ^ (1 - κ) * (2 * T ^ (-g)) ^ 2) * b ^ 3 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hdata 2) (hp _)) (pow_nonneg hb₀ _)
        _ = 4 * (T ^ (1 - κ) * (T ^ (-δ)) ^ 3 * (T ^ (-g)) ^ 2) := by
          dsimp [b]
          ring
        _ = 4 * T ^ (1 - κ - 3 * δ - 2 * g) := by
          rw [hmul, hmul, ← Real.rpow_add hT, ← Real.rpow_add hT]
          congr 2
          push_cast
          ring
        _ ≤ 4 := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (Real.rpow_le_one hT.le hT₁ hpar) (by norm_num : 0 ≤ (4 : ℝ))
    have hz_le (m : ℕ) (hm : m ≤ 3) : z * b ^ m ≤ 4 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hm) hz).trans hz₃
    have hz₀ : z ≤ 4 := by simpa only [pow_zero, mul_one] using hz_le 0 (by decide)
    have hz₁ : z * b ≤ 4 := by simpa only [pow_one] using hz_le 1 (by decide)
    have hts : T ^ (1 / 2 : ℝ) * s ≤ 4 * K := by
      calc
        _ = K * (z * b) := by
          dsimp [s, z]
          rw [← hhalf]
          ring
        _ ≤ _ := by simpa only [mul_comm 4 K] using mul_le_mul_of_nonneg_left hz₁ hK
    have hhiggs₁ : T ^ (1 / 2 : ℝ) * s * h ≤ 4 * K ^ 2 * a := by
      calc
        _ = (K ^ 2 * a) * (z * b ^ 2) := by
          dsimp [s, h, z]
          rw [← hhalf]
          ring
        _ ≤ (K ^ 2 * a) * 4 :=
          mul_le_mul_of_nonneg_left (hz_le 2 (by decide)) (by positivity)
        _ = _ := by ring
    have hhiggs₂ : T ^ (1 / 2 : ℝ) * (T ^ (1 / 2 : ℝ) * s ^ 2 * h) ≤ 16 * K ^ 3 * a := by
      calc
        _ = (T ^ (1 / 2 : ℝ) * s) * (T ^ (1 / 2 : ℝ) * s * h) := by ring
        _ ≤ (4 * K) * (4 * K ^ 2 * a) :=
          mul_le_mul hts hhiggs₁ (by positivity) (by positivity)
        _ = _ := by ring
    have hhiggs₃ : T ^ (1 / 2 : ℝ) * (T ^ (1 / 2 - κ) * h ^ 3) ≤ 4 * K ^ 3 * a := by
      calc
        _ = (K ^ 3 * a) * (z * b ^ 3) := by
          dsimp [h, z]
          rw [← hhalf]
          ring
        _ ≤ (K ^ 3 * a) * 4 := mul_le_mul_of_nonneg_left hz₃ (by positivity)
        _ = _ := by ring
    have hconn₁ : T ^ κ * s ^ 2 ≤ 4 * K ^ 2 * (b ^ 2 * a ^ 2) := by
      calc
        _ = (K ^ 2 * (b ^ 2 * a ^ 2)) * z := by
          dsimp [s, z]
          rw [← hsq]
          ring
        _ ≤ (K ^ 2 * (b ^ 2 * a ^ 2)) * 4 := mul_le_mul_of_nonneg_left hz₀ (by positivity)
        _ = _ := by ring
    have hconn₂ : T ^ (1 / 2 + κ) * s ^ 3 ≤ 16 * K ^ 3 * (b ^ 2 * a ^ 2) := by
      calc
        _ = (T ^ (1 / 2 : ℝ) * s) * (T ^ κ * s ^ 2) := by rw [Real.rpow_add hT]; ring
        _ ≤ (4 * K) * (4 * K ^ 2 * (b ^ 2 * a ^ 2)) :=
          mul_le_mul hts hconn₁ (by positivity) (by positivity)
        _ = _ := by ring
    have hh_sq : h ^ 2 = K ^ 2 * (b ^ 2 * a ^ 2) := by dsimp [h]; ring
    have hconn₄ : T ^ (1 / 2 : ℝ) * s * h ^ 2 ≤ 4 * K ^ 3 * (b ^ 2 * a ^ 2) := by
      calc
        _ ≤ (4 * K) * h ^ 2 := mul_le_mul_of_nonneg_right hts (sq_nonneg h)
        _ = _ := by rw [hh_sq]; ring
    constructor
    · rw [mul_add, mul_add, ← mul_assoc _ s h]
      refine (add_le_add (add_le_add hhiggs₁ hhiggs₂) hhiggs₃).trans_eq ?_
      ring
    · refine (add_le_add (add_le_add (add_le_add hconn₁ hconn₂) hh_sq.le) hconn₄).trans_eq ?_
      ring
  let pairs (ϰ : ℝ) : List (ℝ × ℝ) :=
    let κ := kappaOf ϰ
    [(2 * κ, -3 * κ), (1 - 3 * κ, -1 + 2 * κ), (1 + 2 * κ, -1 - 3 * κ),
      (lambdaOf ϰ - κ, -lambdaOf ϰ), (1 - reg1Of ϰ, -1 + reg1Of ϰ - κ),
      (reg1Of ϰ + κ, -reg1Of ϰ - 2 * κ), (5 * κ, -lambdaOf ϰ)]
  have pairRange {ϰ : ℝ} (hϰ : 0 < ϰ) (hϰ' : ϰ < 1 / 64)
      {z : ℝ × ℝ} (hz : z ∈ pairs ϰ) :
      z.1 ∈ Icc (0 : ℝ) 2 ∧ z.2 ≤ 0 ∧ z.1 + z.2 ≤ -kappaOf ϰ := by
    have hϰ₁ : ϰ ≤ 1 := by linarith
    have hκ : 0 ≤ kappaOf ϰ := pow_nonneg hϰ.le _
    have hκ' : kappaOf ϰ ≤ ϰ := pow_le_of_le_one hϰ.le hϰ₁ (by decide)
    have hr : 0 ≤ reg1Of ϰ := pow_nonneg hϰ.le _
    have hr' : reg1Of ϰ ≤ ϰ := pow_le_of_le_one hϰ.le hϰ₁ (by decide)
    have hl : 0 ≤ lambdaOf ϰ := pow_nonneg hϰ.le _
    have hl' : lambdaOf ϰ ≤ ϰ := pow_le_of_le_one hϰ.le hϰ₁ (by decide)
    have hKappaLambda : 6 * kappaOf ϰ ≤ lambdaOf ϰ := by
      have h := pow_le_pow_of_le_one hϰ.le hϰ₁ (m := 5) (n := 64) (by decide)
      calc
        6 * kappaOf ϰ ≤ 6 * ϰ ^ (5 : ℕ) := mul_le_mul_of_nonneg_left h (by norm_num)
        _ = (6 * ϰ) * lambdaOf ϰ := by rw [lambdaOf]; ring
        _ ≤ _ := mul_le_of_le_one_left hl (by linarith)
    simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have listUniform (l : List (ℝ × ℝ)) (P : ℝ × ℝ → ℝ → Prop)
      (hmono : ∀ i, Monotone (fun K => P i K)) (h : ∀ i ∈ l, ∃ K : ℝ, 0 < K ∧ P i K) :
      ∃ K : ℝ, 0 < K ∧ ∀ i ∈ l, P i K := by
    induction l with
    | nil => exact ⟨1, zero_lt_one, fun _ hi => (List.not_mem_nil hi).elim⟩
    | cons i l ih =>
      obtain ⟨A, hA, hi⟩ := h i List.mem_cons_self
      obtain ⟨B, _, hl⟩ := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
      refine ⟨max A B, hA.trans_le (le_max_left _ _), fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hmono _ (le_max_left _ _) hi
      · exact hmono _ (le_max_right _ _) (hl j hj)
  filter_upwards [solNorm_cutoff_covHeatPropagation_le S, solNorm_dyadicDuhamel_higgsForce_le S,
    solNorm_dyadicDuhamel_connectionForce_le S,
    exists_deterministicSystemSol_norms_le_of_assumptions S, eventually_ge_atTop (0 : ℝ)] with
    C₀ hLinear hHiggs hConn hWitness hC₀
  filter_upwards [hWitness, self_mem_nhdsWithin (a := (2 : ℝ)) (s := Ioi 2)]
    with γ₀ hWitness hγ₀
  have hγ : 0 < γ₀ := by have : 2 < γ₀ := hγ₀; linarith
  have hg : 0 < γ₀⁻¹ := inv_pos.mpr hγ
  have hg' : γ₀⁻¹ < 1 / 2 := by
    simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hγ₀
  filter_upwards [hLinear, hHiggs, hConn, hWitness, exists_isCovHeatPropagation_roughDataWeight S,
    localMain_eventually_small hg hg'] with ϰ hLinear hHiggs hConn hWitness hProp hSmall
  obtain ⟨hϰ, hϰ', _, hgap⟩ := hSmall
  obtain ⟨T₀, hT₀, K₄, hK₄, hWitness⟩ := hWitness
  intro χ hχ
  let κ := kappaOf ϰ
  let δ := deltaLossOf ϰ
  have hϰ₁ : ϰ ≤ 1 := by linarith
  have hκ : κ ≤ ϰ := pow_le_of_le_one hϰ.le hϰ₁ (by decide)
  have hδ : δ ≤ ϰ := pow_le_of_le_one hϰ.le hϰ₁ (by decide)
  have hδ₀ : 0 ≤ δ := pow_nonneg hϰ.le _
  have hpar : 0 ≤ 1 - κ - 3 * δ - 2 * γ₀⁻¹ := by linarith
  -- These estimates apply to any solution with the two bounds supplied by the witness.
  let P (z : ℝ × ℝ) (K : ℝ) := ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
      {B : ℝ → Torus2 → OneFormVal 𝔤} {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V}
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
      {C : ℝ → Torus2 → OneFormVal 𝔤} {H v : ℝ → Torus2 → V},
      0 < T → T ≤ 1 / 128 → IsYMFlowFrom S κ T A₀ B →
      lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-δ)) →
      IsCovHeatKernelCurv S S.bracket T B q → IsCovHeatKernel (higgsAct S) T B p →
      IsHiggsDataSplit (rOf ϰ) H₀ h₀ Hrough₀ →
      IsDeterministicSystemSol S T B C H H₀ →
      IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T B H₀ v →
      let A := eLpNorm h₀ (ENNReal.ofReal (rOf ϰ)) volume
      let R := covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀
      max A R ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)) →
      deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C ≤
        ENNReal.ofReal K₄ * ENNReal.ofReal (T ^ (-δ)) *
          ENNReal.ofReal (T ^ (1 / 2 - κ)) * (A + R) ^ 2 →
      deterministicContinuityNorm (higgsAct S) B T κ H ≤
        ENNReal.ofReal K₄ * ENNReal.ofReal (T ^ (-δ)) * (A + R) →
      let cap := ENNReal.ofReal K * ENNReal.ofReal (T ^ (-3 * δ)) * (A + R)
      solNorm (oneFormAct S.bracket) B T z.1 z.2 (deterministicConnBlocks S B q χ C H) ≤ cap ∧
        solNorm (higgsAct S) B T z.1 z.2 (deterministicHiggsBlocks S B p χ C H v) ≤ cap
  have hmono (z : ℝ × ℝ) : Monotone (P z) := by
    intro K K' hKK' hK T A₀ B H₀ Hrough₀ h₀ q p C H v
      hT hT₁₂₈ hB hLoss hq hp hSplit hSol hv A R hData hNS hNh cap
    obtain ⟨hc, hh⟩ := hK hT hT₁₂₈ hB hLoss hq hp hSplit hSol hv hData hNS hNh
    have hcap : ENNReal.ofReal K * ENNReal.ofReal (T ^ (-3 * δ)) * (A + R) ≤ cap := by
      dsimp only [cap]
      gcongr
    exact ⟨hc.trans hcap, hh.trans hcap⟩
  have hEach : ∀ z ∈ pairs ϰ, ∃ K : ℝ, 0 < K ∧ P z K := by
    intro z hz
    obtain ⟨ha, he, hae⟩ := pairRange hϰ hϰ' hz
    have hαη : z.1 + z.2 ≤ 1 - 2 * κ := by linarith
    obtain ⟨K₁, hK₁, hLinear⟩ := hLinear χ hχ z.1 z.2 he hae
    obtain ⟨K₂, hK₂, hHiggs⟩ := hHiggs χ hχ z.1 z.2 ha he hae
    obtain ⟨K₃, hK₃, hConn⟩ := hConn χ hχ z.1 z.2 ha he hαη
    let Kh := 4 * K₄ ^ 2 + 20 * K₄ ^ 3
    let Kc := 5 * K₄ ^ 2 + 20 * K₄ ^ 3
    have hKh : 0 ≤ Kh := by dsimp [Kh]; positivity
    have hKc : 0 ≤ Kc := by dsimp [Kc]; positivity
    let K := (K₁ + K₂ * Kh) + 2 * (K₃ * Kc)
    refine ⟨K, by dsimp [K]; positivity, ?_⟩
    intro T A₀ B H₀ Hrough₀ h₀ q p C H v hT hT₁₂₈ hB hLoss hq hp hSplit hSol hv
      A R hData hNS hNh cap
    have hT₁ : T ≤ 1 := hT₁₂₈.trans (by norm_num)
    have hLossFinite := hLoss.trans_lt ENNReal.ofReal_lt_top
    have hR : R < ⊤ := ((le_max_right A R).trans hData).trans_lt ENNReal.ofReal_lt_top
    have hA : A < ⊤ := ((le_max_left A R).trans hData).trans_lt ENNReal.ofReal_lt_top
    let a := (A + R).toReal
    have ha₀ : 0 ≤ a := ENNReal.toReal_nonneg
    have ha_rep : ENNReal.ofReal a = A + R :=
      ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hA.ne, hR.ne⟩)
    have ha_data : a ≤ 2 * T ^ (-γ₀⁻¹) := by
      have h (X : ℝ≥0∞) (hX : X ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹))) :
          X.toReal ≤ T ^ (-γ₀⁻¹) := by
        simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg hT.le _)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hX
      rw [show a = A.toReal + R.toReal from ENNReal.toReal_add hA.ne hR.ne, two_mul]
      exact add_le_add (h A ((le_max_left _ _).trans hData)) (h R ((le_max_right _ _).trans hData))
    let W (e : ℝ) := ENNReal.ofReal (T ^ e)
    let NS := deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C
    let Nh := deterministicContinuityNorm (higgsAct S) B T κ H
    let b := T ^ (-δ)
    let s := K₄ * b * T ^ (1 / 2 - κ) * a ^ 2
    let h := K₄ * b * a
    have hs : 0 ≤ s := by dsimp [s, b]; positivity
    have hh : 0 ≤ h := by dsimp [h, b]; positivity
    have hS : NS ≤ ENNReal.ofReal s := by
      simpa (disch := positivity) only [s, b, ENNReal.ofReal_mul, ENNReal.ofReal_pow, ha_rep]
        using hNS
    have hH : Nh ≤ ENNReal.ofReal h := by
      simpa (disch := positivity) only [h, b, ENNReal.ofReal_mul, ha_rep] using hNh
    obtain ⟨hAbsHiggs, hAbsConn⟩ :=
      absorbForces hT hT₁ hδ₀ hpar hK₄.le ha₀ ha_data
    have hHiggsForce : W (1 / 2) *
        (NS * Nh + W (1 / 2) * NS ^ 2 * Nh + W (1 / 2 - κ) * Nh ^ 3) ≤
          ENNReal.ofReal Kh * (A + R) := by
      calc
        _ ≤ ENNReal.ofReal (T ^ (1 / 2 : ℝ) *
              (s * h + T ^ (1 / 2 : ℝ) * s ^ 2 * h + T ^ (1 / 2 - κ) * h ^ 3)) := by
          simp (disch := positivity) only [W, ENNReal.ofReal_mul, ENNReal.ofReal_add,
            ENNReal.ofReal_pow]
          gcongr
        _ ≤ _ := by
          simpa (disch := positivity) only [ENNReal.ofReal_mul, ha_rep] using
            ENNReal.ofReal_le_ofReal hAbsHiggs
    have hConnForce : W κ * NS ^ 2 + W (1 / 2 + κ) * NS ^ 3 + Nh ^ 2 +
          W (1 / 2) * NS * Nh ^ 2 ≤ ENNReal.ofReal Kc * ((W (-δ)) ^ 2 * (A + R) ^ 2) := by
      calc
        _ ≤ ENNReal.ofReal (T ^ κ * s ^ 2 + T ^ (1 / 2 + κ) * s ^ 3 + h ^ 2 +
              T ^ (1 / 2 : ℝ) * s * h ^ 2) := by
          simp (disch := positivity) only [W, ENNReal.ofReal_mul, ENNReal.ofReal_add,
            ENNReal.ofReal_pow]
          gcongr
        _ ≤ _ := by
          simpa (disch := positivity) only [W, b, ENNReal.ofReal_mul, ENNReal.ofReal_pow, ha_rep]
            using ENNReal.ofReal_le_ofReal hAbsConn
    have hW (e f : ℝ) : W (e + f) = W e * W f := localMain_timePower_add hT e f
    have hW₀ : W 0 = 1 := by simp [W]
    have hδ' : W (-δ) ≤ W (-3 * δ) := localMain_timePower_le hT hT₁ (by linarith)
    have hData' : A + R ≤ 2 * W (-γ₀⁻¹) := by
      rw [two_mul]
      exact add_le_add ((le_max_left _ _).trans hData) ((le_max_right _ _).trans hData)
    let e := (1 - z.1 - z.2 - 2 * κ) / 2
    -- The connection estimate gains enough time power to absorb one initial-data factor.
    have hDataWeight : W e * (A + R) ≤ 2 := by
      calc
        _ ≤ W e * (2 * W (-γ₀⁻¹)) := by gcongr
        _ = 2 * W (e - γ₀⁻¹) := by rw [sub_eq_add_neg, hW]; ring
        _ ≤ 2 * W 0 := by
          gcongr
          exact localMain_timePower_le hT hT₁ (by dsimp [e]; linarith)
        _ = 2 := by rw [hW₀, mul_one]
    let f := -(z.1 + z.2 + κ) / 2
    have hf : W f ≤ 1 := by
      rw [← hW₀]
      exact localMain_timePower_le hT hT₁ (by dsimp [f]; linarith)
    constructor
    · calc
        _ ≤ ENNReal.ofReal K₃ * lossFactor S C₀ ϰ T B * W e *
            (W κ * NS ^ 2 + W (1 / 2 + κ) * NS ^ 3 + Nh ^ 2 + W (1 / 2) * NS * Nh ^ 2) :=
          hConn hT hT₁₂₈ hB hq hp hSol
        _ ≤ ENNReal.ofReal K₃ * W (-δ) * W e *
            (ENNReal.ofReal Kc * ((W (-δ)) ^ 2 * (A + R) ^ 2)) := by gcongr
        _ = ENNReal.ofReal (K₃ * Kc) * W (-3 * δ) * (A + R) * (W e * (A + R)) := by
          rw [ENNReal.ofReal_mul hK₃.le, show -3 * δ = -δ + -δ + -δ by ring, hW, hW]
          ring
        _ ≤ ENNReal.ofReal (K₃ * Kc) * W (-3 * δ) * (A + R) * 2 := by gcongr
        _ = ENNReal.ofReal (2 * (K₃ * Kc)) * W (-3 * δ) * (A + R) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
          ring
        _ ≤ cap := mul_le_mul_left (mul_le_mul_left
          (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity))) _) _
    · let lin := fun (j : ℕ) (t : ℝ) (x : Torus2) => dyadicCutoffN χ ((2 : ℝ) ^ j) t • v t x
      let duh := fun (j : ℕ) (t : ℝ) (x : Torus2) =>
        dyadicDuhamel p χ ((2 : ℝ) ^ j) (fun s y =>
          deterministicHiggsOperator S (B s) (C s) (H s) y -
            covLap (higgsAct S) (B s) (H s) y - higgsCube (H s y)) t x
      have hLin : solNorm (higgsAct S) B T z.1 z.2 lin ≤
          ENNReal.ofReal K₁ * W (-3 * δ) * (A + R) := by
        refine (hLinear hT hT₁₂₈ hB hLossFinite.ne hSplit hR hv).trans ?_
        calc
          _ ≤ ENNReal.ofReal K₁ * W (-3 * δ) * 1 * (A + R) := by
            gcongr
            exact hLoss.trans hδ'
          _ = _ := by rw [mul_one]
      have hDuh : solNorm (higgsAct S) B T z.1 z.2 duh ≤
          ENNReal.ofReal (K₂ * Kh) * W (-3 * δ) * (A + R) := by
        calc
          _ ≤ ENNReal.ofReal K₂ * lossFactor S C₀ ϰ T B * W f *
                (W (1 / 2) * (NS * Nh + W (1 / 2) * NS ^ 2 * Nh + W (1 / 2 - κ) * Nh ^ 3)) := by
            simpa only [mul_assoc] using hHiggs hT hT₁₂₈ hB hq hp hSol
          _ ≤ ENNReal.ofReal K₂ * W (-3 * δ) * 1 * (ENNReal.ofReal Kh * (A + R)) := by
            gcongr
            exact hLoss.trans hδ'
          _ = _ := by rw [ENNReal.ofReal_mul hK₂.le]; ring
      calc
        _ ≤ solNorm (higgsAct S) B T z.1 z.2 lin + solNorm (higgsAct S) B T z.1 z.2 duh :=
          solNorm_add_le z.1 z.2 lin duh
        _ ≤ _ := add_le_add hLin hDuh
        _ = ENNReal.ofReal (K₁ + K₂ * Kh) * W (-3 * δ) * (A + R) := by
          rw [ENNReal.ofReal_add hK₁.le (mul_nonneg hK₂.le hKh)]
          ring
        _ ≤ cap := mul_le_mul_left (mul_le_mul_left
          (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))) _) _
  obtain ⟨K, hK, hRows⟩ := listUniform _ P hmono hEach
  refine ⟨T₀, hT₀, K, hK, ?_⟩
  intro T A₀ B H₀ Hrough₀ h₀ q p hT hTT₀ hB hLoss hq hp hSplit _ A R hData
  have hT₁₂₈ := hTT₀.trans hT₀.2
  have hR := ((le_max_right A R).trans hData).trans_lt ENNReal.ofReal_lt_top
  have hA := ((le_max_left A R).trans hData).trans_lt ENNReal.ofReal_lt_top
  have hsum : A + R < ⊤ := ENNReal.add_lt_top.mpr ⟨hA, hR⟩
  obtain ⟨C, H, hSol, hNS, hNh⟩ := hWitness hT hTT₀ hB hLoss hSplit hData
  have hv := hProp hC₀ hT (hT₁₂₈.trans (by norm_num)) hB
    (hLoss.trans_lt ENNReal.ofReal_lt_top) hSplit hR
  refine ⟨C, H, hSol, hNS.trans_lt ?_, hNh.trans_lt ?_, hv, ?_⟩
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top)
      (ENNReal.pow_lt_top hsum)
  · exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hsum
  · intro v hv
    let cap := ENNReal.ofReal K * ENNReal.ofReal (T ^ (-3 * δ)) * (A + R)
    change ((pairs ϰ).map fun z =>
      solNorm (oneFormAct S.bracket) B T z.1 z.2 (deterministicConnBlocks S B q χ C H) +
        solNorm (higgsAct S) B T z.1 z.2 (deterministicHiggsBlocks S B p χ C H v)).sum ≤ _
    calc
      _ ≤ ((pairs ϰ).map fun _ => cap + cap).sum :=
        List.sum_le_sum fun z hz => by
          have h := hRows z hz hT hT₁₂₈ hB hLoss hq hp hSplit hSol hv hData hNS hNh
          exact add_le_add h.1 h.2
      _ = ENNReal.ofReal (14 * K) * ENNReal.ofReal (T ^ (-3 * δ)) * (A + R) := by
        simp only [pairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          cap, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 14), ENNReal.ofReal_ofNat]
        ring

/-- Internal (T7, `local:prop-main` L9218–9235 under R-046 (2)–(4)).
For inputs satisfying the data size and Cauchy conditions, the cutoff fixed points
exist, the four printed coordinates converge, and the two remainder estimates hold
uniformly in the cutoff. Conditional on the three G7 row bounds. This helper is
never reported as the source result. -/
theorem localMap_fixedPoints_tendsto_of_remainderRows (S : YMHSetting n 𝔤 V)
    (hG7 : localMapRemainderRowBound S) (hG7c : localMapRemainderRowContraction S)
    (hG7d : localMapRemainderRowDataDifference S) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ in 𝓝[>] (2 : ℝ), ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ χ ∈ dyadicCutoffClass, ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ K : ℝ, 0 < K ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V}
          {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {ρ : ℝ → ℝ}
          (input : ℕ → EnhancedAnsatz 𝔤 V),
          ρ ∈ mollifierClass →
          0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel (oneFormAct S.bracket) T B p' →
          IsCovHeatKernel (higgsAct S) T B p →
          IsHiggsDataSplit (rOf ϰ) H₀ h₀ Hrough₀ →
          (∀ m, VanishesEarly T (1 / 16) (input m).linearConn) →
          (∀ m, VanishesEarly T (1 / 16) (input m).linearHiggs) →
          (∀ m, VanishesEarly T (1 / 16) (input m).quadraticConn) →
          (∀ m, VanishesEarly T (1 / 16) (input m).quadraticHiggsCurrent) →
          (∀ m, VanishesEarly T (1 / 16) (input m).quadraticMixed) →
          let κ := kappaOf ϰ
          let A := eLpNorm h₀ (ENNReal.ofReal (rOf ϰ)) volume
          let Rr := covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀
          let D := fun m : ℕ => makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m (input m)
          max A Rr ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)) →
          (⨆ m, enhancedDataSize S B ϰ T (D m)) ≤ ENNReal.ofReal (T ^ (-lambda1Of ϰ)) →
          Tendsto (fun mm : ℕ × ℕ => enhancedDataDistance S B ϰ T (D mm.1) (D mm.2))
            atTop (𝓝 0) →
          ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V),
            IsDeterministicSystemSol S T B C H H₀ ∧
            deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
            deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ ∧
            (∃ v : ℝ → Torus2 → V,
              IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T B H₀ v) ∧
            ∀ v : ℝ → Torus2 → V,
              IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T B H₀ v →
              let Sd := deterministicConnBlocks S B q χ C H
              let hd := deterministicHiggsBlocks S B p χ C H v
              let Rad := ENNReal.ofReal (T ^ (-(1 / γ₀) - lambda2Of ϰ))
              ∃ (u : ℕ → LocalUnknowns 𝔤 V) (uLim : LocalUnknowns 𝔤 V),
                (∀ m, u m ∈ localBall S B T ϰ Rad (1 / 16) ∧
                  localMap S B T ϰ χ q p ρ m (D m) Sd hd (u m) = u m) ∧
                Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0
                  ((u m).xWhite + (u m).xBlack - (uLim.xWhite + uLim.xBlack))) atTop (𝓝 0) ∧
                Tendsto (fun m => solNorm (higgsAct S) B T (1 - reg1Of ϰ) 0
                  ((u m).xHiggs - uLim.xHiggs)) atTop (𝓝 0) ∧
                Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 + reg2Of ϰ)
                  (-lambdaOf ϰ) ((u m).yConn - uLim.yConn)) atTop (𝓝 0) ∧
                Tendsto (fun m => solNorm (higgsAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
                  ((u m).yHiggs - uLim.yHiggs)) atTop (𝓝 0) ∧
                ∀ m,
                  (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
                      ‖∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j},
                        ((D m).ansatz.quadraticConn j t x +
                          (D m).ansatz.quadraticHiggsCurrent j t x + (u m).xWhite j t x +
                          (u m).xBlack j t x + (u m).yConn j t x)‖ₑ) +
                    (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
                      ‖∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j},
                        ((D m).ansatz.quadraticMixed j t x + (u m).xHiggs j t x +
                          (u m).yHiggs j t x)‖ₑ) ≤
                    ENNReal.ofReal K *
                      ENNReal.ofReal (T ^ ((1 - lambdaOf ϰ) / 2 - 1 / γ₀ - lambda2Of ϰ)) ∧
                  solNorm (oneFormAct S.bracket) B T (1 - lambdaOf ϰ) 0
                      ((D m).ansatz.quadraticConn + (D m).ansatz.quadraticHiggsCurrent +
                        (u m).xWhite + (u m).xBlack + (u m).yConn) +
                    solNorm (higgsAct S) B T (1 - lambdaOf ϰ) 0
                      ((D m).ansatz.quadraticMixed + (u m).xHiggs + (u m).yHiggs) ≤
                    ENNReal.ofReal K * ENNReal.ofReal (T ^ (-(1 / γ₀) - lambda2Of ϰ)) := by
  filter_upwards [localMain_deterministic_witness S,
    localMap_selfMap_le_of_remainderRow S hG7, localMap_contraction_le_of_remainderRow S hG7c,
    localMap_dataDifference_le_of_remainderRow S hG7d] with C₀ hWitness hSelf hContr hDiff
  filter_upwards [hWitness, self_mem_nhdsWithin (a := (2 : ℝ)) (s := Ioi 2)]
    with γ₀ hWitness hγ₀
  have hγ : 0 < γ₀ := by have : 2 < γ₀ := hγ₀; linarith
  have hg : 0 < γ₀⁻¹ := inv_pos.mpr hγ
  have hg' : γ₀⁻¹ < 1 / 2 := by
    simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hγ₀
  filter_upwards [hWitness, hSelf, hContr, hDiff, localMain_eventually_small hg hg',
    solNorm_reconstruction_le_of_mem_localBall (n := n) (𝔤 := 𝔤) (V := V)]
    with ϰ hWitness hSelf hContr hDiff hSmall hRec
  obtain ⟨hϰ, hϰ', hϰg, hgap⟩ := hSmall
  intro χ hχ
  obtain ⟨Tw, hTw, K, hK, hWitness⟩ := hWitness χ hχ
  obtain ⟨Ts, hTs, _, Cs, hCs, hSelf⟩ := hSelf χ hχ
  obtain ⟨Tc, hTc, _, Cc, hCc, hContr⟩ := hContr χ hχ
  obtain ⟨Td, hTd, _, Cd, _, hDiff⟩ := hDiff χ hχ
  have hϰ₁ : ϰ ≤ 1 := by linarith
  have hLambda : lambdaOf ϰ < 1 := pow_lt_one₀ hϰ.le (by linarith) (by decide)
  have hregLambda : reg1Of ϰ ≤ lambdaOf ϰ := pow_le_pow_of_le_one hϰ.le hϰ₁ (by decide)
  have hκreg : 2 * kappaOf ϰ ≤ reg1Of ϰ := by
    have hr : reg1Of ϰ ≤ ϰ := pow_le_of_le_one hϰ.le hϰ₁ (by decide)
    change 2 * ϰ ^ 64 ≤ ϰ ^ 32
    rw [show ϰ ^ (64 : ℕ) = (ϰ ^ (32 : ℕ)) ^ (2 : ℕ) by rw [← pow_mul]]
    change 2 * (reg1Of ϰ) ^ 2 ≤ reg1Of ϰ
    rw [pow_two, ← mul_assoc]
    exact mul_le_of_le_one_left (pow_nonneg hϰ.le _) (by linarith)
  obtain ⟨Cr, hCr, hRec⟩ := hRec (1 / 16) (by norm_num)
  obtain ⟨Lconn, hLconn⟩ :=
    iSup_enorm_tsum_le_rpow_mul_solNorm (𝔤 := 𝔤) (E := OneFormVal 𝔤) hLambda
  obtain ⟨Lhiggs, hLhiggs⟩ := iSup_enorm_tsum_le_rpow_mul_solNorm (𝔤 := 𝔤) (E := V) hLambda
  let L := max 1 (max Lconn Lhiggs)
  have hL₁ : 1 ≤ L := le_max_left _ _
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  let P := 3 + 2 * Cr
  have hP : 0 < P := by dsimp [P]; positivity
  have hl : lambda1Of ϰ ≤ ϰ / 64 := by
    simpa only [lambda1Of, pow_two, div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left hϰ'.le hϰ.le
  have hd : deltaLossOf ϰ ≤ lambda1Of ϰ := pow_le_pow_of_le_one hϰ.le hϰ₁ (by decide)
  obtain ⟨τ, hτ, hClose⟩ := localMain_exponent_closure hϰ hϰg hgap
    (by linarith) (by linarith) (K := 28 * K) (by positivity) hCs hCc
  let T₀ := min Tw (min Ts (min Tc (min Td τ)))
  refine ⟨T₀, ⟨lt_min hTw.1 (lt_min hTs (lt_min hTc (lt_min hTd hτ))),
    (min_le_left _ _).trans hTw.2⟩, L * P, mul_pos hL hP, ?_⟩
  intro T A₀ B H₀ Hrough₀ h₀ q p' p ρ input hρ hT hTT₀ hB hLoss hq hp' hp hSplit
    hLc hLh hQc hQh hQm κ A Rr D hData hSize hCauchy
  have ⟨hTTw, hTTs, hTTc, hTTd, hTTτ⟩ :
      T ≤ Tw ∧ T ≤ Ts ∧ T ≤ Tc ∧ T ≤ Td ∧ T ≤ τ := by
    simpa only [T₀, le_min_iff] using hTT₀
  have hT₁₂₈ := hTTw.trans hTw.2
  have hT₁ : T ≤ 1 := hT₁₂₈.trans (by norm_num)
  let ξ := ENNReal.ofReal (T ^ (-lambda1Of ϰ))
  have hΞ (m : ℕ) : enhancedDataSize S B ϰ T (D m) ≤ ξ := (le_iSup _ m).trans hSize
  obtain ⟨C, H, hSol, hNS, hNh, hProp, hDet⟩ :=
    hWitness hT hTTw hB hLoss hq hp hSplit hData
  refine ⟨C, H, hSol, hNS, hNh, hProp, ?_⟩
  intro v hv Sd hd Rad
  let Γ (m : ℕ) := localMap S B T ϰ χ q p ρ m (D m) Sd hd
  have hSd : VanishesEarly T (1 / 16) Sd :=
    deterministicConnBlocks_vanishesEarly S B q hχ C H T
  have hHd : VanishesEarly T (1 / 16) hd :=
    deterministicHiggsBlocks_vanishesEarly S B p hχ C H v T
  have hdata_add : A + Rr ≤ 2 * ENNReal.ofReal (T ^ (-γ₀⁻¹)) := by
    rw [two_mul]
    exact add_le_add ((le_max_left _ _).trans hData) ((le_max_right _ _).trans hData)
  have hHsize : detBlockSize S B T ϰ Sd hd ≤
      ENNReal.ofReal (28 * K) * ENNReal.ofReal (T ^ (-γ₀⁻¹ - 3 * deltaLossOf ϰ)) := by
    calc
      _ ≤ ENNReal.ofReal (14 * K) * ENNReal.ofReal (T ^ (-3 * deltaLossOf ϰ)) *
          (2 * ENNReal.ofReal (T ^ (-γ₀⁻¹))) := (hDet v hv).trans (by gcongr)
      _ = _ := by
        rw [sub_eq_add_neg, localMain_timePower_add hT,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 14),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 28)]
        simp only [ENNReal.ofReal_ofNat, neg_mul]
        ring
  have hRad : Rad = ENNReal.ofReal (T ^ (-γ₀⁻¹ - ϰ)) := by
    simp only [Rad, one_div, lambda2Of]
  have hΞ₂ (m : ℕ) : enhancedDataSize S B ϰ T (D m) ^ 2 ≤ Rad := by
    calc
      _ ≤ ξ ^ 2 := pow_le_pow_left' (hΞ m) _
      _ = ENNReal.ofReal (T ^ (-lambda1Of ϰ + -lambda1Of ϰ)) := by
        rw [localMain_timePower_add hT, pow_two]
      _ ≤ Rad := by
        rw [hRad]
        exact localMain_timePower_le hT hT₁ (by linarith)
  have hParts (m : ℕ) (u : LocalUnknowns 𝔤 V) (hu : u ∈ localBall S B T ϰ Rad (1 / 16)) :
      remainderNorm S B T ϰ (D m) u ≤ 8 * Rad ∧ smoothNorm S B T ϰ u ≤ 2 * Rad := by
    let a := 1 - reg1Of ϰ
    let η := -lambdaOf ϰ
    let Ac := oneFormAct S.bracket
    let Ah := higgsAct S
    have hη : η ≤ 0 := neg_nonpos.mpr (pow_nonneg hϰ.le _)
    have ha : a ≤ 1 + reg2Of ϰ := by
      have hr : 0 ≤ reg1Of ϰ := pow_nonneg hϰ.le _
      have hr' : 0 ≤ reg2Of ϰ := pow_nonneg hϰ.le _
      dsimp [a]
      linarith
    have hα : a ≤ 1 - 2 * kappaOf ϰ := sub_le_sub_left hκreg 1
    obtain ⟨hq₁, hq₂, hq₃⟩ := localMain_quadratic_le S B T ϰ (D m)
    have hq₁' := (localMain_solNorm_le Ac B hT₁ hα hη _).trans (hq₁.trans (hΞ₂ m))
    have hq₂' := (localMain_solNorm_le Ac B hT₁ hα hη _).trans (hq₂.trans (hΞ₂ m))
    have hq₃' := (localMain_solNorm_le Ah B hT₁ hα hη _).trans (hq₃.trans (hΞ₂ m))
    have hparts : solNorm Ac B T a 0 u.xWhite ≤ Rad ∧ solNorm Ac B T a 0 u.xBlack ≤ Rad ∧
        solNorm Ah B T a 0 u.xHiggs ≤ Rad ∧
        solNorm Ac B T (1 + reg2Of ϰ) η u.yConn ≤ Rad ∧
        solNorm Ah B T (1 + reg2Of ϰ) η u.yHiggs ≤ Rad := by
      simpa only [a, η, Ac, Ah, localUnknownsDist, LocalUnknowns.zero, sub_zero, max_le_iff,
        and_assoc] using hu.1
    obtain ⟨hw, hb, hx, hy, hh⟩ := hparts
    have hw' := (localMain_solNorm_le Ac B hT₁ le_rfl hη u.xWhite).trans hw
    have hb' := (localMain_solNorm_le Ac B hT₁ le_rfl hη u.xBlack).trans hb
    have hx' := (localMain_solNorm_le Ah B hT₁ le_rfl hη u.xHiggs).trans hx
    have hy' := (localMain_solNorm_le Ac B hT₁ ha le_rfl u.yConn).trans hy
    have hh' := (localMain_solNorm_le Ah B hT₁ ha le_rfl u.yHiggs).trans hh
    have hconn : solNorm Ac B T a η
        ((D m).ansatz.quadraticConn + (D m).ansatz.quadraticHiggsCurrent + u.xWhite +
          u.xBlack + u.yConn) ≤ Rad + Rad + Rad + Rad + Rad := by
      refine (solNorm_add_le a η _ _).trans (add_le_add ?_ hy')
      refine (solNorm_add_le a η _ _).trans (add_le_add ?_ hb')
      refine (solNorm_add_le a η _ _).trans (add_le_add ?_ hw')
      exact (solNorm_add_le a η _ _).trans (add_le_add hq₁' hq₂')
    have hhiggs : solNorm Ah B T a η ((D m).ansatz.quadraticMixed + u.xHiggs + u.yHiggs) ≤
        Rad + Rad + Rad := (solNorm_add_le a η _ _).trans
      (add_le_add ((solNorm_add_le a η _ _).trans (add_le_add hq₃' hx')) hh')
    exact ⟨(add_le_add hconn hhiggs).trans_eq (by ring), (add_le_add hy hh).trans_eq (by ring)⟩
  have hRat : ENNReal.ofReal (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_ofNat, one_div, ENNReal.coe_inv_two]
  let ball := localBall S B T ϰ Rad (1 / 16)
  have hContraction (m : ℕ) (u : LocalUnknowns 𝔤 V) (hu : u ∈ ball)
      (w : LocalUnknowns 𝔤 V) (hw : w ∈ ball) :
      localUnknownsDist S B T ϰ (Γ m u) (Γ m w) ≤ (↑(1 / 2 : ℝ≥0) : ℝ≥0∞) *
        localUnknownsDist S B T ϰ u w := by
    have ⟨hr, hy⟩ := hParts m u hu
    have ⟨hr', _⟩ := hParts m w hw
    rw [hRad] at hr hr' hy
    have hLipschitz := hContr m (input m) Sd hd u w Rad ENNReal.ofReal_ne_top
      hρ hT hTTc hB hLoss hq hp' hp (hLc m) (hLh m) (hQc m) (hQh m) (hQm m) hSd hHd hu hw
    have hFactor := (hClose T hT hTTτ _ _ _ _ _ (hΞ m) hHsize hr hr' hy).2
    rw [hRat] at hFactor
    exact hLipschitz.trans (mul_le_mul_left hFactor _)
  have hSelfMap (m : ℕ) (u : LocalUnknowns 𝔤 V) (hu : u ∈ ball) : Γ m u ∈ ball := by
    have hSupported := localMap_isLocalBlockSupported S B T ϰ χ q p ρ m (D m) Sd hd u
    refine ⟨?_, hSupported⟩
    have ⟨hr, hy⟩ := hParts m u hu
    rw [hRad] at hr hy
    have hMap := hSelf m (input m) Sd hd u hρ hT hTTs hB hLoss hq hp' hp
      (hLc m) (hLh m) (hQc m) (hQh m) (hQm m) hSd hHd
      hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2
    change localUnknownsDist S B T ϰ (Γ m u) LocalUnknowns.zero ≤ Rad
    rw [hRad]
    exact hMap.trans (hClose T hT hTTτ _ _ _ _ _ (hΞ m) hHsize hr hr hy).1
  let rad : ℝ≥0 := Real.toNNReal (T ^ (-(1 / γ₀) - lambda2Of ϰ))
  have hhalf : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hFixed (m : ℕ) : ∃ u ∈ ball, Γ m u = u := by
    obtain ⟨u, hu, hfix, _⟩ := existsUnique_fixedPoint_localBall S
      (B := B) (R := rad) (c := 1 / 16) (by norm_num) hB.2.1.exists_bound
      (Γ m) (hSelfMap m) hhalf (hContraction m)
    exact ⟨u, hu, hfix⟩
  choose u hu hfix using hFixed
  let det := detBlockSize S B T ϰ Sd hd
  let M := ENNReal.ofReal Cd * ξ * (1 + ξ + ξ + det + Rad) ^ 3
  have hM : M ≠ ⊤ := by
    have hdet : det ≠ ⊤ := ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hHsize
    have hξ : ξ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hrad : Rad ≠ ⊤ := ENNReal.ofReal_ne_top
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hξ)
      (ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr
        ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
          ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hξ⟩, hξ⟩, hdet⟩, hrad⟩))
  let defect (mm : ℕ × ℕ) := M * enhancedDataDistance S B ϰ T (D mm.1) (D mm.2)
  have hDefect (mm : ℕ × ℕ) (w : LocalUnknowns 𝔤 V) (hw : w ∈ ball) :
      localUnknownsDist S B T ϰ (Γ mm.1 w) (Γ mm.2 w) ≤ defect mm := by
    refine (hDiff mm.1 mm.2 (input mm.1) (input mm.2) Sd hd w Rad
      hρ hT hTTd hB hLoss hq hp' hp (hLc mm.1) (hLh mm.1) (hQc mm.1) (hQh mm.1) (hQm mm.1)
      (hLc mm.2) (hLh mm.2) (hQc mm.2) (hQh mm.2) (hQm mm.2) hSd hHd hw (hΞ mm.1)
      (hΞ mm.2)).trans ?_
    dsimp only [defect, M]
    gcongr <;> exact hΞ _
  have hDefectLim : Tendsto defect (atTop ×ˢ atTop) (𝓝 0) := by
    rw [prod_atTop_atTop_eq]
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := M) hCauchy (Or.inr hM)
  have hCauchy' := tendsto_localUnknownsDist_fixedPoints_of_uniform_defect S Γ u hu hfix
    hhalf hContraction defect hDefect hDefectLim
  obtain ⟨uLim, _, hLim⟩ := exists_tendsto_of_cauchy_localBall S (R := rad)
    hB.2.1.exists_bound u hu hCauchy'
  have hComponents (m : ℕ) :
      let A := oneFormAct S.bracket
      let H := higgsAct S
      let a := 1 - reg1Of ϰ
      let d := localUnknownsDist S B T ϰ (u m) uLim
      solNorm A B T a 0 ((u m).xWhite - uLim.xWhite) ≤ d ∧
      solNorm A B T a 0 ((u m).xBlack - uLim.xBlack) ≤ d ∧
      solNorm H B T a 0 ((u m).xHiggs - uLim.xHiggs) ≤ d ∧
      solNorm A B T (1 + reg2Of ϰ) (-lambdaOf ϰ) ((u m).yConn - uLim.yConn) ≤ d ∧
      solNorm H B T (1 + reg2Of ϰ) (-lambdaOf ϰ) ((u m).yHiggs - uLim.yHiggs) ≤ d := by
    simpa only [localUnknownsDist, max_le_iff, and_assoc] using
      (le_rfl : localUnknownsDist S B T ϰ (u m) uLim ≤ localUnknownsDist S B T ϰ (u m) uLim)
  have hZero {f g : ℕ → ℝ≥0∞} (hfg : ∀ m, f m ≤ g m) (hg : Tendsto g atTop (𝓝 0)) :
      Tendsto f atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => bot_le) hfg
  refine ⟨u, uLim, fun m => ⟨hu m, hfix m⟩, ?_, hZero (fun m => (hComponents m).2.2.1) hLim,
    hZero (fun m => (hComponents m).2.2.2.1) hLim,
    hZero (fun m => (hComponents m).2.2.2.2) hLim, ?_⟩
  · have hlim₂ := hLim.add hLim
    rw [add_zero] at hlim₂
    apply hZero _ hlim₂
    intro m
    rw [add_sub_add_comm]
    exact (solNorm_add_le _ _ _ _).trans (add_le_add (hComponents m).1 (hComponents m).2.1)
  · intro m
    let Ac := oneFormAct S.bracket
    let Ah := higgsAct S
    let a := 1 - lambdaOf ϰ
    let Rconn := (D m).ansatz.quadraticConn + (D m).ansatz.quadraticHiggsCurrent +
      (u m).xWhite + (u m).xBlack + (u m).yConn
    let Rhiggs := (D m).ansatz.quadraticMixed + (u m).xHiggs + (u m).yHiggs
    let Nc := solNorm Ac B T a 0 Rconn
    let Nh := solNorm Ah B T a 0 Rhiggs
    have hα : a ≤ 1 - 2 * kappaOf ϰ := sub_le_sub_left (hκreg.trans hregLambda) 1
    obtain ⟨hq₁, hq₂, hq₃⟩ := localMain_quadratic_le S B T ϰ (D m)
    have hq₁' := (localMain_solNorm_le Ac B hT₁ hα le_rfl _).trans (hq₁.trans (hΞ₂ m))
    have hq₂' := (localMain_solNorm_le Ac B hT₁ hα le_rfl _).trans (hq₂.trans (hΞ₂ m))
    have hq₃' := (localMain_solNorm_le Ah B hT₁ hα le_rfl _).trans (hq₃.trans (hΞ₂ m))
    obtain ⟨hRecConn, hRecHiggs⟩ := hRec S B T Rad (u m) hT hT₁₂₈ (hu m)
    have hNc : Nc ≤ Rad + Rad + ENNReal.ofReal Cr * Rad := by
      dsimp only [Nc, Rconn]
      rw [add_assoc (_ + _) ((u m).xWhite) ((u m).xBlack), add_assoc (_ + _) _ ((u m).yConn)]
      exact (solNorm_add_le a 0 _ _).trans
        (add_le_add ((solNorm_add_le a 0 _ _).trans (add_le_add hq₁' hq₂')) hRecConn)
    have hNh : Nh ≤ Rad + ENNReal.ofReal Cr * Rad := by
      dsimp only [Nh, Rhiggs]
      rw [add_assoc]
      exact (solNorm_add_le a 0 _ _).trans (add_le_add hq₃' hRecHiggs)
    have hNorm : Nc + Nh ≤ ENNReal.ofReal P * Rad := by
      refine (add_le_add hNc hNh).trans_eq ?_
      dsimp only [P]
      rw [ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [ENNReal.ofReal_ofNat]
      ring
    constructor
    · let weight := ENNReal.ofReal (T ^ (a / 2))
      have hL₁' : Lconn ≤ L := (le_max_left _ _).trans (le_max_right _ _)
      have hL₂' : Lhiggs ≤ L := (le_max_right _ _).trans (le_max_right _ _)
      change (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
          ‖∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, Rconn j t x‖ₑ) +
        (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
          ‖∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, Rhiggs j t x‖ₑ) ≤ _
      calc
        _ ≤ ENNReal.ofReal Lconn * weight * Nc + ENNReal.ofReal Lhiggs * weight * Nh :=
          add_le_add (hLconn Ac B T Rconn hT hT₁₂₈) (hLhiggs Ah B T Rhiggs hT hT₁₂₈)
        _ ≤ ENNReal.ofReal L * weight * (Nc + Nh) := by
          rw [mul_add]
          gcongr
        _ ≤ ENNReal.ofReal L * weight * (ENNReal.ofReal P * Rad) := mul_le_mul_right hNorm _
        _ = _ := by
          rw [ENNReal.ofReal_mul hL.le]
          have hWeight : weight * Rad =
              ENNReal.ofReal (T ^ ((1 - lambdaOf ϰ) / 2 - 1 / γ₀ - lambda2Of ϰ)) := by
            dsimp only [weight, Rad, a]
            rw [← localMain_timePower_add hT]
            congr 2
            ring
          rw [← hWeight]
          ac_rfl
    · exact hNorm.trans (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hP.le hL₁)) Rad)

end YangMillsGlobal.Proofs
