module

public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Section5.DeterministicDecrease
public import YangMillsGlobal.Frozen.Setting.TorusProj
public import YangMillsGlobal.Frozen.SmoothData.CovEnergy
public import YangMillsGlobal.Frozen.SmoothData.TimeScale1
public import YangMillsGlobal.Frozen.SmoothData.TimeScale2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import YangMillsGlobal.Frozen.SmoothData.TimeScale2Eq
import YangMillsGlobal.Frozen.SmoothData.TimeScalePos
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.YMFlow.FlowCalculus

/-!
# Admissible restart horizon: quantitative calculation (internal helper)

Internal algebra for the proof of `pr:admissible_timescale` (`Yang-Mills_Global.tex`
L13391–13423), with `defn:L_admissible` (L13375–13389). None of these lemmas is the
source proposition.

* The restart horizon T^{(L)} = (T^{(1)} ∧ T^{(2)})(A⁺, Φ⁺) ∧ L⁻¹ (L13387) is positive, at most
  L⁻¹ ≤ 1, and at most ε₀ (used at L13439). It is written out in full, as the real number
  `(min (min (timeScale1 …) (timeScale2 …)) (ENNReal.ofReal L⁻¹)).toReal`.
* T ≤ L⁻¹ gives L^α ≤ T^{-α}. With M ≤ T^{-α} (L13402), a rough norm ≤ L^α (L13380) and a
  heat comparison ≤ C·M·(rough norm) (L13406–13409) become ≤ C·T^{-2α}.
* With K = C·T^{-2α} (L13411, keeping the implicit constant C ≥ 1 of the "≲"), K ≥ 1 and
  M·T^{(1-κ)/2}·K ≤ c whenever ε₀ ≤ (c/C)^{((1-κ)/2-3α)⁻¹} and (1-κ)/2 - 3α > 0
  (`e:admissible_timescale_smallness`, L6290).
* The exponent (1-κ)/2 - 2α at L13416: T^{(1-κ)/2}·T^{-2α} ≤ ε₀^{(1-κ)/2-2α}.

M stands for M_{T^{(L)}}(B⁺, 2) (L6277). Its monotonicity in T and the bound
M_{T₁₂} ≤ T₁₂^{-α} (L13402) are supplied by the caller and are not proved here.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

namespace AdmissibleRestart

/-! ### Real-valued calculation -/

/-- If 0 < T ≤ L⁻¹ and α ≥ 0, then L^α ≤ T^{-α} (L13402–13409). -/
theorem rpow_le_rpow_neg_of_le_inv {T L α : ℝ} (hT : 0 < T) (hTL : T ≤ L⁻¹) (hα : 0 ≤ α) :
    L ^ α ≤ T ^ (-α) := by
  have hL : 0 < L := inv_pos.mp (hT.trans_le hTL)
  have hLT : L ≤ T⁻¹ := by
    have h := (inv_le_inv₀ (inv_pos.mpr hL) hT).mpr hTL
    rwa [inv_inv] at h
  rw [Real.rpow_neg hT.le, ← Real.inv_rpow hT.le]
  exact Real.rpow_le_rpow hL.le hLT hα

/-- T ↦ T^{-α} is antitone on (0, ∞) for α ≥ 0. Used for T₁₂^{-α} ≤ (T^{(L)})^{-α}
(L13402). -/
theorem rpow_neg_le_rpow_neg_of_le {T T' α : ℝ} (hT : 0 < T) (hTT' : T ≤ T') (hα : 0 ≤ α) :
    T' ^ (-α) ≤ T ^ (-α) := by
  rw [Real.rpow_neg (hT.le.trans hTT'), Real.rpow_neg hT.le]
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos (hT.trans_le hTT') α)
    (Real.rpow_pos_of_pos hT α)).mpr (Real.rpow_le_rpow hT.le hTT' hα)

/-- For 0 < T ≤ 1 and α ≥ 0: 1 ≤ T^{-2α} (so K ≥ 1 at L13411, as L6288 requires). -/
theorem one_le_rpow_neg_two_mul {T α : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hα : 0 ≤ α) :
    1 ≤ T ^ (-(2 * α)) := by
  have h := Real.rpow_le_rpow_of_exponent_ge hT hT1 (show -(2 * α) ≤ 0 by linarith)
  rwa [Real.rpow_zero] at h

/-- Multiply the separate curvature and data losses on the restart horizon
(TeX L13429–13440). -/
theorem le_mul_rpow_neg_add_of_le_inv {T L α β M ρ H C : ℝ} (hT : 0 < T) (hTL : T ≤ L⁻¹)
    (hα : 0 ≤ α) (hC : 0 ≤ C) (hM0 : 0 ≤ M) (hM : M ≤ T ^ (-β)) (hρ : ρ ≤ L ^ α)
    (hH : H ≤ C * M * ρ) : H ≤ C * T ^ (-(α + β)) := by
  have hρT : ρ ≤ T ^ (-α) := hρ.trans (rpow_le_rpow_neg_of_le_inv hT hTL hα)
  calc H ≤ C * M * ρ := hH
    _ ≤ C * M * T ^ (-α) := mul_le_mul_of_nonneg_left hρT (mul_nonneg hC hM0)
    _ ≤ C * T ^ (-β) * T ^ (-α) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hC)
          (Real.rpow_nonneg hT.le _)
    _ = C * T ^ (-(α + β)) := by
        rw [mul_assoc, ← Real.rpow_add hT, show -β + -α = -(α + β) by ring]

/-- Use the same exponent for both the curvature and the admissibility loss. -/
theorem le_mul_rpow_neg_two_mul {T L α M ρ H C : ℝ} (hT : 0 < T) (hTL : T ≤ L⁻¹)
    (hα : 0 ≤ α) (hC : 0 ≤ C) (hM0 : 0 ≤ M) (hM : M ≤ T ^ (-α)) (hρ : ρ ≤ L ^ α)
    (hH : H ≤ C * M * ρ) : H ≤ C * T ^ (-(2 * α)) := by
  simpa only [two_mul] using le_mul_rpow_neg_add_of_le_inv hT hTL hα hC hM0 hM hρ hH

/-- Smallness `e:admissible_timescale_smallness` (L6290) for K = C·T^{-2α}: if
M ≤ T^{-α}, (1-κ)/2 - 3α > 0 and T ≤ (c/C)^{((1-κ)/2-3α)⁻¹}, then
M·T^{(1-κ)/2}·K ≤ c. -/
theorem mul_rpow_mul_le_of_le {T α κ M C c : ℝ} (hT : 0 < T) (hC : 0 < C) (hc : 0 < c)
    (he : 0 < (1 - κ) / 2 - 3 * α) (hM : M ≤ T ^ (-α))
    (hTc : T ≤ (c / C) ^ ((1 - κ) / 2 - 3 * α)⁻¹) :
    M * T ^ ((1 - κ) / 2) * (C * T ^ (-(2 * α))) ≤ c := by
  have hCne : C ≠ 0 := hC.ne'
  have hK0 : 0 ≤ C * T ^ (-(2 * α)) := mul_nonneg hC.le (Real.rpow_nonneg hT.le _)
  have hpow : T ^ ((1 - κ) / 2 - 3 * α) ≤ c / C := by
    have h := Real.rpow_le_rpow hT.le hTc he.le
    rwa [Real.rpow_inv_rpow (div_nonneg hc.le hC.le) he.ne'] at h
  have hsplit : T ^ (-α) * T ^ ((1 - κ) / 2) * (C * T ^ (-(2 * α))) =
      C * T ^ ((1 - κ) / 2 - 3 * α) := by
    rw [show (1 - κ) / 2 - 3 * α = -α + (1 - κ) / 2 + -(2 * α) by ring,
      Real.rpow_add hT, Real.rpow_add hT]
    ring
  calc M * T ^ ((1 - κ) / 2) * (C * T ^ (-(2 * α)))
      ≤ T ^ (-α) * T ^ ((1 - κ) / 2) * (C * T ^ (-(2 * α))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hT.le _)) hK0
    _ = C * T ^ ((1 - κ) / 2 - 3 * α) := hsplit
    _ ≤ C * (c / C) := mul_le_mul_of_nonneg_left hpow hC.le
    _ = c := by field_simp

/-- The exponent (1-κ)/2 - 2α at L13416: for 0 < T ≤ ε₀,
T^{(1-κ)/2}·T^{-2α} ≤ ε₀^{(1-κ)/2-2α}. -/
theorem rpow_mul_rpow_neg_two_mul_le {T ε₀ α κ : ℝ} (hT : 0 < T) (hTε : T ≤ ε₀)
    (he : 0 ≤ (1 - κ) / 2 - 2 * α) :
    T ^ ((1 - κ) / 2) * T ^ (-(2 * α)) ≤ ε₀ ^ ((1 - κ) / 2 - 2 * α) := by
  rw [← Real.rpow_add hT, ← sub_eq_add_neg]
  exact Real.rpow_le_rpow hT.le hTε he

/-! ### The horizon min(τ, L⁻¹) in `ℝ≥0∞` and its real value -/

/-- min(τ, L⁻¹) has positive real value when τ > 0 and L > 0. -/
theorem toReal_min_ofReal_inv_pos {τ : ℝ≥0∞} {L : ℝ} (hτ : 0 < τ) (hL : 0 < L) :
    0 < (min τ (ENNReal.ofReal L⁻¹)).toReal :=
  ENNReal.toReal_pos (lt_min hτ (ENNReal.ofReal_pos.mpr (inv_pos.mpr hL))).ne'
    ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top).ne

/-- The real value of min(τ, L⁻¹) is at most L⁻¹. -/
theorem toReal_min_ofReal_inv_le_inv (τ : ℝ≥0∞) {L : ℝ} (hL : 0 ≤ L) :
    (min τ (ENNReal.ofReal L⁻¹)).toReal ≤ L⁻¹ :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)).trans_eq
    (ENNReal.toReal_ofReal (inv_nonneg.mpr hL))

/-- The real value of min(τ, L⁻¹) is at most τ when τ is finite. -/
theorem toReal_min_ofReal_inv_le_toReal {τ : ℝ≥0∞} (L : ℝ) (hτ : τ ≠ ⊤) :
    (min τ (ENNReal.ofReal L⁻¹)).toReal ≤ τ.toReal :=
  ENNReal.toReal_mono hτ (min_le_left _ _)

/-! ### Specialisation to the frozen time scales -/

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- T^{(1)}(A, Φ) ≤ ε₀ (the last entry of the minimum in `main:eq-time-step-1`). -/
theorem timeScale1_le_ofReal_eps (S : YMHSetting n 𝔤 V) (ε₀ δ r γ₀ : ℝ)
    (A : Torus2 → OneFormVal 𝔤) (Φ : Torus2 → V) :
    timeScale1 S ε₀ δ r γ₀ A Φ ≤ ENNReal.ofReal ε₀ := by
  unfold timeScale1
  exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

/-- The Higgs entry in the first time scale bounds the smooth initial Higgs
norm on the admissible horizon (TeX L13424–13428). -/
theorem eLpNorm_le_of_le_timeScale1 (S : YMHSetting n 𝔤 V) {ε₀ δ r γ₀ T : ℝ}
    {A : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V} (hγ₀ : 0 < γ₀) (hT : 0 < T)
    (hBound : T ≤ (timeScale1 S ε₀ δ r γ₀ A Φ).toReal) :
    eLpNorm Φ (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)) := by
  let P := eLpNorm Φ (ENNReal.ofReal r) volume
  change P ≤ _
  by_cases hP : P = 0
  · simp [hP]
  have hTerm : timeScale1 S ε₀ δ r γ₀ A Φ ≤ P ^ (-γ₀) := by
    unfold timeScale1
    exact (min_le_right _ _).trans ((min_le_left _ _).trans_eq (ite_eq_right hP))
  have hFinite : timeScale1 S ε₀ δ r γ₀ A Φ ≠ ⊤ :=
    ((timeScale1_le_ofReal_eps S ε₀ δ r γ₀ A Φ).trans_lt ENNReal.ofReal_lt_top).ne
  have hNegative : ENNReal.ofReal T ≤ P ^ (-γ₀) :=
    ((ENNReal.ofReal_le_ofReal hBound).trans_eq (ENNReal.ofReal_toReal hFinite)).trans hTerm
  have hPower := (ENNReal.le_rpow_inv_iff_of_neg (neg_lt_zero.mpr hγ₀)).2 hNegative
  simpa only [inv_neg, ← ENNReal.ofReal_rpow_of_pos hT] using hPower

/-- T^{(1)}(A, Φ) ≤ δ_step (the third entry of the minimum in `main:eq-time-step-1`). -/
theorem timeScale1_le_ofReal_delta (S : YMHSetting n 𝔤 V) (ε₀ δ r γ₀ : ℝ)
    (A : Torus2 → OneFormVal 𝔤) (Φ : Torus2 → V) :
    timeScale1 S ε₀ δ r γ₀ A Φ ≤ ENNReal.ofReal δ := by
  unfold timeScale1
  exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

/-- T^{(1)}(A, Φ) > 0 for ε₀, δ > 0, finite curvature energy and finite ‖Φ‖_{L^r}
(as `timeScale1_zero_pos`, now with a general Higgs field). -/
theorem timeScale1_pos_of_ne_top (S : YMHSetting n 𝔤 V) {ε₀ δ : ℝ} (r γ₀ : ℝ)
    (hε₀ : 0 < ε₀) (hδ : 0 < δ) {A : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V}
    (hfin : eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume ≠ ⊤)
    (hΦ : eLpNorm Φ (ENNReal.ofReal r) volume ≠ ⊤) :
    0 < timeScale1 S ε₀ δ r γ₀ A Φ := by
  unfold timeScale1
  refine lt_min ?_ (lt_min ?_ (lt_min (ENNReal.ofReal_pos.mpr hδ) (ENNReal.ofReal_pos.mpr hε₀)))
  · split_ifs with h0
    · simp
    · apply ENNReal.ofReal_pos.mpr
      have hN := ENNReal.toReal_pos h0 hfin
      have hlog : 0 < Real.log (max (eLpNorm (fun x => twoFormNorm (curvature S A x)) 2
          volume).toReal 2) :=
        Real.log_pos (lt_of_lt_of_le one_lt_two (le_max_right _ _))
      exact mul_pos (mul_pos hε₀ (inv_pos.mpr hN)) hlog
  · split_ifs with h0
    · simp
    · exact ENNReal.rpow_pos (pos_iff_ne_zero.mpr h0) hΦ

/-- The smooth horizon (T^{(1)} ∧ T^{(2)})(A, Φ) is finite. -/
theorem min_timeScale_ne_top (S : YMHSetting n 𝔤 V) (ε₀ δ r γ₀ : ℝ)
    (A : Torus2 → OneFormVal 𝔤) (Φ : Torus2 → V) :
    min (timeScale1 S ε₀ δ r γ₀ A Φ) (timeScale2 S ε₀ A) ≠ ⊤ :=
  (((min_le_left _ _).trans (timeScale1_le_ofReal_eps S ε₀ δ r γ₀ A Φ)).trans_lt
    ENNReal.ofReal_lt_top).ne

/-- T^{(L)} > 0 for smooth A, ‖Φ‖_{L^r} < ∞ and L > 0 (L13387). -/
theorem restartHorizon_pos (S : YMHSetting n 𝔤 V) {ε₀ δ L : ℝ} (r γ₀ : ℝ)
    (hε₀ : 0 < ε₀) (hδ : 0 < δ) (hL : 0 < L) {A : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hΦ : eLpNorm Φ (ENNReal.ofReal r) volume ≠ ⊤) :
    0 < (min (min (timeScale1 S ε₀ δ r γ₀ A Φ) (timeScale2 S ε₀ A))
      (ENNReal.ofReal L⁻¹)).toReal := by
  have hA1 : ContDiff ℝ 1 (A ∘ torusProj) := hA.of_le (by simp)
  have hfin := (eLpNorm_twoFormNorm_curvature_lt_top S hA1).ne
  exact toReal_min_ofReal_inv_pos
    (lt_min (timeScale1_pos_of_ne_top S r γ₀ hε₀ hδ hfin hΦ)
      (lt_min_iff.mp (timeScale_pos S r γ₀ hε₀ hδ hA)).2) hL

/-- T^{(L)} ≤ ε₀ (used as "T^{(L)} ≤ ε₀" at L13439). -/
theorem restartHorizon_le_eps (S : YMHSetting n 𝔤 V) {ε₀ : ℝ} (δ r γ₀ L : ℝ)
    (hε₀ : 0 ≤ ε₀) (A : Torus2 → OneFormVal 𝔤) (Φ : Torus2 → V) :
    (min (min (timeScale1 S ε₀ δ r γ₀ A Φ) (timeScale2 S ε₀ A))
      (ENNReal.ofReal L⁻¹)).toReal ≤ ε₀ :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((min_le_left _ _).trans ((min_le_left _ _).trans
      (timeScale1_le_ofReal_eps S ε₀ δ r γ₀ A Φ)))).trans_eq (ENNReal.toReal_ofReal hε₀)

/-- The quantitative calculation of L13400–13411, on the real value T of T^{(L)}:
0 < T ≤ 1; M ≤ T^{-α}; the heat comparison gives H ≤ C·T^{-2α}; K = C·T^{-2α} ≥ 1; and
M·T^{(1-κ)/2}·K ≤ c once ε₀ ≤ (c/C)^{((1-κ)/2-3α)⁻¹}. Here `hM` is the caller's
M_{T^{(L)}} ≤ M_{T₁₂} ≤ T₁₂^{-α} (L13402), `hρ` is admissibility (L13380), and `hH` is the
heat comparison (L13406–13408) with its implicit constant C. Internal helper, not
`pr:admissible_timescale`. -/
theorem restartHorizon_calc (S : YMHSetting n 𝔤 V) {ε₀ δ L α κ M ρ H C c : ℝ} (r γ₀ : ℝ)
    (hε₀ : 0 < ε₀) (hδ : 0 < δ) (hL : 1 ≤ L) {A : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hΦ : eLpNorm Φ (ENNReal.ofReal r) volume ≠ ⊤) (hα : 0 ≤ α) (hM0 : 0 ≤ M)
    (hM : M ≤ (min (timeScale1 S ε₀ δ r γ₀ A Φ) (timeScale2 S ε₀ A)).toReal ^ (-α))
    (hρ : ρ ≤ L ^ α) (hC : 1 ≤ C) (hH : H ≤ C * M * ρ)
    (he : 0 < (1 - κ) / 2 - 3 * α) (hc : 0 < c)
    (hε₀c : ε₀ ≤ (c / C) ^ ((1 - κ) / 2 - 3 * α)⁻¹) :
    let T := (min (min (timeScale1 S ε₀ δ r γ₀ A Φ) (timeScale2 S ε₀ A))
      (ENNReal.ofReal L⁻¹)).toReal
    0 < T ∧ T ≤ 1 ∧ M ≤ T ^ (-α) ∧ H ≤ C * T ^ (-(2 * α)) ∧ 1 ≤ C * T ^ (-(2 * α)) ∧
      M * T ^ ((1 - κ) / 2) * (C * T ^ (-(2 * α))) ≤ c := by
  intro T
  have hL0 : (0 : ℝ) < L := by linarith
  have hT : 0 < T := restartHorizon_pos S r γ₀ hε₀ hδ hL0 hA hΦ
  have hTL : T ≤ L⁻¹ := toReal_min_ofReal_inv_le_inv _ hL0.le
  have hT1 : T ≤ 1 := hTL.trans (inv_le_one_of_one_le₀ hL)
  have hTτ : T ≤ (min (timeScale1 S ε₀ δ r γ₀ A Φ) (timeScale2 S ε₀ A)).toReal :=
    toReal_min_ofReal_inv_le_toReal L (min_timeScale_ne_top S ε₀ δ r γ₀ A Φ)
  have hMT : M ≤ T ^ (-α) := hM.trans (rpow_neg_le_rpow_neg_of_le hT hTτ hα)
  have hTc : T ≤ (c / C) ^ ((1 - κ) / 2 - 3 * α)⁻¹ :=
    (restartHorizon_le_eps S δ r γ₀ L hε₀.le A Φ).trans hε₀c
  refine ⟨hT, hT1, hMT, ?_, ?_, ?_⟩
  · exact le_mul_rpow_neg_two_mul hT hTL hα (by linarith) hM0 hMT hρ hH
  · exact hC.trans (le_mul_of_one_le_right (by linarith) (one_le_rpow_neg_two_mul hT hT1 hα))
  · exact mul_rpow_mul_le_of_le hT (by linarith) hc he hMT hTc

end AdmissibleRestart

/-! ### First crossing for the second time scale -/

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- Internal (#100; TeX L13279–13298). The real spatial `L²` norm of curvature. -/
@[expose] noncomputable def curvatureL2 (S : YMHSetting n 𝔤 V) (A : Torus2 → Conn) : ℝ :=
  (eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume).toReal

/-- Internal (#100; TeX L13283–13299). The first crossing and lower bound for `T^{(2)}`. -/
@[expose] def timeScale2_firstCrossing_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ {ε : ℝ} {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn},
    0 < ε → ε ≤ 1 → IsSmoothYMFlowFrom S A B →
    let t := (timeScale2 S ε A).toReal
    let E := fun s => curvatureL2 S (B s) ^ 2
    0 < t ∧ t ≤ 1 ∧ E 0 - E t = ε * t⁻¹ * Real.log t⁻¹ ∧
      (∀ s ∈ Ioo (0 : ℝ) t, E 0 - E s < ε * s⁻¹ * Real.log s⁻¹) ∧
      ε * (max (curvatureL2 S A) 2) ^ (-2 : ℝ) *
        Real.log (max (curvatureL2 S A) 2) ≤ t

/-- Internal (#100; TeX L13290–13299). The threshold is above `X²` before the
explicit lower bound for the crossing time. -/
private theorem timeScale2_threshold_gt_sq {ε X : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hX2 : 2 ≤ X) :
    let a := ε * X ^ (-2 : ℝ) * Real.log X
    0 < a ∧ a ≤ 1 ∧ ∀ {s : ℝ}, 0 < s → s < a → X ^ 2 < ε * s⁻¹ * Real.log s⁻¹ := by
  intro a
  have hX1 : 1 < X := one_lt_two.trans_le hX2
  have hX : 0 < X := zero_lt_one.trans hX1
  have hlog := Real.log_pos hX1
  have ha : 0 < a := mul_pos (mul_pos hε (Real.rpow_pos_of_pos hX _)) hlog
  have haX : a * X ^ 2 = ε * Real.log X := by
    dsimp only [a]
    rw [Real.rpow_neg hX.le, Real.rpow_two]
    calc
      _ = ε * Real.log X * ((X ^ 2)⁻¹ * X ^ 2) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ hX.ne'), mul_one]
  have hainv : a ≤ X⁻¹ := by
    apply (mul_le_mul_iff_left₀ (pow_pos hX 2)).mp
    rw [haX, pow_two, ← mul_assoc, inv_mul_cancel₀ hX.ne', one_mul]
    exact (mul_le_of_le_one_left hlog.le hε1).trans (Real.log_le_self hX.le)
  refine ⟨ha, hainv.trans (inv_le_one_of_one_le₀ hX1.le), ?_⟩
  intro s hs hsa
  have hXs : X < s⁻¹ := by
    have h := (inv_lt_inv₀ (inv_pos.mpr hX) hs).2 (hsa.trans_le hainv)
    rwa [inv_inv] at h
  have hsX : s * X ^ 2 < ε * Real.log X := by
    rw [← haX]
    exact mul_lt_mul_of_pos_right hsa (pow_pos hX 2)
  calc
    X ^ 2 < (ε * Real.log X) / s := (lt_div_iff₀ hs).2 (by rwa [mul_comm])
    _ ≤ ε * s⁻¹ * Real.log s⁻¹ := by
      rw [div_eq_mul_inv, mul_right_comm]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hX hXs.le)
        (mul_nonneg hε.le (inv_nonneg.mpr hs.le))

/-- Internal (#100; TeX L13283–13299). The smooth-flow energy identity identifies
the frozen dissipation crossing with the first crossing of the curvature energy drop. -/
theorem timeScale2_firstCrossing_internal_thm (S : YMHSetting n 𝔤 V) :
    timeScale2_firstCrossing_internal S := by
  intro ε A B hε hε1 hB t E
  let Q (s : ℝ) := 2 * ∫⁻ r in Icc (0 : ℝ) s, ∫⁻ x, ‖covDivCurvature S (B r) x‖ₑ ^ 2
  let f (s : ℝ) := ε * s⁻¹ * Real.log s⁻¹
  let D (s : ℝ) := E 0 - E s
  let X := max (curvatureL2 S A) 2
  let a := ε * X ^ (-2 : ℝ) * Real.log X
  obtain ⟨ha, ha1, hthreshold⟩ := timeScale2_threshold_gt_sq hε hε1 (le_max_right
    (curvatureL2 S A) 2)
  -- Express the curvature energy as a continuous real integral on [0, 1].
  have hB₁ : IsYMFlowOn S (Icc 0 1) B :=
    ⟨hB.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun s hs => hB.1.2 s (interior_mono Icc_subset_Ici_self hs)⟩
  obtain ⟨hcf, _⟩ := IsYMFlowOn.continuous_energy_densities S zero_lt_one hB₁
  have henergy (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      eLpNorm (fun x => twoFormNorm (curvature S (B s) x)) 2 volume ^ 2 =
        ENNReal.ofReal (∫ x, ‖curvature S (B s) x 0 1‖ ^ 2) :=
    eLpNorm_twoFormNorm_curvature_sq S
      (hcf.comp ((continuous_const (y := (⟨s, hs⟩ : Icc (0 : ℝ) 1))).prodMk continuous_id))
  have hE (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : E s = ∫ x, ‖curvature S (B s) x 0 1‖ ^ 2 := by
    change curvatureL2 S (B s) ^ 2 = _
    rw [curvatureL2, ← ENNReal.toReal_pow, henergy s hs,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  have hEc : ContinuousOn E (Icc (0 : ℝ) 1) := by
    refine ContinuousOn.congr ?_ hE
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun s : Icc (0 : ℝ) 1 => ∫ x, ‖curvature S (B s) x 0 1‖ ^ 2)
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (s := univ)
      (f := fun (s : Icc (0 : ℝ) 1) x => ‖curvature S (B s) x 0 1‖ ^ 2) hcf isCompact_univ
  have hDc : ContinuousOn D (Icc (0 : ℝ) 1) := continuousOn_const.sub hEc
  have hD (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      D s = (Q s).toReal ∧ Q s ≠ ⊤ := by
    have hid := IsSmoothYMFlowFrom.energy_identity S hB hs.1
    rw [← hB.2, henergy s hs, henergy 0 ⟨le_rfl, zero_le_one⟩, ← hE s hs,
      ← hE 0 ⟨le_rfl, zero_le_one⟩] at hid
    change ENNReal.ofReal (E s) + Q s = ENNReal.ofReal (E 0) at hid
    have hQ : Q s ≠ ⊤ := by
      intro htop
      simp [htop] at hid
    have h := congrArg ENNReal.toReal hid
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hQ,
      ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)] at h
    exact ⟨(eq_sub_of_add_eq' h).symm, hQ⟩
  have hhit (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ENNReal.ofReal (f s) ≤ Q s ↔ f s ≤ D s := by
    obtain ⟨hreal, hfin⟩ := hD s hs
    rw [← ENNReal.ofReal_toReal hfin, ← hreal,
      ENNReal.ofReal_le_ofReal_iff (hreal.symm ▸ ENNReal.toReal_nonneg)]
  have hE0 : E 0 ≤ X ^ 2 := by
    change curvatureL2 S (B 0) ^ 2 ≤ X ^ 2
    rw [hB.2]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (le_max_left _ _) _
  have hbound (s : ℝ) (hs : 0 < s) (hh : ENNReal.ofReal (f s) ≤ Q s) : a ≤ s := by
    by_contra! hsa
    have hle := (hhit s ⟨hs.le, hsa.le.trans ha1⟩).mp hh
    exact (hthreshold hs hsa).not_ge
      (hle.trans ((sub_le_self _ (sq_nonneg _)).trans hE0))
  -- The first hit is the least point of a nonempty compact set in [a, 1].
  have hfc (s : ℝ) (hs : 0 < s) : ContinuousAt f s := by
    have hinv : ContinuousAt (fun r : ℝ => r⁻¹) s := continuousAt_id.inv₀ hs.ne'
    exact (continuousAt_const.mul hinv).mul (hinv.log (inv_ne_zero hs.ne'))
  let P := {s ∈ Icc a 1 | f s ≤ D s}
  have hPcompact : IsCompact P := by
    have hsub : Icc a 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left ha.le
    have hfc' : ContinuousOn f (Icc a 1) := fun s hs =>
      (hfc s (ha.trans_le hs.1)).continuousWithinAt
    have heq : P = Icc a 1 ∩ (fun s => f s - D s) ⁻¹' Iic 0 := by
      ext s
      simp [P]
    rw [heq]
    exact isCompact_Icc.of_isClosed_subset
      ((hfc'.sub (hDc.mono hsub)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  have hPone : 1 ∈ P := ⟨⟨ha1, le_rfl⟩, (hhit 1 ⟨zero_le_one, le_rfl⟩).mp (by simp [f])⟩
  obtain ⟨r, hPr, hleast⟩ := hPcompact.exists_isLeast ⟨1, hPone⟩
  have hrpos : 0 < r := ha.trans_le hPr.1.1
  have hTr : timeScale2 S ε A = ENNReal.ofReal r := by
    rw [timeScale2_eq S ε hB]
    refine le_antisymm (iInf₂_le r ⟨hrpos, (hhit r ⟨hrpos.le, hPr.1.2⟩).mpr hPr.2⟩) ?_
    refine le_iInf₂ fun s hs => ENNReal.ofReal_le_ofReal ?_
    by_cases hs1 : s ≤ 1
    · exact hleast ⟨⟨hbound s hs.1 hs.2, hs1⟩, (hhit s ⟨hs.1.le, hs1⟩).mp hs.2⟩
    · exact hPr.1.2.trans (le_of_not_ge hs1)
  have htr : t = r := by
    dsimp only [t]
    rw [hTr, ENNReal.toReal_ofReal hrpos.le]
  rw [htr]
  have hstrict (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) r) : D s < f s := by
    by_contra! hh
    have hs1 := hs.2.le.trans hPr.1.2
    have hsa := hbound s hs.1 ((hhit s ⟨hs.1.le, hs1⟩).mpr hh)
    exact hs.2.not_ge (hleast ⟨⟨hsa, hs1⟩, hh⟩)
  refine ⟨hrpos, hPr.1.2, le_antisymm ?_ hPr.2, hstrict, hPr.1.1⟩
  have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hrpos.le, hPr.1.2⟩
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[<] r := mem_of_superset (Ioo_mem_nhdsLT hrpos)
    fun s hs => ⟨hs.1.le, hs.2.le.trans hPr.1.2⟩
  have hlim := (hDc r hrI).tendsto.mono_left (nhdsWithin_le_of_mem hmem)
  refine le_of_tendsto_of_tendsto hlim
    ((hfc r hrpos).tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT hrpos] with s hs using (hstrict s hs).le

/-! ### Young absorption for the Higgs replacement error -/

/-- Internal (#100; TeX L13887–13904). Absorption of the Higgs replacement error into
one quarter of the dissipative term and a remainder of order `t ^ (-1 + κ)`. -/
@[expose] def ordinary_higgs_replacement_young_internal : Prop :=
  ∀ {b γ κ c K : ℝ}, 0 < b → b < γ + 2 → 0 ≤ κ →
    b / (γ + 2 - b) ≤ 1 - κ → 0 < c → 0 ≤ K →
    ∃ C ≥ (0 : ℝ), ∀ {X t : ℝ}, 0 ≤ X → t ∈ Ioc 0 1 →
      K * X ^ b ≤ (c / 4) * X ^ (γ + 2) * t + C * t ^ (-1 + κ)

/-- Internal (#100; TeX L13893–13904). Use conjugate powers `(γ + 2) / b` and
`(γ + 2) / (γ + 2 - b)` in Young's inequality. -/
theorem ordinary_higgs_replacement_young_internal_thm :
    ordinary_higgs_replacement_young_internal := by
  intro b γ κ c K hb hbg _hκ hexp hc hK
  let p := (γ + 2) / b
  let q := (γ + 2) / (γ + 2 - b)
  have hg : 0 < γ + 2 := hb.trans hbg
  have hpq : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨(one_lt_div hb).2 hbg, ?_⟩
    dsimp only [p, q]
    rw [inv_div, inv_div, ← add_div]
    rw [show b + (γ + 2 - b) = γ + 2 by ring, div_self hg.ne']
  have hbp : b * p = γ + 2 := by
    dsimp only [p]
    exact mul_div_cancel₀ _ hb.ne'
  have hqp : -p⁻¹ * q = -(b / (γ + 2 - b)) := by
    dsimp only [p, q]
    rw [inv_div, neg_mul, div_mul_div_cancel₀ hg.ne']
  let d := (c / 4 * p) ^ p⁻¹
  have hd0 : 0 < c / 4 * p := mul_pos (div_pos hc (by norm_num)) hpq.pos
  have hd : 0 < d := Real.rpow_pos_of_pos hd0 _
  have hd_pow : d ^ p = c / 4 * p := Real.rpow_inv_rpow hd0.le hpq.ne_zero
  have hKd : 0 ≤ K / d := div_nonneg hK hd.le
  let C := (K / d) ^ q / q
  have hC : 0 ≤ C := div_nonneg (Real.rpow_nonneg hKd _) hpq.symm.nonneg
  refine ⟨C, hC, ?_⟩
  intro X t hX ht
  have hXb : 0 ≤ X ^ b := Real.rpow_nonneg hX _
  have htinv : 0 ≤ t ^ p⁻¹ := Real.rpow_nonneg ht.1.le _
  have hprod : (d * (X ^ b * t ^ p⁻¹)) * (K / d * t ^ (-p⁻¹)) = K * X ^ b := by
    calc
      _ = (d * (K / d)) * X ^ b * (t ^ p⁻¹ * t ^ (-p⁻¹)) := by ring
      _ = _ := by
        rw [mul_div_cancel₀ K hd.ne', ← Real.rpow_add ht.1, add_neg_cancel,
          Real.rpow_zero, mul_one]
  have hmain : (d * (X ^ b * t ^ p⁻¹)) ^ p / p = (c / 4) * X ^ (γ + 2) * t := by
    rw [Real.mul_rpow hd.le (mul_nonneg hXb htinv), Real.mul_rpow hXb htinv, hd_pow,
      ← Real.rpow_mul hX, hbp, Real.rpow_inv_rpow ht.1.le hpq.ne_zero]
    rw [show c / 4 * p * (X ^ (γ + 2) * t) = ((c / 4) * X ^ (γ + 2) * t) * p by ring,
      mul_div_cancel_right₀ _ hpq.ne_zero]
  have hrem : (K / d * t ^ (-p⁻¹)) ^ q / q = C * t ^ (-(b / (γ + 2 - b))) := by
    rw [Real.mul_rpow hKd (Real.rpow_nonneg ht.1.le _), ← Real.rpow_mul ht.1.le, hqp]
    dsimp only [C]
    ring
  have hyoung := Real.young_inequality_of_nonneg (mul_nonneg hd.le (mul_nonneg hXb htinv))
    (mul_nonneg hKd (Real.rpow_nonneg ht.1.le (-p⁻¹))) hpq
  rw [hprod, hmain, hrem] at hyoung
  exact hyoung.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith only [hexp])) hC))

/-! ### Adjacent time scales -/

/-- Internal (#100; TeX L13747–13750). The endpoint energy bound controls the
preceding step length by a power of the next uncapped horizon. -/
@[expose] def ordinary_endpoint_scale_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ γ₁ : ℝ in 𝓝[>] 4, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∀ {K : ℝ}, 0 < K → ∀ {ε : ℝ}, 0 < ε →
    ∃ C > (0 : ℝ), ∀ {δ t : ℝ} {A : Torus2 → Conn} {H : Torus2 → V},
      0 < δ → t ∈ Ioc 0 (min ε δ) →
      ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) → Continuous H →
      covEnergy S (rOf ϰ) γ₁ 3 A H ≤ ENNReal.ofReal (K * t ^ (-4 : ℝ)) →
      t ≤ C * (min (timeScale1 S ε δ (rOf ϰ) γ₀ A H)
        (timeScale2 S ε A)).toReal ^ (1 / 10 : ℝ)

/-- Internal (#100; TeX L13748–13769). Bound both time scales using the curvature
square and the Higgs cube in the endpoint energy. -/
theorem ordinary_endpoint_scale_internal_thm (S : YMHSetting n 𝔤 V) :
    ordinary_endpoint_scale_internal S := by
  filter_upwards [Ioo_mem_nhdsGT (show (2 : ℝ) < 3 by norm_num)] with γ₀ hγ₀
  refine Eventually.of_forall fun γ₁ => Eventually.of_forall fun ϰ => ?_
  intro K hK ε hε
  let M := K + 1
  let U := max 1 ε
  let d := min (1 / 2 : ℝ) (min (ε / (2 * M)) (min (ε * Real.log 2 / M) (M ^ (-γ₀ / 3))))
  have hM : 0 < M := by dsimp [M]; linarith
  have hU : 0 < U := zero_lt_one.trans_le (le_max_left _ _)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdhalf : d ≤ 1 / 2 := min_le_left _ _
  have hd₂ : d ≤ ε / (2 * M) := (min_le_right _ _).trans (min_le_left _ _)
  have hdF : d ≤ ε * Real.log 2 / M :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdH : d ≤ M ^ (-γ₀ / 3) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨U * d ^ (-(1 / 10 : ℝ)), mul_pos hU (Real.rpow_pos_of_pos hd _), ?_⟩
  intro δ t A H _hδ ht _hA _hH hE
  let u := t / U
  have hu : 0 < u := div_pos ht.1 hU
  have hu₁ : u ≤ 1 := (div_le_one hU).2 ((ht.2.trans (min_le_left _ _)).trans (le_max_right _ _))
  have hut : u ≤ t := div_le_self ht.1.le (le_max_left _ _)
  have hE' : covEnergy S (rOf ϰ) γ₁ 3 A H ≤ ENNReal.ofReal (K * u ^ (-4 : ℝ)) :=
    hE.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hu hut (by norm_num)) hK.le))
  let F := eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume
  let R := eLpNorm H (ENNReal.ofReal (rOf ϰ)) volume
  have hF : F ^ 2 ≤ ENNReal.ofReal (K * u ^ (-4 : ℝ)) := by
    refine le_trans ?_ hE'
    unfold covEnergy
    exact (le_self_add.trans le_self_add).trans le_self_add
  have hR : R ^ (3 : ℝ) ≤ ENNReal.ofReal (K * u ^ (-4 : ℝ)) := by
    refine le_trans ?_ hE'
    unfold covEnergy
    exact le_add_self.trans le_self_add
  have hu₄ : 1 ≤ u ^ (-4 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_ge hu hu₁ (by norm_num : (-4 : ℝ) ≤ 0)).trans_eq'
      (Real.rpow_zero u)
  have hMu : 0 < M * u ^ (-4 : ℝ) := mul_pos hM (Real.rpow_pos_of_pos hu _)
  have hKMu : K * u ^ (-4 : ℝ) + 1 ≤ M * u ^ (-4 : ℝ) := by
    simpa only [M, add_mul, one_mul] using add_le_add_right hu₄ (K * u ^ (-4 : ℝ))
  have hFreal : F.toReal ≤ M * u ^ (-4 : ℝ) := by
    have hsq := ENNReal.toReal_mono ENNReal.ofReal_ne_top hF
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal
      (mul_nonneg hK.le (Real.rpow_nonneg hu.le _))] at hsq
    exact (show F.toReal ≤ K * u ^ (-4 : ℝ) + 1 by
      nlinarith [sq_nonneg (F.toReal - 1)]).trans hKMu
  have hu_split : u ^ (-4 : ℝ) * u ^ (4 : ℝ) = 1 := by
    rw [← Real.rpow_add hu, show (-4 : ℝ) + 4 = 0 by norm_num, Real.rpow_zero]
  have hu₁₀ : u ^ (10 : ℝ) ≤ u ^ (4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hu hu₁ (by norm_num)
  have hdu : d * u ^ (10 : ℝ) ≤ u :=
    (mul_le_of_le_one_left (Real.rpow_nonneg hu.le _) (hdhalf.trans (by norm_num))).trans
      ((Real.rpow_le_rpow_of_exponent_ge hu hu₁ (show (1 : ℝ) ≤ 10 by norm_num)).trans_eq
        (Real.rpow_one u))
  have h1 : ENNReal.ofReal (d * u ^ (10 : ℝ)) ≤ timeScale1 S ε δ (rOf ϰ) γ₀ A H := by
    unfold timeScale1
    apply le_min
    · change ENNReal.ofReal _ ≤ if F = 0 then ⊤ else
        ENNReal.ofReal (ε * F.toReal⁻¹ * Real.log (max F.toReal 2))
      split_ifs with hF0
      · exact le_top
      · have hFfin : F ≠ ⊤ := by
          intro htop
          simp [htop] at hF
        have hFpos := ENNReal.toReal_pos hF0 hFfin
        apply ENNReal.ofReal_le_ofReal
        calc
          d * u ^ (10 : ℝ) ≤ (ε * Real.log 2 / M) * u ^ (4 : ℝ) :=
            mul_le_mul hdF hu₁₀ (Real.rpow_nonneg hu.le _) (by positivity)
          _ = ε * (M * u ^ (-4 : ℝ))⁻¹ * Real.log 2 := by
            rw [mul_inv, show (u ^ (-4 : ℝ))⁻¹ = u ^ (4 : ℝ) by
              rw [Real.rpow_neg hu.le, inv_inv]]
            simp only [div_eq_mul_inv]
            ring
          _ ≤ ε * F.toReal⁻¹ * Real.log (max F.toReal 2) := mul_le_mul
            (mul_le_mul_of_nonneg_left ((inv_le_inv₀ hMu hFpos).2 hFreal) hε.le)
            (Real.log_le_log (by norm_num) (le_max_right _ _)) (by positivity) (by positivity)
    · refine le_min ?_ (le_min (ENNReal.ofReal_le_ofReal (hdu.trans (hut.trans
        (ht.2.trans (min_le_right _ _))))) (ENNReal.ofReal_le_ofReal (hdu.trans
        (hut.trans (ht.2.trans (min_le_left _ _))))))
      change ENNReal.ofReal _ ≤ if R = 0 then ⊤ else R ^ (-γ₀)
      split_ifs
      · exact le_top
      · have hR' : R ≤ (ENNReal.ofReal (M * u ^ (-4 : ℝ))) ^ (3 : ℝ)⁻¹ :=
          (ENNReal.le_rpow_inv_iff (by norm_num)).2
            (hR.trans (ENNReal.ofReal_le_ofReal (by linarith only [hKMu])))
        have hpow : (ENNReal.ofReal (M * u ^ (-4 : ℝ))) ^ (-γ₀ / 3) ≤ R ^ (-γ₀) := by
          rw [show -γ₀ / 3 = (3 : ℝ)⁻¹ * -γ₀ by ring, ENNReal.rpow_mul]
          rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
          exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hR' (by linarith only [hγ₀.1]))
        refine le_trans ?_ hpow
        rw [ENNReal.ofReal_rpow_of_pos hMu, Real.mul_rpow hM.le (Real.rpow_nonneg hu.le _),
          ← Real.rpow_mul hu.le]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul hdH
          (Real.rpow_le_rpow_of_exponent_ge hu hu₁ (by linarith only [hγ₀.2]))
          (Real.rpow_nonneg hu.le _) (Real.rpow_nonneg hM.le _))
  have h2 : ENNReal.ofReal (d * u ^ (10 : ℝ)) ≤ timeScale2 S ε A := by
    refine le_trans (ENNReal.ofReal_le_ofReal (le_min ?_ ?_))
      (le_timeScale2_of_energy_le S hε (mul_nonneg hK.le (Real.rpow_nonneg hu.le _)) hF)
    · exact (mul_le_of_le_one_right hd.le
        (Real.rpow_le_one hu.le hu₁ (by norm_num))).trans hdhalf
    · calc
        d * u ^ (10 : ℝ) ≤ (ε / (2 * M)) * u ^ (4 : ℝ) :=
          mul_le_mul hd₂ hu₁₀ (Real.rpow_nonneg hu.le _) (by positivity)
        _ ≤ ε / (2 * (K * u ^ (-4 : ℝ) + 1)) := by
          rw [le_div_iff₀ (by positivity)]
          calc
            _ ≤ (ε / (2 * M)) * u ^ (4 : ℝ) * (2 * (M * u ^ (-4 : ℝ))) := by gcongr
            _ = ε := by
              calc
                _ = ε * (u ^ (-4 : ℝ) * u ^ (4 : ℝ)) := by field_simp
                _ = ε := by rw [hu_split, mul_one]
  have hmin := ENNReal.toReal_mono
    (AdmissibleRestart.min_timeScale_ne_top S ε δ (rOf ϰ) γ₀ A H) (le_min h1 h2)
  rw [ENNReal.toReal_ofReal (by positivity)] at hmin
  have hroot := Real.rpow_le_rpow (by positivity) hmin (show 0 ≤ (1 / 10 : ℝ) by norm_num)
  rw [Real.mul_rpow hd.le (Real.rpow_nonneg hu.le _), ← Real.rpow_mul hu.le,
    show (10 : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] at hroot
  calc
    t = U * d ^ (-(1 / 10 : ℝ)) * (d ^ (1 / 10 : ℝ) * u) := by
      rw [mul_assoc U, ← mul_assoc (d ^ (-(1 / 10 : ℝ))), ← Real.rpow_add hd,
        neg_add_cancel, Real.rpow_zero, one_mul, mul_div_cancel₀ _ hU.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hroot (by positivity)

/-! ### Active near-Yang–Mills scale -/

/-- Internal (#100; TeX L13375–13389). The smooth horizon with the inverse
admissibility cap. -/
@[expose] noncomputable def capOf (S : YMHSetting n 𝔤 V) (ε δ r γ₀ : ℝ) (A : Torus2 → Conn)
    (H : Torus2 → V) (L : ℕ) : ℝ≥0 :=
  Real.toNNReal (min (min (timeScale1 S ε δ r γ₀ A H) (timeScale2 S ε A))
    (ENNReal.ofReal ((L : ℝ)⁻¹))).toReal

/-- Internal (#100; TeX L14053–14064). A small decrease forces the horizon to
equal the curvature-only first scale and gives a curvature lower bound at the endpoint. -/
@[expose] def close_YM_connection_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ {ε Cchange r γ₀ γ₁ c₄ cᵣ : ℝ}, 0 < ε → 0 ≤ Cchange →
    2 < γ₀ → γ₀ < 5 / 2 → 0 ≤ γ₁ → 0 ≤ c₄ → 0 < cᵣ →
    ∃ δ₀ > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ {δ : ℝ}, 0 < δ → δ < δ₀ →
      ∀ {L : ℕ} {A : Torus2 → Conn} {H : Torus2 → V}
        {Bplus Bactual : ℝ → Torus2 → Conn} {h : ℝ → Torus2 → V},
        1 ≤ L → IsSmoothYMFlowFrom S A Bplus → Continuous H →
        let T : ℝ := capOf S ε δ r γ₀ A H L
        T < (L : ℝ)⁻¹ →
        deterministicDecrease S r γ₁ c₄ cᵣ T Bplus Bactual H h ≤ (16 * Cchange + 1) * T⁻¹ →
        ENNReal.ofReal T = timeScale1 S ε δ r γ₀ A 0 ∧
          (T < min δ ε → c * |Real.log T| / T ≤ curvatureL2 S (Bplus T))

/-- Internal (#100; TeX L14069–14073). The smooth curvature energy drops by the
real dissipation on each positive-length subinterval. -/
private theorem nearYM_curvature_energy_identity (S : YMHSetting n 𝔤 V)
    {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn} (hB : IsSmoothYMFlowFrom S A B)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    curvatureL2 S (B t) ^ 2 +
        2 * (∫ v in Ioc s t, ∫ x : Torus2, ‖covDivCurvature S (B v) x‖ ^ 2) =
      curvatureL2 S (B s) ^ 2 := by
  have hsub : Icc s t ⊆ Ici 0 := fun _ hv => hs.trans hv.1
  have hBI : IsYMFlowOn S (Icc s t) B :=
    ⟨hB.1.1.mono (prod_mono hsub Subset.rfl), fun v hv => hB.1.2 v (interior_mono hsub hv)⟩
  have hE (v : ℝ) (hv : 0 ≤ v) :
      curvatureL2 S (B v) ^ 2 = ∫ x, ‖curvature S (B v) x 0 1‖ ^ 2 := by
    have hslice := contDiff_torus_slice hB.1.1 (show v ∈ Ici 0 from hv)
    have hc := continuous_curvature_zero_one S (hslice.of_le (by simp))
    rw [curvatureL2, ← ENNReal.toReal_pow, eLpNorm_twoFormNorm_curvature_sq S (hc.norm.pow 2),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  rw [hE t (hs.trans hst.le), hE s hs, ← intervalIntegral.integral_of_le hst.le]
  exact IsYMFlowOn.curvature_energy_identity S hst.le hBI

/-- Internal (#100; TeX L14069–14073). The crossing time is monotone in its
threshold coefficient, including the region where the threshold is nonpositive. -/
private theorem nearYM_timeScale2_mono (S : YMHSetting n 𝔤 V)
    {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn} (hB : IsSmoothYMFlowFrom S A B)
    {e ε : ℝ} (he : 0 ≤ e) (heε : e ≤ ε) :
    timeScale2 S e A ≤ timeScale2 S ε A := by
  rw [timeScale2_eq S e hB, timeScale2_eq S ε hB]
  refine le_iInf₂ fun t ht => iInf₂_le t ⟨ht.1, ?_⟩
  by_cases ht₁ : t ≤ 1
  · have hlog := Real.log_nonneg (one_le_inv₀ ht.1 |>.mpr ht₁)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ht.2
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right heε (inv_nonneg.mpr ht.1.le)) hlog
  · have hlog := Real.log_nonpos (inv_nonneg.mpr ht.1.le)
      (inv_le_one_of_one_le₀ (le_of_not_ge ht₁))
    rw [ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg he (inv_nonneg.mpr ht.1.le)) hlog)]
    exact zero_le

/-- Internal (#100; TeX L14082–14090). Invert the active curvature entry for
times below both curvature thresholds. -/
private theorem nearYM_initial_curvature_lower {T ε X : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hε : 0 < ε) (hX : 0 < X)
    (hsmall : T < ε * Real.log 2 / 2) (hsmall' : T < (ε * Real.log 2) ^ 2)
    (heq : T = ε * X⁻¹ * Real.log (max X 2)) :
    (ε / 2) * |Real.log T| ≤ X * T := by
  have hlog₂ : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hTX : T * X = ε * Real.log (max X 2) := by
    rw [heq]
    field_simp
  have hX₂ : 2 ≤ X := by
    by_contra! hlt
    rw [max_eq_right hlt.le] at hTX
    have hm := mul_le_mul_of_nonneg_left hlt.le hT.le
    linarith
  rw [max_eq_left hX₂] at hTX
  have hlogle : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX₂
  have hεlog : 0 < ε * Real.log 2 := mul_pos hε hlog₂
  have hlogTX := Real.log_le_log hεlog (show ε * Real.log 2 ≤ T * X by
    rw [hTX]
    exact mul_le_mul_of_nonneg_left hlogle hε.le)
  rw [Real.log_mul hT.ne' hX.ne'] at hlogTX
  have hlogT := Real.log_le_log hT hsmall'.le
  norm_num only [Real.log_pow, Nat.cast_ofNat] at hlogT
  rw [abs_of_nonpos (Real.log_nonpos hT.le hT₁), mul_comm X T, hTX]
  calc
    ε / 2 * -Real.log T = ε * (-Real.log T / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hlogTX, hlogT]) hε.le

/-- Internal (#100; TeX L14053–14093). Exclude the dissipation and Higgs branches
with one cap threshold, then control the endpoint curvature by the energy drop. -/
theorem close_YM_connection_internal_thm (S : YMHSetting n 𝔤 V) :
    close_YM_connection_internal S := by
  intro ε Cchange r γ₀ γ₁ c₄ cᵣ hε hC hγ₀ hγ₀' _hγ₁ hc₄ hcᵣ
  let D := 16 * Cchange + 1
  let e := min ε 1
  let a := 5 / γ₀ - 2
  have hD : 0 < D := by dsimp [D]; linarith
  have he : 0 < e := lt_min hε zero_lt_one
  have hγ : 0 < γ₀ := by linarith
  have ha : 0 < a := sub_pos.mpr ((lt_div_iff₀ hγ).2 (by linarith))
  have hlog₂ : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  let δ₀ := min (Real.exp (-max 1 (D / e))) (min ((cᵣ / D) ^ a⁻¹)
    (min (ε * Real.log 2 / 2) (min ((ε * Real.log 2) ^ 2) (ε ^ 2 / (8 * D)))))
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  refine ⟨δ₀, hδ₀, ε / 4, by positivity, ?_⟩
  intro δ hδ hδsmall L A H Bplus Bactual h hL hB hH T hTL hDec
  let F := eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume
  let R := eLpNorm H (ENNReal.ofReal r) volume
  let tF := if F = 0 then ⊤ else ENNReal.ofReal (ε * F.toReal⁻¹ * Real.log (max F.toReal 2))
  let tH := if R = 0 then ⊤ else R ^ (-γ₀)
  let caps := min (ENNReal.ofReal δ) (ENNReal.ofReal ε)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (zero_lt_one.trans_le hL)
  have hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) := by
    rw [← hB.2]
    exact contDiff_torus_slice hB.1.1 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  have hRfin : R ≠ ⊤ := (hH.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace H)
    (p := ENNReal.ofReal r) (μ := volume)).eLpNorm_ne_top
  have hT_eq : T =
      (min (min (timeScale1 S ε δ r γ₀ A H) (timeScale2 S ε A))
        (ENNReal.ofReal (L : ℝ)⁻¹)).toReal :=
    Real.coe_toNNReal _ ENNReal.toReal_nonneg
  have hT : 0 < T := by
    rw [hT_eq]
    exact AdmissibleRestart.restartHorizon_pos S r γ₀ hε hδ hLpos hA hRfin
  have hcap : ENNReal.ofReal T =
      min (min (timeScale1 S ε δ r γ₀ A H) (timeScale2 S ε A)) (ENNReal.ofReal (L : ℝ)⁻¹) := by
    rw [hT_eq]
    exact ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top).ne
  have hT12 : ENNReal.ofReal T = min (timeScale1 S ε δ r γ₀ A H) (timeScale2 S ε A) := by
    rcases min_choice (min (timeScale1 S ε δ r γ₀ A H) (timeScale2 S ε A))
        (ENNReal.ofReal (L : ℝ)⁻¹) with h₁ | h₂
    · exact hcap.trans h₁
    · exact ((ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hLpos)).2 hTL).ne (hcap.trans h₂)
      |>.elim
  have hTleδ : T ≤ δ := (ENNReal.ofReal_le_ofReal_iff hδ.le).mp
    ((hT12.le.trans (min_le_left _ _)).trans
      (AdmissibleRestart.timeScale1_le_ofReal_delta S ε δ r γ₀ A H))
  have hTsmall : T < δ₀ := hTleδ.trans_lt hδsmall
  simp only [δ₀, lt_min_iff] at hTsmall
  obtain ⟨hTexp, hTpower, hTcurv, hTcurv', hTdrop⟩ := hTsmall
  have hlogT := (Real.log_lt_iff_lt_exp hT).2 hTexp
  have hT₁ : T < 1 := (Real.log_neg_iff hT).1 (hlogT.trans_le (by
    linarith only [le_max_left (1 : ℝ) (D / e)]))
  have hlogabs : |Real.log T| = -Real.log T := abs_of_neg (Real.log_neg hT hT₁)
  have hlogabs₁ : 1 ≤ |Real.log T| := by rw [hlogabs]; linarith [le_max_left (1 : ℝ) (D / e)]
  have hDec' : deterministicDecrease S r γ₁ c₄ cᵣ T Bplus Bactual H h ≤ D * T⁻¹ := hDec
  have h₄nonneg : 0 ≤ if 1 ≤ (eLpNorm H 4 volume).toReal then
      max (γ₁ * ((eLpNorm (h T) 4 volume).toReal) ^ (γ₁ - 4) *
        higgsFourDissipation S T Bactual h)
        (c₄ * ((eLpNorm H 4 volume).toReal) ^ (γ₁ + 2) * T) else 0 := by
    split_ifs
    · exact (by positivity : 0 ≤ c₄ * ((eLpNorm H 4 volume).toReal) ^ (γ₁ + 2) * T).trans
        (le_max_right _ _)
    · exact le_rfl
  have hdrop : curvatureL2 S A ^ 2 - curvatureL2 S (Bplus T) ^ 2 ≤
      deterministicDecrease S r γ₁ c₄ cᵣ T Bplus Bactual H h := by
    have h := nearYM_curvature_energy_identity S hB le_rfl hT
    rw [hB.2] at h
    unfold deterministicDecrease
    have h₁ : 0 ≤ if 1 ≤ R.toReal then cᵣ * R.toReal ^ (3 + 2 : ℝ) * T else 0 := by
      split_ifs <;> positivity
    change _ ≤ _ + (if 1 ≤ R.toReal then cᵣ * R.toReal ^ (3 + 2 : ℝ) * T else 0) + _
    linarith only [h, h₁, h₄nonneg]
  have hTne₂ : ENNReal.ofReal T ≠ timeScale2 S ε A := by
    intro hscale
    let u := (timeScale2 S e A).toReal
    obtain ⟨hu, _, hcross, _, _⟩ :=
      timeScale2_firstCrossing_internal_thm S he (min_le_right _ _) hB
    change 0 < u at hu
    have huT : u ≤ T := by
      rw [← ENNReal.toReal_ofReal hT.le, hscale]
      exact ENNReal.toReal_mono (hscale ▸ ENNReal.ofReal_ne_top)
        (nearYM_timeScale2_mono S hB he.le (min_le_left _ _))
    have hmono : curvatureL2 S (Bplus T) ^ 2 ≤ curvatureL2 S (Bplus u) ^ 2 := by
      rcases huT.lt_or_eq with hlt | heq
      · have h := nearYM_curvature_energy_identity S hB hu.le hlt
        have hnonneg : 0 ≤ ∫ v in Ioc u T, ∫ x : Torus2, ‖covDivCurvature S (Bplus v) x‖ ^ 2 :=
          integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
        linarith only [h, hnonneg]
      · rw [heq]
    have hinv := (inv_le_inv₀ hT hu).2 huT
    have hlinv : |Real.log T| = Real.log T⁻¹ := by rw [hlogabs, Real.log_inv]
    have hlarge : D < e * |Real.log T| := by
      rw [mul_comm e]
      apply (div_lt_iff₀ he).mp
      rw [hlogabs]
      linarith only [hlogT, le_max_right (1 : ℝ) (D / e)]
    have hbound : e * (T⁻¹ * |Real.log T|) ≤
        curvatureL2 S A ^ 2 - curvatureL2 S (Bplus T) ^ 2 := by
      change curvatureL2 S (Bplus 0) ^ 2 - curvatureL2 S (Bplus u) ^ 2 =
        e * u⁻¹ * Real.log u⁻¹ at hcross
      rw [hB.2] at hcross
      calc
        e * (T⁻¹ * |Real.log T|) ≤ e * (u⁻¹ * Real.log u⁻¹) := by
          rw [hlinv]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hinv (Real.log_le_log (inv_pos.mpr hT) hinv)
              (hlinv ▸ abs_nonneg _) (inv_nonneg.mpr hu.le)) he.le
        _ = _ := (mul_assoc _ _ _).symm.trans hcross.symm
        _ ≤ _ := sub_le_sub_left hmono _
    have hlt : D * T⁻¹ < e * (T⁻¹ * |Real.log T|) := calc
      _ < e * |Real.log T| * T⁻¹ := mul_lt_mul_of_pos_right hlarge (inv_pos.mpr hT)
      _ = _ := by ring
    exact hlt.not_ge (hbound.trans (hdrop.trans hDec'))
  have hT₁eq : ENNReal.ofReal T = timeScale1 S ε δ r γ₀ A H :=
    (min_choice (timeScale1 S ε δ r γ₀ A H) (timeScale2 S ε A)).elim
      (fun heq => hT12.trans heq) (fun heq => (hTne₂ (hT12.trans heq)).elim)
  have hTneH : ENNReal.ofReal T ≠ tH := by
    intro hscale
    have hR₀ : R ≠ 0 := by
      intro hzero
      simp [tH, hzero] at hscale
    have hR := ENNReal.toReal_pos hR₀ hRfin
    have heq := congrArg ENNReal.toReal (hscale.trans (ite_eq_right hR₀))
    rw [ENNReal.toReal_ofReal hT.le, ← ENNReal.toReal_rpow] at heq
    have hRval : R.toReal = T ^ (-γ₀⁻¹) := by
      rw [heq, ← Real.rpow_mul hR.le, show -γ₀ * -γ₀⁻¹ = 1 by field_simp, Real.rpow_one]
    have hR₁ : 1 ≤ R.toReal := by
      rw [hRval, ← Real.rpow_zero T]
      exact Real.rpow_le_rpow_of_exponent_ge hT hT₁.le (neg_nonpos.mpr (inv_nonneg.mpr hγ.le))
    have hHdec : cᵣ * R.toReal ^ (3 + 2 : ℝ) * T ≤
        deterministicDecrease S r γ₁ c₄ cᵣ T Bplus Bactual H h := by
      dsimp only [deterministicDecrease]
      rw [ite_eq_left hR₁]
      have h₁ : 0 ≤ 2 *
          (∫ s in Ioc 0 T, ∫ x : Torus2, ‖covDivCurvature S (Bplus s) x‖ ^ 2) :=
        mul_nonneg zero_le_two (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
      linarith only [h₁, h₄nonneg]
    have hTa : T ^ a < cᵣ / D := by
      have hp := Real.rpow_lt_rpow hT.le hTpower ha
      rwa [Real.rpow_inv_rpow (by positivity) ha.ne'] at hp
    have hLhs : cᵣ * R.toReal ^ (3 + 2 : ℝ) * T * T = cᵣ * (T ^ a)⁻¹ := by
      rw [hRval, ← Real.rpow_mul hT.le, ← Real.rpow_neg hT.le]
      calc
        _ = cᵣ * (T ^ (-γ₀⁻¹ * (3 + 2 : ℝ)) * T ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
        _ = _ := by rw [← Real.rpow_add hT, show -γ₀⁻¹ * (3 + 2 : ℝ) + 2 = -a by
          dsimp [a]
          rw [div_eq_mul_inv]
          ring]
    have hscaled' : cᵣ * (T ^ a)⁻¹ ≤ D := by
      have h := mul_le_mul_of_nonneg_right (hHdec.trans hDec') hT.le
      rw [hLhs] at h
      rwa [mul_assoc D, inv_mul_cancel₀ hT.ne', mul_one] at h
    have hlt : D * T ^ a < cᵣ := by
      simpa only [mul_comm D] using (lt_div_iff₀ hD).mp hTa
    exact hlt.not_ge ((div_le_iff₀ (Real.rpow_pos_of_pos hT a)).mp
      (by simpa only [div_eq_mul_inv] using hscaled'))
  change ENNReal.ofReal T = min tF (min tH caps) at hT₁eq
  have hTcases : ENNReal.ofReal T = tF ∨ ENNReal.ofReal T = caps := by
    rcases min_choice tF (min tH caps) with hf | hmin
    · exact Or.inl (hT₁eq.trans hf)
    · rcases min_choice tH caps with hh | hc
      · exact (hTneH (hT₁eq.trans (hmin.trans hh))).elim
      · exact Or.inr (hT₁eq.trans (hmin.trans hc))
  refine ⟨?_, ?_⟩
  · have hle : ENNReal.ofReal T ≤ tF ∧ ENNReal.ofReal T ≤ caps :=
      ⟨hT₁eq.le.trans (min_le_left _ _),
        hT₁eq.le.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    have heq : ENNReal.ofReal T = min tF caps :=
      hTcases.elim (fun hf => hf.trans (min_eq_left (hf ▸ hle.2)).symm)
        (fun hc => hc.trans (min_eq_right (hc ▸ hle.1)).symm)
    simp only [timeScale1, eLpNorm_zero]
    change ENNReal.ofReal T = min tF (min ⊤ caps)
    rwa [min_eq_right le_top]
  · intro hTcaps
    have hcurv : ENNReal.ofReal T = tF := hTcases.resolve_right (by
      have hleft := (ENNReal.ofReal_lt_ofReal_iff hδ).2 (hTcaps.trans_le (min_le_left _ _))
      have hright := (ENNReal.ofReal_lt_ofReal_iff hε).2 (hTcaps.trans_le (min_le_right _ _))
      exact (lt_min hleft hright).ne)
    have hF₀ : F ≠ 0 := by
      intro hzero
      simp [tF, hzero] at hcurv
    have hFfin : F ≠ ⊤ :=
      (eLpNorm_twoFormNorm_curvature_lt_top S (hA.of_le (by simp))).ne
    have hF := ENNReal.toReal_pos hF₀ hFfin
    have hcurv' := congrArg ENNReal.toReal (hcurv.trans (ite_eq_right hF₀))
    have hlogF : 0 ≤ Real.log (max F.toReal 2) :=
      hlog₂.le.trans (Real.log_le_log (by norm_num) (le_max_right _ _))
    rw [ENNReal.toReal_ofReal hT.le,
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hε.le (inv_nonneg.mpr hF.le)) hlogF)] at hcurv'
    have hinit := nearYM_initial_curvature_lower hT hT₁.le hε hF hTcurv hTcurv' hcurv'
    have hDT : D * T ≤ ε ^ 2 / 8 := by
      have hm := (lt_div_iff₀ (by positivity)).mp hTdrop
      linarith only [hm]
    have hscaled := mul_le_mul_of_nonneg_right (hdrop.trans hDec') (sq_nonneg T)
    have hsd : D * T⁻¹ * T ^ 2 = D * T := by field_simp
    rw [hsd, sub_mul, ← mul_pow, ← mul_pow] at hscaled
    have hinitSq : ((ε / 2) * |Real.log T|) ^ 2 ≤ (F.toReal * T) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinit 2
    have hlogSq : 1 ≤ |Real.log T| ^ 2 := by nlinarith [sq_nonneg (|Real.log T| - 1)]
    have hDT' : D * T ≤ ε ^ 2 / 8 * |Real.log T| ^ 2 :=
      hDT.trans (le_mul_of_one_le_right (by positivity) hlogSq)
    have hend : ((ε / 4) * |Real.log T|) ^ 2 ≤ (curvatureL2 S (Bplus T) * T) ^ 2 := by
      change (F.toReal * T) ^ 2 - (curvatureL2 S (Bplus T) * T) ^ 2 ≤ D * T at hscaled
      nlinarith only [hscaled, hinitSq, hDT', sq_nonneg (ε * |Real.log T|)]
    exact (div_le_iff₀ hT).2 ((pow_le_pow_iff_left₀
      (by positivity) (mul_nonneg ENNReal.toReal_nonneg hT.le) (by decide : (2 : ℕ) ≠ 0)).mp hend)

end YangMillsGlobal

end
