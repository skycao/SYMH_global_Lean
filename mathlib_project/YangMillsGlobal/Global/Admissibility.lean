module

public import YangMillsGlobal.Frozen.Setting.TorusProj
public import YangMillsGlobal.Frozen.SmoothData.TimeScale1
public import YangMillsGlobal.Frozen.SmoothData.TimeScale2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import YangMillsGlobal.Frozen.SmoothData.TimeScalePos
import YangMillsGlobal.SmoothData.TimeScaleEstimates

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

open MeasureTheory
open scoped ENNReal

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

end YangMillsGlobal

end
