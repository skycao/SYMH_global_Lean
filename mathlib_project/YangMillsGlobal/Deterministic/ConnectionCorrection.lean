module

public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import YangMillsGlobal.Frozen.CurvNorm.CovariantDerivativeWord
public import YangMillsGlobal.Frozen.CurvNorm.CovariantDerivativeWords
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.Frozen.Heat.CovLapCurv
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Frozen.Renorm.Bil
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Setting.TorusProj
public import YangMillsGlobal.Heat.CurvatureKernelBounds
public import YangMillsGlobal.Heat.TerminalForcedEnergy
public import YangMillsGlobal.YMFlow.RoughBackground

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.Frozen.Renorm.InnerBil
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.ForcedCurvatureEnergy
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.SYMHEps.CoefficientGrowth
import YangMillsGlobal.YMFlow.AdmissibleTimeScale
import YangMillsGlobal.YMFlow.Bracket

/-! # Pointwise expansion of the Higgs current and the `(S, H)` bootstrap cores

Internal helpers for #103 on the current `𝔅(H ⊗ ∇_{B+S} H)` in
`Yang-Mills_Global.tex` L7119–7122; the zeroth-order `L²` control of `S` (L6967–6978); the
continuity argument of the bootstrap (L6934–6965); the closing step and cubic expansion of
`le:remhiggsdet_bound` (L7080–7113); and the terminal forcing bounds by monomials
(L6864–6874, L6906–6915, L7060–7099) and for the Higgs remainder (L7064–7099).
-/

public section

open scoped TensorProduct

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal pointwise expansion of the Higgs current at the start of the proof of
`lemma:bil-covd-higgsdet-higgsdet-replace-shiggsdet` (L7119–7122):
`𝔅(H ⊗ ∇_A H) = 𝔅(u ⊗ ∇_A u) + 𝔅(w ⊗ ∇_A u) + 𝔅(H ⊗ ∇_A w)` for `H = u + w`, with
`u = h⁺`, `w = h_lin + h_rem` and `A = B + S`. Both differentiability hypotheses are needed. -/
theorem bil_tmul_covD_add_split (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    {u w : Torus2 → V} (hu : Differentiable ℝ (u ∘ torusProj))
    (hw : Differentiable ℝ (w ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    bil S ((u + w) x ⊗ₜ[ℝ]
        covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A j (u + w) x) =
      bil S (u x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A j u x)
        + bil S (w x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A j u x)
        + bil S ((u + w) x ⊗ₜ[ℝ]
            covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A j w x) := by
  have hcov : covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A j (u + w) x =
      covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A j u x +
        covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A j w x := by
    simp only [covD, torusPartial_add_lift hu hw, Pi.add_apply, map_add]
    abel
  rw [hcov, TensorProduct.tmul_add, map_add, Pi.add_apply, TensorProduct.add_tmul, map_add]

/-- Internal one-form version of `bil_tmul_covD_add_split`, for the norm estimates on the
current `𝔅(H ⊗ ∇_A H)` as a one-form (cf. the frozen current in
`Frozen/SYMHEps/SymhEpsRhsConn.lean`). -/
theorem bil_current_add_split (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    {u w : Torus2 → V} (hu : Differentiable ℝ (u ∘ torusProj))
    (hw : Differentiable ℝ (w ∘ torusProj)) (x : Torus2) :
    (WithLp.toLp 2 fun k =>
        bil S ((u + w) x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A k (u + w) x)
        : OneFormVal 𝔤) =
      (WithLp.toLp 2 fun k =>
        bil S (u x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A k u x))
      + (WithLp.toLp 2 fun k =>
        bil S (w x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A k u x))
      + (WithLp.toLp 2 fun k =>
        bil S ((u + w) x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A k w x)) := by
  simp only [bil_tmul_covD_add_split S A hu hw, ← WithLp.toLp_add]
  rfl

/-- Internal (L6975–6978): absorption of the perturbative terms into the left-hand side. -/
theorem le_two_mul_of_le_mul_add {x g J δ : ℝ} (hg : 0 ≤ g) (hJ : 0 ≤ J)
    (hgδ : g * δ ≤ 1 / 2) (h : x ≤ g * (J + δ * x)) : x ≤ 2 * g * J := by
  by_cases hx : 0 ≤ x
  · have hperturb := mul_le_mul_of_nonneg_right hgδ hx
    nlinarith only [h, hperturb]
  · have hprod := mul_nonneg hg hJ
    linarith

open Set

private theorem lt_of_continuousOn_ne_of_initial_lt {T a : ℝ} {f : ℝ → ℝ}
    (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T)) (hf0 : f 0 < a)
    (hne : ∀ t ∈ Icc 0 T, f t ≠ a) : ∀ t ∈ Icc 0 T, f t < a := by
  intro t ht
  by_contra! hle
  obtain ⟨u, hu, heq⟩ :=
    isPreconnected_Icc.intermediate_value (left_mem_Icc.mpr hT) ht hf ⟨hf0.le, hle⟩
  exact hne u hu heq

/-- Internal (L6934–6965): the abstract continuity argument for two continuous quantities on
`[0, T]`. If the bounds hold strictly at `0` and every non-strict bound improves to a strict one,
then the strict bounds hold on `[0, T]`. (Time-dependent bounds `b(t)` are handled by applying it
to `f − b` with a positive constant.) -/
theorem continuity_argument_two {T A B : ℝ} {f g : ℝ → ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (h0 : f 0 < A ∧ g 0 < B)
    (himp : ∀ t ∈ Icc 0 T, f t ≤ A → g t ≤ B → f t < A ∧ g t < B) :
    ∀ t ∈ Icc 0 T, f t < A ∧ g t < B := by
  have hcont : ContinuousOn (fun t => max (f t - A) (g t - B)) (Icc 0 T) :=
    (hf.sub continuousOn_const).sup (hg.sub continuousOn_const)
  have hinit : max (f 0 - A) (g 0 - B) < 0 :=
    max_lt_iff.mpr ⟨sub_neg.mpr h0.1, sub_neg.mpr h0.2⟩
  have hne : ∀ t ∈ Icc 0 T, max (f t - A) (g t - B) ≠ 0 := by
    intro t ht heq
    obtain ⟨hft, hgt⟩ := max_le_iff.mp heq.le
    obtain ⟨hft', hgt'⟩ := himp t ht (sub_nonpos.mp hft) (sub_nonpos.mp hgt)
    exact (max_lt_iff.mpr ⟨sub_neg.mpr hft', sub_neg.mpr hgt'⟩).ne heq
  intro t ht
  obtain ⟨hft, hgt⟩ := max_lt_iff.mp (lt_of_continuousOn_ne_of_initial_lt hT hcont hinit hne t ht)
  exact ⟨sub_neg.mp hft, sub_neg.mp hgt⟩

/-- Internal (L7106–7108): the scalar gap lemma. A continuous `f` with `f 0 ≤ 2a` and
`f ≤ a + b f² + c f³` on `[0, T]` stays below `2a` when `4ab + 8a²c < 1`.
The sign hypotheses of the reviewed draft are omitted; the proof does not use them. -/
theorem le_two_mul_of_continuous_gap {T a b c : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (ha : 0 < a)
    (hsmall : 4 * a * b + 8 * a ^ 2 * c < 1) (hf0 : f 0 ≤ 2 * a)
    (hbound : ∀ t ∈ Icc 0 T, f t ≤ a + b * f t ^ 2 + c * f t ^ 3) :
    ∀ t ∈ Icc 0 T, f t ≤ 2 * a := by
  have hne : ∀ t ∈ Icc 0 T, f t ≠ 2 * a := by
    intro t ht heq
    have hineq := hbound t ht
    rw [heq] at hineq
    have hscaled := mul_lt_mul_of_pos_left hsmall ha
    nlinarith only [hineq, hscaled]
  have hf0' := lt_of_le_of_ne hf0 (hne 0 (left_mem_Icc.mpr hT))
  exact fun t ht => (lt_of_continuousOn_ne_of_initial_lt hT hf hf0' hne t ht).le

/-- Internal (L7100–7113): the closing step of `le:remhiggsdet_bound`. `f(t)` is
`‖h_rem‖_{L^∞([0,t])} + ‖s^{1/2} ∇_B h_rem‖_{L^∞([0,t])}`, `Q = C c(T)² T^{−κ/2} ‖h₀⁻‖`,
`K = C(1 + 𝓕_{T,1})`, `A` as in L7086–7088, `p, q` the coefficients of L7103–7104 (bounded
uniformly in `t₁ ≤ T`). Proof: `f` never equals `3(Q + KA)`.
The sign hypotheses of the reviewed draft are omitted; the proof does not use them. -/
theorem remhiggsdet_closing_core {T Q K A p q : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (hf0 : f 0 = 0) (hpos : 0 < Q + K * A) (hKp : K * p ≤ 1 / 4)
    (hsmall : 10 * (Q + K * A) * K * q + 30 * (Q + K * A) ^ 2 * K < 1)
    (hbound : ∀ t ∈ Icc 0 T, f t ≤ f t / 10 + Q + K * (A + p * f t + q * f t ^ 2 + f t ^ 3)) :
    ∀ t ∈ Icc 0 T, f t ≤ 4 * (Q + K * A) := by
  have hinit : f 0 < 3 * (Q + K * A) := by
    rw [hf0]
    positivity
  have hne : ∀ t ∈ Icc 0 T, f t ≠ 3 * (Q + K * A) := by
    intro t ht heq
    have hineq := hbound t ht
    rw [heq] at hineq
    have hlinear := mul_le_mul_of_nonneg_right hKp (show 0 ≤ 3 * (Q + K * A) by positivity)
    have hnonlinear := mul_lt_mul_of_pos_left hsmall
      (show 0 < 9 / 10 * (Q + K * A) by positivity)
    nlinarith only [hineq, hlinear, hnonlinear, hpos]
  intro t ht
  have hlt := lt_of_continuousOn_ne_of_initial_lt hT hf hinit hne t ht
  linarith only [hlt, hpos]

omit [FiniteDimensional ℝ V] in
private theorem norm_cubic_sub_cubic_le (u v : V) :
    ‖‖u + v‖ ^ 2 • (u + v) - ‖u‖ ^ 2 • u - ‖v‖ ^ 2 • v‖ ≤
      3 * (‖u‖ ^ 2 * ‖v‖ + ‖u‖ * ‖v‖ ^ 2) := by
  have hcross : ‖(2 * inner ℝ u v) • (u + v)‖ ≤ 2 * (‖u‖ * ‖v‖) * (‖u‖ + ‖v‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u v) (by norm_num))
      (norm_add_le u v) (norm_nonneg _) (by positivity)
  calc
    _ = ‖(‖u‖ ^ 2 • v + ‖v‖ ^ 2 • u) + (2 * inner ℝ u v) • (u + v)‖ := by
      congr 1
      simp only [norm_add_sq_real, add_smul, smul_add]
      abel
    _ ≤ (‖‖u‖ ^ 2 • v‖ + ‖‖v‖ ^ 2 • u‖) + ‖(2 * inner ℝ u v) • (u + v)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg ‖u‖), abs_of_nonneg (sq_nonneg ‖v‖)]
      nlinarith only [hcross]

omit [FiniteDimensional ℝ V] in
/-- Internal (L7080–7084): pointwise expansion of the cubic Higgs nonlinearity around the
large part `h` and the remainder `w`, with `ρ` the rough linear part. -/
theorem norm_cubic_sub_cubic_sub_cubic_le (h ρ w : V) :
    ‖‖h + ρ + w‖ ^ 2 • (h + ρ + w) - ‖h‖ ^ 2 • h - ‖w‖ ^ 2 • w‖ ≤
      6 * ((‖h‖ ^ 2 * ‖ρ‖ + ‖h‖ * ‖ρ‖ ^ 2 + ‖ρ‖ ^ 3) + (‖h‖ ^ 2 + ‖ρ‖ ^ 2) * ‖w‖
        + (‖h‖ + ‖ρ‖) * ‖w‖ ^ 2) := by
  have hsplit : ‖h + ρ + w‖ ^ 2 • (h + ρ + w) - ‖h‖ ^ 2 • h - ‖w‖ ^ 2 • w =
      (‖h + ρ + w‖ ^ 2 • (h + ρ + w) - ‖h + ρ‖ ^ 2 • (h + ρ) - ‖w‖ ^ 2 • w) +
        ((‖h + ρ‖ ^ 2 • (h + ρ) - ‖h‖ ^ 2 • h - ‖ρ‖ ^ 2 • ρ) + ‖ρ‖ ^ 2 • ρ) := by
    abel
  have hsum := norm_add_le h ρ
  have hsum_sq : ‖h + ρ‖ ^ 2 ≤ 2 * (‖h‖ ^ 2 + ‖ρ‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans (by nlinarith only [sq_nonneg (‖h‖ - ‖ρ‖)])
  have hrho : ‖‖ρ‖ ^ 2 • ρ‖ = ‖ρ‖ ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖ρ‖)]
    ring
  rw [hsplit]
  calc
    _ ≤ ‖‖h + ρ + w‖ ^ 2 • (h + ρ + w) - ‖h + ρ‖ ^ 2 • (h + ρ) - ‖w‖ ^ 2 • w‖ +
        (‖‖h + ρ‖ ^ 2 • (h + ρ) - ‖h‖ ^ 2 • h - ‖ρ‖ ^ 2 • ρ‖ + ‖‖ρ‖ ^ 2 • ρ‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ _ := by
      rw [hrho]
      have hquad := mul_le_mul_of_nonneg_right hsum_sq (norm_nonneg w)
      have hlin := mul_le_mul_of_nonneg_right hsum (sq_nonneg ‖w‖)
      have hρ : 0 ≤ ‖h‖ ^ 2 * ‖ρ‖ + ‖h‖ * ‖ρ‖ ^ 2 + ‖ρ‖ ^ 3 := by positivity
      have hw : 0 ≤ (‖h‖ + ‖ρ‖) * ‖w‖ ^ 2 := by positivity
      nlinarith only [norm_cubic_sub_cubic_le (h + ρ) w, norm_cubic_sub_cubic_le h ρ,
        hquad, hlin, hρ, hw, pow_nonneg (norm_nonneg ρ) 3]

open Filter MeasureTheory
open scoped ContDiff Topology

/-- Internal (L6967–6970, `cor:higher-regularity-with-curvature` with `K ≡ 1`): a classical
solution of `(∂_t − Δ_B − 2 ad F_B) u = G` on `(0, T]`, continuous up to `t = 0` with `u(0) = 0`,
satisfies `sup_t ‖u(t)‖_{L²} + (2 ∫∫ |∇_B u|²)^{1/2} ≤ 2 exp(∫ sup|2 ad F_B|) ∫ ‖G‖_{L²}`.
Proof: `Proofs.sqrt_weighted_covLapCurv_forced_sup_add_sqrt_dissipation_le_of_isYMFlowOn` with
`K ≡ 1` on `[a, t]`, then `a ↓ 0`. The dissipation is also integrable down to `0`. -/
theorem sqrt_integral_norm_sq_add_dissipation_le_of_forced (S : YMHSetting n 𝔤 V) {T : ℝ}
    (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u G : ℝ → Torus2 → OneFormVal 𝔤}
    (hG : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => G q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ))
    (hu : IsClassicalSolOn (fun r f y => covLapCurv S S.bracket (B r) f y + G r y) (Ioc 0 T) u)
    (hc : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2)) (Icc 0 T ×ˢ univ))
    (h0 : ∀ x, u 0 x = 0)
    (hGi : IntervalIntegrable (fun r => Real.sqrt (∫ y, ‖G r y‖ ^ 2)) volume 0 T)
    (hPi : IntervalIntegrable
      (fun r => ⨆ z : Torus2, ‖Proofs.curvatureHeatPotential S S.bracket (B r) z‖) volume 0 T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let D (r : ℝ) := ∫ y, ∑ i : Fin 2, ∑ j : Fin 2,
      ‖covD S.bracket (B r) j (fun z => u r z i) y‖ ^ 2
    IntervalIntegrable D volume 0 t ∧
      Real.sqrt (∫ y, ‖u t y‖ ^ 2) + Real.sqrt (2 * ∫ r in 0..t, D r) ≤
        2 * (Real.exp (∫ r in 0..T, ⨆ z : Torus2,
            ‖Proofs.curvatureHeatPotential S S.bracket (B r) z‖) *
          ∫ r in 0..t, Real.sqrt (∫ y, ‖G r y‖ ^ 2)) := by
  intro D
  by_cases ht0 : t = 0
  · subst t
    simp [h0]
  have ht' : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  let U (r : ℝ) := Real.sqrt (∫ y, ‖u r y‖ ^ 2)
  let F (r : ℝ) := Real.sqrt (∫ y, ‖G r y‖ ^ 2)
  let P (r : ℝ) := ⨆ z : Torus2, ‖Proofs.curvatureHeatPotential S S.bracket (B r) z‖
  let C := 2 * Real.exp (∫ r in 0..T, P r)
  let J := ∫ r in 0..t, F r
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hD₀ (r : ℝ) : 0 ≤ D r := integral_nonneg fun y => by positivity
  have hrow {a b : ℝ} {f : ℝ → Torus2 → ℝ}
      (hf : Continuous (fun q : Icc a b × Torus2 => f q.1 q.2)) :
      ContinuousOn (fun r => ∫ y, f r y) (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : Icc a b => ∫ y, f r y)
    simpa only [setIntegral_univ] using
      continuous_parametric_integral_of_continuous (μ := (volume : Measure Torus2))
        (s := univ) (f := fun (r : Icc a b) y => f r y) hf isCompact_univ
  have hUc : ContinuousOn U (Icc 0 T) :=
    Real.continuous_sqrt.comp_continuousOn
      (hrow ((continuous_torusLift_slab hc).norm.pow 2))
  have hU0 : U 0 = 0 := by simp [U, h0]
  let l := 𝓝[Ioo 0 t] 0
  have : NeBot l := left_nhdsWithin_Ioo_neBot ht'
  have hl : ∀ᶠ a in l, a ∈ Ioo 0 t := self_mem_nhdsWithin
  have hUlim : Tendsto U l (𝓝 0) := by
    rw [← hU0]
    exact (hUc 0 (left_mem_Icc.mpr hT.le)).mono_left
      (nhdsWithin_mono _ (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
  have hslab {a : ℝ} (ha : 0 < a) : Icc a t ⊆ Ioc 0 T :=
    fun _ hr => ⟨ha.trans_le hr.1, hr.2.trans ht.2⟩
  have hDint {a : ℝ} (ha : 0 < a) (hat : a < t) : IntervalIntegrable D volume a t := by
    have hBs := hB.1.mono (prod_mono (hslab ha) Subset.rfl)
    have hus := hu.1.mono (prod_mono (hslab ha) Subset.rfl)
    have hderiv (i j : Fin 2) : Continuous (fun q : Icc a t × Torus2 =>
        covD S.bracket (B q.1) j (fun z => u q.1 z i) q.2) := by
      have hcomp : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2) i)
          (Icc a t ×ˢ univ) :=
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn
          (hus.of_le (by simp))
      apply continuous_torusLift_slab (f := fun r => covD S.bracket (B r) j (fun z => u r z i))
      exact (Proofs.contDiffOn_covD_torusLift S.bracket hat (m := 0)
        (u := fun r z => u r z i) (hBs.of_le (by simp))
        (by simpa only [zero_add] using hcomp) j).continuousOn
    exact (hrow (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => (hderiv i j).norm.pow 2)).intervalIntegrable_of_Icc hat.le
  have hbound {a : ℝ} (ha : 0 < a) (hat : a < t) :
      U t + Real.sqrt (2 * ∫ r in a..t, D r) ≤ C * (U a + J) := by
    have hGs := continuous_torusLift_slab (hG.mono (prod_mono (hslab ha) Subset.rfl))
    have hus : IsClassicalSolOn
        (fun r f y => covLapCurv S S.bracket (B r) f y + G r y) (Icc a t) u :=
      ⟨hu.1.mono (prod_mono (hslab ha) Subset.rfl),
        fun r hr => hu.2 r (interior_mono (hslab ha) hr)⟩
    have henergy : U t + Real.sqrt (2 * ∫ r in a..t, D r) ≤
        2 * (Real.exp (∫ r in a..t, P r) * (U a + ∫ r in a..t, F r)) := by
      have h := Proofs.sqrt_weighted_covLapCurv_forced_sup_add_sqrt_dissipation_le_of_isYMFlowOn
        S S.bracket S.inner_bracket_left ha hat ht.2 hB hGs hus
        (K := fun _ _ => 1) contDiffOn_const
        (fun r _ _ => by simpa [flatLap, torusPartial] using hasDerivAt_const r (1 : ℝ))
        (fun _ _ _ => zero_le_one) (right_mem_Icc.mpr hat.le)
      simpa only [one_mul] using h
    have hPmono : (∫ r in a..t, P r) ≤ ∫ r in 0..T, P r :=
      intervalIntegral.integral_mono_interval ha.le hat.le ht.2
        (Eventually.of_forall fun r => Real.iSup_nonneg fun z =>
          ContinuousLinearMap.opNorm_nonneg (Proofs.curvatureHeatPotential S S.bracket (B r) z))
        hPi
    have hFmono : (∫ r in a..t, F r) ≤ J :=
      intervalIntegral.integral_mono_interval ha.le hat.le le_rfl
        (Eventually.of_forall fun r => Real.sqrt_nonneg _)
        (hGi.mono_set (by
          simpa only [uIcc_of_le ht.1, uIcc_of_le hT.le] using Icc_subset_Icc_right ht.2))
    have hF₀ : 0 ≤ ∫ r in a..t, F r :=
      intervalIntegral.integral_nonneg_of_forall hat.le fun r => Real.sqrt_nonneg _
    rw [show C * (U a + J) = 2 * (Real.exp (∫ r in 0..T, P r) * (U a + J)) by
      dsimp only [C]; rw [mul_assoc]]
    exact henergy.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.exp_le_exp.mpr hPmono) (add_le_add_right hFmono _)
        (add_nonneg (Real.sqrt_nonneg _) hF₀) (Real.exp_nonneg _)) zero_le_two)
  -- The slab bound uniformly controls the nonnegative dissipation near zero.
  have hDi : IntervalIntegrable D volume 0 t := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
    let a₀ (a : ℝ) := if a ∈ Ioo 0 t then a else t
    have hlim : Tendsto a₀ l (𝓝 0) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
        (hl.mono fun a ha => (ite_eq_left ha).symm)
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
      (I := (C * (1 + J)) ^ 2 / 2) (a := a₀) (fun a => ?_) hlim ?_
    · by_cases ha : a ∈ Ioo 0 t
      · simpa only [a₀, ite_eq_left ha] using (hDint ha.1 ha.2).1
      · simp only [a₀, ite_eq_right ha, Ioc_self, integrableOn_empty]
    · filter_upwards [hl, hUlim.eventually (gt_mem_nhds zero_lt_one)] with a ha hUa
      rw [show a₀ a = a from ite_eq_left ha, ← intervalIntegral.integral_of_le ha.2.le]
      have hDn (r : ℝ) : ‖D r‖ = D r := Real.norm_of_nonneg (hD₀ r)
      simp_rw [hDn]
      have hsq : Real.sqrt (2 * ∫ r in a..t, D r) ≤ C * (1 + J) :=
        (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans
          ((hbound ha.1 ha.2).trans
            (mul_le_mul_of_nonneg_left (add_le_add_left hUa.le _) hC))
      have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
      rw [Real.sq_sqrt (mul_nonneg zero_le_two
        (intervalIntegral.integral_nonneg_of_forall ha.2.le hD₀))] at hpow
      linarith
  have hDc : ContinuousOn (fun a => ∫ r in a..t, D r) (Icc 0 t) := by
    rw [← uIcc_of_le ht.1]
    exact intervalIntegral.continuousOn_primitive_interval_left ((intervalIntegrable_iff').mp hDi)
  have hDlim : Tendsto (fun a => ∫ r in a..t, D r) l (𝓝 (∫ r in 0..t, D r)) :=
    (hDc 0 (left_mem_Icc.mpr ht.1)).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  refine ⟨hDi, ?_⟩
  change U t + Real.sqrt (2 * ∫ r in 0..t, D r) ≤ 2 * (_ * J)
  have hlim : U t + Real.sqrt (2 * ∫ r in 0..t, D r) ≤ C * (0 + J) := by
    apply le_of_tendsto_of_tendsto
      (tendsto_const_nhds.add (Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul hDlim)))
      (tendsto_const_nhds.mul (hUlim.add tendsto_const_nhds))
    exact hl.mono fun a ha => hbound ha.1 ha.2
  simpa only [zero_add, C, mul_assoc] using hlim

/-- Internal (L6967–6970): the same bound with the frozen Grönwall factor
`Gr_T(2‖[·,·]‖ F_B)` (via `ofReal_exp_curvatureHeatPotential_le_gronwallFactor` with `c = 1`),
in `ℝ≥0∞`. -/
theorem ofReal_sqrt_integral_norm_sq_le_gronwallFactor_of_forced (S : YMHSetting n 𝔤 V) {T : ℝ}
    (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u G : ℝ → Torus2 → OneFormVal 𝔤}
    (hG : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => G q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ))
    (hu : IsClassicalSolOn (fun r f y => covLapCurv S S.bracket (B r) f y + G r y) (Ioc 0 T) u)
    (hc : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2)) (Icc 0 T ×ˢ univ))
    (h0 : ∀ x, u 0 x = 0)
    (hGi : IntervalIntegrable (fun r => Real.sqrt (∫ y, ‖G r y‖ ^ 2)) volume 0 T)
    (hPi : IntervalIntegrable
      (fun r => ⨆ z : Torus2, ‖Proofs.curvatureHeatPotential S S.bracket (B r) z‖) volume 0 T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ENNReal.ofReal (Real.sqrt (∫ y, ‖u t y‖ ^ 2)) ≤
      2 * gronwallFactor (2 * ‖S.bracket.toContinuousBilinearMap‖)
          (fun r => curvature S (B r)) 0 T *
        ENNReal.ofReal (∫ r in 0..t, Real.sqrt (∫ y, ‖G r y‖ ^ 2)) := by
  let E := Real.exp (∫ r in 0..T, ⨆ z : Torus2,
    ‖Proofs.curvatureHeatPotential S S.bracket (B r) z‖)
  let J := ∫ r in 0..t, Real.sqrt (∫ y, ‖G r y‖ ^ 2)
  have h := (sqrt_integral_norm_sq_add_dissipation_le_of_forced S hT hB hG hu hc h0
    hGi hPi ht).2
  have hreal : Real.sqrt (∫ y, ‖u t y‖ ^ 2) ≤ (2 * E) * J :=
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (by
      rw [mul_assoc]
      exact h)
  have hExp : ENNReal.ofReal E ≤ gronwallFactor (2 * ‖S.bracket.toContinuousBilinearMap‖)
      (fun r => curvature S (B r)) 0 T := by
    simpa only [one_mul, E] using
      ofReal_exp_curvatureHeatPotential_le_gronwallFactor S B (c := 1) zero_le_one hT.le
  calc
    _ ≤ ENNReal.ofReal ((2 * E) * J) := ENNReal.ofReal_le_ofReal hreal
    _ = 2 * ENNReal.ofReal E * ENNReal.ofReal J := by
      rw [ENNReal.ofReal_mul (show 0 ≤ 2 * E from mul_nonneg zero_le_two (Real.exp_nonneg _)),
        ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 from zero_le_two)]
      norm_num
    _ ≤ _ := by gcongr

/-- Internal (L6970–6972): pointwise bound on the quadratic and cubic force of the `S`
equation, `|O(S ∇_B S) + O(S³)| ≤ ‖[·,·]‖ (6D + 2‖[·,·]‖ M²) |S|`, where `D` bounds every
`|∇_{B,j} S_i|` and `M` bounds `|S|`. -/
theorem norm_backgroundDeturckForce_le (S : YMHSetting n 𝔤 V) {B u : Torus2 → OneFormVal 𝔤}
    {D M : ℝ} (hD : ∀ i j : Fin 2, ∀ y, ‖covD S.bracket B j (fun z => u z i) y‖ ≤ D)
    (hM : ∀ y, ‖u y‖ ≤ M) (x : Torus2) :
    ‖backgroundDeturckForce S B u x‖ ≤
      ‖S.bracket.toContinuousBilinearMap‖ *
        (6 * D + 2 * ‖S.bracket.toContinuousBilinearMap‖ * M ^ 2) * ‖u x‖ := by
  let L := S.bracket.toContinuousBilinearMap
  have hL : 0 ≤ ‖L‖ := ContinuousLinearMap.opNorm_nonneg L
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0 0 x)
  have hbr (v w : 𝔤) : ‖S.bracket v w‖ ≤ ‖L‖ * ‖v‖ * ‖w‖ := by
    change ‖L v w‖ ≤ _
    exact ((L v).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (L.le_opNorm v) (norm_nonneg w))
  let a (j : Fin 2) := ‖u x j‖
  have ha (j : Fin 2) : 0 ≤ a j := norm_nonneg _
  have hu_sq : a 0 ^ 2 + a 1 ^ 2 = ‖u x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  let A := 3 * ‖L‖ * D
  let C := ‖L‖ ^ 2 * M ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hterm (i j : Fin 2) :
      ‖(2 : ℝ) • S.bracket (u x j) (covD S.bracket B j (fun y => u y i) x) -
          S.bracket (u x j) (covD S.bracket B i (fun y => u y j) x) +
          S.bracket (u x j) (S.bracket (u x j) (u x i))‖ ≤
        A * a j + ‖L‖ ^ 2 * a j ^ 2 * a i := by
    have hquad (k l : Fin 2) :
        ‖S.bracket (u x j) (covD S.bracket B l (fun y => u y k) x)‖ ≤ ‖L‖ * a j * D :=
      (hbr _ _).trans (mul_le_mul_of_nonneg_left (hD k l x) (mul_nonneg hL (ha j)))
    have hcubic : ‖S.bracket (u x j) (S.bracket (u x j) (u x i))‖ ≤
        ‖L‖ ^ 2 * a j ^ 2 * a i := by
      refine (hbr _ _).trans ((mul_le_mul_of_nonneg_left (hbr _ _) ?_).trans_eq ?_)
      · exact mul_nonneg hL (ha j)
      · change ‖L‖ * a j * (‖L‖ * a j * a i) = _
        ring
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) hcubic)
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hquad i j) zero_le_two)
      (hquad j i)).trans_eq (by dsimp only [A]; ring)
  let σ := a 0 + a 1
  have hcomp (i : Fin 2) : ‖backgroundDeturckForce S B u x i‖ ≤ A * σ + C * a i := by
    unfold backgroundDeturckForce
    simp only
    rw [Fin.sum_univ_two]
    calc
      _ ≤ (A * a 0 + ‖L‖ ^ 2 * a 0 ^ 2 * a i) + (A * a 1 + ‖L‖ ^ 2 * a 1 ^ 2 * a i) :=
        (norm_add_le _ _).trans (add_le_add (hterm i 0) (hterm i 1))
      _ = A * σ + ‖L‖ ^ 2 * ‖u x‖ ^ 2 * a i := by
        rw [← hu_sq]
        dsimp only [σ]
        ring
      _ ≤ _ := by
        dsimp only [C]
        gcongr
        exact hM x
  have hσ : σ ^ 2 ≤ 2 * ‖u x‖ ^ 2 := by
    rw [← hu_sq]
    dsimp only [σ]
    nlinarith only [sq_nonneg (a 0 - a 1)]
  have hsquare : ‖backgroundDeturckForce S B u x‖ ^ 2 ≤ ((2 * A + C) * ‖u x‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    calc
      _ ≤ (A * σ + C * a 0) ^ 2 + (A * σ + C * a 1) ^ 2 :=
        add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hcomp 0) 2)
          (pow_le_pow_left₀ (norm_nonneg _) (hcomp 1) 2)
      _ = (2 * A ^ 2 + 2 * A * C) * σ ^ 2 + C ^ 2 * ‖u x‖ ^ 2 := by
        rw [← hu_sq]
        dsimp only [σ]
        ring
      _ ≤ (2 * A ^ 2 + 2 * A * C) * (2 * ‖u x‖ ^ 2) + C ^ 2 * ‖u x‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hσ
          (show 0 ≤ 2 * A ^ 2 + 2 * A * C by positivity)) le_rfl
      _ = _ := by ring
  calc
    _ ≤ (2 * A + C) * ‖u x‖ := le_of_pow_le_pow_left₀ (by decide) (by positivity) hsquare
    _ ≤ _ := by
      change (2 * A + C) * ‖u x‖ ≤ ‖L‖ * (6 * D + 2 * ‖L‖ * M ^ 2) * ‖u x‖
      have hrhs : ‖L‖ * (6 * D + 2 * ‖L‖ * M ^ 2) = 2 * A + (C + C) := by
        dsimp only [A, C]
        ring
      rw [hrhs]
      gcongr
      exact le_add_of_nonneg_right hC

/-- Internal (L6708, L6856, L7121). The one-form Higgs current.
Use the contraction in `Deterministic/ConnectionCorrection.lean:63`. -/
@[expose] noncomputable def deterministicHiggsCurrent (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (H : Torus2 → V) (x : Torus2) : OneFormVal 𝔤 :=
  WithLp.toLp 2 (fun i : Fin 2 =>
    bil S (H x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A i H x))

/-- Internal (L6856–6858). The connection forcing is the existing DeTurck
force (`YMFlow/RoughBackground.lean:47`) plus the current at B + C. -/
@[expose] noncomputable def deterministicConnectionForce (S : YMHSetting n 𝔤 V)
    (B C : Torus2 → OneFormVal 𝔤) (H : Torus2 → V) (x : Torus2) : OneFormVal 𝔤 :=
  backgroundDeturckForce S B C x + deterministicHiggsCurrent S (B + C) H x

/-- Internal (L6890–6896). Use the expanded Higgs polynomial of
`LocalTheory/CovariantAnsatz.lean:370,410` with the counterterm and noise absent. -/
@[expose] noncomputable def deterministicHiggsForce (S : YMHSetting n 𝔤 V)
    (B C : Torus2 → OneFormVal 𝔤) (H : Torus2 → V) (x : Torus2) : V :=
  (∑ j : Fin 2, (2 : ℝ) • S.ρStar (C x j)
    (covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B j H x)) +
    (∑ j : Fin 2, S.ρStar (C x j) (S.ρStar (C x j) (H x))) - ‖H x‖ ^ 2 • H x

/-- Internal (L2540–2545, L6866, L6908). Sum the norms of the ordered words at
one point using `Frozen/CurvNorm/CovariantDerivativeWords.lean:11` and
`Frozen/CurvNorm/CovariantDerivativeWord.lean:15`. Each summand is controlled
by the corresponding spatial supremum. -/
@[expose] noncomputable def deterministicForceJetSize {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : Torus2 → OneFormVal 𝔤)
    (F : Torus2 → E) (x : Torus2) (j : ℕ) : ℝ :=
  ((covariantDerivativeWords j).map (fun w =>
    ‖covariantDerivativeWord act B F w x‖)).sum

/-- Internal (L1108–1110, L6856–6872). Pair with an arbitrary Lie algebra
element via `Frozen/Renorm/InnerBil.lean:27`. Move the bracket and the
infinitesimal action across their inner products using
`YMFlow/Bracket.lean:47` and `Heat/KernelUniqueness.lean:48`, then use the
representation commutator `Prelim/CovariantCommutators.lean:46`. This is
the equivariance premise of `LocalTheory/CovariantAnsatz.lean:561`. -/
theorem bracket_bil_tmul_eq (S : YMHSetting n 𝔤 V) (X : 𝔤) (u v : V) :
    S.bracket X (bil S (u ⊗ₜ[ℝ] v)) =
      bil S (S.ρStar X u ⊗ₜ[ℝ] v) + bil S (u ⊗ₜ[ℝ] S.ρStar X v) := by
  apply ext_inner_right ℝ
  intro Z
  have hComm : S.ρStar (S.bracket X Z) v =
      S.ρStar X (S.ρStar Z v) - S.ρStar Z (S.ρStar X v) := S.ρStar_act X Z v
  rw [S.inner_bracket_left, inner_add_left, inner_bil, inner_bil, inner_bil,
    hComm, inner_sub_right, S.inner_rhoStar_left X u (S.ρStar Z v)]
  ring

open scoped Interval

/-- Internal (L6864–6867, L6906–6908). Real time norm built from nonnegative
order-zero and order-one spatial bounds. Apply the time bound per direction
if the order-one mixed norm is written as a sum of word norms. Follow the assembly in
`YMFlow/RoughBackgroundWeightedForce.lean:392,398`. The force bound below
provides integrability for all five terms. -/
@[expose] noncomputable def deterministicForceN2 (F : Fin 2 → ℝ → ℝ) (T : ℝ) : ℝ :=
  let W (j : Fin 2) (s : ℝ) := s ^ ((((j : ℕ) : ℝ) + 1) / 2) * F j s
  (∫ s in 0..T, F 0 s) + ∑ j : Fin 2,
    (Real.sqrt (∫ s in 0..T, W j s ^ 2) +
      ⨆ u : Icc (0 : ℝ) T, ∫ s in 0..(u : ℝ), ((u : ℝ) - s) ^ (-(1 / 2 : ℝ)) * W j s)

private theorem deterministicForce_integral_le_sum {ι : Type*} (m : Finset ι)
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} {g : ι → ℝ → ℝ}
    (hf : ContinuousOn f (Ioo 0 t)) (hf₀ : ∀ s ∈ Ioo 0 t, 0 ≤ f s)
    (hg : ∀ i ∈ m, IntervalIntegrable (g i) volume 0 t)
    (hfg : ∀ s ∈ Ioo 0 t, f s ≤ ∑ i ∈ m, g i s) :
    IntervalIntegrable f volume 0 t ∧ (∫ s in 0..t, f s) ≤ ∑ i ∈ m, ∫ s in 0..t, g i s := by
  have hSum : IntervalIntegrable (fun s => ∑ i ∈ m, g i s) volume 0 t := by
    exact (IntervalIntegrable.sum m hg).congr (fun s _ => Finset.sum_apply s m g)
  have hInt : IntervalIntegrable f volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le] at hSum ⊢
    apply hSum.mono' (hf.aestronglyMeasurable measurableSet_Ioo)
    exact (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun s hs =>
      (Real.norm_of_nonneg (hf₀ s hs)).symm ▸ hfg s hs)
  exact ⟨hInt, (intervalIntegral.integral_mono_on_of_le_Ioo ht.le hInt hSum hfg).trans_eq
    (intervalIntegral.integral_finsetSum hg)⟩

private theorem deterministicForce_integral_power {p t : ℝ} (hp : 0 < p) :
    IntervalIntegrable (fun s : ℝ => s ^ (p - 1)) volume 0 t ∧
      (∫ s in 0..t, s ^ (p - 1)) = p⁻¹ * t ^ p := by
  have hr : -1 < p - 1 := by linarith
  refine ⟨intervalIntegral.intervalIntegrable_rpow' hr, ?_⟩
  rw [integral_rpow (Or.inl hr), sub_add_cancel,
    Real.zero_rpow hp.ne', sub_zero, div_eq_mul_inv, mul_comm]

/-- Internal (L6864–6874, L6906–6915). Integrate finitely many source
monomials. For the beta-type term specialize
`YMFlow/AdmissibleTimeScale.lean:50` to a = 1/2 and weighted exponent b − 1/2.
For the squared contribution the integrability condition is 2(b − 1/2) < 1.
Use finite-sum Minkowski, then take u ≤ T under the positive exponent 1 − b.
The two-envelope proof at `YMFlow/RoughBackgroundWeightedForce.lean:23,408`
is a proof reference. -/
theorem exists_deterministicForceN2_le_monomial_sum {ι : Type*}
    (m : Finset ι) (b : ι → ℝ) (hb : ∀ i ∈ m, b i < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ}, 0 < T → ∀ (a : ι → ℝ) (F : Fin 2 → ℝ → ℝ),
      (∀ i ∈ m, 0 ≤ a i) →
      (∀ j, ContinuousOn (F j) (Ioc 0 T)) →
      (∀ j, ∀ s ∈ Ioc 0 T, 0 ≤ F j s ∧
        F j s ≤ ∑ i ∈ m, a i * s ^ (-(b i + ((j : ℕ) : ℝ) / 2))) →
      let W (j : Fin 2) (s : ℝ) := s ^ ((((j : ℕ) : ℝ) + 1) / 2) * F j s
      let R := K * ∑ i ∈ m, a i * T ^ (1 - b i)
      (IntervalIntegrable (F 0) volume 0 T ∧ (∫ s in 0..T, F 0 s) ≤ R) ∧
      (∀ j, IntervalIntegrable (fun s => W j s ^ 2) volume 0 T ∧
        Real.sqrt (∫ s in 0..T, W j s ^ 2) ≤ R ∧
        ∀ u ∈ Icc 0 T,
          IntervalIntegrable (fun s => (u - s) ^ (-(1 / 2 : ℝ)) * W j s) volume 0 u ∧
          (∫ s in 0..u, (u - s) ^ (-(1 / 2 : ℝ)) * W j s) ≤ R) ∧
      deterministicForceN2 F T ≤ 5 * R := by
  classical
  have hBetaExists (i : ι) (hi : i ∈ m) : ∃ c : ℝ, 0 ≤ c ∧ ∀ u : ℝ, 0 < u →
      IntervalIntegrable (fun s => s ^ (1 / 2 - b i) * (u - s) ^ (-(1 / 2 : ℝ)))
        volume 0 u ∧
      (∫ s in 0..u, s ^ (1 / 2 - b i) * (u - s) ^ (-(1 / 2 : ℝ))) = c * u ^ (1 - b i) := by
    simpa only [show -(b i - 1 / 2) = 1 / 2 - b i by ring,
      show 1 - (1 / 2 : ℝ) - (b i - 1 / 2) = 1 - b i by ring] using
      exists_volterraPower_integral (a := 1 / 2) (b := b i - 1 / 2) (by norm_num)
        (by linarith only [hb i hi])
  choose! cβ hcβ hBeta using hBetaExists
  let c₀ (i : ι) : ℝ := (1 - b i)⁻¹
  let c₂ (i : ι) : ℝ := Real.sqrt ((2 * (1 - b i))⁻¹)
  let K : ℝ := 1 + ∑ i ∈ m, (c₀ i + c₂ i + cβ i)
  have hp (i : ι) (hi : i ∈ m) : 0 < 1 - b i := sub_pos.mpr (hb i hi)
  have hc₀ (i : ι) (hi : i ∈ m) : 0 ≤ c₀ i := inv_nonneg.mpr (hp i hi).le
  have hc (i : ι) (hi : i ∈ m) : 0 ≤ c₀ i + c₂ i + cβ i :=
    add_nonneg (add_nonneg (hc₀ i hi) (Real.sqrt_nonneg _)) (hcβ i hi)
  have hK : 0 < K := by
    dsimp only [K]
    linarith only [Finset.sum_nonneg hc]
  have hCoeffs (i : ι) (hi : i ∈ m) : c₀ i ≤ K ∧ c₂ i ≤ K ∧ cβ i ≤ K := by
    have h := Finset.single_le_sum hc hi
    dsimp only [K]
    have h₂ : 0 ≤ c₂ i := Real.sqrt_nonneg _
    exact ⟨by linarith only [h, h₂, hcβ i hi], by linarith only [h, hc₀ i hi, hcβ i hi],
      by linarith only [h, hc₀ i hi, h₂]⟩
  refine ⟨K, hK, ?_⟩
  intro T hT a F ha hF hBound W R
  let q (i : ι) : ℝ := a i * T ^ (1 - b i)
  let w (i : ι) (s : ℝ) : ℝ := a i * s ^ (1 / 2 - b i)
  have hq (i : ι) (hi : i ∈ m) : 0 ≤ q i :=
    mul_nonneg (ha i hi) (Real.rpow_nonneg hT.le _)
  have hR : 0 ≤ R := mul_nonneg hK.le (Finset.sum_nonneg hq)
  have hScale {c : ι → ℝ} (h : ∀ i ∈ m, c i ≤ K) : ∑ i ∈ m, c i * q i ≤ R := by
    change ∑ i ∈ m, c i * q i ≤ K * ∑ i ∈ m, q i
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (h i hi) (hq i hi)
  have hSub {u : ℝ} (hu : u ≤ T) : Ioo 0 u ⊆ Ioc 0 T :=
    fun _ hs => ⟨hs.1, hs.2.le.trans hu⟩
  have hWc (j : Fin 2) : ContinuousOn (W j) (Ioc 0 T) :=
    (continuousOn_id.rpow_const (fun _ (hs : _ ∈ Ioc 0 T) => Or.inl hs.1.ne')).mul (hF j)
  have hW₀ (j : Fin 2) (s : ℝ) (hs : s ∈ Ioc 0 T) : 0 ≤ W j s :=
    mul_nonneg (Real.rpow_nonneg hs.1.le _) (hBound j s hs).1
  have hW (j : Fin 2) (s : ℝ) (hs : s ∈ Ioc 0 T) : W j s ≤ ∑ i ∈ m, w i s := by
    apply (mul_le_mul_of_nonneg_left (hBound j s hs).2 (Real.rpow_nonneg hs.1.le _)).trans_eq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm, ← Real.rpow_add hs.1]
    congr 2
    ring
  have hL₀ : IntervalIntegrable (F 0) volume 0 T ∧ (∫ s in 0..T, F 0 s) ≤ R := by
    have hPow (i : ι) (hi : i ∈ m) := deterministicForce_integral_power (t := T) (hp i hi)
    have hExp (i : ι) : 1 - b i - 1 = -b i := by ring
    have hMono (i : ι) (hi : i ∈ m) :
        IntervalIntegrable (fun s => a i * s ^ (-b i)) volume 0 T := by
      exact ((hExp i) ▸ (hPow i hi).1).const_mul (a i)
    obtain ⟨hI, hLe⟩ := deterministicForce_integral_le_sum m hT ((hF 0).mono (hSub le_rfl))
      (fun s hs => (hBound 0 s (hSub le_rfl hs)).1) hMono
      (fun s hs => by simpa using (hBound 0 s (hSub le_rfl hs)).2)
    refine ⟨hI, hLe.trans ((Finset.sum_congr rfl fun i hi => ?_).le.trans
      (hScale fun i hi => (hCoeffs i hi).1))⟩
    rw [intervalIntegral.integral_const_mul, ← hExp i, (hPow i hi).2]
    exact mul_left_comm _ _ _
  have hL₂ (j : Fin 2) : IntervalIntegrable (fun s => W j s ^ 2) volume 0 T ∧
      Real.sqrt (∫ s in 0..T, W j s ^ 2) ≤ R := by
    let μ : Measure ℝ := volume.restrict (Ioc 0 T)
    have hLpNorm {f : ℝ → ℝ} (hf : AEStronglyMeasurable f μ) :
        lpNorm f 2 μ = Real.sqrt (∫ s in 0..T, f s ^ 2) := by
      rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf,
        intervalIntegral.integral_of_le hT.le, Real.sqrt_eq_rpow]
      norm_num [Real.rpow_two, Real.norm_eq_abs, sq_abs, μ, one_div]
    have hMono (i : ι) (hi : i ∈ m) :
        MemLp (w i) 2 μ ∧ lpNorm (w i) 2 μ = c₂ i * q i := by
      have hf : AEStronglyMeasurable (w i) μ :=
        (continuousOn_const.mul (continuousOn_id.rpow_const
          (fun _ (hs : _ ∈ Ioc 0 T) => Or.inl hs.1.ne'))).aestronglyMeasurable measurableSet_Ioc
      let g (s : ℝ) : ℝ := (a i) ^ 2 * s ^ (2 * (1 - b i) - 1)
      have hEq (s : ℝ) (hs : 0 ≤ s) : (w i s) ^ 2 = g s := by
        dsimp only [g]
        rw [show 2 * (1 - b i) - 1 = (1 / 2 - b i) * 2 by ring,
          Real.rpow_mul hs, Real.rpow_two, mul_pow]
      have hp₂ : 0 < 2 * (1 - b i) := by linarith only [hp i hi]
      obtain ⟨hInt, hEval⟩ := deterministicForce_integral_power (t := T) hp₂
      have hIntW : IntervalIntegrable (fun s => (w i s) ^ 2) volume 0 T := by
        apply (hInt.const_mul ((a i) ^ 2)).congr
        rw [uIoc_of_le hT.le]
        exact fun s hs => (hEq s hs.1.le).symm
      refine ⟨(memLp_two_iff_integrable_sq hf).mpr hIntW.1, ?_⟩
      have hIntEq : (∫ s in 0..T, (w i s) ^ 2) = ∫ s in 0..T, g s := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hT.le]
        exact fun s hs => hEq s hs.1
      have hTime : T ^ (2 * (1 - b i)) = (T ^ (1 - b i)) ^ 2 := by
        rw [mul_comm, Real.rpow_mul hT.le, Real.rpow_two]
      rw [hLpNorm hf, hIntEq]
      dsimp only [g]
      rw [intervalIntegral.integral_const_mul, hEval, hTime]
      rw [show a i ^ 2 * ((2 * (1 - b i))⁻¹ * (T ^ (1 - b i)) ^ 2) =
        (2 * (1 - b i))⁻¹ * (q i) ^ 2 by dsimp only [q]; ring]
      rw [Real.sqrt_mul (inv_nonneg.mpr hp₂.le), Real.sqrt_sq (hq i hi)]
    let g : ℝ → ℝ := ∑ i ∈ m, w i
    have hg : MemLp g 2 μ := memLp_finsetSum' m fun i hi => (hMono i hi).1
    have hMeas : AEStronglyMeasurable (W j) μ :=
      (hWc j).aestronglyMeasurable measurableSet_Ioc
    have hDom : ∀ᵐ s ∂μ, ‖W j s‖ ≤ g s :=
      (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs => by
        rw [Real.norm_of_nonneg (hW₀ j s hs)]
        simpa only [g, Finset.sum_apply] using hW j s hs)
    have hMem : MemLp (W j) 2 μ := hg.mono' hMeas hDom
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
      ((memLp_two_iff_integrable_sq hMeas).mp hMem), ?_⟩
    rw [← hLpNorm hMeas]
    calc
      _ ≤ lpNorm g 2 μ :=
        ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae_real hMeas hDom)
      _ ≤ ∑ i ∈ m, lpNorm (w i) 2 μ := lpNorm_sum_le (fun i hi => (hMono i hi).1) (by norm_num)
      _ = ∑ i ∈ m, c₂ i * q i := Finset.sum_congr rfl fun i hi => (hMono i hi).2
      _ ≤ R := hScale fun i hi => (hCoeffs i hi).2.1
  have hV (j : Fin 2) (u : ℝ) (hu : u ∈ Icc 0 T) :
      IntervalIntegrable (fun s => (u - s) ^ (-(1 / 2 : ℝ)) * W j s) volume 0 u ∧
        (∫ s in 0..u, (u - s) ^ (-(1 / 2 : ℝ)) * W j s) ≤ R := by
    rcases hu.1.eq_or_lt with hu₀ | hu₀
    · subst u
      simpa only [IntervalIntegrable.refl, intervalIntegral.integral_same, true_and] using hR
    let k (s : ℝ) : ℝ := (u - s) ^ (-(1 / 2 : ℝ))
    have hk : ContinuousOn k (Ioo 0 u) := (continuousOn_const.sub continuousOn_id).rpow_const
      (fun s hs => Or.inl (sub_ne_zero.mpr hs.2.ne'))
    have hk₀ (s : ℝ) (hs : s ∈ Ioo 0 u) : 0 ≤ k s := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
    have hMono (i : ι) (hi : i ∈ m) :
        IntervalIntegrable (fun s => a i * (s ^ (1 / 2 - b i) * k s)) volume 0 u :=
      ((hBeta i hi u hu₀).1).const_mul (a i)
    have hDom (s : ℝ) (hs : s ∈ Ioo 0 u) :
        k s * W j s ≤ ∑ i ∈ m, a i * (s ^ (1 / 2 - b i) * k s) := by
      apply (mul_le_mul_of_nonneg_left (hW j s (hSub hu.2 hs)) (hk₀ s hs)).trans_eq
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by dsimp only [w]; ring
    obtain ⟨hI, hLe⟩ := deterministicForce_integral_le_sum m hu₀ (hk.mul ((hWc j).mono (hSub hu.2)))
      (fun s hs => mul_nonneg (hk₀ s hs) (hW₀ j s (hSub hu.2 hs))) hMono hDom
    refine ⟨hI, hLe.trans ((Finset.sum_le_sum fun i hi => ?_).trans
      (hScale fun i hi => (hCoeffs i hi).2.2))⟩
    rw [intervalIntegral.integral_const_mul, (hBeta i hi u hu₀).2, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu.1 hu.2 (hp i hi).le) (ha i hi)) (hcβ i hi)
  refine ⟨hL₀, fun j => ⟨(hL₂ j).1, (hL₂ j).2, hV j⟩, ?_⟩
  let : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  have hSup (j : Fin 2) :
      (⨆ u : Icc (0 : ℝ) T, ∫ s in 0..(u : ℝ), ((u : ℝ) - s) ^ (-(1 / 2 : ℝ)) * W j s) ≤ R :=
    ciSup_le fun u => (hV j u u.property).2
  change (∫ s in 0..T, F 0 s) + ∑ j : Fin 2,
    (Real.sqrt (∫ s in 0..T, W j s ^ 2) +
      ⨆ u : Icc (0 : ℝ) T, ∫ s in 0..(u : ℝ), ((u : ℝ) - s) ^ (-(1 / 2 : ℝ)) * W j s) ≤ 5 * R
  rw [Fin.sum_univ_two]
  linarith only [hL₀.2, (hL₂ 0).2, (hL₂ 1).2, hSup 0, hSup 1]

/-- Internal (L6864–6874, L6906–6915). Substitute the connection monomials
with exponents (1/2, 0, 1/2 + κ, κ) and the Higgs monomials with exponents
(1/2 + κ/2, κ/2, 3κ/2) into the preceding integration bound. The smooth
DeTurck prototype is `YMFlow/RoughBackgroundWeightedForce.lean:398,408`. -/
theorem exists_deterministicForceN2_le_connection_higgs {κ : ℝ} (hκ : 0 < κ)
    (hκ' : κ < 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T M P : ℝ}, 0 < T → 0 ≤ M → 0 ≤ P →
      ∀ (G F : Fin 2 → ℝ → ℝ),
        (∀ j, ContinuousOn (G j) (Ioc 0 T)) →
        (∀ j, ContinuousOn (F j) (Ioc 0 T)) →
        (∀ j : Fin 2, ∀ s ∈ Ioc 0 T, let d := ((j : ℕ) : ℝ) / 2
          0 ≤ G j s ∧ G j s ≤ M ^ 2 * s ^ (-(1 / 2 + d)) +
            M ^ 3 * s ^ (-d) + P ^ 2 * s ^ (-(1 / 2 + κ + d)) +
            M * P ^ 2 * s ^ (-(κ + d))) →
        (∀ j : Fin 2, ∀ s ∈ Ioc 0 T, let d := ((j : ℕ) : ℝ) / 2
          0 ≤ F j s ∧ F j s ≤ M * P * s ^ (-(1 / 2 + κ / 2 + d)) +
            M ^ 2 * P * s ^ (-(κ / 2 + d)) + P ^ 3 * s ^ (-(3 * κ / 2 + d))) →
        deterministicForceN2 G T ≤ K * (M ^ 2 * T ^ (1 / 2 : ℝ) + M ^ 3 * T +
          P ^ 2 * T ^ (1 / 2 - κ) + M * P ^ 2 * T ^ (1 - κ)) ∧
        deterministicForceN2 F T ≤ K * (M * P * T ^ ((1 - κ) / 2) +
          M ^ 2 * P * T ^ (1 - κ / 2) + P ^ 3 * T ^ (1 - 3 * κ / 2)) := by
  let bG : Fin 4 → ℝ := ![1 / 2, 0, 1 / 2 + κ, κ]
  let bF : Fin 3 → ℝ := ![1 / 2 + κ / 2, κ / 2, 3 * κ / 2]
  have hbG : ∀ i ∈ Finset.univ, bG i < 1 := by
    intro i _
    fin_cases i <;> simp [bG] <;> linarith
  have hbF : ∀ i ∈ Finset.univ, bF i < 1 := by
    intro i _
    fin_cases i <;> simp [bF] <;> linarith
  obtain ⟨KG, hKG, hConn⟩ := exists_deterministicForceN2_le_monomial_sum Finset.univ bG hbG
  obtain ⟨KF, _, hHiggs⟩ := exists_deterministicForceN2_le_monomial_sum Finset.univ bF hbF
  refine ⟨5 * max KG KF, mul_pos (by norm_num) (hKG.trans_le (le_max_left _ _)), ?_⟩
  intro T M P hT hM hP G F hGc hFc hG hF
  let aG : Fin 4 → ℝ := ![M ^ 2, M ^ 3, P ^ 2, M * P ^ 2]
  let aF : Fin 3 → ℝ := ![M * P, M ^ 2 * P, P ^ 3]
  have haG : ∀ i ∈ Finset.univ, 0 ≤ aG i := by
    intro i _
    fin_cases i
    · exact sq_nonneg M
    · exact pow_nonneg hM 3
    · exact sq_nonneg P
    · exact mul_nonneg hM (sq_nonneg P)
  have haF : ∀ i ∈ Finset.univ, 0 ≤ aF i := by
    intro i _
    fin_cases i
    · exact mul_nonneg hM hP
    · exact mul_nonneg (sq_nonneg M) hP
    · exact pow_nonneg hP 3
  have hSumG (j : Fin 2) (s : ℝ) (hs : s ∈ Ioc 0 T) : 0 ≤ G j s ∧
      G j s ≤ ∑ i : Fin 4, aG i * s ^ (-(bG i + ((j : ℕ) : ℝ) / 2)) := by
    simpa [aG, bG, Fin.sum_univ_four, add_assoc] using hG j s hs
  have hSumF (j : Fin 2) (s : ℝ) (hs : s ∈ Ioc 0 T) : 0 ≤ F j s ∧
      F j s ≤ ∑ i : Fin 3, aF i * s ^ (-(bF i + ((j : ℕ) : ℝ) / 2)) := by
    simpa [aF, bF, Fin.sum_univ_three, add_assoc] using hF j s hs
  have hScale {ι : Type} (m : Finset ι) (b a : ι → ℝ) {K : ℝ} (hK : K ≤ max KG KF)
      (ha : ∀ i ∈ m, 0 ≤ a i) :
      5 * (K * ∑ i ∈ m, a i * T ^ (1 - b i)) ≤ 5 * max KG KF * ∑ i ∈ m, a i * T ^ (1 - b i) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hK (Finset.sum_nonneg fun i hi =>
        mul_nonneg (ha i hi) (Real.rpow_nonneg hT.le _))) (by norm_num)
  have hConn' := (hConn hT aG G haG hGc hSumG).2.2 |>.trans
    (hScale Finset.univ bG aG (le_max_left _ _) haG)
  have hHiggs' := (hHiggs hT aF F haF hFc hSumF).2.2 |>.trans
    (hScale Finset.univ bF aF (le_max_right _ _) haF)
  constructor
  · simpa [aG, bG, Fin.sum_univ_four, add_assoc, Real.rpow_one,
      show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num,
      show 1 - ((2 : ℝ)⁻¹ + κ) = 2⁻¹ - κ by ring] using hConn'
  · simpa [aF, bF, Fin.sum_univ_three, add_assoc,
      show 1 - ((2 : ℝ)⁻¹ + κ / 2) = (1 - κ) / 2 by ring] using hHiggs'

/-- Internal (L7121–7134). Split the difference by
`Deterministic/ConnectionCorrection.lean:63` and
`SYMHEps/CoefficientGrowth.lean:227`. Use Cauchy–Schwarz in time for
the term with the large-field derivative in L¹ and a weighted supremum
for that term in weighted L². Expand the derivative of L + w around B
for the other term. `Deterministic/HiggsEvolution.lean:775,875`
supplies the two dissipation inputs when the large field is a solution. -/
theorem exists_deterministicHiggsCurrent_sub_timeNorms_le (S : YMHSetting n 𝔤 V)
    {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ}, 0 < T →
      ∀ {B C : ℝ → Torus2 → OneFormVal 𝔤} {u L w : ℝ → Torus2 → V},
      (∀ f ∈ ({B, C} : Set (ℝ → Torus2 → OneFormVal 𝔤)),
        ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ)) →
      (∀ f ∈ ({u, L, w} : Set (ℝ → Torus2 → V)),
        ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ)) →
      ∀ {M P R W D : ℝ}, 0 ≤ M → 0 ≤ P → 0 ≤ R → 0 ≤ W → 0 ≤ D →
      let A := B + C
      let H := u + L + w
      let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
      let diss (s : ℝ) := ∫ x, ∑ j : Fin 2, ‖covD act (A s) j (u s) x‖ ^ 2
      IntervalIntegrable diss volume 0 T →
      Real.sqrt (∫ s in 0..T, diss s) ≤ D →
      (∀ s ∈ Ioc 0 T, ∀ x,
        ‖C s x‖ ≤ M ∧ ‖H s x‖ ≤ P * s ^ (-(κ / 2)) ∧
        ‖L s x‖ ≤ R * s ^ (-(κ / 2)) ∧ ‖w s x‖ ≤ W ∧
        ∀ j : Fin 2, ‖covD act (B s) j (L s) x‖ ≤ R * s ^ (-((1 + κ) / 2)) ∧
          ‖covD act (B s) j (w s) x‖ ≤ W * s ^ (-(1 / 2 : ℝ))) →
      let E (s : ℝ) := Real.sqrt (∫ x, ‖deterministicHiggsCurrent S (A s) (H s) x -
        deterministicHiggsCurrent S (A s) (u s) x‖ ^ 2)
      let Q := K * (D * (R * T ^ ((1 - κ) / 2) + W * Real.sqrt T) +
        P * (1 + Real.sqrt T * M) *
          (R * T ^ (1 / 2 - κ) + W * T ^ ((1 - κ) / 2)))
      IntervalIntegrable E volume 0 T ∧
        IntervalIntegrable (fun s => s * E s ^ 2) volume 0 T ∧
        (∫ s in 0..T, E s) ≤ Q ∧ Real.sqrt (∫ s in 0..T, s * E s ^ 2) ≤ Q := by
  classical
  have hPowers {b d : ℝ} (hb : b < 1) (hd : d < 1) :
      ∃ k : ℝ, 0 < k ∧ ∀ {T r z : ℝ}, 0 < T → 0 ≤ r → 0 ≤ z →
        let f (s : ℝ) := r * s ^ (-b) + z * s ^ (-d)
        let bound := k * (r * T ^ (1 - b) + z * T ^ (1 - d))
        (IntervalIntegrable f volume 0 T ∧ (∫ s in 0..T, f s) ≤ bound) ∧
        IntervalIntegrable (fun s => (Real.sqrt s * f s) ^ 2) volume 0 T ∧
        Real.sqrt (∫ s in 0..T, (Real.sqrt s * f s) ^ 2) ≤ bound := by
    let exponents : Fin 2 → ℝ := ![b, d]
    obtain ⟨k, hk, h⟩ := exists_deterministicForceN2_le_monomial_sum Finset.univ exponents
      (by
        intro i _
        fin_cases i <;> assumption)
    refine ⟨k, hk, ?_⟩
    intro T r z hT hr hz f bound
    let a : Fin 2 → ℝ := ![r, z]
    let F (j : Fin 2) (s : ℝ) := ∑ i : Fin 2, a i * s ^ (-(exponents i + ((j : ℕ) : ℝ) / 2))
    have ha (i : Fin 2) : 0 ≤ a i := by fin_cases i <;> assumption
    have hF (j : Fin 2) : ContinuousOn (F j) (Ioc 0 T) :=
      continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
        (continuousOn_id.rpow_const (fun _ hs => Or.inl hs.1.ne'))
    have hbound (j : Fin 2) (s : ℝ) (hs : s ∈ Ioc 0 T) : 0 ≤ F j s :=
      Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (Real.rpow_nonneg hs.1.le _)
    have h' := h hT a F (fun i _ => ha i) hF (fun j s hs => ⟨hbound j s hs, le_rfl⟩)
    refine ⟨?_, ?_⟩
    · simpa [F, f, bound, exponents, a, Fin.sum_univ_two] using h'.1
    · have h₂ := h'.2.1 0
      constructor
      · simpa [F, f, exponents, a, Fin.sum_univ_two, Real.sqrt_eq_rpow] using h₂.1
      · simpa [F, f, bound, exponents, a, Fin.sum_univ_two, Real.sqrt_eq_rpow] using h₂.2.1
  obtain ⟨k₁, hk₁, hPowers₁⟩ := hPowers (b := (1 + κ) / 2) (d := 1 / 2) (by linarith)
    (by norm_num)
  obtain ⟨k₂, hk₂, hPowers₂⟩ := hPowers (b := 1 / 2 + κ) (d := (1 + κ) / 2)
    (by linarith) (by linarith)
  let c₀ := (1 + symhBilConst S) * (1 + symhRhoConst S)
  let c := 2 * c₀
  let v := Real.sqrt ((volume : Measure Torus2).real univ)
  let c' := c * (1 + v)
  let k := 1 + k₁ + k₂
  have hc : 0 < c := by
    dsimp [c, c₀]
    have := symhBilConst_nonneg S
    have := symhRhoConst_nonneg S
    positivity
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hc' : 0 < c' := by dsimp [c']; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨c' * k, mul_pos hc' hk, ?_⟩
  intro T hT B C u L w hBC hFields M P R W D hM hP hR hW hD A H act diss hDi hDiss hEnv E Q
  let p (s : ℝ) := R * s ^ (-((1 + κ) / 2)) + W * s ^ (-(1 / 2 : ℝ))
  let a (s : ℝ) := R * s ^ (-(κ / 2)) + W
  let β := P * (1 + Real.sqrt T * M)
  let g (s : ℝ) := β * (R * s ^ (-(1 / 2 + κ)) + W * s ^ (-((1 + κ) / 2)))
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have ha (s : ℝ) (hs : 0 < s) : 0 ≤ a s := by dsimp [a]; positivity
  have hp (s : ℝ) (hs : 0 < s) : 0 ≤ p s := by dsimp [p]; positivity
  have hg (s : ℝ) (hs : 0 < s) : 0 ≤ g s := by dsimp [g]; positivity
  have hShift (s : ℝ) (hs : 0 < s) (b d r : ℝ) :
      s ^ b * (r * s ^ d) = r * s ^ (b + d) := by
    rw [mul_left_comm, ← Real.rpow_add hs]
  have haEq (s : ℝ) (hs : 0 < s) : Real.sqrt s * p s = a s := by
    simp only [p, a, Real.sqrt_eq_rpow, mul_add, hShift s hs,
      show 1 / 2 + -((1 + κ) / 2) = -(κ / 2) by ring, add_neg_cancel,
      Real.rpow_zero, mul_one]
  have hgEq (s : ℝ) (hs : 0 < s) : g s = β * (s ^ (-(κ / 2)) * p s) := by
    simp only [g, p, mul_add, hShift s hs,
      show -(κ / 2) + -((1 + κ) / 2) = -(1 / 2 + κ) by ring,
      show -(κ / 2) + -(1 / 2 : ℝ) = -((1 + κ) / 2) by ring]
  let J (s : ℝ) (x : Torus2) :=
    deterministicHiggsCurrent S (A s) (H s) x - deterministicHiggsCurrent S (A s) (u s) x
  let grad (s : ℝ) (x : Torus2) := Real.sqrt (∑ j : Fin 2, ‖covD act (A s) j (u s) x‖ ^ 2)
  have hA := (hBC B (by simp)).add (hBC C (by simp))
  have hu := hFields u (by simp)
  have hL := hFields L (by simp)
  have hw := hFields w (by simp)
  have hH := (hu.add hL).add hw
  have hSlab {l : ℝ} (hl : 0 < l) (hlT : l < T) :
      Continuous (fun q : Icc l T × Torus2 => J q.1 q.2) ∧
      Continuous (fun q : Icc l T × Torus2 => grad q.1 q.2) := by
    have hs : Icc l T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
      prod_mono (fun _ ht => ⟨hl.trans_le ht.1, ht.2⟩) Subset.rfl
    have hDeriv {f : ℝ → Torus2 → V}
        (hf : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2))
          (Ioc 0 T ×ˢ univ)) (j : Fin 2) :
        Continuous (fun q : Icc l T × Torus2 => covD act (A q.1) j (f q.1) q.2) :=
      continuous_torusLift_slab (f := fun s => covD act (A s) j (f s))
        (Proofs.contDiffOn_covD_torusLift act hlT (m := 0) (B := A) (u := f)
          (contDiffOn_zero.mpr (hA.mono hs)) (by simpa using hf.mono hs) j).continuousOn
    have hCurrent {f : ℝ → Torus2 → V}
        (hf : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2))
          (Ioc 0 T ×ˢ univ)) :
        Continuous (fun q : Icc l T × Torus2 => deterministicHiggsCurrent S (A q.1) (f q.1) q.2) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => 𝔤)).comp (continuous_pi fun j =>
        ((((TensorProduct.mk ℝ V V).compr₂ (bil S)).toContinuousBilinearMap.continuous.comp
          (continuous_torusLift_slab (hf.continuousOn.mono hs))).clm_apply (hDeriv hf j)))
    exact ⟨(hCurrent hH).sub (hCurrent hu), Real.continuous_sqrt.comp
      (continuous_finsetSum _ fun j _ => (hDeriv hu j).norm.pow 2)⟩
  have hEc : ContinuousOn E (Ioc 0 T) := by
    apply continuousOn_of_locally_continuousOn
    intro s hs
    have hl : 0 < s / 2 := by linarith [hs.1]
    have hlT : s / 2 < T := by linarith [hs.1, hs.2]
    refine ⟨Ioi (s / 2), isOpen_Ioi, show s / 2 < s by linarith [hs.1], ?_⟩
    have hInt : ContinuousOn E (Icc (s / 2) T) := Real.continuous_sqrt.comp_continuousOn
      (continuousOn_torus_integral (f := fun r x => ‖J r x‖ ^ 2) ((hSlab hl hlT).1.norm.pow 2))
    exact hInt.mono (fun _ (ht : _ ∈ Ioc 0 T ∩ Ioi (s / 2)) => ⟨ht.2.le, ht.1.2⟩)
  have hLp2 {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
      (hf : AEStronglyMeasurable f μ) : lpNorm f 2 μ = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf, Real.sqrt_eq_rpow]
    norm_num [Real.rpow_two, Real.norm_eq_abs, sq_abs, one_div]
  have hLpScale {α : Type} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) {b : ℝ}
      (hb : 0 ≤ b) : lpNorm (fun x => b * f x) 2 μ = b * lpNorm f 2 μ := by
    simpa only [Pi.smul_def, smul_eq_mul, coe_nnnorm, Real.norm_of_nonneg hb] using
      lpNorm_const_smul (p := 2) b f μ
  have hLpMono {α : Type} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
      (hf : AEStronglyMeasurable f μ) (hg : MemLp g 2 μ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ g x) :
      lpNorm f 2 μ ≤ lpNorm g 2 μ :=
    ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae_real hf h)
  have hSpatial (s : ℝ) (hs : s ∈ Ioc 0 T) :
      E s ≤ c' * (a s * Real.sqrt (diss s) + g s) := by
    -- Kernel-check the spatial estimate separately from the time estimates.
    as_aux_lemma =>
      have hl : 0 < s / 2 := by linarith [hs.1]
      have hlT : s / 2 < T := by linarith [hs.1, hs.2]
      let t : Icc (s / 2) T := ⟨s, ⟨show s / 2 ≤ s by linarith [hs.1], hs.2⟩⟩
      have hSlice : Continuous (fun x : Torus2 => (t, x)) := continuous_const.prodMk continuous_id
      have hJc := (hSlab hl hlT).1.comp hSlice
      have hgc := (hSlab hl hlT).2.comp hSlice
      change Continuous (J s) at hJc
      change Continuous (grad s) at hgc
      have hDiff {f : ℝ → Torus2 → V}
          (hf : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2))
            (Ioc 0 T ×ˢ univ)) : Differentiable ℝ (f s ∘ torusProj) :=
        (contDiff_torusLift_slice hf hs).differentiable (by simp)
      have hPoint (x : Torus2) : ‖J s x‖ ≤ c * (a s * grad s x + g s) := by
        obtain ⟨hC, hHx, hLx, hwx, hGrad⟩ := hEnv s hs x
        have hSum : ‖(L s + w s) x‖ ≤ a s := (norm_add_le _ _).trans (add_le_add hLx hwx)
        have hShiftGrad (j : Fin 2) : ‖covD act (A s) j (L s + w s) x‖ ≤
            (1 + symhRhoConst S) * (1 + Real.sqrt T * M) * p s := by
          change ‖covD act (B s + C s) j (fun y => L s y + w s y) x‖ ≤ _
          rw [covD_add_connection, Proofs.covD_add_of_differentiable act _ (hDiff hL) (hDiff hw)]
          have hρ := norm_symhRhoStar_le S (C s x j) ((L s + w s) x)
          have hCj := (PiLp.norm_apply_le (C s x) j).trans hC
          have hρ₀ := symhRhoConst_nonneg S
          have hPerturb : ‖act (C s x j) ((L s + w s) x)‖ ≤
              symhRhoConst S * M * (Real.sqrt T * p s) := by
            refine hρ.trans ?_
            gcongr
            exact hSum.trans ((haEq s hs.1).symm.le.trans
              (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hs.2) (hp s hs.1)))
          have hBase : ‖covD act (B s) j (L s) x + covD act (B s) j (w s) x‖ ≤ p s :=
            (norm_add_le _ _).trans (add_le_add (hGrad j).1 (hGrad j).2)
          refine (norm_add_le _ _).trans ((add_le_add hBase hPerturb).trans ?_)
          have hMp := mul_nonneg (mul_nonneg (Real.sqrt_nonneg T) hM) (hp s hs.1)
          have hρp := mul_nonneg hρ₀ (hp s hs.1)
          nlinarith only [hMp, hρp]
        have hSplit := bil_current_add_split S (A s) (w := L s + w s)
          (hDiff hu) ((hDiff hL).add (hDiff hw)) x
        have hAssoc : (u s + (L s + w s)) = H s := by
          change u s + (L s + w s) = (u s + L s) + w s
          abel
        rw [hAssoc] at hSplit
        have hComp (j : Fin 2) : ‖J s x j‖ ≤ c₀ * (a s * grad s x + g s) := by
          have hEq := congrArg (fun F : OneFormVal 𝔤 => F j) hSplit
          simp only [PiLp.add_apply] at hEq
          have hj : ‖covD act (A s) j (u s) x‖ ≤ grad s x :=
            Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun i _ => sq_nonneg
              ‖covD act (A s) i (u s) x‖) (Finset.mem_univ j))
          have hb := symhBilConst_nonneg S
          have hr := symhRhoConst_nonneg S
          have h₁ := norm_symhBil_tmul_le S ((L s + w s) x) (covD act (A s) j (u s) x)
          have h₂ := norm_symhBil_tmul_le S (H s x) (covD act (A s) j (L s + w s) x)
          change ‖(deterministicHiggsCurrent S (A s) (H s) x -
            deterministicHiggsCurrent S (A s) (u s) x) j‖ ≤ _
          simp only [PiLp.sub_apply, deterministicHiggsCurrent]
          rw [hEq, add_assoc, add_sub_cancel_left]
          refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
          calc
            _ ≤ (1 + symhBilConst S) * a s * grad s x +
                (1 + symhBilConst S) * (P * s ^ (-(κ / 2))) *
                  ((1 + symhRhoConst S) * (1 + Real.sqrt T * M) * p s) := by
              have := ha s hs.1
              have := hShiftGrad j
              have : 0 ≤ P * s ^ (-(κ / 2)) := (norm_nonneg _).trans hHx
              have : symhBilConst S ≤ 1 + symhBilConst S := by linarith only
              gcongr
            _ ≤ _ := by
              rw [hgEq s hs.1]
              dsimp only [β, c₀]
              have hExtra : 0 ≤ (1 + symhBilConst S) * symhRhoConst S * (a s * grad s x) :=
                mul_nonneg (mul_nonneg (by linarith only [hb]) hr)
                  (mul_nonneg (ha s hs.1) (Real.sqrt_nonneg _))
              nlinarith only [hExtra]
        apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
          (mul_nonneg hc.le (add_nonneg (mul_nonneg (ha s hs.1) (Real.sqrt_nonneg _)) (hg s hs.1)))
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        have h₀ := pow_le_pow_left₀ (norm_nonneg _) (hComp 0) 2
        have h₁ := pow_le_pow_left₀ (norm_nonneg _) (hComp 1) 2
        dsimp only [c]
        rw [mul_assoc, mul_pow]
        linarith only [h₀, h₁, sq_nonneg (c₀ * (a s * grad s x + g s))]
      let f (x : Torus2) := a s * grad s x
      let b (x : Torus2) := g s
      have hf : MemLp f 2 volume := (continuous_const.mul hgc).memLp_of_hasCompactSupport
        (.of_compactSpace _)
      have hb : MemLp b 2 volume := memLp_const _
      have hGradNorm : lpNorm (grad s) 2 volume = Real.sqrt (diss s) := by
        rw [hLp2 hgc.aestronglyMeasurable]
        simp only [grad, diss, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hConstNorm : lpNorm b 2 volume = g s * v := by
        simp [b, v, lpNorm_const' (by norm_num : (2 : ENNReal) ≠ 0) (by simp),
          Real.norm_of_nonneg (hg s hs.1), Real.sqrt_eq_rpow, one_div]
      rw [show E s = lpNorm (fun x => ‖J s x‖) 2 volume from
        (hLp2 hJc.norm.aestronglyMeasurable).symm]
      calc
        _ ≤ lpNorm (fun x => c * (f + b) x) 2 volume :=
          hLpMono hJc.norm.aestronglyMeasurable ((hf.add hb).const_mul c)
            (Eventually.of_forall fun x => by
              simpa only [Real.norm_of_nonneg (norm_nonneg (J s x)), f, b, Pi.add_apply]
                using hPoint x)
        _ ≤ c * (lpNorm f 2 volume + lpNorm b 2 volume) := by
          rw [hLpScale _ hc.le]
          exact mul_le_mul_of_nonneg_left (lpNorm_add_le hf (by norm_num)) hc.le
        _ ≤ _ := by
          have hfNorm : lpNorm f 2 volume = a s * Real.sqrt (diss s) := by
            change lpNorm (fun x => a s * grad s x) 2 volume = _
            rw [hLpScale _ (ha s hs.1), hGradNorm]
          rw [hConstNorm, hfNorm]
          dsimp only [c']
          rw [mul_assoc c (1 + v)]
          apply mul_le_mul_of_nonneg_left _ hc.le
          have := mul_nonneg hv (mul_nonneg (ha s hs.1) (Real.sqrt_nonneg (diss s)))
          nlinarith only [this, hg s hs.1]
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  have hAE {F : ℝ → Prop} (h : ∀ s ∈ Ioc 0 T, F s) : ∀ᵐ s ∂μ, F s :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall h)
  have hMeas {f : ℝ → ℝ} (hf : ContinuousOn f (Ioc 0 T)) : AEStronglyMeasurable f μ :=
    hf.aestronglyMeasurable measurableSet_Ioc
  have hMem {f : ℝ → ℝ} (hf : AEStronglyMeasurable f μ)
      (hi : IntervalIntegrable (fun s => f s ^ 2) volume 0 T) : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq hf).mpr hi.1
  have hTimeNorm {f : ℝ → ℝ} (hf : AEStronglyMeasurable f μ) :
      lpNorm f 2 μ = Real.sqrt (∫ s in 0..T, f s ^ 2) := by
    rw [hLp2 hf, intervalIntegral.integral_of_le hT.le]
  have hSqrt : ContinuousOn (fun s : ℝ => Real.sqrt s) (Ioc 0 T) :=
    Real.continuous_sqrt.continuousOn
  have hPowCont (e : ℝ) : ContinuousOn (fun s : ℝ => s ^ e) (Ioc 0 T) :=
    continuousOn_id.rpow_const (fun _ hs => Or.inl hs.1.ne')
  have hap := hPowers₁ hT hR hW
  have hgp := hPowers₂ hT (mul_nonneg hβ hR) (mul_nonneg hβ hW)
  let X := R * T ^ ((1 - κ) / 2) + W * Real.sqrt T
  let Y := β * (R * T ^ (1 / 2 - κ) + W * T ^ ((1 - κ) / 2))
  have hA2 : IntervalIntegrable (fun s => a s ^ 2) volume 0 T ∧
      Real.sqrt (∫ s in 0..T, a s ^ 2) ≤ k₁ * X := by
    have hEq : ∀ᵐ s ∂μ, (Real.sqrt s * p s) ^ 2 = a s ^ 2 :=
      hAE fun s hs => by rw [haEq s hs.1]
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
      (hap.2.1.1.congr hEq), ?_⟩
    rw [intervalIntegral.integral_of_le hT.le, ← integral_congr_ae hEq,
      ← intervalIntegral.integral_of_le hT.le]
    simpa [p, X, Real.sqrt_eq_rpow, show 1 - (1 + κ) / 2 = (1 - κ) / 2 by ring,
      show 1 - (2 : ℝ)⁻¹ = 2⁻¹ by norm_num] using hap.2.2
  have hG : (IntervalIntegrable g volume 0 T ∧ (∫ s in 0..T, g s) ≤ k₂ * Y) ∧
      IntervalIntegrable (fun s => (Real.sqrt s * g s) ^ 2) volume 0 T ∧
      Real.sqrt (∫ s in 0..T, (Real.sqrt s * g s) ^ 2) ≤ k₂ * Y := by
    simpa only [g, Y, mul_add, mul_assoc, show 1 - (1 / 2 + κ) = 1 / 2 - κ by ring,
      show 1 - (1 + κ) / 2 = (1 - κ) / 2 by ring] using hgp
  let d (s : ℝ) := Real.sqrt (diss s)
  let G (s : ℝ) := Real.sqrt s * g s
  have hd₀ (s : ℝ) : 0 ≤ diss s := integral_nonneg fun _ => by positivity
  have hd : MemLp d 2 μ := hMem (Real.continuous_sqrt.comp_aestronglyMeasurable
    hDi.1.aestronglyMeasurable) (by simpa only [d, Real.sq_sqrt (hd₀ _)] using hDi)
  have ha₂ : MemLp a 2 μ := hMem (hMeas ((continuousOn_const.mul (hPowCont (-(κ / 2)))).add
    continuousOn_const)) hA2.1
  have hG₂ : MemLp G 2 μ := hMem (hMeas (hSqrt.mul (continuousOn_const.mul
    ((continuousOn_const.mul (hPowCont (-(1 / 2 + κ)))).add
      (continuousOn_const.mul (hPowCont (-((1 + κ) / 2)))))))) hG.2.1
  have hCS : (∫ s, a s * d s ∂μ) ≤ k₁ * X * D := by
    have ht := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (hAE fun s hs => ha s hs.1) (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
      (by simpa using ha₂) (by simpa using hd)
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.sq_sqrt (hd₀ _), μ,
      ← intervalIntegral.integral_of_le hT.le] at ht ⊢
    exact ht.trans (mul_le_mul hA2.2 hDiss (Real.sqrt_nonneg _)
      ((Real.sqrt_nonneg _).trans hA2.2))
  have hProd : Integrable (fun s => a s * d s) μ :=
    (ha₂.fun_mul hd : MemLp _ 1 μ).integrable le_rfl
  have hL1 : Integrable E μ := ((hProd.add hG.1.1.1).const_mul c').mono'
    (hMeas hEc) (hAE fun s hs => by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact hSpatial s hs)
  have hL1Bound : (∫ s in 0..T, E s) ≤ Q := by
    rw [intervalIntegral.integral_of_le hT.le]
    calc
      _ ≤ ∫ s, c' * (a s * d s + g s) ∂μ :=
        integral_mono_ae hL1 ((hProd.add hG.1.1.1).const_mul c') (hAE hSpatial)
      _ ≤ c' * (k₁ * X * D + k₂ * Y) := by
        rw [integral_const_mul, integral_add hProd hG.1.1.1]
        exact mul_le_mul_of_nonneg_left (add_le_add hCS (by
          simpa only [intervalIntegral.integral_of_le hT.le] using hG.1.2)) hc'.le
      _ ≤ Q := by
        change _ ≤ c' * k * (D * X + Y)
        have hX : 0 ≤ X := by dsimp [X]; positivity
        have hY : 0 ≤ Y := by dsimp [Y]; positivity
        rw [mul_assoc c' k]
        apply mul_le_mul_of_nonneg_left _ hc'.le
        dsimp only [k]
        nlinarith only [mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 + k₂) hX) hD,
          mul_nonneg (by linarith : 0 ≤ 1 + k₁) hY]
  have hSup (s : ℝ) (hs : s ∈ Ioc 0 T) : Real.sqrt s * a s ≤ X := by
    have hEq : Real.sqrt s * a s = R * s ^ ((1 - κ) / 2) + W * Real.sqrt s := by
      simp only [a, mul_add, Real.sqrt_eq_rpow, hShift s hs.1,
        show 1 / 2 + -(κ / 2) = (1 - κ) / 2 by ring, mul_comm (s ^ (1 / 2 : ℝ)) W]
    rw [hEq]
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1.le hs.2 (by linarith)) hR)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2) hW)
  let F (s : ℝ) := Real.sqrt s * E s
  let U (s : ℝ) := X * d s
  have hFc : AEStronglyMeasurable F μ := hMeas (hSqrt.mul hEc)
  have hU : MemLp U 2 μ := hd.const_mul X
  have hDom : ∀ᵐ s ∂μ, ‖F s‖ ≤ c' * (U + G) s := hAE fun s hs => by
    rw [show ‖F s‖ = Real.sqrt s * E s from Real.norm_of_nonneg (by dsimp [F, E]; positivity)]
    refine (mul_le_mul_of_nonneg_left (hSpatial s hs) (Real.sqrt_nonneg s)).trans ?_
    change Real.sqrt s * (c' * (a s * d s + g s)) ≤ c' * (X * d s + Real.sqrt s * g s)
    calc
      _ = c' * ((Real.sqrt s * a s) * d s + Real.sqrt s * g s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (hSup s hs)
          (show 0 ≤ d s from Real.sqrt_nonneg _)) le_rfl) hc'.le
  have hF₂ : MemLp F 2 μ := ((hU.add hG₂).const_mul c').mono' hFc hDom
  have hSq : ∀ s ∈ uIoc 0 T, F s ^ 2 = s * E s ^ 2 := by
    rw [uIoc_of_le hT.le]
    intro s hs
    dsimp only [F]
    rw [mul_pow, Real.sq_sqrt hs.1.le]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hL1,
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
      ((memLp_two_iff_integrable_sq hFc).mp hF₂)).congr hSq,
    hL1Bound, ?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict (ae_restrict_iff' measurableSet_uIoc |>.mpr
    (Eventually.of_forall hSq)), ← hTimeNorm hFc]
  have hX : 0 ≤ X := by dsimp [X]; positivity
  calc
    _ ≤ lpNorm (fun s => c' * (U + G) s) 2 μ := hLpMono hFc ((hU.add hG₂).const_mul c') hDom
    _ ≤ c' * (lpNorm U 2 μ + lpNorm G 2 μ) := by
      rw [hLpScale _ hc'.le]
      exact mul_le_mul_of_nonneg_left (lpNorm_add_le hU (by norm_num)) hc'.le
    _ ≤ c' * (X * D + k₂ * Y) := by
      rw [show lpNorm U 2 μ = X * lpNorm d 2 μ from hLpScale d hX,
        hTimeNorm hd.aestronglyMeasurable, hTimeNorm hG₂.aestronglyMeasurable]
      simp only [d, Real.sq_sqrt (hd₀ _)]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hDiss hX) hG.2.2) hc'.le
    _ ≤ Q := by
      change _ ≤ c' * k * (D * X + Y)
      have hY : 0 ≤ Y := by dsimp [Y]; positivity
      rw [mul_assoc c' k]
      apply mul_le_mul_of_nonneg_left _ hc'.le
      dsimp only [k]
      nlinarith only [mul_nonneg (mul_nonneg (by linarith : 0 ≤ k₁ + k₂) hX) hD,
        mul_nonneg (by linarith : 0 ≤ 1 + k₁) hY]

end YangMillsGlobal

namespace YangMillsGlobal

open Filter MeasureTheory Proofs Set
open scoped ContDiff ENNReal Interval

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem exists_terminalForcingNorm_le_monomial_sum_of_orders {ι : Type*}
    (m : Finset ι) (β : ι → ℝ) (hβ : ∀ i ∈ m, β i < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ},
      0 ≤ a → a < b →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {G : ℝ → Torus2 → E},
      ∀ (A : ι → ℝ), (∀ i ∈ m, 0 ≤ A i) → ∀ k : ℕ, k ≤ 2 →
      (∀ j : ℕ, (j = 0 ∨ j < k) → ∀ w ∈ covariantDerivativeWords j, ∀ t ∈ Ioo a b, ∀ x,
        ‖covariantDerivativeWord act (B t) (G t) w x‖ ≤
          ∑ i ∈ m, A i * t ^ (-(β i + (j : ℝ) / 2))) →
        terminalForcingNorm act B G a b k ≤
          ENNReal.ofReal (K * ∑ i ∈ m, A i * b ^ (1 - β i)) := by
  obtain ⟨K, hK, hMajorant⟩ := exists_deterministicForceN2_le_monomial_sum m β hβ
  refine ⟨7 * K, mul_pos (by norm_num) hK, ?_⟩
  intro act a b ha hab B G A hA k hk hG
  let F (j : Fin 2) (t : ℝ) := ∑ i ∈ m, A i * t ^ (-(β i + ((j : ℕ) : ℝ) / 2))
  let W (j : Fin 2) (t : ℝ) := t ^ ((((j : ℕ) : ℝ) + 1) / 2) * F j t
  let R := K * ∑ i ∈ m, A i * b ^ (1 - β i)
  have hb := ha.trans_lt hab
  have hF (j : Fin 2) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ F j t :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hA i hi) (Real.rpow_nonneg ht _)
  have hW (j : Fin 2) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ W j t :=
    mul_nonneg (Real.rpow_nonneg ht _) (hF j ht)
  have hFc (j : Fin 2) : ContinuousOn (F j) (Ioc 0 b) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ ht => Or.inl ht.1.ne')
  obtain ⟨hL1, hWeighted, _⟩ := hMajorant hb A F hA hFc fun j _ ht => ⟨hF j ht.1.le, le_rfl⟩
  have hIntegral {d : ℝ} (hd : a < d) {f : ℝ → ℝ≥0∞} {p : ℝ → ℝ}
      (hp : IntervalIntegrable p volume 0 d) (hp₀ : ∀ t ∈ Ioo 0 d, 0 ≤ p t)
      (hfp : ∀ t ∈ Ioo a d, f t ≤ ENNReal.ofReal (p t)) :
      (∫⁻ t in Ioo a d, f t) ≤ ENNReal.ofReal (∫ t in 0..d, p t) := by
    have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le (ha.trans hd.le)).mp hp
    rw [intervalIntegral.integral_of_le (ha.trans hd.le), ← restrict_Ioo_eq_restrict_Ioc,
      ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem measurableSet_Ioo hp₀)]
    exact (setLIntegral_mono' measurableSet_Ioo hfp).trans
      (lintegral_mono_set (Ioo_subset_Ioo_left ha))
  let g (w : List (Fin 2)) (t : ℝ) :=
    ⨆ x : Torus2, ENNReal.ofReal ‖covariantDerivativeWord act (B t) (G t) w x‖
  let f (j : ℕ) (w : List (Fin 2)) (t : ℝ) :=
    ENNReal.ofReal ((t - a) ^ (((j : ℝ) + 1) / 2)) * g w t
  have hg (j : Fin 2) (hj : (j : ℕ) = 0 ∨ (j : ℕ) < k)
      {w : List (Fin 2)} (hw : w ∈ covariantDerivativeWords j)
      {t : ℝ} (ht : t ∈ Ioo a b) : g w t ≤ ENNReal.ofReal (F j t) :=
    iSup_le fun x => ENNReal.ofReal_le_ofReal (hG j hj w hw t ht x)
  have hf (j : Fin 2) (hj : (j : ℕ) < k) {w : List (Fin 2)}
      (hw : w ∈ covariantDerivativeWords j)
      {t : ℝ} (ht : t ∈ Ioo a b) : f j w t ≤ ENNReal.ofReal (W j t) := by
    have hlag := Real.rpow_le_rpow (sub_nonneg.mpr ht.1.le) (sub_le_self t ha)
      (show 0 ≤ (((j : ℕ) : ℝ) + 1) / 2 by positivity)
    dsimp only [W]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (ha.trans ht.1.le) _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hlag) (hg j (Or.inr hj) hw ht)
  have hFirst : (∫⁻ t in Ioo a b, g [] t) ≤ ENNReal.ofReal R :=
    (hIntegral hab hL1.1 (fun _ ht => hF 0 ht.1.le) fun _ ht =>
      hg 0 (Or.inl rfl) (by simp [covariantDerivativeWords]) ht).trans
      (ENNReal.ofReal_le_ofReal hL1.2)
  have hSquare (j : Fin 2) (hj : (j : ℕ) < k) {w} (hw : w ∈ covariantDerivativeWords j) :
      (∫⁻ t in Ioo a b, (f j w t) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal R := by
    have hInt := hIntegral hab (f := fun t => (f j w t) ^ (2 : ℝ)) (p := fun t => W j t ^ 2)
      (hWeighted j).1 (fun _ _ => sq_nonneg _) fun t ht => by
        rw [← Real.rpow_two,
          ← ENNReal.ofReal_rpow_of_nonneg (hW j (ha.trans ht.1.le)) (by norm_num)]
        exact ENNReal.rpow_le_rpow (hf j hj hw ht) (by norm_num)
    have hInt₀ : 0 ≤ ∫ t in 0..b, W j t ^ 2 :=
      intervalIntegral.integral_nonneg hb.le fun _ _ => sq_nonneg _
    calc
      _ ≤ ENNReal.ofReal (Real.sqrt (∫ t in 0..b, W j t ^ 2)) := by
        rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hInt₀ (by norm_num)]
        exact ENNReal.rpow_le_rpow hInt (by norm_num)
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hWeighted j).2.1
  have hPrefix (j : Fin 2) (hj : (j : ℕ) < k) {w} (hw : w ∈ covariantDerivativeWords j) :
      (⨆ d : Ioc a b, ∫⁻ t in Ioo a (d : ℝ),
        ENNReal.ofReal (((d : ℝ) - t) ^ (-(1 / 2 : ℝ))) * f j w t) ≤ ENNReal.ofReal R := by
    refine iSup_le fun d => ?_
    obtain ⟨hi, hle⟩ := (hWeighted j).2.2 d ⟨ha.trans d.2.1.le, d.2.2⟩
    refine (hIntegral d.2.1 (p := fun t => ((d : ℝ) - t) ^ (-(1 / 2 : ℝ)) * W j t) hi (fun t ht =>
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) (hW j ht.1.le)) ?_).trans
      (ENNReal.ofReal_le_ofReal hle)
    intro t ht
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)]
    exact mul_le_mul_of_nonneg_left (hf j hj hw ⟨ht.1, ht.2.trans_le d.2.2⟩) zero_le
  let term (j : ℕ) (w : List (Fin 2)) :=
    (∫⁻ t in Ioo a b, (f j w t) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
      (⨆ d : Ioc a b, ∫⁻ t in Ioo a (d : ℝ),
        ENNReal.ofReal (((d : ℝ) - t) ^ (-(1 / 2 : ℝ))) * f j w t)
  change (∫⁻ t in Ioo a b, g [] t) + ∑ j ∈ Finset.range k,
    ((covariantDerivativeWords j).map (term j)).sum ≤ _
  have hSum := Finset.sum_le_sum (s := Finset.range k) fun j hj =>
    List.sum_le_sum (f := term j) (g := fun _ => ENNReal.ofReal R + ENNReal.ofReal R) fun w hw =>
      have hjk := Finset.mem_range.mp hj
      let j₂ : Fin 2 := ⟨j, hjk.trans_le hk⟩
      add_le_add (hSquare j₂ hjk hw) (hPrefix j₂ hjk hw)
  refine (add_le_add hFirst hSum).trans ((add_le_add_right
    (Finset.sum_le_sum_of_subset (Finset.range_mono hk)) _).trans ?_)
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, covariantDerivativeWords,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rw [mul_assoc, show 7 * R = (7 : ℕ) • R by norm_num [nsmul_eq_mul], ENNReal.ofReal_nsmul]
  apply le_of_eq
  norm_num [nsmul_eq_mul]; ring

-- The reviewed statement retains both finite-dimensional instances.
set_option linter.unusedSectionVars false in
/-- Internal, TeX L6864–6874, L6906–6915 and L7060–7099. Use the monomial
integration bounds, with the lag weight dominated by the unshifted weight. -/
theorem exists_terminalForcingNorm_le_monomial_sum {ι : Type*}
    (m : Finset ι) (β : ι → ℝ) (hβ : ∀ i ∈ m, β i < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ},
      0 ≤ a → a < b →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {G : ℝ → Torus2 → E},
      ∀ (A : ι → ℝ), (∀ i ∈ m, 0 ≤ A i) →
      (∀ j : ℕ, j ≤ 1 → ∀ w ∈ covariantDerivativeWords j, ∀ t ∈ Ioo a b, ∀ x,
        ‖covariantDerivativeWord act (B t) (G t) w x‖ ≤
          ∑ i ∈ m, A i * t ^ (-(β i + (j : ℝ) / 2))) →
      ∀ k : ℕ, k ≤ 2 →
        terminalForcingNorm act B G a b k ≤
          ENNReal.ofReal (K * ∑ i ∈ m, A i * b ^ (1 - β i)) := by
  obtain ⟨K, hK, hBound⟩ :=
    exists_terminalForcingNorm_le_monomial_sum_of_orders (𝔤 := 𝔤) (E := E) m β hβ
  refine ⟨K, hK, ?_⟩
  intro act a b ha hab B G A hA hG k hk
  exact hBound act ha hab A hA k hk fun j hj => hG j (by omega)

/-- Internal, TeX L7064–7099. Bound the transport and cubic difference term by term,
then use the same monomial integration for the three order-one forcing terms. -/
theorem exists_higgsRemainderTerminalForcing_le (S : YMHSetting n 𝔤 V) {κ r : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hr : 1 ≤ r) (hκr : 1 / r ≤ κ / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T M P R W : ℝ}, 0 < T →
      0 ≤ M → 0 ≤ P → 0 ≤ R → 0 ≤ W →
      ∀ {B C : ℝ → Torus2 → OneFormVal 𝔤} {h L w : ℝ → Torus2 → V},
      let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
      (∀ t ∈ Ioo 0 T, ∀ x : Torus2, ∀ i : Fin 2,
        ‖C t x‖ ≤ M ∧ ‖h t x‖ ≤ P * t ^ (-(1 / r)) ∧
        ‖L t x‖ ≤ R * t ^ (-(κ / 2)) ∧
        ‖covD act (B t) i (L t) x‖ ≤ R * t ^ (-((1 + κ) / 2)) ∧
        ‖w t x‖ ≤ W ∧ ‖covD act (B t) i (w t) x‖ ≤ W * t ^ (-(1 / 2 : ℝ))) →
      (∀ t ∈ Ioo 0 T, ∀ f ∈ ({h, L, w} : Set (ℝ → Torus2 → V)),
        ContDiff ℝ 1 (f t ∘ torusProj)) →
      let U := P * T ^ (-(1 / r))
      let Z := R * T ^ (-(κ / 2))
      terminalForcingNorm act B
        (fun t x => deterministicHiggsForce S (B t) (C t) (h t + L t + w t) x -
          deterministicHiggsForce S (B t) (C t) (h t) x) 0 T 1 ≤
        ENNReal.ofReal (K * ((Real.sqrt T * M + T * M ^ 2) * (Z + W) +
          T * ((U ^ 2 * Z + U * Z ^ 2 + Z ^ 3) +
            (U ^ 2 + Z ^ 2) * W + (U + Z) * W ^ 2 + W ^ 3))) := by
  let p := 1 / r
  let q := κ / 2
  let β : Fin 12 → ℝ :=
    ![1 / 2 + q, 1 / 2, q, 0, p + p + q, p + q + q, q + q + q, p + p, q + q, p, q, 0]
  have hβ : ∀ i ∈ Finset.univ, β i < 1 := by
    intro i _
    fin_cases i <;> norm_num [β, p, q, one_div] at hκr ⊢ <;> linarith
  obtain ⟨K, hK, hBound⟩ :=
    exists_terminalForcingNorm_le_monomial_sum_of_orders (𝔤 := 𝔤) (E := V) Finset.univ β hβ
  let c := symhRhoConst S
  have hc : 0 ≤ c := symhRhoConst_nonneg S
  let d := 6 * r + 4 * c + 2 * c ^ 2
  refine ⟨K * d, mul_pos hK (by dsimp only [d]; linarith only [hr, hc, sq_nonneg c]), ?_⟩
  intro T M P R W hT hM hP hR hW B C h L w act hEnv hSmooth U Z
  let F (t : ℝ) (x : Torus2) := deterministicHiggsForce S (B t) (C t) (h t + L t + w t) x -
    deterministicHiggsForce S (B t) (C t) (h t) x
  let u (t : ℝ) := P * t ^ (-p)
  let z (t : ℝ) := R * t ^ (-q)
  let cub (a b v : ℝ) := (a ^ 2 * b + a * b ^ 2 + b ^ 3) +
    (a ^ 2 + b ^ 2) * v + (a + b) * v ^ 2 + v ^ 3
  let Q (t : ℝ) := (t ^ (-(1 / 2 : ℝ)) * M + M ^ 2) * (z t + W) + cub (u t) (z t) W
  let A : Fin 12 → ℝ := fun i => d * (![M * R, M * W, M ^ 2 * R, M ^ 2 * W,
    P ^ 2 * R, P * R ^ 2, R ^ 3, P ^ 2 * W, R ^ 2 * W, P * W ^ 2, R * W ^ 2, W ^ 3] i)
  have hA : ∀ i ∈ Finset.univ, 0 ≤ A i := by
    intro i _
    fin_cases i <;> simp only [A, d, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;> positivity
  have hSum (t : ℝ) (ht : 0 < t) : ∑ i, A i * t ^ (-β i) = d * Q t := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, A, β, Matrix.cons_val_zero,
      Matrix.cons_val_succ, neg_add, neg_zero, Real.rpow_add ht, Real.rpow_zero, Q, cub, u, z]
    ring
  refine (hBound act le_rfl hT (B := B) (G := F) A hA 1 (by decide) ?_).trans_eq ?_
  · intro j hj v hv t ht x
    obtain rfl : j = 0 := by omega
    obtain rfl : v = [] := by simpa [covariantDerivativeWords] using hv
    have ht₀ : 0 < t := ht.1
    change ‖F t x‖ ≤ _
    simp only [Nat.cast_zero, zero_div, add_zero, hSum t ht.1]
    obtain ⟨hC, hH, hL, _, hw, _⟩ := hEnv t ht x (0 : Fin 2)
    have hDiff (f : ℝ → Torus2 → V) (hf : f ∈ ({h, L, w} : Set _)) :
        Differentiable ℝ (f t ∘ torusProj) := (hSmooth t ht f hf).differentiable one_ne_zero
    have dh := hDiff h (by simp)
    have dL := hDiff L (by simp)
    have dw := hDiff w (by simp)
    let Y (i : Fin 2) := S.ρStar (C t x i)
    let D (i : Fin 2) := covD act (B t) i (L t) x + covD act (B t) i (w t) x
    let X := h t x + L t x + w t x
    have hCov (i : Fin 2) : covD act (B t) i (h t + L t + w t) x =
        covD act (B t) i (h t) x + D i := by
      change covD act (B t) i (fun y => (h t + L t) y + w t y) x = _
      rw [covD_add_of_differentiable act _ (u := h t + L t) (dh.add dL) dw,
        show covD act (B t) i (h t + L t) x = _ from
          covD_add_of_differentiable act _ dh dL i x]
      exact add_assoc _ _ _
    have hEq : F t x = (∑ i : Fin 2, (2 : ℝ) • Y i (D i)) +
        (∑ i : Fin 2, Y i (Y i (L t x + w t x))) - (‖X‖ ^ 2 • X - ‖h t x‖ ^ 2 • h t x) := by
      simp only [F, deterministicHiggsForce, Fin.sum_univ_two]
      rw [hCov 0, hCov 1]
      simp only [Pi.add_apply, Y, X, map_add, smul_add]
      abel
    have hAct (i : Fin 2) (v : V) : ‖Y i v‖ ≤ c * M * ‖v‖ :=
      (norm_symhRhoStar_le S _ v).trans (by gcongr; exact (PiLp.norm_apply_le _ i).trans hC)
    have hD (i : Fin 2) : ‖D i‖ ≤ t ^ (-(1 / 2 : ℝ)) * (z t + W) := by
      have he : -((1 + κ) / 2) = -(1 / 2 : ℝ) + -q := by dsimp [q]; ring
      obtain ⟨_, _, _, hGradL, _, hGradW⟩ := hEnv t ht x i
      refine (norm_add_le _ _).trans ?_
      rw [he, Real.rpow_add ht₀] at hGradL
      rw [mul_add]
      convert add_le_add hGradL hGradW using 1; dsimp [z]; ring
    have hLin (i : Fin 2) : ‖(2 : ℝ) • Y i (D i)‖ ≤
        2 * (c * M * (t ^ (-(1 / 2 : ℝ)) * (z t + W))) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      exact mul_le_mul_of_nonneg_left ((hAct i _).trans
        (mul_le_mul_of_nonneg_left (hD i) (by positivity))) (by norm_num)
    have hQuad (i : Fin 2) : ‖Y i (Y i (L t x + w t x))‖ ≤ c * M * (c * M * (z t + W)) :=
      (hAct i _).trans (by
        gcongr
        exact (hAct i _).trans (by gcongr; exact (norm_add_le _ _).trans (add_le_add hL hw)))
    have hCube : ‖‖X‖ ^ 2 • X - ‖h t x‖ ^ 2 • h t x‖ ≤ 6 * cub (u t) (z t) W := by
      have hTri := norm_le_norm_add_norm_sub' (‖X‖ ^ 2 • X - ‖h t x‖ ^ 2 • h t x)
        (‖w t x‖ ^ 2 • w t x)
      rw [add_comm, norm_smul, Real.norm_of_nonneg (sq_nonneg ‖w t x‖)] at hTri
      refine (hTri.trans (add_le_add
        (norm_cubic_sub_cubic_sub_cubic_le (h t x) (L t x) (w t x)) le_rfl)).trans ?_
      dsimp only [cub]
      calc
        _ ≤ 6 * ((u t ^ 2 * z t + u t * z t ^ 2 + z t ^ 3) +
            (u t ^ 2 + z t ^ 2) * W + (u t + z t) * W ^ 2) + W ^ 2 * W := by gcongr
        _ ≤ _ := by linarith only [pow_nonneg hW 3]
    rw [hEq]
    refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    have h₁ := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ => hLin i)
    have h₂ := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ => hQuad i)
    simp only [Fin.sum_univ_two] at h₁ h₂ ⊢
    calc
      _ ≤ 4 * c * (M * (t ^ (-(1 / 2 : ℝ)) * (z t + W))) +
          2 * c ^ 2 * (M ^ 2 * (z t + W)) + 6 * cub (u t) (z t) W :=
        by nlinarith only [h₁, h₂, hCube]
      _ ≤ d * (M * (t ^ (-(1 / 2 : ℝ)) * (z t + W))) +
          d * (M ^ 2 * (z t + W)) + d * cub (u t) (z t) W := by
        gcongr <;> dsimp only [d] <;> nlinarith only [hr, hc, sq_nonneg c]
      _ = _ := by dsimp only [Q]; ring
  · have hSqrt : T * T ^ (-(1 / 2 : ℝ)) = Real.sqrt T := by
      nth_rw 1 [← Real.rpow_one T]
      rw [← Real.rpow_add hT, Real.sqrt_eq_rpow]
      norm_num
    simp only [sub_eq_add_neg, Real.rpow_add hT, Real.rpow_one, mul_left_comm (A _),
      ← Finset.mul_sum, hSum T hT]
    congr 1
    dsimp only [Q, cub, u, z, U, Z]
    linear_combination K * d * M * (R * T ^ (-q) + W) * hSqrt

end YangMillsGlobal
