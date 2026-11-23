module

public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.Frozen.Heat.CovLapCurv
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Frozen.Renorm.Bil
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Setting.TorusProj
public import YangMillsGlobal.Heat.CurvatureKernelBounds
public import YangMillsGlobal.YMFlow.RoughBackground

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.ForcedCurvatureEnergy
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.Bracket

/-! # Pointwise expansion of the Higgs current and the `(S, H)` bootstrap cores

Internal helpers for #103 on the current `𝔅(H ⊗ ∇_{B+S} H)` in
`Yang-Mills_Global.tex` L7119–7122; the zeroth-order `L²` control of `S` (L6967–6978); the
continuity argument of the bootstrap (L6934–6965); and the closing step and cubic expansion of
`le:remhiggsdet_bound` (L7080–7113).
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

end YangMillsGlobal
