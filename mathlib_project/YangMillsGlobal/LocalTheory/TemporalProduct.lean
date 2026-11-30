/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Local.TimeRegLrENorm
public import YangMillsGlobal.Frozen.Setting.Torus2
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Temporal product estimate

The temporal product bound of `prelim:lem-product-temporal` (`Yang-Mills_Global.tex` L3584–3592),
used in the first inequality of the display at L10254–10262 in the proof of the second
trichotomy estimate (`local:lem-trichotomy`, L10129–10141).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

private theorem temporalHolder_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T γ : ℝ} {r : ℝ≥0∞} (F : ℝ → Torus2 → E) :
    (∀ t ∈ Icc (0 : ℝ) T, eLpNorm (F t) r volume ≤ timeHolderLrENorm T γ r F) ∧
    (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Ioc s T, eLpNorm (F t - F s) r volume ≤
      timeHolderLrENorm T γ r F * ENNReal.ofReal ((t - s) ^ γ)) := by
  unfold timeHolderLrENorm
  constructor
  · intro t ht
    calc
      _ ≤ ⨆ u ∈ Icc (0 : ℝ) T, eLpNorm (F u) r volume :=
        le_iSup₂ (f := fun u _ => eLpNorm (F u) r volume) t ht
      _ ≤ _ := le_self_add
  · intro s hs t ht
    have hd : ENNReal.ofReal ((t - s) ^ γ) ≠ 0 := by
      exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr ht.1) _)).ne'
    apply (ENNReal.div_le_iff_le_mul (Or.inl hd) (Or.inl ENNReal.ofReal_ne_top)).mp
    let R (u v : ℝ) := eLpNorm (F v - F u) r volume / ENNReal.ofReal ((v - u) ^ γ)
    calc
      R s t ≤ ⨆ v ∈ Ioc s T, R s v := le_iSup₂ (f := fun v _ => R s v) t ht
      _ ≤ ⨆ u ∈ Icc (0 : ℝ) T, ⨆ v ∈ Ioc u T, R u v :=
        le_iSup₂ (f := fun u _ => ⨆ v ∈ Ioc u T, R u v) s hs
      _ ≤ _ := le_add_self

private theorem temporal_norm_le_of_eLpNorm_top {E : Type*} [NormedAddCommGroup E]
    {F : Torus2 → E} (hF : Continuous F) {M : ℝ} (hM : 0 ≤ M)
    (h : eLpNorm F ⊤ volume ≤ ENNReal.ofReal M) : ∀ x, ‖F x‖ ≤ M := by
  rw [eLpNorm_exponent_top hF.aestronglyMeasurable] at h
  have hae : ∀ᵐ x ∂volume, ‖F x‖ ≤ M := (enorm_ae_le_eLpNormEssSup F volume).mono fun x hx => by
    rw [← ofReal_norm] at hx
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp (hx.trans h)
  have hd := Measure.dense_of_ae hae
  have hclosed := isClosed_le hF.norm (continuous_const (y := M))
  exact fun x => hclosed.closure_subset_iff.mpr Subset.rfl (hd.closure_eq ▸ mem_univ x)

private theorem temporal_integral_on_slab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T U : ℝ} {F : ℝ → Torus2 → E}
    (hF : ContinuousOn (Function.uncurry F) (Ioc (0 : ℝ) T ×ˢ univ))
    (hU : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ U)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (∀ x, IntervalIntegrable (fun u => F u x) volume s t) ∧
      Continuous (fun x => ∫ u in s..t, F u x) := by
  have hsub : Ioc s t ⊆ Ioc 0 T := Ioc_subset_Ioc hs ht
  have hInt (x : Torus2) : IntegrableOn (fun u => F u x) (Ioc s t) := by
    refine ⟨?_, .restrict_of_bounded (C := U) measure_Ioc_lt_top ?_⟩
    · exact (hF.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun u hu => ⟨hsub hu, mem_univ x⟩)).aestronglyMeasurable measurableSet_Ioc
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun u hu => hU u (hsub hu) x
  refine ⟨fun x => (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr (hInt x), ?_⟩
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ => U) ?_ ?_
    intervalIntegrable_const ?_
  · rw [uIoc_of_le hst]
    exact fun x => (hInt x).aestronglyMeasurable
  · exact fun x => .of_forall fun u hu => hU u (hsub (uIoc_of_le hst ▸ hu)) x
  · refine .of_forall fun u hu => continuousOn_univ.mp ?_
    exact hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨hsub (uIoc_of_le hst ▸ hu), mem_univ x⟩)

private theorem temporal_reg_of_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T a U : ℝ} {r : ℝ≥0∞} {F : ℝ → Torus2 → E}
    (ha : a < 0) (hT : 0 ≤ T)
    (hF : ContinuousOn (Function.uncurry F) (Ioc (0 : ℝ) T ×ˢ univ))
    (hU : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ U) :
    timeRegLrENorm T a r F =
      timeHolderLrENorm T (1 + a) r (fun t x => ∫ u in (0 : ℝ)..t, F u x) := by
  have hMeas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Ioc 0 T)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hF.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)
  have hInt : ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => F s x) (Ioc 0 T) :=
    .of_forall fun x => (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      ((temporal_integral_on_slab hF hU le_rfl hT le_rfl).1 x)
  rw [timeRegLrENorm, ite_eq_left ha, ite_eq_left ⟨hMeas, hInt⟩]

-- The contribution from the smallest intervals tends to zero under repeated bisection.
private theorem temporal_bisection_bound {D : ℝ → ℝ → ℝ≥0∞} {T p q A B : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbase : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Ioc s T, D s t ≤ ENNReal.ofReal (B * (t - s) ^ q))
    (hstep : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Ioc s T,
      D s t ≤ D s ((s + t) / 2) + D ((s + t) / 2) t + ENNReal.ofReal (A * (t - s) ^ p)) :
    ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Ioc s T,
      D s t ≤ ENNReal.ofReal (A / (1 - 2 * (1 / 2 : ℝ) ^ p) * (t - s) ^ p) := by
  let ρ (z : ℝ) := 2 * (1 / 2 : ℝ) ^ z
  have hρ₀ (z : ℝ) : 0 ≤ ρ z := by dsimp [ρ]; positivity
  have hρ₁ {z : ℝ} (hz : 1 < z) : ρ z < 1 := by
    have h := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : 0 < (1 / 2 : ℝ))
      (by norm_num) hz
    rw [Real.rpow_one] at h
    dsimp [ρ]
    linarith
  let K := A / (1 - ρ p)
  have hK : 0 ≤ K := div_nonneg hA (sub_nonneg.mpr (hρ₁ hp).le)
  have hK_eq : K * ρ p + A = K := by
    have h := div_mul_cancel₀ A (sub_pos.mpr (hρ₁ hp)).ne'
    change K * (1 - ρ p) = A at h
    linarith
  let bound (n : ℕ) (d : ℝ) := K * d ^ p + B * d ^ q * (ρ q) ^ n
  have hnonneg (n : ℕ) {d : ℝ} (hd : 0 ≤ d) : 0 ≤ bound n d := by
    dsimp [bound]
    positivity
  have hhalve {d : ℝ} (hd : 0 ≤ d) (z : ℝ) :
      (d / 2) ^ z = d ^ z * (1 / 2 : ℝ) ^ z := by
    rw [show d / 2 = d * (1 / 2) by ring, Real.mul_rpow hd (by norm_num)]
  have hiter (n : ℕ) : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Ioc s T,
      D s t ≤ ENNReal.ofReal (bound n (t - s)) := by
    induction n with
    | zero =>
      intro s hs t ht
      refine (hbase s hs t ht).trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp [bound]
      rw [pow_zero, mul_one]
      exact le_add_of_nonneg_left (mul_nonneg hK (Real.rpow_nonneg (sub_nonneg.mpr ht.1.le) _))
    | succ n ih =>
      intro s hs t ht
      let m := (s + t) / 2
      have hm₁ : s < m := by dsimp [m]; linarith [ht.1]
      have hm₂ : m < t := by dsimp [m]; linarith [ht.1]
      have hd := sub_nonneg.mpr ht.1.le
      have hsum : bound n (m - s) + bound n (t - m) + A * (t - s) ^ p =
          bound (n + 1) (t - s) := by
        rw [show m - s = (t - s) / 2 by dsimp [m]; ring,
          show t - m = (t - s) / 2 by dsimp [m]; ring]
        simp only [bound, hhalve hd, pow_succ, ρ]
        dsimp [ρ] at hK_eq
        linear_combination (t - s) ^ p * hK_eq
      refine (hstep s hs t ht).trans ((add_le_add (add_le_add
        (ih s hs m ⟨hm₁, hm₂.le.trans ht.2⟩)
        (ih m ⟨hs.1.trans hm₁.le, hm₂.le.trans ht.2⟩ t ⟨hm₂, ht.2⟩)) le_rfl).trans_eq ?_)
      rw [← ENNReal.ofReal_add (hnonneg n (sub_nonneg.mpr hm₁.le))
        (hnonneg n (sub_nonneg.mpr hm₂.le)), ← ENNReal.ofReal_add
        (add_nonneg (hnonneg n (sub_nonneg.mpr hm₁.le)) (hnonneg n (sub_nonneg.mpr hm₂.le)))
        (mul_nonneg hA (Real.rpow_nonneg hd _)), hsum]
  intro s hs t ht
  have hlim : Tendsto (fun n => bound n (t - s)) atTop (𝓝 (K * (t - s) ^ p)) := by
    have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (hρ₀ q) (hρ₁ hq)
    simpa [bound] using (tendsto_const_nhds (x := K * (t - s) ^ p)).add
      (hz.const_mul (B * (t - s) ^ q))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (ENNReal.tendsto_ofReal hlim)
    (fun n => hiter n s hs t ht)

section TemporalProduct

variable {E₁ E₂ E₃ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [CompleteSpace E₃]

omit [CompleteSpace E₁] in
/-- Internal: the temporal product estimate in the frozen time-regularity norm, for a bounded
negative-regularity factor `g` (regularity `a ∈ (-1, 0)`) and a positive-regularity factor `f`
(regularity `b ∈ (0, 1]`) with `a + b > 0`. This is the form used in the second trichotomy
estimate.

Route: dyadic midpoint increments of the primitive of `Q (f t x) (g t x)`. The primitive is
identified pointwise using the bound `U` and continuity. Each increment of a frozen-in-time
product is bounded by `‖Q‖` times a spatial `L^∞` bound on `f` and an `L^r` increment bound on
the primitive of `g`; the dyadic sum converges because `a + b > 0` (sewing/Young argument).
The constant `C` does not depend on `U` or on `T ≤ 1`, and the finiteness premises exclude
`0 * ⊤`. -/
theorem exists_timeRegLrENorm_bilinear_le_of_bounded
    (Q : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {a b : ℝ} {r : ℝ≥0∞}
    (ha₀ : -1 < a) (ha : a < 0) (hb : 0 < b) (hb₁ : b ≤ 1) (hab : 0 < a + b) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} {f : ℝ → Torus2 → E₁} {g : ℝ → Torus2 → E₂},
      0 < T → T ≤ 1 →
      ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) T ×ˢ univ) →
      ContinuousOn (Function.uncurry g) (Ioc (0 : ℝ) T ×ˢ univ) →
      (∃ U : ℝ, ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, ‖g t x‖ ≤ U) →
      timeRegLrENorm T a r g < ⊤ → timeRegLrENorm T b ⊤ f < ⊤ →
      timeRegLrENorm T a r (fun t x => Q (f t x) (g t x)) ≤
        ENNReal.ofReal C * timeRegLrENorm T b ⊤ f * timeRegLrENorm T a r g := by
  classical
  have hb_range : b ∈ Ioc (0 : ℝ) 1 := ⟨hb, hb₁⟩
  let γ := 1 + a
  have hγ : 0 ≤ γ := by dsimp [γ]; linarith
  let p := γ + b
  let k := (1 - 2 * (1 / 2 : ℝ) ^ p)⁻¹
  have hp : 1 < p := by dsimp [p, γ]; linarith
  have hk : 0 < k := by
    have h := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : 0 < (1 / 2 : ℝ))
      (by norm_num) hp
    rw [Real.rpow_one] at h
    exact inv_pos.mpr (by linarith)
  let C := 2 * (‖Q‖ * (1 + k) + 1)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro T f g hT hT₁ hf hg ⟨U, hU⟩ hgfin hffin
  have hU₀ := (norm_nonneg (g T 0)).trans (hU T ⟨hT, le_rfl⟩ 0)
  let M := (timeRegLrENorm T b ⊤ f).toReal
  let N := (timeRegLrENorm T a r g).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hM_eq : ENNReal.ofReal M = timeRegLrENorm T b ⊤ f := ENNReal.ofReal_toReal hffin.ne
  have hN_eq : ENNReal.ofReal N = timeRegLrENorm T a r g := ENNReal.ofReal_toReal hgfin.ne
  have hf_reg : timeRegLrENorm T b ⊤ f = timeHolderLrENorm T b ⊤ f := by
    simp [timeRegLrENorm, hb_range.1.not_gt, hb_range.1.ne']
  have hf_cont {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : Continuous (f t) :=
    continuousOn_univ.mp (hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨ht, mem_univ x⟩))
  have hf_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : ∀ x, ‖f t x‖ ≤ M :=
    temporal_norm_le_of_eLpNorm_top (hf_cont ht) hM
      ((temporalHolder_bounds f).1 t ht |>.trans_eq (hf_reg.symm.trans hM_eq.symm))
  have hf_inc {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Ioc s T) :
      ∀ x, ‖f t x - f s x‖ ≤ M * (t - s) ^ b := by
    have hd : 0 ≤ (t - s) ^ b := Real.rpow_nonneg (sub_nonneg.mpr ht.1.le) _
    refine temporal_norm_le_of_eLpNorm_top
      ((hf_cont ⟨hs.1.trans ht.1.le, ht.2⟩).sub (hf_cont hs)) (mul_nonneg hM hd) ?_
    rw [ENNReal.ofReal_mul hM, hM_eq, hf_reg]
    exact (temporalHolder_bounds f).2 s hs t ht
  let P (t : ℝ) (x : Torus2) := Q (f t x) (g t x)
  have hP : ContinuousOn (Function.uncurry P) (Ioc (0 : ℝ) T ×ˢ univ) :=
    Q.continuous₂.comp_continuousOn ((hf.mono (prod_mono Ioc_subset_Icc_self Subset.rfl)).prodMk hg)
  have hP_bound (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
      ‖P t x‖ ≤ ‖Q‖ * M * U :=
    (Q.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (hf_bound (Ioc_subset_Icc_self ht) x) (norm_nonneg Q)) (hU t ht x)
      (norm_nonneg _) (mul_nonneg (norm_nonneg Q) hM))
  let G (s t : ℝ) (x : Torus2) := ∫ u in s..t, g u x
  let H (s t : ℝ) (x : Torus2) := ∫ u in s..t, P u x
  have hG_slab {s t : ℝ} := temporal_integral_on_slab hg hU (s := s) (t := t)
  have hH_slab {s t : ℝ} := temporal_integral_on_slab hP hP_bound (s := s) (t := t)
  have hg_reg : timeRegLrENorm T a r g = timeHolderLrENorm T γ r (G 0) :=
    temporal_reg_of_bounded ha hT.le hg hU
  have hG_inc {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Ioc s T) :
      eLpNorm (G s t) r volume ≤ ENNReal.ofReal (N * (t - s) ^ γ) := by
    have heq : G s t = G 0 t - G 0 s := by
      funext x
      exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
        ((hG_slab le_rfl hs.1 hs.2).1 x) ((hG_slab hs.1 ht.1.le ht.2).1 x))
    rw [heq, ENNReal.ofReal_mul hN, hN_eq, hg_reg]
    exact (temporalHolder_bounds (G 0)).2 s hs t ht
  have hQ_bound {F : Torus2 → E₁} {J : Torus2 → E₂} {L : ℝ}
      (hF : Continuous F) (hJ : Continuous J) (hL : ∀ x, ‖F x‖ ≤ L) :
      eLpNorm (fun x => Q (F x) (J x)) r volume ≤ ENNReal.ofReal (‖Q‖ * L) *
        eLpNorm J r volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (Q.continuous₂.comp (hF.prodMk hJ)).aestronglyMeasurable (.of_forall fun x => ?_) r
    exact (Q.le_opNorm₂ _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hL x) (norm_nonneg Q))
        (norm_nonneg _))
  let D (s t : ℝ) (x : Torus2) := H s t x - Q (f s x) (G s t x)
  let A := ‖Q‖ * M * N
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let V := ((volume : Measure Torus2) univ ^ r.toReal⁻¹).toReal
  have hV_eq : ENNReal.ofReal V = (volume : Measure Torus2) univ ^ r.toReal⁻¹ :=
    ENNReal.ofReal_toReal (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (measure_ne_top volume univ)).ne
  let B := V * (‖Q‖ * M * U)
  have hB : 0 ≤ B := by dsimp [B, V]; positivity
  have hbase (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (t : ℝ) (ht : t ∈ Ioc s T) :
      eLpNorm (D s t) r volume ≤ ENNReal.ofReal (B * (t - s) ^ (1 + b)) := by
    have hDc : Continuous (D s t) :=
      (hH_slab hs.1 ht.1.le ht.2).2.sub
        (Q.continuous₂.comp ((hf_cont hs).prodMk (hG_slab hs.1 ht.1.le ht.2).2))
    rw [Real.rpow_add (sub_pos.mpr ht.1), Real.rpow_one,
      show B * ((t - s) * (t - s) ^ b) = V * (‖Q‖ * (M * (t - s) ^ b) * U * (t - s))
        by dsimp [B]; ring, ENNReal.ofReal_mul ENNReal.toReal_nonneg, hV_eq]
    refine eLpNorm_le_of_ae_bound hDc.aestronglyMeasurable (.of_forall fun x => ?_)
    have hgI := (hG_slab hs.1 ht.1.le ht.2).1 x
    have hPI := (hH_slab hs.1 ht.1.le ht.2).1 x
    have hD : D s t x = ∫ u in s..t, Q (f u x - f s x) (g u x) := by
      have hFI : IntervalIntegrable (fun u => Q (f s x) (g u x)) volume s t :=
        ⟨(Q (f s x)).integrable_comp hgI.1, (Q (f s x)).integrable_comp hgI.2⟩
      change (∫ u in s..t, P u x) - Q (f s x) (∫ u in s..t, g u x) = _
      rw [← (Q (f s x)).intervalIntegral_comp_comm hgI, ← intervalIntegral.integral_sub hPI hFI]
      simp [P, map_sub, sub_apply]
    rw [hD]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖Q‖ * (M * (t - s) ^ b) * U)
      fun u hu => ?_).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)])
    rw [uIoc_of_le ht.1.le] at hu
    have huT : u ∈ Ioc s T := ⟨hu.1, hu.2.trans ht.2⟩
    have hd : 0 < t - s := sub_pos.mpr ht.1
    refine (Q.le_opNorm₂ _ _).trans (mul_le_mul ?_ (hU u ⟨hs.1.trans_lt hu.1, huT.2⟩ x)
      (norm_nonneg _) (by positivity))
    exact mul_le_mul_of_nonneg_left ((hf_inc hs huT x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sub_nonneg.mpr hu.1.le) (sub_le_sub_right hu.2 s) hb.le) hM))
      (norm_nonneg Q)
  have hstep (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (t : ℝ) (ht : t ∈ Ioc s T) :
      eLpNorm (D s t) r volume ≤ eLpNorm (D s ((s + t) / 2)) r volume +
        eLpNorm (D ((s + t) / 2) t) r volume + ENNReal.ofReal (A * (t - s) ^ p) := by
    let m := (s + t) / 2
    have hm₁ : s < m := by dsimp [m]; linarith [ht.1]
    have hm₂ : m < t := by dsimp [m]; linarith [ht.1]
    have hmt : m ∈ Icc (0 : ℝ) T := ⟨hs.1.trans hm₁.le, hm₂.le.trans ht.2⟩
    let J (x : Torus2) := Q (f m x - f s x) (G m t x)
    have hD : D s t = D s m + D m t + J := by
      funext x
      have hG := intervalIntegral.integral_add_adjacent_intervals
        ((hG_slab hs.1 hm₁.le hmt.2).1 x) ((hG_slab hmt.1 hm₂.le ht.2).1 x)
      have hH := intervalIntegral.integral_add_adjacent_intervals
        ((hH_slab hs.1 hm₁.le hmt.2).1 x) ((hH_slab hmt.1 hm₂.le ht.2).1 x)
      change G s m x + G m t x = G s t x at hG
      change H s m x + H m t x = H s t x at hH
      simp only [D, J, Pi.add_apply, ← hG, ← hH, map_add, map_sub, sub_apply]
      abel
    rw [hD]
    refine (eLpNorm_add_le hr).trans (add_le_add (eLpNorm_add_le hr) ?_)
    refine (hQ_bound ((hf_cont hmt).sub (hf_cont hs)) (hG_slab hmt.1 hm₂.le ht.2).2
      (hf_inc hs ⟨hm₁, hmt.2⟩)).trans ?_
    have hL : 0 ≤ ‖Q‖ * (M * (m - s) ^ b) := by positivity
    refine (mul_le_mul_right (hG_inc hmt ⟨hm₂, ht.2⟩) _).trans ?_
    rw [← ENNReal.ofReal_mul hL]
    apply ENNReal.ofReal_le_ofReal
    have hd : 0 < t - s := sub_pos.mpr ht.1
    dsimp [A, p]
    rw [Real.rpow_add hd]
    have hmb := Real.rpow_le_rpow (sub_nonneg.mpr hm₁.le)
      (sub_le_sub_right hm₂.le s) hb.le
    have htγ := Real.rpow_le_rpow (sub_nonneg.mpr hm₂.le) (sub_le_sub_left hm₁.le t) hγ
    calc
      _ ≤ ‖Q‖ * (M * (t - s) ^ b) * (N * (t - s) ^ γ) := by gcongr
      _ = _ := by ring
  have hSew := temporal_bisection_bound hp (by linarith : 1 < 1 + b) hA hB hbase hstep
  have hH_inc {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Ioc s T) :
      eLpNorm (H s t) r volume ≤ ENNReal.ofReal ((A * (1 + k)) * (t - s) ^ γ) := by
    have hFrozen : eLpNorm (fun x => Q (f s x) (G s t x)) r volume ≤
        ENNReal.ofReal (‖Q‖ * M) * ENNReal.ofReal (N * (t - s) ^ γ) :=
      (hQ_bound (hf_cont hs) (hG_slab hs.1 ht.1.le ht.2).2 (hf_bound hs)).trans
        (mul_le_mul_right (hG_inc hs ht) _)
    have hD : H s t = D s t + fun x => Q (f s x) (G s t x) := by
      ext x
      simp [D]
    rw [hD]
    refine (eLpNorm_add_le hr).trans ((add_le_add (hSew s hs t ht) hFrozen).trans ?_)
    have hd : 0 < t - s := sub_pos.mpr ht.1
    have hd₁ : t - s ≤ 1 := by linarith [hs.1, ht.2]
    have hAk : 0 ≤ A / (1 - 2 * (1 / 2 : ℝ) ^ p) := by
      simpa [div_eq_mul_inv, k] using mul_nonneg hA hk.le
    rw [← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg Q) hM), ← ENNReal.ofReal_add
      (mul_nonneg hAk (Real.rpow_nonneg hd.le _)) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hpow : (t - s) ^ p ≤ (t - s) ^ γ :=
      Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by dsimp [p]; linarith)
    calc
      _ ≤ A / (1 - 2 * (1 / 2 : ℝ) ^ p) * (t - s) ^ γ +
          ‖Q‖ * M * (N * (t - s) ^ γ) := by gcongr
      _ = _ := by simp only [div_eq_mul_inv, k, A]; ring
  have hH_reg : timeRegLrENorm T a r P = timeHolderLrENorm T γ r (H 0) :=
    temporal_reg_of_bounded ha hT.le hP hP_bound
  have hK : 0 ≤ A * (1 + k) := by positivity
  change timeRegLrENorm T a r P ≤ _
  rw [hH_reg, timeHolderLrENorm]
  calc
    _ ≤ ENNReal.ofReal (A * (1 + k)) + ENNReal.ofReal (A * (1 + k)) := by
      apply add_le_add
      · refine iSup₂_le fun t ht => ?_
        rcases ht.1.eq_or_lt with h | h
        · subst t
          simp [H]
        · refine (hH_inc ⟨le_rfl, hT.le⟩ ⟨h, ht.2⟩).trans (ENNReal.ofReal_le_ofReal ?_)
          simpa using mul_le_of_le_one_right hK
            (Real.rpow_le_one h.le (ht.2.trans hT₁) hγ)
      · refine iSup₂_le fun s hs => iSup₂_le fun t ht => ENNReal.div_le_of_le_mul ?_
        have heq : H 0 t - H 0 s = H s t := by
          funext x
          exact (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
            ((hH_slab le_rfl hs.1 hs.2).1 x) ((hH_slab hs.1 ht.1.le ht.2).1 x))).symm
        rw [heq, ← ENNReal.ofReal_mul hK]
        exact hH_inc hs ht
    _ ≤ ENNReal.ofReal C * timeRegLrENorm T b ⊤ f * timeRegLrENorm T a r g := by
      rw [← hM_eq, ← hN_eq, ← ENNReal.ofReal_add hK hK,
        ← ENNReal.ofReal_mul (by dsimp [C]; positivity), ← ENNReal.ofReal_mul
          (show 0 ≤ C * M by dsimp [C]; positivity)]
      apply ENNReal.ofReal_le_ofReal
      dsimp [C, A]
      nlinarith [mul_nonneg hM hN]

end TemporalProduct

end YangMillsGlobal

end
