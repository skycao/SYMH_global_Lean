module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.ProjIcc

/-! # Temporal regularity estimates

Temporal Hölder estimates and cutoff localization for the time primitive in §3.4.
-/

public section

namespace YangMillsGlobal.Proofs

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Integration by parts of a continuously differentiable real factor against an interval
integrable Banach-valued input, written with the primitive of the input based at the left
endpoint. Fubini exchanges the two integrals over the triangle `a < t ≤ u ≤ b`. -/
theorem intervalIntegral_smul_eq_sub_intervalIntegral_deriv_smul_primitive
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hab : a ≤ b) :
    ∫ t in a..b, χ t • f t =
      χ b • (∫ t in a..b, f t) - ∫ t in a..b, deriv χ t • ∫ s in a..t, f s := by
  have hfi : IntegrableOn f (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf
  have hfIcc : IntegrableOn f (Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf
  have hdχ : Continuous (deriv χ) := hχ.continuous_deriv_one
  have hgi : IntegrableOn (deriv χ) (Ioc a b) :=
    hdχ.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hFTC (t : ℝ) : ∫ u in t..b, deriv χ u = χ b - χ t :=
    intervalIntegral.integral_deriv_eq_sub' χ rfl (fun x _ => hχ.differentiable_one x)
      hdχ.continuousOn
  let H : ℝ × ℝ → E := {p | p.2 ≤ p.1}.indicator (fun p => deriv χ p.1 • f p.2)
  have hH : Integrable (Function.uncurry fun u t => H (u, t))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
    (hgi.smul_prod hfi).indicator (measurableSet_le measurable_snd measurable_fst)
  have hswap := integral_integral_swap hH
  have h1 : ∀ u ∈ Ioc a b, ∫ t in Ioc a b, H (u, t) = deriv χ u • ∫ t in a..u, f t := by
    intro u hu
    have hfun : (fun t => H (u, t)) = (Iic u).indicator (fun t => deriv χ u • f t) := by
      ext t
      simp [H, Set.indicator_apply]
    have hset : Ioc a b ∩ Iic u = Ioc a u := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      constructor
      · rintro ⟨⟨h₁, _⟩, h₂⟩
        exact ⟨h₁, h₂⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨⟨h₁, h₂.trans hu.2⟩, h₂⟩
    rw [hfun, setIntegral_indicator measurableSet_Iic, hset, integral_smul,
      intervalIntegral.integral_of_le hu.1.le]
  have h2 : ∀ t ∈ Ioc a b, ∫ u in Ioc a b, H (u, t) = (χ b - χ t) • f t := by
    intro t ht
    have hfun : (fun u => H (u, t)) = (Ici t).indicator (fun u => deriv χ u • f t) := by
      ext u
      simp [H, Set.indicator_apply]
    have hset : Ioc a b ∩ Ici t = Icc t b := by
      ext u
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      constructor
      · rintro ⟨⟨_, h⟩, h'⟩
        exact ⟨h', h⟩
      · rintro ⟨h', h⟩
        exact ⟨⟨ht.1.trans_le h', h⟩, h'⟩
    rw [hfun, setIntegral_indicator measurableSet_Ici, hset, integral_smul_const,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.2, hFTC]
  have hL : ∫ u in Ioc a b, ∫ t in Ioc a b, H (u, t) =
      ∫ u in Ioc a b, deriv χ u • ∫ t in a..u, f t :=
    setIntegral_congr_fun measurableSet_Ioc fun u hu => h1 u hu
  have hR : ∫ t in Ioc a b, ∫ u in Ioc a b, H (u, t) =
      ∫ t in Ioc a b, (χ b - χ t) • f t :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht => h2 t ht
  have hkey : ∫ t in Ioc a b, (χ b - χ t) • f t =
      ∫ u in Ioc a b, deriv χ u • ∫ t in a..u, f t :=
    hR.symm.trans (hswap.symm.trans hL)
  have hconst : IntegrableOn (fun t => χ b • f t) (Ioc a b) :=
    (hfIcc.continuousOn_smul continuousOn_const isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hdiff : IntegrableOn (fun t => (χ b - χ t) • f t) (Ioc a b) :=
    (hfIcc.continuousOn_smul (continuousOn_const.sub hχ.continuous.continuousOn)
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hsplit : ∫ t in Ioc a b, χ t • f t =
      ∫ t in Ioc a b, (χ b • f t - (χ b - χ t) • f t) := by
    congr 1
    funext t
    rw [sub_smul, sub_sub_cancel]
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab, hsplit, integral_sub hconst hdiff, integral_smul, hkey]

omit [CompleteSpace E] in
private theorem timePrimitive_sub_eq_intervalIntegral_of_intervalIntegrable {T : ℝ}
    {f : ℝ → E} (hf : IntervalIntegrable f volume 0 T) {s t : ℝ}
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    (∫ r in 0..t, f r) - (∫ r in 0..s, f r) = ∫ r in s..t, f r := by
  have hsub {x : ℝ} (hx : x ∈ Icc 0 T) : IntervalIntegrable f volume 0 x := by
    apply hf.mono_set
    rw [uIcc_of_le hx.1, uIcc_of_le (hx.1.trans hx.2)]
    exact Icc_subset_Icc le_rfl hx.2
  exact intervalIntegral.integral_interval_sub_left (hsub ht) (hsub hs)

omit [CompleteSpace E] in
/-- The primitive based at zero of an input integrable on the slab is continuous there. -/
private theorem continuousOn_timePrimitive {T : ℝ} {f : ℝ → E}
    (hf : IntervalIntegrable f volume 0 T) (hT : 0 ≤ T) :
    ContinuousOn (fun x => ∫ r in 0..x, f r) (Icc 0 T) := by
  have hi : IntegrableOn f (uIcc 0 T) volume := by
    rw [uIcc_of_le hT]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hf
  have h := intervalIntegral.continuousOn_primitive_interval hi
  rwa [uIcc_of_le hT] at h

private theorem hasDerivAt_comp_const_mul {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (scale x : ℝ) :
    HasDerivAt (fun y => χ (scale * y)) (scale * deriv χ (scale * x)) x := by
  have hx := (hχ.differentiable_one.differentiableAt (x := scale * x)).hasDerivAt
  simpa [Function.comp_def, mul_comm] using hx.comp x ((hasDerivAt_id x).const_mul scale)

/-- Cutoff of a time-regularity input given by an explicit primitive `F`: the rescaled
profile times `F`, minus the primitive based at zero of the rescaled profile derivative
times `F`. When `F` is the primitive based at zero of an interval integrable input, its
increments are the integrals of the cut-off input. -/
@[expose] noncomputable def timeCutoffPrimitive (χ : ℝ → ℝ) (scale : ℝ) (F : ℝ → E)
    (t : ℝ) : E :=
  χ (scale * t) • F t - ∫ r in 0..t, (scale * deriv χ (scale * r)) • F r

/-- Increments of the cutoff primitive, from the fundamental theorem of calculus for the
rescaled profile. -/
theorem timeCutoffPrimitive_sub {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) {scale T : ℝ}
    {F : ℝ → E} (hF : ContinuousOn F (Icc 0 T)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) :
    timeCutoffPrimitive χ scale F t - timeCutoffPrimitive χ scale F s =
      χ (scale * t) • (F t - F s) -
        ∫ r in s..t, (scale * deriv χ (scale * r)) • (F r - F s) := by
  have hdχ : Continuous fun r => scale * deriv χ (scale * r) :=
    continuous_const.mul (hχ.continuous_deriv_one.comp (continuous_const.mul continuous_id))
  have hint {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
      IntervalIntegrable (fun r => (scale * deriv χ (scale * r)) • F r) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hdχ.continuousOn.smul (hF.mono (Icc_subset_Icc ha hb))
  have hFTC : ∫ r in s..t, scale * deriv χ (scale * r) = χ (scale * t) - χ (scale * s) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_comp_const_mul hχ scale x) (hdχ.intervalIntegrable s t)
  have hconst : IntervalIntegrable (fun r => (scale * deriv χ (scale * r)) • F s) volume s t :=
    (hdχ.smul continuous_const).intervalIntegrable s t
  have hsplit : ∫ r in s..t, (scale * deriv χ (scale * r)) • (F r - F s) =
      (∫ r in s..t, (scale * deriv χ (scale * r)) • F r) -
        (χ (scale * t) - χ (scale * s)) • F s := by
    simp only [smul_sub]
    rw [intervalIntegral.integral_sub (hint hs hst ht) hconst,
      intervalIntegral.integral_smul_const, hFTC]
  rw [hsplit, ← intervalIntegral.integral_interval_sub_left
    (hint le_rfl (hs.trans hst) ht) (hint le_rfl hs (hst.trans ht))]
  unfold timeCutoffPrimitive
  simp only [smul_sub, sub_smul]
  abel

omit [CompleteSpace E] in
/-- The cutoff estimate for one increment over a window of rescaled length at most `R`. -/
private theorem norm_timeCutoffIncrement_le_of_bound {P : ℝ → E} {χ : ℝ → ℝ}
    {R K scale a b q A : ℝ} (hK : 0 ≤ K) (hscale : 0 < scale) (hA : 0 ≤ A)
    (hq : 0 ≤ q) (hab : a ≤ b) (hlen : scale * (b - a) ≤ R)
    (hχ₀ : ∀ x, ‖χ x‖ ≤ K) (hχ₁ : ∀ x, ‖deriv χ x‖ ≤ K)
    (hP : ∀ x ∈ Icc a b, ‖P x - P a‖ ≤ A * (x - a) ^ q) :
    ‖χ (scale * b) • (P b - P a) -
        ∫ x in a..b, (scale * deriv χ (scale * x)) • (P x - P a)‖ ≤
      (K + R * K) * A * (b - a) ^ q := by
  have hdiff : 0 ≤ b - a := sub_nonneg.mpr hab
  have hsize : 0 ≤ A * (b - a) ^ q := mul_nonneg hA (Real.rpow_nonneg hdiff _)
  have hterm : ‖χ (scale * b) • (P b - P a)‖ ≤ K * (A * (b - a) ^ q) := by
    rw [norm_smul]
    exact mul_le_mul (hχ₀ _) (hP b ⟨hab, le_rfl⟩) (norm_nonneg _) hK
  have hint : ‖∫ x in a..b, (scale * deriv χ (scale * x)) • (P x - P a)‖ ≤
      R * K * (A * (b - a) ^ q) := by
    calc
      _ ≤ (scale * K * (A * (b - a) ^ q)) * |b - a| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro x hx
        rw [uIoc_of_le hab] at hx
        rw [norm_smul, show ‖scale * deriv χ (scale * x)‖ = scale * ‖deriv χ (scale * x)‖ by
          simp [norm_mul, Real.norm_eq_abs, abs_of_nonneg hscale.le]]
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hχ₁ _) hscale.le) ?_
          (norm_nonneg _) (mul_nonneg hscale.le hK)
        exact (hP x ⟨hx.1.le, hx.2⟩).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (sub_nonneg.mpr hx.1.le) (sub_le_sub_right hx.2 a) hq) hA)
      _ = (scale * (b - a)) * (K * (A * (b - a) ^ q)) := by rw [abs_of_nonneg hdiff]; ring
      _ ≤ R * (K * (A * (b - a) ^ q)) :=
        mul_le_mul_of_nonneg_right hlen (mul_nonneg hK hsize)
      _ = _ := by ring
  calc
    _ ≤ ‖χ (scale * b) • (P b - P a)‖ +
        ‖∫ x in a..b, (scale * deriv χ (scale * x)) • (P x - P a)‖ := norm_sub_le _ _
    _ ≤ K * (A * (b - a) ^ q) + R * K * (A * (b - a) ^ q) := add_le_add hterm hint
    _ = _ := by ring

/-- Time localization of the cutoff primitive of a primitive `F` that is continuous on the
slab and has Hölder increments of order `q`. The bound is uniform in the time horizon and the
dilation, and permits equal exponents. -/
theorem exists_norm_timeCutoffPrimitive_sub_le
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {scale T A : ℝ} {F : ℝ → E}, 0 < scale → 0 ≤ A →
      ContinuousOn F (Icc 0 T) →
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖F t - F s‖ ≤ A * (t - s) ^ q) →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        ‖timeCutoffPrimitive χ scale F t - timeCutoffPrimitive χ scale F s‖ ≤
          C * scale ^ (p - q) * A * (t - s) ^ p := by
  obtain ⟨R₀, hR₀⟩ := hχc.bddAbove
  obtain ⟨K₀, hK₀⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  obtain ⟨K₁, hK₁⟩ := hχ.continuous_deriv_one.bounded_above_of_compact_support hχc.deriv
  let R := max 1 R₀
  let K := max K₀ K₁
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hK : 0 ≤ K := (norm_nonneg (χ 0)).trans ((hK₀ 0).trans (le_max_left ..))
  have hχ₀ (x : ℝ) : ‖χ x‖ ≤ K := (hK₀ x).trans (le_max_left ..)
  have hχ₁ (x : ℝ) : ‖deriv χ x‖ ≤ K := (hK₁ x).trans (le_max_right ..)
  have hvanish {x : ℝ} (hx : R < x) : χ x = 0 := by
    by_contra hn
    exact (not_lt_of_ge ((hR₀ (subset_closure (Function.mem_support.mpr hn))).trans
      (le_max_right ..))) hx
  have hvanish' {x : ℝ} (hx : R < x) : deriv χ x = 0 := by
    by_contra hn
    exact (not_lt_of_ge ((hR₀ (support_deriv_subset (Function.mem_support.mpr hn))).trans
      (le_max_right ..))) hx
  have hcoeff : 0 ≤ K + R * K := add_nonneg hK (mul_nonneg hR.le hK)
  refine ⟨(K + R * K) * R ^ (q - p), mul_nonneg hcoeff (Real.rpow_nonneg hR.le _), ?_⟩
  intro scale T A F hscale hA hF hFq s t hs hst ht
  have hlt {x : ℝ} (hx : R / scale < x) : R < scale * x := by
    rw [mul_comm]
    exact (div_lt_iff₀ hscale).mp hx
  have hzero {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (hRa : R / scale ≤ a)
      (hRb : R / scale < b) :
      timeCutoffPrimitive χ scale F b - timeCutoffPrimitive χ scale F a = 0 := by
    rw [timeCutoffPrimitive_sub hχ hF ha hab hb, hvanish (hlt hRb), zero_smul, zero_sub,
      neg_eq_zero, intervalIntegral.integral_of_le hab]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [hvanish' (hlt (hRa.trans_lt hx.1)), mul_zero, zero_smul]
  by_cases hclip : s ≤ R / scale
  · let b := min t (R / scale)
    have hsb : s ≤ b := le_min hst hclip
    have hbt : b ≤ t := min_le_left ..
    have hbc : b ≤ R / scale := min_le_right ..
    have hrestrict : timeCutoffPrimitive χ scale F t - timeCutoffPrimitive χ scale F s =
        timeCutoffPrimitive χ scale F b - timeCutoffPrimitive χ scale F s := by
      by_cases htc : t ≤ R / scale
      · simp [b, min_eq_left htc]
      · have hb : b = R / scale := min_eq_right (le_of_not_ge htc)
        rw [← sub_add_sub_cancel (timeCutoffPrimitive χ scale F t)
            (timeCutoffPrimitive χ scale F b) (timeCutoffPrimitive χ scale F s),
          hzero (hs.trans hsb) hbt ht hb.ge (lt_of_not_ge htc), zero_add]
    have hlen : b - s ≤ R / scale := (sub_le_self _ hs).trans hbc
    have hlen' : scale * (b - s) ≤ R := by
      rw [mul_comm]
      exact (le_div_iff₀ hscale).mp hlen
    have hpow : (b - s) ^ q ≤ (t - s) ^ p * (R / scale) ^ (q - p) := by
      conv_lhs => rw [show q = p + (q - p) by ring]
      rw [Real.rpow_add_of_nonneg (sub_nonneg.mpr hsb) hp.le (sub_nonneg.mpr hpq)]
      exact mul_le_mul
        (Real.rpow_le_rpow (sub_nonneg.mpr hsb) (sub_le_sub_right hbt s) hp.le)
        (Real.rpow_le_rpow (sub_nonneg.mpr hsb) hlen (sub_nonneg.mpr hpq))
        (Real.rpow_nonneg (sub_nonneg.mpr hsb) _) (Real.rpow_nonneg (sub_nonneg.mpr hst) _)
    rw [hrestrict, timeCutoffPrimitive_sub hχ hF hs hsb (hbt.trans ht)]
    calc
      _ ≤ (K + R * K) * A * (b - s) ^ q :=
        norm_timeCutoffIncrement_le_of_bound hK hscale hA (hp.le.trans hpq) hsb hlen'
          hχ₀ hχ₁ (fun x hx => hFq s x hs hx.1 (hx.2.trans (hbt.trans ht)))
      _ ≤ (K + R * K) * A * ((t - s) ^ p * (R / scale) ^ (q - p)) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hcoeff hA)
      _ = _ := by
        rw [Real.div_rpow hR.le hscale.le, show p - q = -(q - p) by ring,
          Real.rpow_neg hscale.le]
        rw [div_eq_mul_inv]
        ring
  · rw [hzero hs hst ht (le_of_not_ge hclip) ((lt_of_not_ge hclip).trans_le hst), norm_zero]
    positivity

/-- For the primitive based at zero of an interval integrable input, increments of the
cutoff primitive are the integrals of the cut-off input. -/
theorem intervalIntegral_timeCutoff_smul_eq_timeCutoffPrimitive_sub
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) {scale T : ℝ} {f : ℝ → E}
    (hf : IntervalIntegrable f volume 0 T) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) :
    ∫ r in s..t, χ (scale * r) • f r =
      timeCutoffPrimitive χ scale (fun x => ∫ r in 0..x, f r) t -
        timeCutoffPrimitive χ scale (fun x => ∫ r in 0..x, f r) s := by
  have hT : 0 ≤ T := hs.trans (hst.trans ht)
  have hχs : ContDiff ℝ 1 (fun x : ℝ => χ (scale * x)) :=
    hχ.comp ((contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => scale)).mul contDiff_id)
  have hderiv : deriv (fun x : ℝ => χ (scale * x)) = fun x => scale * deriv χ (scale * x) :=
    funext fun x => (hasDerivAt_comp_const_mul hχ scale x).deriv
  have hsub {x : ℝ} (hx : x ∈ Icc 0 T) :
      (∫ r in 0..x, f r) - (∫ r in 0..s, f r) = ∫ r in s..x, f r :=
    timePrimitive_sub_eq_intervalIntegral_of_intervalIntegrable hf ⟨hs, hst.trans ht⟩ hx
  have hft : IntervalIntegrable f volume s t := by
    apply hf.mono_set
    rw [uIcc_of_le hst, uIcc_of_le hT]
    exact Icc_subset_Icc hs ht
  rw [timeCutoffPrimitive_sub hχ (continuousOn_timePrimitive hf hT) hs hst ht,
    intervalIntegral_smul_eq_sub_intervalIntegral_deriv_smul_primitive hχs hft hst, hderiv,
    ← hsub ⟨hs.trans hst, ht⟩]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hst] at hx
  simp only [← hsub ⟨hs.trans hx.1, hx.2.trans ht⟩]

/-- Time localization of primitive increments for an interval integrable input, from the
cutoff primitive of its primitive based at zero. The bound is uniform in the time horizon and
the dilation, and permits equal exponents or a Lipschitz input primitive. -/
theorem exists_norm_intervalIntegral_timeCutoff_smul_le_of_intervalIntegrable
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {scale T A : ℝ} {f : ℝ → E}, 0 < scale → 0 ≤ A →
      IntervalIntegrable f volume 0 T →
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖∫ r in s..t, f r‖ ≤ A * (t - s) ^ q) →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        ‖∫ r in s..t, χ (scale * r) • f r‖ ≤ C * scale ^ (p - q) * A * (t - s) ^ p := by
  obtain ⟨C, hC, hest⟩ := exists_norm_timeCutoffPrimitive_sub_le (E := E) hχ hχc hp hpq
  refine ⟨C, hC, ?_⟩
  intro scale T A f hscale hA hf hF s t hs hst ht
  have hT : 0 ≤ T := hs.trans (hst.trans ht)
  rw [intervalIntegral_timeCutoff_smul_eq_timeCutoffPrimitive_sub hχ hf hs hst ht]
  refine hest hscale hA (continuousOn_timePrimitive hf hT) (fun a b ha hab hb => ?_)
    s t hs hst ht
  show ‖(∫ r in 0..b, f r) - ∫ r in 0..a, f r‖ ≤ A * (b - a) ^ q
  rw [timePrimitive_sub_eq_intervalIntegral_of_intervalIntegrable hf
    ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩]
  exact hF a b ha hab hb

/-- Time localization of primitive increments for a continuous input. -/
theorem exists_norm_intervalIntegral_timeCutoff_smul_le
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {scale T A : ℝ} {f : ℝ → E}, 0 < scale → 0 ≤ A → Continuous f →
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖∫ r in s..t, f r‖ ≤ A * (t - s) ^ q) →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        ‖∫ r in s..t, χ (scale * r) • f r‖ ≤ C * scale ^ (p - q) * A * (t - s) ^ p := by
  obtain ⟨C, hC, hest⟩ :=
    exists_norm_intervalIntegral_timeCutoff_smul_le_of_intervalIntegrable (E := E) hχ hχc hp hpq
  refine ⟨C, hC, ?_⟩
  intro scale T A f hscale hA hf
  exact hest hscale hA (hf.intervalIntegrable 0 T)

/-! ## Time norms on a closed slab -/

/-- The temporal supremum norm on the closed interval starting at zero. -/
@[expose] noncomputable def timeSupNorm (T : ℝ) (f : ℝ → E) : ℝ :=
  sSup ((fun t => ‖f t‖) '' Icc 0 T)

/-- The ratios of a two-point increment to a power of the interval length. -/
@[expose] noncomputable def timeIncrementRatios (T γ : ℝ) (e : ℝ → ℝ → ℝ) : Set ℝ :=
  {z | ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ T ∧ z = e s t / (t - s) ^ γ}

/-- The time Hölder seminorm of §3.4 on functions with bounded increment ratios.
Use this real-valued supremum with a boundedness proof on the relevant function class. -/
@[expose] noncomputable def timeHolderSeminorm (T γ : ℝ) (f : ℝ → E) : ℝ :=
  sSup (timeIncrementRatios T γ (fun s t => ‖f t - f s‖))

/-- The supremum norm plus the Hölder seminorm of a time-dependent function. -/
@[expose] noncomputable def timeHolderNorm (T γ : ℝ) (f : ℝ → E) : ℝ :=
  timeSupNorm T f + timeHolderSeminorm T γ f

/-- Temporal regularity norm on the slab. Negative exponents use the primitive based at zero
and exponent zero uses the supremum norm. The Hölder branches are used when the relevant
increment ratios are bounded. -/
@[expose] noncomputable def timeRegularityNorm (T α : ℝ) (f : ℝ → E) : ℝ :=
  if α < 0 then timeHolderNorm T (1 + α) (fun t => ∫ r in 0..t, f r)
  else if α = 0 then timeSupNorm T f else timeHolderNorm T α f

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem timeHolderRatios_congr_on {T γ : ℝ} {f g : ℝ → E}
    (hfg : EqOn f g (Icc 0 T)) :
    timeIncrementRatios T γ (fun s t => ‖f t - f s‖) =
      timeIncrementRatios T γ (fun s t => ‖g t - g s‖) := by
  apply Subset.antisymm
  · rintro z ⟨s, t, hs, hst, ht, rfl⟩
    refine ⟨s, t, hs, hst, ht, ?_⟩
    dsimp only
    rw [hfg ⟨hs, hst.le.trans ht⟩, hfg ⟨hs.trans hst.le, ht⟩]
  · rintro z ⟨s, t, hs, hst, ht, rfl⟩
    refine ⟨s, t, hs, hst, ht, ?_⟩
    dsimp only
    rw [hfg ⟨hs, hst.le.trans ht⟩, hfg ⟨hs.trans hst.le, ht⟩]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem timeSupNorm_congr_on {T : ℝ} {f g : ℝ → E} (hfg : EqOn f g (Icc 0 T)) :
    timeSupNorm T f = timeSupNorm T g := by
  unfold timeSupNorm
  rw [Set.image_congr (fun _ hx => congrArg norm (hfg hx))]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem timeHolderNorm_congr_on {T γ : ℝ} {f g : ℝ → E} (hfg : EqOn f g (Icc 0 T)) :
    timeHolderNorm T γ f = timeHolderNorm T γ g := by
  unfold timeHolderNorm timeHolderSeminorm
  rw [timeSupNorm_congr_on hfg, timeHolderRatios_congr_on hfg]

omit [CompleteSpace E] in
/-- The temporal norm depends only on the values inside its closed time slab. -/
theorem timeRegularityNorm_congr_on {T α : ℝ} {f g : ℝ → E} (hfg : EqOn f g (Icc 0 T)) :
    timeRegularityNorm T α f = timeRegularityNorm T α g := by
  by_cases hα : α < 0
  · have hF : EqOn (fun t => ∫ r in 0..t, f r) (fun t => ∫ r in 0..t, g r) (Icc 0 T) := by
      intro t ht
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1]
      intro r hr
      exact hfg ⟨hr.1, hr.2.trans ht.2⟩
    simpa only [timeRegularityNorm, ite_eq_left hα] using timeHolderNorm_congr_on hF (γ := 1 + α)
  · by_cases h0 : α = 0
    · simpa only [timeRegularityNorm, ite_eq_right hα, ite_eq_left h0] using
        timeSupNorm_congr_on hfg
    · simpa only [timeRegularityNorm, ite_eq_right hα, ite_eq_right h0] using
        timeHolderNorm_congr_on hfg (γ := α)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem exists_continuous_eqOn_Icc {T : ℝ} (hT : 0 ≤ T) {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 T)) : ∃ g : ℝ → E, Continuous g ∧ EqOn g f (Icc 0 T) := by
  let g : Icc (0 : ℝ) T → E := fun x => f x
  have hg : Continuous g := continuousOn_iff_continuous_domRestrict.mp hf
  exact ⟨IccExtend hT g, hg.Icc_extend', fun _ ht => IccExtend_of_mem hT g ht⟩

private theorem timeIncrementRatios_nonempty {T γ : ℝ} {e : ℝ → ℝ → ℝ}
    (hT : 0 < T) : (timeIncrementRatios T γ e).Nonempty :=
  ⟨_, 0, T, le_rfl, hT, le_rfl, rfl⟩

private theorem bddAbove_timeIncrementRatios {T γ A : ℝ} {e : ℝ → ℝ → ℝ}
    (hbound : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T → e s t ≤ A * (t - s) ^ γ) :
    BddAbove (timeIncrementRatios T γ e) := by
  refine ⟨A, ?_⟩
  rintro z ⟨s, t, hs, hst, ht, rfl⟩
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (sub_pos.mpr hst) _)).mpr (hbound s t hs hst ht)

private theorem le_sSup_timeIncrementRatios {T γ : ℝ} {e : ℝ → ℝ → ℝ}
    (h : BddAbove (timeIncrementRatios T γ e)) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    e s t ≤ sSup (timeIncrementRatios T γ e) * (t - s) ^ γ := by
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (sub_pos.mpr hst) _)).mp
  exact le_csSup h ⟨s, t, hs, hst, ht, rfl⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem norm_le_timeSupNorm {T : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 T)) {x : ℝ} (hx : x ∈ Icc 0 T) :
    ‖f x‖ ≤ timeSupNorm T f :=
  le_csSup (isCompact_Icc.bddAbove_image hf.norm) (mem_image_of_mem _ hx)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem timeSupNorm_le_of_bound {T A : ℝ} {f : ℝ → E} (hT : 0 ≤ T)
    (hbound : ∀ x ∈ Icc 0 T, ‖f x‖ ≤ A) : timeSupNorm T f ≤ A := by
  apply csSup_le (Set.Nonempty.image _ (nonempty_Icc.mpr hT))
  rintro z ⟨x, hx, rfl⟩
  exact hbound x hx

omit [CompleteSpace E] in
private theorem norm_intervalIntegral_le_timeSupNorm {T : ℝ} {f : ℝ → E}
    (hf : Continuous f) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖∫ r in s..t, f r‖ ≤ timeSupNorm T f * (t - s) := by
  rw [← abs_of_nonneg (sub_nonneg.mpr hst)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le hst] at hx
  exact norm_le_timeSupNorm hf.continuousOn ⟨hs.trans hx.1.le, hx.2.trans ht⟩

omit [CompleteSpace E] in
private theorem timePrimitive_sub_eq_intervalIntegral {f : ℝ → E} (hf : Continuous f)
    (s t : ℝ) :
    (∫ r in 0..t, f r) - (∫ r in 0..s, f r) = ∫ r in s..t, f r :=
  intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)

omit [CompleteSpace E] in
private theorem bddAbove_timeHolderRatios_primitive {T γ : ℝ} (hT : T ≤ 1) (hγ : γ ≤ 1)
    {f : ℝ → E} (hf : Continuous f) :
    BddAbove (timeIncrementRatios T γ (fun s t => ‖(∫ r in 0..t, f r) - (∫ r in 0..s, f r)‖)) := by
  apply bddAbove_timeIncrementRatios (A := timeSupNorm T f)
  intro s t hs hst ht
  have hA : 0 ≤ timeSupNorm T f :=
    (norm_nonneg (f s)).trans (norm_le_timeSupNorm hf.continuousOn ⟨hs, hst.le.trans ht⟩)
  rw [timePrimitive_sub_eq_intervalIntegral hf]
  calc
    _ ≤ timeSupNorm T f * (t - s) := norm_intervalIntegral_le_timeSupNorm hf hs hst.le ht
    _ ≤ _ := by
      conv_lhs => rw [← Real.rpow_one (t - s)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hst) (by linarith) hγ) hA

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- A function vanishing at zero with Hölder increments of order `γ ≥ 0` on a slab of length
at most one has Hölder norm at most twice the increment constant. -/
private theorem timeHolderNorm_le_of_sub_le {T γ A : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1)
    (hγ : 0 ≤ γ) (hA : 0 ≤ A) {H : ℝ → E} (h0 : H 0 = 0)
    (hbound : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖H t - H s‖ ≤ A * (t - s) ^ γ) :
    timeHolderNorm T γ H ≤ 2 * A := by
  have hsup : timeSupNorm T H ≤ A := by
    apply timeSupNorm_le_of_bound hT.le
    intro t ht
    simpa [h0] using (hbound 0 t le_rfl ht.1 ht.2).trans
      (mul_le_of_le_one_right hA (Real.rpow_le_one (sub_nonneg.mpr ht.1)
        (by simpa using ht.2.trans hT₁) hγ))
  have hseminorm : timeHolderSeminorm T γ H ≤ A := by
    apply csSup_le (timeIncrementRatios_nonempty hT)
    rintro z ⟨s, t, hs, hst, ht, rfl⟩
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (sub_pos.mpr hst) _)).mpr
      (hbound s t hs hst.le ht)
  unfold timeHolderNorm
  linarith

omit [CompleteSpace E] in
private theorem timeHolderNorm_primitive_le_of_integral_le
    {T γ A : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1) (hγ : 0 ≤ γ) (hA : 0 ≤ A)
    {f : ℝ → E} (hf : IntervalIntegrable f volume 0 T)
    (hbound : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖∫ r in s..t, f r‖ ≤ A * (t - s) ^ γ) :
    timeHolderNorm T γ (fun t => ∫ r in 0..t, f r) ≤ 2 * A :=
  timeHolderNorm_le_of_sub_le hT hT₁ hγ hA (by simp) fun s t hs hst ht => by
    show ‖(∫ r in 0..t, f r) - ∫ r in 0..s, f r‖ ≤ A * (t - s) ^ γ
    rw [timePrimitive_sub_eq_intervalIntegral_of_intervalIntegrable hf
      ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩]
    exact hbound s t hs hst ht

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem norm_le_timeSupNorm_of_bddAbove {T : ℝ} {f : ℝ → E}
    (hf : BddAbove ((fun t => ‖f t‖) '' Icc 0 T)) {x : ℝ} (hx : x ∈ Icc 0 T) :
    ‖f x‖ ≤ timeSupNorm T f :=
  le_csSup hf (mem_image_of_mem _ hx)

omit [CompleteSpace E] in
/-- Bounded increment ratios of the primitive based at zero bound the primitive itself. -/
private theorem bddAbove_timeSup_primitive_of_bddAbove_ratios {T γ : ℝ} (hT₁ : T ≤ 1)
    (hγ : 0 ≤ γ) {f : ℝ → E}
    (hbdd : BddAbove (timeIncrementRatios T γ
      (fun s t => ‖(∫ r in 0..t, f r) - ∫ r in 0..s, f r‖))) :
    BddAbove ((fun t => ‖∫ r in 0..t, f r‖) '' Icc 0 T) := by
  obtain ⟨S, hS⟩ := hbdd
  refine ⟨max S 0, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.1.eq_or_lt with rfl | htpos
  · change ‖∫ r in (0 : ℝ)..0, f r‖ ≤ max S 0
    rw [intervalIntegral.integral_same, norm_zero]
    exact le_max_right _ _
  · have hmem : ‖(∫ r in 0..t, f r) - ∫ r in 0..0, f r‖ / (t - 0) ^ γ ∈
        timeIncrementRatios T γ (fun s t => ‖(∫ r in 0..t, f r) - ∫ r in 0..s, f r‖) :=
      ⟨0, t, le_rfl, htpos, ht.2, rfl⟩
    have h1 := hS hmem
    rw [intervalIntegral.integral_same, sub_zero, sub_zero] at h1
    have hpow : 0 < t ^ γ := Real.rpow_pos_of_pos htpos _
    have hpow1 : t ^ γ ≤ 1 := Real.rpow_le_one ht.1 (ht.2.trans hT₁) hγ
    have h2 : ‖∫ r in 0..t, f r‖ ≤ S * t ^ γ := (div_le_iff₀ hpow).mp h1
    change ‖∫ r in 0..t, f r‖ ≤ max S 0
    calc ‖∫ r in 0..t, f r‖ ≤ max S 0 * t ^ γ :=
          h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow.le)
      _ ≤ max S 0 := mul_le_of_le_one_right (le_max_right _ _) hpow1

omit [CompleteSpace E] in
/-- Primitive increments are bounded by the regularity norm of an input integrable on the
slab whose source norm is finite. -/
private theorem norm_intervalIntegral_le_timeRegularityNorm_of_intervalIntegrable
    {T β : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1) (hβ : β ≤ 0) (hβ₁ : -1 < β) {f : ℝ → E}
    (hf : IntervalIntegrable f volume 0 T)
    (hsup : β = 0 → BddAbove ((fun t => ‖f t‖) '' Icc 0 T))
    (hratio : β < 0 → BddAbove (timeIncrementRatios T (1 + β)
      (fun s t => ‖(∫ r in 0..t, f r) - ∫ r in 0..s, f r‖))) :
    0 ≤ timeRegularityNorm T β f ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ‖∫ r in s..t, f r‖ ≤ timeRegularityNorm T β f * (t - s) ^ (1 + β) := by
  by_cases h0 : β = 0
  · subst β
    have hb := hsup rfl
    simp only [timeRegularityNorm, lt_irrefl, ite_false, ite_true, add_zero, Real.rpow_one]
    refine ⟨(norm_nonneg (f 0)).trans (norm_le_timeSupNorm_of_bddAbove hb ⟨le_rfl, hT.le⟩),
      fun s t hs hst ht => ?_⟩
    rw [← abs_of_nonneg (sub_nonneg.mpr hst)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hst] at hx
    exact norm_le_timeSupNorm_of_bddAbove hb ⟨hs.trans hx.1.le, hx.2.trans ht⟩
  · have hneg : β < 0 := lt_of_le_of_ne hβ h0
    have hbdd := hratio hneg
    have hFbdd := bddAbove_timeSup_primitive_of_bddAbove_ratios hT₁
      (show 0 ≤ 1 + β by linarith) hbdd
    have hsupF : 0 ≤ timeSupNorm T (fun t => ∫ r in 0..t, f r) :=
      (norm_nonneg _).trans
        (norm_le_timeSupNorm_of_bddAbove (f := fun t => ∫ r in 0..t, f r) hFbdd ⟨le_rfl, hT.le⟩)
    have hsemi : 0 ≤ timeHolderSeminorm T (1 + β) (fun t => ∫ r in 0..t, f r) := by
      have hmem : ‖(∫ r in 0..T, f r) - ∫ r in 0..0, f r‖ / (T - 0) ^ (1 + β) ∈
          timeIncrementRatios T (1 + β)
            (fun s t => ‖(∫ r in 0..t, f r) - ∫ r in 0..s, f r‖) :=
        ⟨0, T, le_rfl, hT, le_rfl, rfl⟩
      exact (div_nonneg (norm_nonneg _) (Real.rpow_nonneg (sub_nonneg.mpr hT.le) _)).trans
        (le_csSup hbdd hmem)
    have hnorm : 0 ≤ timeHolderNorm T (1 + β) (fun t => ∫ r in 0..t, f r) := by
      unfold timeHolderNorm
      exact add_nonneg hsupF hsemi
    rw [timeRegularityNorm, ite_eq_left hneg]
    refine ⟨hnorm, ?_⟩
    intro s t hs hst ht
    rcases hst.eq_or_lt with rfl | hst
    · rw [intervalIntegral.integral_same, norm_zero]
      exact mul_nonneg hnorm (Real.rpow_nonneg (sub_nonneg.mpr le_rfl) _)
    · rw [← timePrimitive_sub_eq_intervalIntegral_of_intervalIntegrable hf
        ⟨hs, hst.le.trans ht⟩ ⟨hs.trans hst.le, ht⟩]
      calc
        _ ≤ timeHolderSeminorm T (1 + β) (fun t => ∫ r in 0..t, f r) * (t - s) ^ (1 + β) :=
          le_sSup_timeIncrementRatios hbdd hs hst ht
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hsupF) (Real.rpow_nonneg (sub_nonneg.mpr hst.le) _)

/-- Time localization in the regularity norms of §3.4 for an input integrable on the closed
slab whose norm of order `β` is finite: for `β = 0` the pointwise norms are bounded on the
slab, and for `β < 0` the increment ratios of the primitive based at zero are bounded.
Taking the dilation to be the square of the dyadic parameter gives the factor in the source. -/
theorem exists_timeRegularityNorm_timeCutoff_smul_le_of_intervalIntegrable
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    {α β : ℝ} (hα : -1 < α) (hαβ : α ≤ β) (hβ : β ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {scale T : ℝ} {f : ℝ → E}, 0 < scale → 0 < T → T ≤ 1 →
      IntervalIntegrable f volume 0 T →
      (β = 0 → BddAbove ((fun t => ‖f t‖) '' Icc 0 T)) →
      (β < 0 → BddAbove (timeIncrementRatios T (1 + β)
        (fun s t => ‖(∫ r in 0..t, f r) - ∫ r in 0..s, f r‖))) →
      timeRegularityNorm T α (fun t => χ (scale * t) • f t) ≤
        C * scale ^ (α - β) * timeRegularityNorm T β f := by
  have hα₀ := hαβ.trans hβ
  by_cases h0 : α = 0
  · have hβ₀ : β = 0 := le_antisymm hβ (h0 ▸ hαβ)
    subst α
    subst β
    obtain ⟨C, hC⟩ := hχ.continuous.bounded_above_of_compact_support hχc
    have hC₀ := (norm_nonneg (χ 0)).trans (hC 0)
    refine ⟨C, hC₀, ?_⟩
    intro scale T f hscale hT hT₁ _ hsup _
    have hb := hsup rfl
    simp only [timeRegularityNorm, lt_irrefl, ite_false, ite_true, sub_self, Real.rpow_zero,
      mul_one]
    apply timeSupNorm_le_of_bound hT.le
    intro t ht
    rw [norm_smul]
    exact mul_le_mul (hC _) (norm_le_timeSupNorm_of_bddAbove hb ht) (norm_nonneg _) hC₀
  · have hαneg := lt_of_le_of_ne hα₀ h0
    obtain ⟨C, hC, hest⟩ :=
      exists_norm_intervalIntegral_timeCutoff_smul_le_of_intervalIntegrable (E := E)
        hχ hχc (p := 1 + α) (q := 1 + β) (by linarith) (by linarith)
    refine ⟨2 * C, mul_nonneg zero_le_two hC, ?_⟩
    intro scale T f hscale hT hT₁ hf hsup hratio
    obtain ⟨hA, hbound⟩ := norm_intervalIntegral_le_timeRegularityNorm_of_intervalIntegrable
      hT hT₁ hβ (by linarith) hf hsup hratio
    have hχscale : Continuous (fun t => χ (scale * t)) :=
      hχ.continuous.comp (continuous_const.mul continuous_id)
    have hg : IntervalIntegrable (fun t => χ (scale * t) • f t) volume 0 T :=
      hf.continuousOn_smul hχscale.continuousOn
    have h := timeHolderNorm_primitive_le_of_integral_le hT hT₁
      (show 0 ≤ 1 + α by linarith)
      (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hscale.le (1 + α - (1 + β)))) hA)
      hg (hest hscale hA hf hbound)
    rw [show 1 + α - (1 + β) = α - β by ring] at h
    rw [timeRegularityNorm, ite_eq_left hαneg]
    simpa only [mul_assoc] using h

/-- Time localization in the regularity norms of §3.4 for functions continuous on the
closed slab. Taking the dilation to be the square of the dyadic parameter gives the
factor in the source. -/
theorem exists_timeRegularityNorm_timeCutoff_smul_le
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    {α β : ℝ} (hα : -1 < α) (hαβ : α ≤ β) (hβ : β ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {scale T : ℝ} {f : ℝ → E}, 0 < scale → 0 < T → T ≤ 1 →
      ContinuousOn f (Icc 0 T) → timeRegularityNorm T α (fun t => χ (scale * t) • f t) ≤
        C * scale ^ (α - β) * timeRegularityNorm T β f := by
  obtain ⟨C, hC, hest⟩ :=
    exists_timeRegularityNorm_timeCutoff_smul_le_of_intervalIntegrable (E := E) hχ hχc hα hαβ hβ
  refine ⟨C, hC, ?_⟩
  intro scale T f hscale hT hT₁ hf
  obtain ⟨g, hg, hgf⟩ := exists_continuous_eqOn_Icc hT.le hf
  have hcut : EqOn (fun t => χ (scale * t) • g t) (fun t => χ (scale * t) • f t) (Icc 0 T) :=
    fun t ht => congrArg (χ (scale * t) • ·) (hgf ht)
  rw [← timeRegularityNorm_congr_on hcut, ← timeRegularityNorm_congr_on hgf]
  exact hest hscale hT hT₁ (hg.intervalIntegrable 0 T)
    (fun _ => isCompact_Icc.bddAbove_image hg.continuousOn.norm)
    (fun hneg => bddAbove_timeHolderRatios_primitive hT₁ (by linarith) hg)

/-- For a negative order, the regularity norm of a cut-off integrable input is the Hölder
norm of the cutoff primitive of its primitive based at zero. -/
theorem timeRegularityNorm_timeCutoff_smul_eq_timeHolderNorm_timeCutoffPrimitive
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) {scale T α : ℝ} (hα : α < 0) {f : ℝ → E}
    (hf : IntervalIntegrable f volume 0 T) :
    timeRegularityNorm T α (fun t => χ (scale * t) • f t) =
      timeHolderNorm T (1 + α)
        (timeCutoffPrimitive χ scale (fun x => ∫ r in 0..x, f r)) := by
  rw [timeRegularityNorm, ite_eq_left hα]
  apply timeHolderNorm_congr_on
  intro t ht
  have hG0 : timeCutoffPrimitive χ scale (fun x => ∫ r in 0..x, f r) 0 = 0 := by
    simp [timeCutoffPrimitive]
  change (∫ r in 0..t, χ (scale * r) • f r) = _
  rw [intervalIntegral_timeCutoff_smul_eq_timeCutoffPrimitive_sub hχ hf le_rfl ht.1 ht.2,
    hG0, sub_zero]

/-- Time localization in the Hölder norms of §3.4 for an explicit primitive based at zero,
continuous on the slab and with bounded increment ratios of order `q`. With `p = 1 + α`,
`q = 1 + β` and the dilation the square of the dyadic parameter, this is the source bound
stated for primitives. -/
theorem exists_timeHolderNorm_timeCutoffPrimitive_le
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {scale T : ℝ} {F : ℝ → E}, 0 < scale → 0 < T → T ≤ 1 →
      ContinuousOn F (Icc 0 T) → F 0 = 0 →
      BddAbove (timeIncrementRatios T q (fun s t => ‖F t - F s‖)) →
      timeHolderNorm T p (timeCutoffPrimitive χ scale F) ≤
        C * scale ^ (p - q) * timeHolderNorm T q F := by
  obtain ⟨C, hC, hest⟩ := exists_norm_timeCutoffPrimitive_sub_le (E := E) hχ hχc hp hpq
  refine ⟨2 * C, mul_nonneg zero_le_two hC, ?_⟩
  intro scale T F hscale hT hT₁ hF hF0 hbdd
  have hsupF : 0 ≤ timeSupNorm T F :=
    (norm_nonneg (F 0)).trans (norm_le_timeSupNorm hF ⟨le_rfl, hT.le⟩)
  have hsemi : 0 ≤ timeHolderSeminorm T q F := by
    have hmem : ‖F T - F 0‖ / (T - 0) ^ q ∈
        timeIncrementRatios T q (fun s t => ‖F t - F s‖) :=
      ⟨0, T, le_rfl, hT, le_rfl, rfl⟩
    exact (div_nonneg (norm_nonneg _) (Real.rpow_nonneg (sub_nonneg.mpr hT.le) _)).trans
      (le_csSup hbdd hmem)
  have hFq : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ‖F t - F s‖ ≤ timeHolderSeminorm T q F * (t - s) ^ q := by
    intro s t hs hst ht
    rcases hst.eq_or_lt with rfl | hst
    · rw [sub_self, norm_zero]
      exact mul_nonneg hsemi (Real.rpow_nonneg (sub_nonneg.mpr le_rfl) _)
    · exact le_sSup_timeIncrementRatios hbdd hs hst ht
  have hG0 : timeCutoffPrimitive χ scale F 0 = 0 := by
    simp [timeCutoffPrimitive, hF0]
  have h := timeHolderNorm_le_of_sub_le hT hT₁ hp.le
    (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hscale.le (p - q))) hsemi) hG0
    (hest hscale hsemi hF hFq)
  have hle : timeHolderSeminorm T q F ≤ timeHolderNorm T q F := by
    unfold timeHolderNorm
    linarith
  calc
    _ ≤ 2 * (C * scale ^ (p - q) * timeHolderSeminorm T q F) := h
    _ ≤ 2 * (C * scale ^ (p - q) * timeHolderNorm T q F) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle
        (mul_nonneg hC (Real.rpow_nonneg hscale.le _))) zero_le_two
    _ = _ := by ring

/-! ## The temporal product estimate -/

private theorem two_mul_half_rpow_lt_one {γ : ℝ} (hγ : 1 < γ) :
    2 * (1 / 2 : ℝ) ^ γ < 1 := by
  have h := Real.rpow_lt_rpow_of_exponent_gt (x := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) hγ
  rw [Real.rpow_one] at h
  linarith

/-- A midpoint subdivision improves any finite initial bound for the normalized
two-point error. The initial bound drops out because the sum of the two child
interval powers is strictly smaller than the parent interval power. -/
private theorem le_of_timeIncrement_midpoint {T γ K : ℝ} {e : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hγ : 1 < γ) (hbdd : BddAbove (timeIncrementRatios T γ e))
    (hmid : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T →
      let m := (s + t) / 2
      e s t ≤ K * (t - s) ^ γ + e s m + e m t)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    e s t ≤ (K / (1 - 2 * (1 / 2 : ℝ) ^ γ)) * (t - s) ^ γ := by
  let L := sSup (timeIncrementRatios T γ e)
  let a := 2 * (1 / 2 : ℝ) ^ γ
  have ha : a < 1 := two_mul_half_rpow_lt_one hγ
  have hL : L ≤ K + a * L := by
    apply csSup_le (timeIncrementRatios_nonempty hT)
    rintro z ⟨u, v, hu, huv, hv, rfl⟩
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (sub_pos.mpr huv) _)).mpr
    let m := (u + v) / 2
    have hum : u < m := by dsimp [m]; linarith
    have hmv : m < v := by dsimp [m]; linarith
    have hpow (x : ℝ) (hx : x = (1 / 2 : ℝ) * (v - u)) :
        x ^ γ = (1 / 2 : ℝ) ^ γ * (v - u) ^ γ := by
      rw [hx, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (sub_nonneg.mpr huv.le)]
    have hl := le_sSup_timeIncrementRatios hbdd hu hum (hmv.le.trans hv)
    have hr := le_sSup_timeIncrementRatios hbdd (hu.trans hum.le) hmv hv
    rw [hpow (m - u) (by dsimp [m]; ring)] at hl
    rw [hpow (v - m) (by dsimp [m]; ring)] at hr
    calc
      _ ≤ K * (v - u) ^ γ + e u m + e m v := hmid u v hu huv hv
      _ ≤ K * (v - u) ^ γ + L * ((1 / 2 : ℝ) ^ γ * (v - u) ^ γ) +
          L * ((1 / 2 : ℝ) ^ γ * (v - u) ^ γ) :=
        add_le_add (add_le_add le_rfl hl) hr
      _ = _ := by dsimp [a]; ring
  have hsolve : L ≤ K / (1 - a) :=
    (le_div_iff₀ (sub_pos.mpr ha)).mpr (by nlinarith only [hL])
  exact (le_sSup_timeIncrementRatios hbdd hs hst ht).trans
    (mul_le_mul_of_nonneg_right hsolve (Real.rpow_nonneg (sub_nonneg.mpr hst.le) _))

section Bilinear

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

omit [CompleteSpace E₁] [CompleteSpace E] in
private theorem norm_bilinear_apply_le (M : E₁ →L[ℝ] E₂ →L[ℝ] E) (u : E₁) (v : E₂) :
    ‖M u v‖ ≤ ‖M‖ * ‖u‖ * ‖v‖ :=
  (M u).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (M.le_opNorm u) (norm_nonneg _))

/-- The remainder after freezing the second factor at the left endpoint in an
integral of a bilinear product. The proof uses the midpoint subdivision of the
increment prescribed in §3.4. -/
private theorem norm_intervalIntegral_bilinear_sub_le
    (M : E₁ →L[ℝ] E₂ →L[ℝ] E) {f : ℝ → E₁} {g : ℝ → E₂}
    (hf : Continuous f) (hg : Continuous g)
    {T p β A B : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1) (hp : 0 < p) (hp₁ : p ≤ 1)
    (hβ : 0 < β) (hγ : 1 < p + β) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖∫ r in s..t, f r‖ ≤ A * (t - s) ^ p)
    (hG : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖g t - g s‖ ≤ B * (t - s) ^ β)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    ‖(∫ r in s..t, M (f r) (g r)) - M (∫ r in s..t, f r) (g s)‖ ≤
      (‖M‖ * A * B / (1 - 2 * (1 / 2 : ℝ) ^ (p + β))) * (t - s) ^ (p + β) := by
  let F (u v : ℝ) := ∫ r in u..v, f r
  let P (u v : ℝ) := ∫ r in u..v, M (f r) (g r)
  let X (u v : ℝ) := M (F u v) (g u)
  let e (u v : ℝ) := ‖P u v - X u v‖
  have hP : Continuous (fun r => M (f r) (g r)) := (M.continuous.comp hf).clm_apply hg
  have hbdd : BddAbove (timeIncrementRatios T (p + β) e) := by
    apply bddAbove_timeIncrementRatios (A := ‖M‖ * timeSupNorm T f * B)
    intro u v hu huv hv
    have hS : 0 ≤ timeSupNorm T f :=
      (norm_nonneg (f u)).trans (norm_le_timeSupNorm hf.continuousOn ⟨hu, huv.le.trans hv⟩)
    have hfreeze : X u v = ∫ r in u..v, M (f r) (g u) := by
      exact ((M.flip (g u)).intervalIntegral_comp_comm (hf.intervalIntegrable u v)).symm
    have hfixed : Continuous (fun r => M (f r) (g u)) :=
      (M.continuous.comp hf).clm_apply continuous_const
    have hPsub : P u v - X u v = ∫ r in u..v, M (f r) (g r - g u) := by
      unfold P
      rw [hfreeze, ← intervalIntegral.integral_sub (hP.intervalIntegrable u v)
        (hfixed.intervalIntegrable u v)]
      simp only [map_sub]
    have hlen : 0 < v - u := sub_pos.mpr huv
    have hconst : 0 ≤ ‖M‖ * timeSupNorm T f * B := mul_nonneg (mul_nonneg (norm_nonneg M) hS) hB
    change ‖P u v - X u v‖ ≤ _
    rw [hPsub]
    calc
      _ ≤ (‖M‖ * timeSupNorm T f * B * (v - u) ^ β) * |v - u| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro r hr
        rw [uIoc_of_le huv.le] at hr
        have hfr := norm_le_timeSupNorm hf.continuousOn ⟨hu.trans hr.1.le, hr.2.trans hv⟩
        have hgr := (hG u r hu hr.1.le (hr.2.trans hv)).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (sub_nonneg.mpr hr.1.le) (sub_le_sub_right hr.2 u) hβ.le) hB)
        calc
          _ ≤ ‖M‖ * ‖f r‖ * ‖g r - g u‖ := norm_bilinear_apply_le M _ _
          _ ≤ ‖M‖ * timeSupNorm T f * (B * (v - u) ^ β) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hfr (norm_nonneg M)) hgr
              (norm_nonneg _) (mul_nonneg (norm_nonneg M) hS)
          _ = _ := by ring
      _ = (‖M‖ * timeSupNorm T f * B) * (v - u) ^ (β + 1) := by
        rw [abs_of_nonneg hlen.le, Real.rpow_add_one hlen.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hlen (by linarith) (by linarith)) hconst
  have hmid (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ T) :
      let m := (u + v) / 2
      e u v ≤ (‖M‖ * A * B) * (v - u) ^ (p + β) + e u m + e m v := by
    let m := (u + v) / 2
    have hum : u ≤ m := by dsimp [m]; linarith
    have hmv : m ≤ v := by dsimp [m]; linarith
    have hFadd : F u m + F m v = F u v :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)
    have hPadd : P u m + P m v = P u v :=
      intervalIntegral.integral_add_adjacent_intervals
        (hP.intervalIntegrable ..) (hP.intervalIntegrable ..)
    have hsplit : P u v - X u v = M (F m v) (g m - g u) +
        (P u m - X u m) + (P m v - X m v) := by
      simp only [X, ← hFadd, ← hPadd, map_add, add_apply, map_sub]
      abel
    have hD : ‖M (F m v) (g m - g u)‖ ≤ (‖M‖ * A * B) * (v - u) ^ (p + β) := by
      have hF' := (hF m v (hu.trans hum) hmv hv).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sub_nonneg.mpr hmv) (sub_le_sub_left hum v) hp.le) hA)
      have hG' := (hG u m hu hum (hmv.trans hv)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sub_nonneg.mpr hum) (sub_le_sub_right hmv u) hβ.le) hB)
      calc
        _ ≤ ‖M‖ * ‖F m v‖ * ‖g m - g u‖ := norm_bilinear_apply_le M _ _
        _ ≤ ‖M‖ * (A * (v - u) ^ p) * (B * (v - u) ^ β) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hF' (norm_nonneg M)) hG' (norm_nonneg _)
            (mul_nonneg (norm_nonneg M)
              (mul_nonneg hA (Real.rpow_nonneg (sub_nonneg.mpr huv.le) _)))
        _ = _ := by rw [Real.rpow_add (sub_pos.mpr huv)]; ring
    change e u v ≤ (‖M‖ * A * B) * (v - u) ^ (p + β) + e u m + e m v
    change ‖P u v - X u v‖ ≤ _
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    exact add_le_add ((norm_add_le _ _).trans (add_le_add hD le_rfl)) le_rfl
  exact le_of_timeIncrement_midpoint hT hγ hbdd hmid hs hst ht

private theorem bddAbove_timeHolderRatios_of_contDiffOn_one {T β : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hβ : β ≤ 1)
    {g : ℝ → E₂} (hg : ContDiffOn ℝ 1 g (Icc 0 T)) :
    BddAbove (timeIncrementRatios T β (fun s t => ‖g t - g s‖)) := by
  let d := derivWithin g (Icc 0 T)
  have hcont : ContinuousOn d (Icc 0 T) := hg.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  have hD := isCompact_Icc.bddAbove_image (f := fun x => ‖d x‖) hcont.norm
  obtain ⟨D, hD⟩ := hD
  have hD₀ : 0 ≤ D := (norm_nonneg (d 0)).trans (hD (mem_image_of_mem _ ⟨le_rfl, hT.le⟩))
  apply bddAbove_timeIncrementRatios (A := D)
  intro u v hu huv hv
  calc
    _ ≤ D * ‖v - u‖ := (convex_Icc 0 T).norm_image_sub_le_of_norm_derivWithin_le
      (hg.differentiableOn one_ne_zero)
      (fun x hx => hD (mem_image_of_mem _ hx)) ⟨hu, huv.le.trans hv⟩ ⟨hu.trans huv.le, hv⟩
    _ ≤ _ := by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr huv.le)]
      conv_lhs => rw [← Real.rpow_one (v - u)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr huv) (by linarith) hβ) hD₀

omit [NormedSpace ℝ E₂] in
private theorem timeHolderNorm_bound_of_bddAbove {T β : ℝ}
    (hT : 0 < T) {g : ℝ → E₂} (hg : ContinuousOn g (Icc 0 T))
    (hbdd : BddAbove (timeIncrementRatios T β (fun s t => ‖g t - g s‖))) :
    0 ≤ timeHolderNorm T β g ∧ timeSupNorm T g ≤ timeHolderNorm T β g ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖g t - g s‖ ≤ timeHolderNorm T β g * (t - s) ^ β := by
  have hS : 0 ≤ timeSupNorm T g :=
    (norm_nonneg (g 0)).trans (norm_le_timeSupNorm hg ⟨le_rfl, hT.le⟩)
  have hseminorm : 0 ≤ timeHolderSeminorm T β g := by
    have hmem : ‖g T - g 0‖ / (T - 0) ^ β ∈ timeIncrementRatios T β (fun s t => ‖g t - g s‖) :=
      ⟨0, T, le_rfl, hT, le_rfl, rfl⟩
    exact (div_nonneg (norm_nonneg _) (Real.rpow_nonneg (sub_nonneg.mpr hT.le) _)).trans
      (le_csSup hbdd hmem)
  have hnorm : 0 ≤ timeHolderNorm T β g := add_nonneg hS hseminorm
  refine ⟨hnorm, le_add_of_nonneg_right hseminorm, ?_⟩
  intro s t hs hst ht
  rcases hst.eq_or_lt with rfl | hst
  · rw [sub_self, norm_zero]
    positivity
  · exact (le_sSup_timeIncrementRatios hbdd hs hst ht).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hS)
        (Real.rpow_nonneg (sub_nonneg.mpr hst.le) _))

private theorem exists_timeRegularityNorm_bilinear_le_of_bddAbove
    (M : E₁ →L[ℝ] E₂ →L[ℝ] E) {α β : ℝ} (hα : -1 < α) (hα₀ : α < 0)
    (hβ : 0 < β) (hsum : 0 < α + β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} {f : ℝ → E₁} {g : ℝ → E₂}, 0 < T → T ≤ 1 →
      Continuous f → Continuous g →
      BddAbove (timeIncrementRatios T β (fun s t => ‖g t - g s‖)) →
      timeRegularityNorm T α (fun t => M (f t) (g t)) ≤
        C * timeRegularityNorm T α f * timeRegularityNorm T β g := by
  let p := 1 + α
  have hp : 0 < p := by dsimp [p]; linarith only [hα]
  have hp₁ : p ≤ 1 := by dsimp [p]; linarith only [hα₀]
  have hγ : 1 < p + β := by dsimp [p]; linarith only [hsum]
  let d := 1 - 2 * (1 / 2 : ℝ) ^ (p + β)
  have hd : 0 < d := sub_pos.mpr (two_mul_half_rpow_lt_one hγ)
  let C₀ := ‖M‖ + ‖M‖ / d
  have hC₀ : 0 ≤ C₀ := add_nonneg (norm_nonneg M) (div_nonneg (norm_nonneg M) hd.le)
  refine ⟨2 * C₀, mul_nonneg zero_le_two hC₀, ?_⟩
  intro T f g hT hT₁ hf hg hgBdd
  let A := timeRegularityNorm T α f
  let B := timeHolderNorm T β g
  obtain ⟨hA, hF⟩ := norm_intervalIntegral_le_timeRegularityNorm_of_intervalIntegrable
    hT hT₁ hα₀.le hα (hf.intervalIntegrable 0 T)
    (fun _ => isCompact_Icc.bddAbove_image hf.continuousOn.norm)
    (fun hneg => bddAbove_timeHolderRatios_primitive hT₁ (by linarith) hf)
  obtain ⟨hB, hsup, hG⟩ := timeHolderNorm_bound_of_bddAbove hT hg.continuousOn hgBdd
  let P : ℝ → E := fun r => M (f r) (g r)
  have hP : Continuous P := (M.continuous.comp hf).clm_apply hg
  have hbound (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
      ‖∫ r in s..t, P r‖ ≤ C₀ * A * B * (t - s) ^ p := by
    rcases hst.eq_or_lt with rfl | hst
    · rw [intervalIntegral.integral_same, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hC₀ hA) hB)
        (Real.rpow_nonneg (sub_nonneg.mpr le_rfl) _)
    let X := M (∫ r in s..t, f r) (g s)
    have hmain : ‖X‖ ≤ ‖M‖ * A * B * (t - s) ^ p := by
      refine (norm_bilinear_apply_le M _ _).trans ?_
      calc
        _ ≤ ‖M‖ * (A * (t - s) ^ p) * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hF s t hs hst.le ht) (norm_nonneg M))
            ((norm_le_timeSupNorm hg.continuousOn ⟨hs, hst.le.trans ht⟩).trans hsup)
            (norm_nonneg _)
            (mul_nonneg (norm_nonneg M)
              (mul_nonneg hA (Real.rpow_nonneg (sub_nonneg.mpr hst.le) _)))
        _ = _ := by ring
    have herr := norm_intervalIntegral_bilinear_sub_le M hf hg hT hT₁
      hp hp₁ hβ hγ hA hB hF hG hs hst ht
    have hexp : (t - s) ^ (p + β) ≤ (t - s) ^ p :=
      Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hst) (by linarith) (by linarith)
    have herr' : ‖(∫ r in s..t, P r) - X‖ ≤ (‖M‖ * A * B / d) * (t - s) ^ p :=
      herr.trans (mul_le_mul_of_nonneg_left hexp
        (div_nonneg (mul_nonneg (mul_nonneg (norm_nonneg M) hA) hB) hd.le))
    calc
      _ = ‖((∫ r in s..t, P r) - X) + X‖ := by rw [sub_add_cancel]
      _ ≤ ‖(∫ r in s..t, P r) - X‖ + ‖X‖ := norm_add_le _ _
      _ ≤ (‖M‖ * A * B / d) * (t - s) ^ p + ‖M‖ * A * B * (t - s) ^ p := add_le_add herr' hmain
      _ = _ := by dsimp [C₀]; simp only [div_eq_mul_inv]; ring
  have hnorm := timeHolderNorm_primitive_le_of_integral_le hT hT₁ hp.le
    (mul_nonneg (mul_nonneg hC₀ hA) hB) (hP.intervalIntegrable 0 T) hbound
  have hregα : timeRegularityNorm T α P = timeHolderNorm T p (fun t => ∫ r in 0..t, P r) :=
    ite_eq_left hα₀
  have hregβ : timeRegularityNorm T β g = B := by
    simp only [B, timeRegularityNorm, ite_eq_right (not_lt_of_ge hβ.le), ite_eq_right hβ.ne']
  change timeRegularityNorm T α P ≤ 2 * C₀ * A * timeRegularityNorm T β g
  rw [hregα, hregβ]
  simpa only [mul_assoc] using hnorm

/-- Temporal product estimate of §3.4 on the closed slab. A continuous first factor
and a continuously differentiable second factor suffice for this estimate. -/
theorem exists_timeRegularityNorm_bilinear_le
    (M : E₁ →L[ℝ] E₂ →L[ℝ] E) {α β : ℝ} (hα : -1 < α) (hα₀ : α < 0)
    (hβ : 0 < β) (hβ₁ : β < 1) (hsum : 0 < α + β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} {f : ℝ → E₁} {g : ℝ → E₂}, 0 < T → T ≤ 1 →
      ContinuousOn f (Icc 0 T) → ContDiffOn ℝ 1 g (Icc 0 T) →
      timeRegularityNorm T α (fun t => M (f t) (g t)) ≤
        C * timeRegularityNorm T α f * timeRegularityNorm T β g := by
  obtain ⟨C, hC, hest⟩ := exists_timeRegularityNorm_bilinear_le_of_bddAbove M hα hα₀ hβ hsum
  refine ⟨C, hC, ?_⟩
  intro T f g hT hT₁ hf hg
  obtain ⟨f', hf', hff'⟩ := exists_continuous_eqOn_Icc hT.le hf
  obtain ⟨g', hg', hgg'⟩ := exists_continuous_eqOn_Icc hT.le hg.continuousOn
  have hbdd := bddAbove_timeHolderRatios_of_contDiffOn_one hT hT₁ hβ₁.le hg
  have hbdd' : BddAbove (timeIncrementRatios T β (fun s t => ‖g' t - g' s‖)) := by
    rwa [timeHolderRatios_congr_on hgg']
  have hprodEq : EqOn (fun t => M (f' t) (g' t)) (fun t => M (f t) (g t)) (Icc 0 T) :=
    fun _ ht => congrArg₂ (fun a b => M a b) (hff' ht) (hgg' ht)
  rw [← timeRegularityNorm_congr_on hprodEq, ← timeRegularityNorm_congr_on hff',
    ← timeRegularityNorm_congr_on hgg']
  exact hest hT hT₁ hf' hg' hbdd'

end Bilinear

end YangMillsGlobal.Proofs
