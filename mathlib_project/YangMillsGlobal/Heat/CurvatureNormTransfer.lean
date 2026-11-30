/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Heat.CovariantGradientLocalization
public import YangMillsGlobal.Heat.CurvatureGradientLocalization

import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.RoughComparison

/-! # Transfer to the shared Gronwall factor and curvature norms

Internal companion lemmas for the shared `Gr` and `𝓕` definitions
(issue #105, revision 3, rulings 18–20).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ## 3. SANITY: the exponential on [0, ∞] -/

theorem ennrealExpMul_top (C₀ : ℝ) : ennrealExpMul C₀ ⊤ = ⊤ := by
  simp [ennrealExpMul]

theorem ennrealExpMul_of_ne_top (C₀ : ℝ) {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    ennrealExpMul C₀ x = ENNReal.ofReal (Real.exp (C₀ * x.toReal)) := by
  simp [ennrealExpMul, hx]

theorem ennrealExpMul_ne_zero (C₀ : ℝ) (x : ℝ≥0∞) : ennrealExpMul C₀ x ≠ 0 := by
  by_cases hx : x = ⊤
  · simp [ennrealExpMul, hx]
  · rw [ennrealExpMul_of_ne_top C₀ hx]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

theorem one_le_ennrealExpMul {C₀ : ℝ} (hC : 0 ≤ C₀) (x : ℝ≥0∞) : 1 ≤ ennrealExpMul C₀ x := by
  by_cases hx : x = ⊤
  · simp [ennrealExpMul, hx]
  · rw [ennrealExpMul_of_ne_top C₀ hx]
    exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (mul_nonneg hC ENNReal.toReal_nonneg))

theorem ennrealExpMul_mono_right {C₀ : ℝ} (hC : 0 ≤ C₀) {x y : ℝ≥0∞} (hxy : x ≤ y) :
    ennrealExpMul C₀ x ≤ ennrealExpMul C₀ y := by
  by_cases hy : y = ⊤
  · rw [hy, ennrealExpMul_top]; exact le_top
  · have hx : x ≠ ⊤ := ne_top_of_le_ne_top hy hxy
    rw [ennrealExpMul_of_ne_top C₀ hx, ennrealExpMul_of_ne_top C₀ hy]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hy hxy) hC))

theorem ennrealExpMul_mono_left {C₀ C₁ : ℝ} (h : C₀ ≤ C₁) (x : ℝ≥0∞) :
    ennrealExpMul C₀ x ≤ ennrealExpMul C₁ x := by
  by_cases hx : x = ⊤
  · rw [hx, ennrealExpMul_top, ennrealExpMul_top]
  · rw [ennrealExpMul_of_ne_top C₀ hx, ennrealExpMul_of_ne_top C₁ hx]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right h ENNReal.toReal_nonneg))

theorem ennrealExpMul_mul_left (C₀ C₁ : ℝ) (x : ℝ≥0∞) :
    ennrealExpMul C₀ x * ennrealExpMul C₁ x = ennrealExpMul (C₀ + C₁) x := by
  by_cases hx : x = ⊤
  · simp [hx, ennrealExpMul_top]
  · rw [ennrealExpMul_of_ne_top C₀ hx, ennrealExpMul_of_ne_top C₁ hx,
      ennrealExpMul_of_ne_top _ hx, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      add_mul]

theorem ennrealExpMul_mul_right (C₀ : ℝ) (x y : ℝ≥0∞) :
    ennrealExpMul C₀ x * ennrealExpMul C₀ y = ennrealExpMul C₀ (x + y) := by
  by_cases hx : x = ⊤
  · rw [hx, ennrealExpMul_top, top_add, ennrealExpMul_top,
      ENNReal.top_mul (ennrealExpMul_ne_zero C₀ y)]
  by_cases hy : y = ⊤
  · rw [hy, ennrealExpMul_top, add_top, ennrealExpMul_top,
      ENNReal.mul_top (ennrealExpMul_ne_zero C₀ x)]
  rw [ennrealExpMul_of_ne_top C₀ hx, ennrealExpMul_of_ne_top C₀ hy,
    ennrealExpMul_of_ne_top C₀ (ENNReal.add_ne_top.mpr ⟨hx, hy⟩), ENNReal.toReal_add hx hy,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_add]

/-! ## 4. SANITY: Gr_I and 𝓕_{I,k} -/

section TwoFormGeneric

variable {W : Type*} [NormedAddCommGroup W]

/-- The endpoints of I do not matter for ‖G‖_{L¹L^∞} (hence for Gr): the integral over
(s₀, t₀] equals the one over [s₀, t₀]. The 𝓕 analogue (L12838, L12844) is `curvNorm_eq_Ioc`. -/
theorem twoFormL1LinfNorm_eq_Ioc (G : ℝ → Torus2 → Fin 2 → Fin 2 → W) (s₀ t₀ : ℝ) :
    twoFormL1LinfNorm G s₀ t₀ =
      ∫⁻ t in Ioc s₀ t₀, ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (G t x)) := by
  rw [twoFormL1LinfNorm, restrict_Ioc_eq_restrict_Icc]

theorem twoFormL1LinfNorm_mono {G : ℝ → Torus2 → Fin 2 → Fin 2 → W} {s₀ t₀ s₁ t₁ : ℝ}
    (hs : s₁ ≤ s₀) (ht : t₀ ≤ t₁) :
    twoFormL1LinfNorm G s₀ t₀ ≤ twoFormL1LinfNorm G s₁ t₁ :=
  lintegral_mono_set (Icc_subset_Icc hs ht)

/-- ‖G‖_{L¹L^∞} is additive over adjacent intervals. -/
theorem twoFormL1LinfNorm_add (G : ℝ → Torus2 → Fin 2 → Fin 2 → W) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    twoFormL1LinfNorm G a b + twoFormL1LinfNorm G b c = twoFormL1LinfNorm G a c := by
  have hdisj : Disjoint (Icc a b) (Ioc b c) :=
    Set.disjoint_left.mpr fun x hx hx' => absurd hx.2 (not_le.mpr hx'.1)
  rw [twoFormL1LinfNorm, twoFormL1LinfNorm, twoFormL1LinfNorm, ← Icc_union_Ioc_eq_Icc hab hbc,
    lintegral_union measurableSet_Ioc hdisj, restrict_Ioc_eq_restrict_Icc]

theorem one_le_gronwallFactor {C₀ : ℝ} (hC : 0 ≤ C₀) (G : ℝ → Torus2 → Fin 2 → Fin 2 → W)
    (s₀ t₀ : ℝ) : 1 ≤ gronwallFactor C₀ G s₀ t₀ :=
  one_le_ennrealExpMul hC _

/-- Gr_I is monotone in the interval I. -/
theorem gronwallFactor_mono_interval {C₀ : ℝ} (hC : 0 ≤ C₀)
    (G : ℝ → Torus2 → Fin 2 → Fin 2 → W) {s₀ t₀ s₁ t₁ : ℝ} (hs : s₁ ≤ s₀) (ht : t₀ ≤ t₁) :
    gronwallFactor C₀ G s₀ t₀ ≤ gronwallFactor C₀ G s₁ t₁ :=
  ennrealExpMul_mono_right hC (twoFormL1LinfNorm_mono hs ht)

/-- Gr_I is monotone in C₀ (for every real C₀): a bound proved for one C₀ holds for all
larger C₀, so "∀ᶠ C₀ in atTop" is upward closed. -/
theorem gronwallFactor_mono_const {C₀ C₁ : ℝ} (h : C₀ ≤ C₁)
    (G : ℝ → Torus2 → Fin 2 → Fin 2 → W) (s₀ t₀ : ℝ) :
    gronwallFactor C₀ G s₀ t₀ ≤ gronwallFactor C₁ G s₀ t₀ :=
  ennrealExpMul_mono_left h _

/-- Gr_I(C₀F) Gr_I(C₁F) = Gr_I((C₀ + C₁)F); e.g. Gr_I(C₀F)² = Gr_I(2C₀F) (L12458, L13149). -/
theorem gronwallFactor_mul_const (C₀ C₁ : ℝ) (G : ℝ → Torus2 → Fin 2 → Fin 2 → W)
    (s₀ t₀ : ℝ) :
    gronwallFactor C₀ G s₀ t₀ * gronwallFactor C₁ G s₀ t₀ = gronwallFactor (C₀ + C₁) G s₀ t₀ :=
  ennrealExpMul_mul_left C₀ C₁ _

theorem gronwallFactor_sq (C₀ : ℝ) (G : ℝ → Torus2 → Fin 2 → Fin 2 → W) (s₀ t₀ : ℝ) :
    gronwallFactor C₀ G s₀ t₀ ^ 2 = gronwallFactor (2 * C₀) G s₀ t₀ := by
  rw [sq, gronwallFactor_mul_const, two_mul]

/-- Gr_{[a,b]} Gr_{[b,c]} = Gr_{[a,c]} (gluing at an intermediate time). -/
theorem gronwallFactor_mul_split (C₀ : ℝ) (G : ℝ → Torus2 → Fin 2 → Fin 2 → W) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    gronwallFactor C₀ G a b * gronwallFactor C₀ G b c = gronwallFactor C₀ G a c := by
  rw [gronwallFactor, gronwallFactor, gronwallFactor, ennrealExpMul_mul_right,
    twoFormL1LinfNorm_add G hab hbc]

/-- Off ⊤, Gr_I is the real exponential. -/
theorem toReal_gronwallFactor (C₀ : ℝ) {G : ℝ → Torus2 → Fin 2 → Fin 2 → W} {s₀ t₀ : ℝ}
    (h : twoFormL1LinfNorm G s₀ t₀ ≠ ⊤) :
    (gronwallFactor C₀ G s₀ t₀).toReal = Real.exp (C₀ * (twoFormL1LinfNorm G s₀ t₀).toReal) := by
  rw [gronwallFactor, ennrealExpMul_of_ne_top C₀ h, ENNReal.toReal_ofReal (Real.exp_pos _).le]

end TwoFormGeneric

/-- 𝓕_{I,k} is monotone in k. -/
theorem curvNorm_mono_k (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (G : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤) (s₀ t₀ : ℝ) {k k' : ℕ} (hk : k ≤ k') :
    curvNorm S B G s₀ t₀ k ≤ curvNorm S B G s₀ t₀ k' :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hk))

/-- Moving the left endpoint s₀ of the weight down only enlarges the weight on t ≥ s₀. -/
theorem weightedTwoFormSup_anti_left {S : YMHSetting n 𝔤 V} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {G : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤} {w : List (Fin 2)} {c s₀ s₁ t : ℝ} (hc : 0 ≤ c)
    (hs : s₁ ≤ s₀) (ht : s₀ ≤ t) :
    weightedTwoFormSup S B G w c s₀ t ≤ weightedTwoFormSup S B G w c s₁ t := by
  unfold weightedTwoFormSup
  gcongr

/-- 𝓕_{I,k} is monotone in the interval I: 𝓕_{[σ,t],k} ≤ 𝓕_{[τ,t],k} for τ ≤ σ (used with
the σ-integrated fluctuation helpers and at L12458–12459). -/
theorem curvNorm_mono_interval (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (G : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤) {s₀ t₀ s₁ t₁ : ℝ} (hs : s₁ ≤ s₀) (ht : t₀ ≤ t₁)
    (k : ℕ) : curvNorm S B G s₀ t₀ k ≤ curvNorm S B G s₁ t₁ k := by
  unfold curvNorm
  refine Finset.sum_le_sum fun j _ => ?_
  have hj0 : (0 : ℝ) ≤ (j : ℝ) / 2 := by positivity
  have hj1 : (0 : ℝ) ≤ ((j : ℝ) + 1) / 2 := by positivity
  refine List.sum_le_sum fun w _ => add_le_add ?_ ?_
  · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    refine (setLIntegral_mono' measurableSet_Icc fun t ht' =>
      ENNReal.rpow_le_rpow (weightedTwoFormSup_anti_left hj1 hs ht'.1) (by norm_num)).trans ?_
    exact lintegral_mono_set (Icc_subset_Icc hs ht)
  · refine (setLIntegral_mono' measurableSet_Icc fun t ht' =>
      weightedTwoFormSup_anti_left hj0 hs ht'.1).trans ?_
    exact lintegral_mono_set (Icc_subset_Icc hs ht)

/-- The endpoints of I do not matter for 𝓕_{I,k}: 𝓕_{(s₀,t₀],k} (L12838, L12844) is
`curvNorm` over [s₀, t₀]. -/
theorem curvNorm_eq_Ioc (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (G : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤) (s₀ t₀ : ℝ) (k : ℕ) :
    curvNorm S B G s₀ t₀ k =
      ∑ j ∈ Finset.range (k + 1), ((covariantDerivativeWords j).map fun w =>
        (∫⁻ t in Ioc s₀ t₀, weightedTwoFormSup S B G w (((j : ℝ) + 1) / 2) s₀ t ^ (2 : ℝ)) ^
            (1 / 2 : ℝ) +
          ∫⁻ t in Ioc s₀ t₀, weightedTwoFormSup S B G w ((j : ℝ) / 2) s₀ t).sum := by
  simp only [curvNorm, restrict_Ioc_eq_restrict_Icc]

/-- M_T(B,k) is monotone in C₀ (one explicit C₀ shared with Gr, upward closed). -/
theorem gronwallPertLoss_mono_const (S : YMHSetting n 𝔤 V) {C₀ C₁ : ℝ} (h : C₀ ≤ C₁) (T : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (k : ℕ) :
    gronwallPertLoss S C₀ T B k ≤ gronwallPertLoss S C₁ T B k :=
  mul_le_mul_of_nonneg_right (gronwallFactor_mono_const h _ _ _) zero_le

/-- M_T(B,k) is monotone in k. -/
theorem gronwallPertLoss_mono_k (S : YMHSetting n 𝔤 V) (C₀ T : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {k k' : ℕ} (hk : k ≤ k') :
    gronwallPertLoss S C₀ T B k ≤ gronwallPertLoss S C₀ T B k' :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ le_self_add hk) zero_le

/-- ‖G‖_{L¹_tL^∞_x(I)} ≤ 𝓕_{I,k}(G): the j = 0 L¹ summand of `def:Fnorm` (L1483; used at
L4302, L4679). -/
theorem twoFormL1LinfNorm_le_curvNorm (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (G : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤) (s₀ t₀ : ℝ) (k : ℕ) :
    twoFormL1LinfNorm G s₀ t₀ ≤ curvNorm S B G s₀ t₀ k := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ((covariantDerivativeWords j).map
    fun w => (∫⁻ t in Icc s₀ t₀, weightedTwoFormSup S B G w (((j : ℝ) + 1) / 2) s₀ t ^
        (2 : ℝ)) ^ (1 / 2 : ℝ) +
      ∫⁻ t in Icc s₀ t₀, weightedTwoFormSup S B G w ((j : ℝ) / 2) s₀ t).sum)
    (fun _ _ => zero_le) (Finset.mem_range.mpr (Nat.succ_pos k)))
  simp only [covariantDerivativeWords, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, Nat.cast_zero, zero_div]
  refine le_trans ?_ le_add_self
  refine le_of_eq (lintegral_congr fun t => ?_)
  simp only [weightedTwoFormSup, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  rfl

theorem gronwallFactor_le_gronwallPertLoss (S : YMHSetting n 𝔤 V) (C₀ T : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (k : ℕ) :
    gronwallFactor C₀ (fun t => curvature S (B t)) 0 T ≤ gronwallPertLoss S C₀ T B k :=
  le_mul_of_one_le_right zero_le (one_le_pow₀ le_self_add)

/-- The exponential factor of #105's approved `lossFactor` (L8366–8370) is literally
`gronwallFactor C₀ F_B 0 T`, so `lossFactor` can be refolded through it. -/
example (S : YMHSetting n 𝔤 V) (C₀ T : ℝ) (B : ℝ → Torus2 → OneFormVal 𝔤) :
    ennrealExpMul C₀ (∫⁻ t in Icc (0 : ℝ) T, ⨆ x : Torus2,
      ENNReal.ofReal (twoFormNorm (curvature S (B t) x))) =
      gronwallFactor C₀ (fun t => curvature S (B t)) 0 T :=
  rfl

/-! ## 5. SANITY: transfer from the stand-ins of the existing #101/#107 helpers -/

theorem ofReal_iSup_le_iSup_ofReal {ι : Type*} [Nonempty ι] (f : ι → ℝ) :
    ENNReal.ofReal (⨆ i, f i) ≤ ⨆ i, ENNReal.ofReal (f i) := by
  by_cases h : (⨆ i, ENNReal.ofReal (f i)) = ⊤
  · rw [h]; exact le_top
  · refine ENNReal.ofReal_le_of_le_toReal (ciSup_le fun i => ?_)
    calc f i ≤ (ENNReal.ofReal (f i)).toReal := by
          rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
      _ ≤ _ := ENNReal.toReal_mono h (le_iSup (fun i => ENNReal.ofReal (f i)) i)

/-- The real interval integral of a nonnegative function is below the ℝ≥0∞ integral over the
closed interval (no measurability needed: a non-integrable function has real integral 0). -/
theorem ofReal_intervalIntegral_le_lintegral {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ∀ r ∈ Ioc a b, 0 ≤ φ r) :
    ENNReal.ofReal (∫ r in a..b, φ r) ≤ ∫⁻ r in Icc a b, ENNReal.ofReal (φ r) := by
  rw [intervalIntegral.integral_of_le hab]
  by_cases hi : IntegrableOn φ (Ioc a b)
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem measurableSet_Ioc hφ)]
    exact lintegral_mono_set Ioc_subset_Icc_self
  · rw [integral_undef hi, ENNReal.ofReal_zero]; exact zero_le

/-- Generic transfer: a real Gronwall stand-in exp(c ∫_a^b sup_z ‖P(r, z)‖ dr) with
‖P‖ ≤ K |F_{B,01}| pointwise is at most Gr_{[a,b]}(cK F_B). No regularity of B is needed. -/
theorem ofReal_exp_le_gronwallFactor_of_le {W : Type*} [NormedAddCommGroup W]
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) (P : ℝ → Torus2 → W)
    {c K a b : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K) (hab : a ≤ b)
    (hP : ∀ r z, ‖P r z‖ ≤ K * ‖curvature S (B r) z 0 1‖) :
    ENNReal.ofReal (Real.exp (c * ∫ r in a..b, ⨆ z : Torus2, ‖P r z‖)) ≤
      gronwallFactor (c * K) (fun r => curvature S (B r)) a b := by
  set X := twoFormL1LinfNorm (fun r => curvature S (B r)) a b with hXdef
  have hI : ENNReal.ofReal (∫ r in a..b, ⨆ z : Torus2, ‖P r z‖) ≤ ENNReal.ofReal K * X := by
    refine (ofReal_intervalIntegral_le_lintegral hab
      fun r _ => Real.iSup_nonneg fun z => norm_nonneg _).trans ?_
    rw [hXdef, twoFormL1LinfNorm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun r => (ofReal_iSup_le_iSup_ofReal _).trans ?_
    rw [ENNReal.mul_iSup]
    refine iSup_mono fun z => ?_
    rw [twoFormNorm_curvature_eq_norm, ← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (hP r z)
  rw [gronwallFactor, ← hXdef]
  by_cases hX : X = ⊤
  · rw [hX, ennrealExpMul_top]; exact le_top
  rw [ennrealExpMul_of_ne_top _ hX]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have h1 : (∫ r in a..b, ⨆ z : Torus2, ‖P r z‖) ≤ K * X.toReal := by
    have := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hX)).mp hI
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] at this
  calc c * (∫ r in a..b, ⨆ z : Torus2, ‖P r z‖) ≤ c * (K * X.toReal) :=
        mul_le_mul_of_nonneg_left h1 hc
    _ = c * K * X.toReal := by ring

/-- #107 stand-in (`RefinedFluctuations`, `RefinedUhBound`, `FluctuationGradientBounds`,
`ShiftedLinearField`): exp(c ∫_a^b sup_z |F_{B,01}(r, z)| dr) ≤ Gr_{[a,b]}(c F_B) for c ≥ 0.
The helpers use c = 2‖[·,·]‖, 4‖[·,·]‖, 8‖[·,·]‖, so C₀ = c is explicit. -/
theorem ofReal_exp_curvature01_le_gronwallFactor (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {c a b : ℝ} (hc : 0 ≤ c) (hab : a ≤ b) :
    ENNReal.ofReal (Real.exp (c * ∫ r in a..b, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖)) ≤
      gronwallFactor c (fun r => curvature S (B r)) a b := by
  have := ofReal_exp_le_gronwallFactor_of_le S B (fun r z => curvature S (B r) z 0 1) hc
    zero_le_one hab fun r z => (one_mul _).ge
  rwa [mul_one] at this

/-- #101 stand-in (`CovariantRegularity`, `MixedDerivativeBounds`, `CurvatureKernelRowEnergy`
with `act = S.bracket`): exp(c ∫ sup_z ‖2 ad(F_B)‖ dr) ≤ Gr_{[a,b]}(2c‖[·,·]‖ F_B). -/
theorem ofReal_exp_curvatureHeatPotential_le_gronwallFactor (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {c a b : ℝ} (hc : 0 ≤ c) (hab : a ≤ b) :
    ENNReal.ofReal (Real.exp (c * ∫ r in a..b, ⨆ z : Torus2,
        ‖Proofs.curvatureHeatPotential S S.bracket (B r) z‖)) ≤
      gronwallFactor (c * (2 * ‖S.bracket.toContinuousBilinearMap‖))
        (fun r => curvature S (B r)) a b := by
  have hK : (0 : ℝ) ≤ 2 * ‖S.bracket.toContinuousBilinearMap‖ :=
    mul_nonneg zero_le_two (ContinuousLinearMap.opNorm_nonneg _)
  exact ofReal_exp_le_gronwallFactor_of_le (W := OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) S B
    (fun r z => Proofs.curvatureHeatPotential S S.bracket (B r) z) hc hK hab
    (fun r z => Proofs.norm_curvatureHeatPotential_bracket_le S (B r) z)

/-- #101 stand-in with a general action (`CovariantRegularity`, `MixedDerivativeBounds`,
`CurvatureGradientLocalization`, `CurvatureBackwardRegularity`; e.g. `act = ρ_*`):
exp(c ∫_a^b sup_z ‖2 act(F_B)(r, z)‖ dr) ≤ Gr_{[a,b]}(2c‖act‖ F_B) for c ≥ 0. No regularity of
`B` is needed. Route: `ofReal_exp_le_gronwallFactor_of_le` with the pointwise bound
`Proofs.norm_curvatureHeatPotential_le_component`. For `act = S.bracket` this is
`ofReal_exp_curvatureHeatPotential_le_gronwallFactor`. -/
theorem ofReal_exp_curvatureHeatPotential_act_le_gronwallFactor {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    {c a b : ℝ} (hc : 0 ≤ c) (hab : a ≤ b) :
    ENNReal.ofReal (Real.exp (c * ∫ r in a..b, ⨆ z : Torus2,
        ‖Proofs.curvatureHeatPotential S act (B r) z‖)) ≤
      gronwallFactor (c * (2 * ‖act.toContinuousBilinearMap‖))
        (fun r => curvature S (B r)) a b := by
  have hK : (0 : ℝ) ≤ 2 * ‖act.toContinuousBilinearMap‖ :=
    mul_nonneg zero_le_two (ContinuousLinearMap.opNorm_nonneg _)
  exact ofReal_exp_le_gronwallFactor_of_le (W := OneFormVal E →L[ℝ] OneFormVal E) S B
    (fun r z => Proofs.curvatureHeatPotential S act (B r) z) hc hK hab
    (fun r z => Proofs.norm_curvatureHeatPotential_le_component S act (B r) z)

/-- Measurability of the weighted sup profile on [a, b] when every pointwise profile
r ↦ |∇^w G(r, x)| is continuous on [a, b] (e.g. B ∈ C^{|w|+1} on the slab). Proof: extend by
`projIcc`, then a sup of continuous functions is lower semicontinuous. Discharges `h0` below. -/
theorem aemeasurable_weightedTwoFormSup_of_continuousOn {S : YMHSetting n 𝔤 V}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {G : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤} {w : List (Fin 2)}
    {c s₀ a b : ℝ}
    (h : ∀ x, ContinuousOn (fun r => twoFormNorm (twoFormDerivativeWord S B G w r x)) (Icc a b)) :
    AEMeasurable (fun r => weightedTwoFormSup S B G w c s₀ r) (volume.restrict (Icc a b)) := by
  rcases lt_or_ge b a with hba | hab
  · rw [Icc_eq_empty (not_le.mpr hba), Measure.restrict_empty]
    exact aemeasurable_zero_measure
  let p : ℝ → ℝ := fun r => (projIcc a b hab r : ℝ)
  have hp : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hsup : Measurable fun r => ⨆ x : Torus2,
      ENNReal.ofReal (twoFormNorm (twoFormDerivativeWord S B G w (p r) x)) :=
    (lowerSemicontinuous_iSup fun x => (ENNReal.continuous_ofReal.comp
      ((h x).comp_continuous hp fun r => (projIcc a b hab r).2)).lowerSemicontinuous).measurable
  have hw : Measurable fun r : ℝ => ENNReal.ofReal ((r - s₀) ^ c) :=
    ((measurable_id.sub_const s₀).pow_const c).ennreal_ofReal
  refine (hw.mul hsup).aemeasurable.congr (ae_restrict_of_forall_mem measurableSet_Icc ?_)
  intro r hr
  simp only [weightedTwoFormSup, p, Pi.mul_apply, projIcc_of_mem hab hr]

/-- #101/#107 stand-in `weightedCurvatureGradient01L1` (the j = 1 L¹ summand of 𝓕 with the
gradient of F_{01}): it is at most 2‖act‖ 𝓕_{[s,t],1}(F_B). The one measurability hypothesis
(of the ℝ≥0∞ sup in the direction 0) is needed because ∫⁻ is subadditive only for measurable
summands; `aemeasurable_weightedTwoFormSup_of_continuousOn` discharges it for B ∈ C² on
[s,t] × 𝕋². -/
theorem ofReal_weightedCurvatureGradient01L1_le_curvNorm {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    {s t : ℝ} (hst : s ≤ t)
    (h0 : AEMeasurable (fun r => weightedTwoFormSup S B (fun r => curvature S (B r)) [0]
      (1 / 2) s r) (volume.restrict (Icc s t))) :
    ENNReal.ofReal (weightedCurvatureGradient01L1 S act B s t) ≤
      ENNReal.ofReal (2 * ‖act.toContinuousBilinearMap‖) *
        curvNorm S B (fun r => curvature S (B r)) s t 1 := by
  have h2K : (0 : ℝ) ≤ 2 * ‖act.toContinuousBilinearMap‖ :=
    mul_nonneg zero_le_two (ContinuousLinearMap.opNorm_nonneg _)
  -- pointwise domination of the integrand
  have hpt (r : ℝ) (_hr : r ∈ Icc s t) :
      ENNReal.ofReal (Real.sqrt (r - s) * (2 * ‖act.toContinuousBilinearMap‖ * ⨆ z : Torus2,
        ‖covariantGradient S.bracket (B r) (fun y => curvature S (B r) y 0 1) z‖)) ≤
        ENNReal.ofReal (2 * ‖act.toContinuousBilinearMap‖) *
          (weightedTwoFormSup S B (fun r => curvature S (B r)) [0] (1 / 2) s r +
            weightedTwoFormSup S B (fun r => curvature S (B r)) [1] (1 / 2) s r) := by
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul h2K, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    simp only [weightedTwoFormSup]
    rw [← mul_add, Real.sqrt_eq_rpow]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    refine (ofReal_iSup_le_iSup_ofReal _).trans (iSup_le fun z => ?_)
    have hD (i : Fin 2) :
        twoFormNorm (twoFormDerivativeWord S B (fun r => curvature S (B r)) [i] r z) =
          ‖covD S.bracket (B r) i (fun y => curvature S (B r) y 0 1) z‖ :=
      twoFormNorm_covDTwoForm_curvature_eq_norm S (B r) i z
    refine le_trans ?_ (add_le_add (le_iSup _ z) (le_iSup _ z))
    rw [hD 0, hD 1, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [covariantGradient, PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    simp only [Fin.sum_univ_two]
    nlinarith [norm_nonneg (covD S.bracket (B r) 0 (fun y => curvature S (B r) y 0 1) z),
      norm_nonneg (covD S.bracket (B r) 1 (fun y => curvature S (B r) y 0 1) z)]
  -- integrate
  have hint : ENNReal.ofReal (weightedCurvatureGradient01L1 S act B s t) ≤
      ENNReal.ofReal (2 * ‖act.toContinuousBilinearMap‖) *
        ((∫⁻ r in Icc s t, weightedTwoFormSup S B (fun r => curvature S (B r)) [0] (1 / 2) s r) +
          ∫⁻ r in Icc s t,
            weightedTwoFormSup S B (fun r => curvature S (B r)) [1] (1 / 2) s r) := by
    unfold weightedCurvatureGradient01L1
    refine (ofReal_intervalIntegral_le_lintegral hst fun r _ => ?_).trans ?_
    · exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg h2K
        (Real.iSup_nonneg fun z => norm_nonneg _))
    rw [← lintegral_add_left' h0, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' measurableSet_Icc hpt
  refine hint.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  -- the two L¹ summands of 𝓕 at j = 1
  rw [curvNorm, Finset.sum_range_succ]
  refine le_trans ?_ le_add_self
  simp only [covariantDerivativeWords, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_one]
  exact add_le_add le_add_self le_add_self

/-- The curvature term in the scalar terminal gradient bound is
controlled by the order-zero curvature norm on an enclosing initial slab. -/
theorem ofReal_sqrt_weightedCurvature01L2Sq_le_curvNorm (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {s r T : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ T) :
    ENNReal.ofReal (Real.sqrt (weightedCurvature01L2Sq S B s r)) ≤
      curvNorm S B (fun t => curvature S (B t)) 0 T 0 := by
  let F (t : ℝ) := ⨆ x : Torus2, ‖curvature S (B t) x 0 1‖
  let L := fun t : ℝ => weightedTwoFormSup S B (fun t => curvature S (B t)) [] (1 / 2) 0 t
  have hW : 0 ≤ weightedCurvature01L2Sq S B s r :=
    intervalIntegral.integral_nonneg hsr fun t ht =>
      mul_nonneg (sub_nonneg.mpr ht.1) (sq_nonneg _)
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hW (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ ≤ (∫⁻ t in Ioc 0 T, L t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      have h := ofReal_intervalIntegral_le_lintegral (φ := fun t => (t - s) * F t ^ 2)
        hsr (fun t ht => mul_nonneg (sub_nonneg.mpr ht.1.le) (sq_nonneg _))
      rw [← restrict_Ioc_eq_restrict_Icc] at h
      refine h.trans ((setLIntegral_mono' measurableSet_Ioc (fun t ht => ?_)).trans
        (lintegral_mono_set (Ioc_subset_Ioc hs hr)))
      have ht₀ := hs.trans ht.1.le
      have hpow : t * F t ^ 2 = (t ^ (1 / 2 : ℝ) * F t) ^ 2 := by
        rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt ht₀]
      refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (sub_le_self t hs) (sq_nonneg (F t)))).trans ?_
      rw [hpow, ENNReal.ofReal_pow
        (mul_nonneg (Real.rpow_nonneg ht₀ _) (Real.iSup_nonneg fun _ => norm_nonneg _)),
        ← ENNReal.rpow_natCast]
      norm_num only [Nat.cast_ofNat]
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht₀ _)]
      unfold L weightedTwoFormSup
      rw [sub_zero]
      change ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * _ ≤
        ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * ⨆ x, ENNReal.ofReal (twoFormNorm (curvature S (B t) x))
      simp only [twoFormNorm_curvature_eq_norm]
      exact mul_le_mul_of_nonneg_left (ofReal_iSup_le_iSup_ofReal _) zero_le
    _ ≤ _ := by
      rw [curvNorm_eq_Ioc]
      simp only [L, Finset.range_one, Finset.sum_singleton, covariantDerivativeWords,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_zero,
        zero_add, zero_div]
      exact le_self_add

end YangMillsGlobal

end
