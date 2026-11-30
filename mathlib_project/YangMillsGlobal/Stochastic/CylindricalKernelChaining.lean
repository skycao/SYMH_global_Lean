/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelGaussianBounds
public import YangMillsGlobal.Stochastic.CylindricalKernelContinuousVersion
public import YangMillsGlobal.Stochastic.CylindricalKernelParametricPower

/-!
# Chaining estimates for cylindrical integrals

Uniform bounds for the covariance trace of deterministic row increments
give stochastic supremum bounds over finite grids and their countable union.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

private theorem eLpNorm_ofReal_eq_lintegral {E : Type*} [ENorm E] [TopologicalSpace E]
    {X : Ω → E} (hX : AEStronglyMeasurable X P) {p : ℝ} (hp : 0 < p) :
    eLpNorm X (ENNReal.ofReal p) P = (∫⁻ ω, ‖X ω‖ₑ ^ p ∂P) ^ p⁻¹ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.2 hp)
    ENNReal.ofReal_ne_top hX, ENNReal.toReal_ofReal hp.le, one_div]

private theorem eLpNorm_iSup_enorm_le {E ι : Type*} [TopologicalSpace E] [ContinuousENorm E]
    [Fintype ι]
    {X : ι → Ω → E} (hX : ∀ i, StronglyMeasurable (X i)) {p : ℝ} (hp : 0 < p)
    {B : ℝ≥0∞} (hB : ∀ i, eLpNorm (X i) (ENNReal.ofReal p) P ≤ B) :
    eLpNorm (fun ω => ⨆ i, ‖X i ω‖ₑ) (ENNReal.ofReal p) P ≤
      (Fintype.card ι : ℝ≥0∞) ^ p⁻¹ * B := by
  classical
  have hmeas (i : ι) : Measurable (fun ω => ‖X i ω‖ₑ) :=
    (hX i).enorm
  have hsup : Measurable (fun ω => ⨆ i, ‖X i ω‖ₑ) := Measurable.iSup hmeas
  have hmom (i : ι) : (∫⁻ ω, ‖X i ω‖ₑ ^ p ∂P) ≤ B ^ p := by
    have hi := hB i
    rw [eLpNorm_ofReal_eq_lintegral (hX i).aestronglyMeasurable hp] at hi
    simpa only [ENNReal.rpow_inv_rpow hp.ne'] using ENNReal.rpow_le_rpow hi hp.le
  rw [eLpNorm_ofReal_eq_lintegral hsup.aestronglyMeasurable hp]
  simp only [enorm_eq_self]
  calc
    _ ≤ (∫⁻ ω, ∑ i, ‖X i ω‖ₑ ^ p ∂P) ^ p⁻¹ := by
      apply ENNReal.rpow_le_rpow _ (inv_nonneg.2 hp.le)
      apply lintegral_mono
      intro ω
      change (⨆ i, ‖X i ω‖ₑ) ^ p ≤ ∑ i, ‖X i ω‖ₑ ^ p
      rw [ENNReal.iSup_rpow_of_pos hp]
      exact iSup_le fun i =>
        Finset.single_le_sum (f := fun i => ‖X i ω‖ₑ ^ p) (fun _ _ => zero_le) (Finset.mem_univ i)
    _ ≤ ((Fintype.card ι : ℝ≥0∞) * B ^ p) ^ p⁻¹ := by
      apply ENNReal.rpow_le_rpow _ (inv_nonneg.2 hp.le)
      rw [lintegral_finsetSum _ (fun i _ => (hmeas i).pow_const p)]
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmom i)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp.le), ENNReal.rpow_rpow_inv hp.ne']

private theorem eLpNorm_ennreal_tsum_le {U : ℕ → Ω → ℝ≥0∞} (hU : ∀ n, Measurable (U n))
    {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun ω => ∑' n, U n ω) (ENNReal.ofReal p) P ≤
      ∑' n, eLpNorm (U n) (ENNReal.ofReal p) P := by
  let q := ENNReal.ofReal p
  let S (n : ℕ) : Ω → ℝ≥0∞ := ∑ i ∈ Finset.range n, U i
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hq : 1 ≤ q := by simpa only [q, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hS (n : ℕ) : Measurable (S n) := by
    have hfun : S n = fun ω => ∑ i ∈ Finset.range n, U i ω := by
      funext ω
      simp only [S, Finset.sum_apply]
    rw [hfun]
    exact Finset.measurable_sum (Finset.range n) fun i _ => hU i
  have hmono : Monotone S :=
    monotone_nat_of_le_succ fun n ω => by
      simp only [S, Finset.sum_range_succ, Pi.add_apply]
      exact le_self_add
  have hsum : Measurable (fun ω => ∑' n, U n ω) := Measurable.tsum hU
  have hl (ω : Ω) : (∑' n, U n ω) ^ p = ⨆ n, (S n ω) ^ p := by
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_rpow_of_pos hp₀]
    simp only [S, Finset.sum_apply]
  rw [eLpNorm_ofReal_eq_lintegral hsum.aestronglyMeasurable hp₀]
  simp only [enorm_eq_self, hl]
  rw [lintegral_iSup (fun n => (hS n).pow_const p)
      (fun _ _ hab ω => ENNReal.rpow_le_rpow (hmono hab ω) hp₀.le),
      ENNReal.iSup_rpow_of_pos (inv_pos.2 hp₀)]
  apply iSup_le
  intro n
  calc
    _ = eLpNorm (S n) q P := by
      rw [eLpNorm_ofReal_eq_lintegral (hS n).aestronglyMeasurable hp₀]
      simp only [enorm_eq_self]
    _ ≤ _ := (eLpNorm_sum_le (s := Finset.range n) (f := U) hq).trans (sum_le_tsum _)

/-- A sum of weighted finite suprema has a moment bound from the individual moments. -/
theorem eLpNorm_tsum_weighted_iSup_ennreal_le
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {D : ∀ n, ι n → Ω → ℝ≥0∞}
    (hD : ∀ n i, Measurable (D n i)) {p : ℝ} (hp : 1 ≤ p)
    (a B : ℕ → ℝ≥0∞) (ha : ∀ n, a n ≠ ∞)
    (hB : ∀ n i, eLpNorm (D n i) (ENNReal.ofReal p) P ≤ B n) :
    eLpNorm (fun ω => ∑' n, a n * ⨆ i, D n i ω) (ENNReal.ofReal p) P ≤
      ∑' n, a n * ((Fintype.card (ι n) : ℝ≥0∞) ^ p⁻¹ * B n) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  let U (n : ℕ) (ω : Ω) := ⨆ i, D n i ω
  have hU (n : ℕ) : Measurable (U n) := Measurable.iSup (hD n)
  have hV (n : ℕ) : Measurable (fun ω => a n * U n ω) :=
    measurable_const.mul (hU n)
  have hSup (n : ℕ) :
      eLpNorm (U n) (ENNReal.ofReal p) P ≤ (Fintype.card (ι n) : ℝ≥0∞) ^ p⁻¹ * B n := by
    simpa only [U, enorm_eq_self] using
      (eLpNorm_iSup_enorm_le (fun i => (hD n i).stronglyMeasurable) hp₀ (hB n))
  have hWeight (n : ℕ) :
      eLpNorm (fun ω => a n * U n ω) (ENNReal.ofReal p) P =
        a n * eLpNorm (U n) (ENNReal.ofReal p) P := by
    rw [eLpNorm_ofReal_eq_lintegral (hV n).aestronglyMeasurable hp₀,
      eLpNorm_ofReal_eq_lintegral (hU n).aestronglyMeasurable hp₀]
    simp only [enorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hp₀.le]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp₀.le (ha n)),
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp₀.le), ENNReal.rpow_rpow_inv hp₀.ne']
  refine (eLpNorm_ennreal_tsum_le hV hp).trans (tsum_le_tsum fun n => ?_)
  rw [hWeight n]
  gcongr
  exact hSup n

/-- Chaining on finite grids for an arbitrary family in a normed group, with moment bounds
stated directly on the dyadic edges. Each point at a finer level has a parent at the
previous level. -/
theorem eLpNorm_iSup_grid_sub_le {E : Type*} [NormedAddCommGroup E]
    {A : Type*} {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {X : A → Ω → E}
    (hX : ∀ x, StronglyMeasurable (X x)) (a : A)
    (g : ∀ n, ι n → A) (parent : ∀ n, ι (n + 1) → ι n)
    {p : ℝ} (hp : 1 ≤ p) (B : ℕ → ℝ≥0∞)
    (hbase : ∀ i, eLpNorm (fun ω => X (g 0 i) ω - X a ω) (ENNReal.ofReal p) P ≤ B 0)
    (hstep : ∀ n i, eLpNorm (fun ω => X (g (n + 1) i) ω - X (g n (parent n i)) ω)
      (ENNReal.ofReal p) P ≤ B (n + 1)) :
    eLpNorm (fun ω => ⨆ n, ⨆ i, ‖X (g n i) ω - X a ω‖ₑ) (ENNReal.ofReal p) P ≤
      ∑' n, (Fintype.card (ι n) : ℝ≥0∞) ^ p⁻¹ * B n := by
  let D : (n : ℕ) → ι n → Ω → E
    | 0, i => fun ω => X (g 0 i) ω - X a ω
    | n + 1, i => fun ω => X (g (n + 1) i) ω - X (g n (parent n i)) ω
  let U (n : ℕ) (ω : Ω) := ⨆ i, ‖D n i ω‖ₑ
  have hD (n : ℕ) (i : ι n) : Measurable (fun ω => ‖D n i ω‖ₑ) := by
    cases n with
    | zero => exact ((hX _).sub (hX _)).enorm
    | succ n => exact ((hX _).sub (hX _)).enorm
  have hU (n : ℕ) : Measurable (U n) := Measurable.iSup (hD n)
  have hb (n : ℕ) :
      eLpNorm (U n) (ENNReal.ofReal p) P ≤ (Fintype.card (ι n) : ℝ≥0∞) ^ p⁻¹ * B n := by
    cases n with
    | zero =>
      exact eLpNorm_iSup_enorm_le (fun _ => (hX _).sub (hX _))
        (by linarith) hbase
    | succ n =>
      exact eLpNorm_iSup_enorm_le (fun _ => (hX _).sub (hX _))
        (by linarith) (hstep n)
  have hpoint (ω : Ω) (n : ℕ) (i : ι n) :
      ‖X (g n i) ω - X a ω‖ₑ ≤ ∑ k ∈ Finset.range (n + 1), U k ω := by
    induction n with
    | zero =>
      rw [Finset.sum_range_one]
      exact le_iSup (fun i => ‖D 0 i ω‖ₑ) i
    | succ n ih =>
      rw [Finset.sum_range_succ]
      calc
        _ = ‖(X (g (n + 1) i) ω - X (g n (parent n i)) ω) +
            (X (g n (parent n i)) ω - X a ω)‖ₑ := by rw [sub_add_sub_cancel]
        _ ≤ _ := by
          refine (enorm_add_le _ _).trans ?_
          exact add_le_add (le_iSup (fun i => ‖D (n + 1) i ω‖ₑ) i) (ih (parent n i))
            |>.trans_eq (add_comm _ _)
  have hs : Measurable (fun ω => ⨆ n, ⨆ i, ‖X (g n i) ω - X a ω‖ₑ) :=
    Measurable.iSup fun n => Measurable.iSup fun i => ((hX _).sub (hX _)).enorm
  calc
    _ ≤ eLpNorm (fun ω => ∑' n, U n ω) (ENNReal.ofReal p) P := by
      apply eLpNorm_mono_enorm hs.aestronglyMeasurable
      intro ω
      simp only [enorm_eq_self]
      exact iSup_le fun n => iSup_le fun i => (hpoint ω n i).trans (sum_le_tsum _)
    _ ≤ _ := (eLpNorm_ennreal_tsum_le hU hp).trans (tsum_le_tsum hb)

/-- The grid bound controls the full parameter supremum of any a.s. continuous version.
The supremum is almost everywhere strongly measurable, by agreement with the supremum over
the countable dense grids. -/
theorem eLpNorm_iSup_continuous_grid_sub_le {E : Type*} [NormedAddCommGroup E]
    {A : Type*} [TopologicalSpace A] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {X V : A → Ω → E} (hX : ∀ x, StronglyMeasurable (X x)) (a : A)
    (g : ∀ n, ι n → A) (parent : ∀ n, ι (n + 1) → ι n)
    (hd : DenseRange (fun z : Σ n, ι n => g z.1 z.2))
    (hc : ∀ᵐ ω ∂P, Continuous (fun x => V x ω))
    (he : ∀ x, V x =ᵐ[P] X x)
    {p : ℝ} (hp : 1 ≤ p) (B : ℕ → ℝ≥0∞)
    (hbase : ∀ i, eLpNorm (fun ω => X (g 0 i) ω - X a ω) (ENNReal.ofReal p) P ≤ B 0)
    (hstep : ∀ n i, eLpNorm (fun ω => X (g (n + 1) i) ω - X (g n (parent n i)) ω)
      (ENNReal.ofReal p) P ≤ B (n + 1)) :
    AEStronglyMeasurable (fun ω => ⨆ x, ‖V x ω - V a ω‖ₑ) P ∧
      eLpNorm (fun ω => ⨆ x, ‖V x ω - V a ω‖ₑ) (ENNReal.ofReal p) P ≤
        ∑' n, (Fintype.card (ι n) : ℝ≥0∞) ^ p⁻¹ * B n := by
  let M (ω : Ω) := ⨆ n, ⨆ i, ‖X (g n i) ω - X a ω‖ₑ
  have hM : Measurable M := by
    apply Measurable.iSup
    intro n
    apply Measurable.iSup
    intro i
    exact ((hX (g n i)).sub (hX a)).enorm
  have hjoint : ∀ᵐ ω ∂P, ∀ n i, V (g n i) ω = X (g n i) ω :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun i => he (g n i)
  have hEq : (fun ω => ⨆ x, ‖V x ω - V a ω‖ₑ) =ᵐ[P] M := by
    filter_upwards [hc, he a, hjoint] with ω hω ha hj
    apply le_antisymm
    · apply iSup_le
      intro x
      have hclosed : IsClosed {x | ‖V x ω - V a ω‖ₑ ≤ M ω} :=
        isClosed_le (continuous_enorm.comp (hω.sub continuous_const)) continuous_const
      apply closure_minimal _ hclosed (hd x)
      rintro _ ⟨⟨n, i⟩, rfl⟩
      change ‖V (g n i) ω - V a ω‖ₑ ≤ M ω
      rw [hj n i, ha]
      exact le_iSup_of_le n (le_iSup (fun i => ‖X (g n i) ω - X a ω‖ₑ) i)
    · apply iSup_le
      intro n
      apply iSup_le
      intro i
      change V a ω = X a ω at ha
      rw [← hj n i, ← ha]
      exact le_iSup (fun x => ‖V x ω - V a ω‖ₑ) (g n i)
  have hS := hM.aestronglyMeasurable.congr hEq.symm
  refine ⟨hS, ?_⟩
  have hn := eLpNorm_congr_enorm_ae (p := ENNReal.ofReal p) hS hM.aestronglyMeasurable
    (hEq.mono fun _ h => congrArg enorm h)
  rw [hn]
  exact eLpNorm_iSup_grid_sub_le hX a g parent hp B hbase hstep

/-- The moment of the maximum of finitely many nonnegative random variables is controlled
by their common moment bound times the cardinality factor. -/
theorem eLpNorm_iSup_ennreal_le {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ≥0∞}
    (hX : ∀ i, AEStronglyMeasurable (X i) P) {p : ℝ} (hp : 0 < p) {B : ℝ≥0∞}
    (hB : ∀ i, eLpNorm (X i) (ENNReal.ofReal p) P ≤ B) :
    AEStronglyMeasurable (fun ω => ⨆ i, X i ω) P ∧
      eLpNorm (fun ω => ⨆ i, X i ω) (ENNReal.ofReal p) P ≤
        (Fintype.card ι : ℝ≥0∞) ^ p⁻¹ * B := by
  let Y (i : ι) := (hX i).mk (X i)
  have hY (i : ι) : StronglyMeasurable (Y i) := (hX i).stronglyMeasurable_mk
  have he : ∀ᵐ ω ∂P, ∀ i, X i ω = Y i ω := ae_all_iff.2 fun i => (hX i).ae_eq_mk
  have hsup : (fun ω => ⨆ i, X i ω) =ᵐ[P] fun ω => ⨆ i, Y i ω := by
    filter_upwards [he] with ω hω using congrArg iSup (funext hω)
  refine ⟨(Measurable.iSup fun i => (hY i).measurable).aestronglyMeasurable.congr hsup.symm, ?_⟩
  rw [eLpNorm_congr_ae hsup]
  simpa only [enorm_eq_self] using eLpNorm_iSup_enorm_le hY hp
    (fun i => (eLpNorm_congr_ae (hX i).ae_eq_mk).ge.trans (hB i))

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Y} [IsProbabilityMeasure P]

/-- A bound on the Hilbert space norm of the deterministic row differences
transfers directly to every real stochastic moment order at least two. -/
theorem IsCylindricalWiener.eLpNorm_sub_cylindricalVectorIntegral_le_of_rowBound
    (hW : IsCylindricalWiener 𝓕 P W)
    (F G : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    {p R : ℝ} (hp : 2 ≤ p) (hR : Real.sqrt (∑ j, ‖F j - G j‖ ^ 2) ≤ R) :
    eLpNorm (fun ω => hW.cylindricalVectorIntegral F ω - hW.cylindricalVectorIntegral G ω)
      (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Real.sqrt (p + 2) * R) := by
  refine (hW.eLpNorm_sub_cylindricalVectorIntegral_le_trace_add_two F G hp).trans ?_
  rw [Real.sqrt_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg _))

/-- Chaining on finite grids. Each point at a finer level has a parent at
the previous level. The right side sums the edge radii multiplied by the
number of edges to the power `1/p`, including the coarsest level. -/
theorem IsCylindricalWiener.eLpNorm_iSup_cylindricalVectorIntegral_sub_le
    (hW : IsCylindricalWiener 𝓕 P W) {A : Type*} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (F : A → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y) (a : A)
    (g : ∀ n, ι n → A) (parent : ∀ n, ι (n + 1) → ι n)
    {p : ℝ} (hp : 2 ≤ p) (R : ℕ → ℝ)
    (hbase : ∀ i, Real.sqrt (∑ j, ‖F (g 0 i) j - F a j‖ ^ 2) ≤ R 0)
    (hstep : ∀ n i, Real.sqrt (∑ j, ‖F (g (n + 1) i) j - F (g n (parent n i)) j‖ ^ 2) ≤ R (n + 1)) :
    eLpNorm (fun ω => ⨆ n, ⨆ i, ‖hW.cylindricalVectorIntegral (F (g n i)) ω -
          hW.cylindricalVectorIntegral (F a) ω‖ₑ) (ENNReal.ofReal p) P ≤
      ∑' n, (Fintype.card (ι n) : ℝ≥0∞) ^ p⁻¹ * ENNReal.ofReal (Real.sqrt (p + 2) * R n) :=
  eLpNorm_iSup_grid_sub_le (X := fun x => hW.cylindricalVectorIntegral (F x))
    (fun x => hW.stronglyMeasurable_cylindricalVectorIntegral (F x)) a g parent
    (le_trans one_le_two hp) (fun n => ENNReal.ofReal (Real.sqrt (p + 2) * R n))
    (fun i => hW.eLpNorm_sub_cylindricalVectorIntegral_le_of_rowBound _ _ hp (hbase i))
    (fun n i => hW.eLpNorm_sub_cylindricalVectorIntegral_le_of_rowBound _ _ hp (hstep n i))

/-- The countable-grid bound also controls the full parameter supremum
of any continuous modification. Its supremum is almost everywhere strongly
measurable, by agreement with the supremum over the countable grids. -/
theorem IsCylindricalWiener.eLpNorm_iSup_continuous_cylindricalVectorIntegral_sub_le
    (hW : IsCylindricalWiener 𝓕 P W) {A : Type*} [TopologicalSpace A]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (F : A → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y) (a : A)
    (g : ∀ n, ι n → A) (parent : ∀ n, ι (n + 1) → ι n)
    (hd : DenseRange (fun z : Σ n, ι n => g z.1 z.2))
    (V : A → Ω → Y) (hc : ∀ᵐ ω ∂P, Continuous (fun x => V x ω))
    (he : ∀ x, V x =ᵐ[P] hW.cylindricalVectorIntegral (F x))
    {p : ℝ} (hp : 2 ≤ p) (R : ℕ → ℝ)
    (hbase : ∀ i, Real.sqrt (∑ j, ‖F (g 0 i) j - F a j‖ ^ 2) ≤ R 0)
    (hstep : ∀ n i, Real.sqrt (∑ j, ‖F (g (n + 1) i) j - F (g n (parent n i)) j‖ ^ 2) ≤ R (n + 1)) :
    AEStronglyMeasurable (fun ω => ⨆ x, ‖V x ω - V a ω‖ₑ) P ∧
      eLpNorm (fun ω => ⨆ x, ‖V x ω - V a ω‖ₑ) (ENNReal.ofReal p) P ≤
        ∑' n, (Fintype.card (ι n) : ℝ≥0∞) ^ p⁻¹ * ENNReal.ofReal (Real.sqrt (p + 2) * R n) :=
  eLpNorm_iSup_continuous_grid_sub_le (X := fun x => hW.cylindricalVectorIntegral (F x)) (V := V)
    (fun x => hW.stronglyMeasurable_cylindricalVectorIntegral (F x)) a g parent hd hc he
    (le_trans one_le_two hp) (fun n => ENNReal.ofReal (Real.sqrt (p + 2) * R n))
    (fun i => hW.eLpNorm_sub_cylindricalVectorIntegral_le_of_rowBound _ _ hp (hbase i))
    (fun n i => hW.eLpNorm_sub_cylindricalVectorIntegral_le_of_rowBound _ _ hp (hstep n i))


/-- Coordinatewise dyadic grid for the unit box, with both endpoints included. -/
@[expose] noncomputable def dyadicBoxPoint {d : ℕ} (n : ℕ)
    (i : Fin d → Fin (2 ^ n + 1)) : Fin d → unitInterval :=
  fun j => dyadicTime n (i j) (Nat.le_of_lt_succ (i j).isLt)

private def dyadicBoxParent {d : ℕ} (n : ℕ) (i : Fin d → Fin (2 ^ (n + 1) + 1)) :
    Fin d → Fin (2 ^ n + 1) := fun j => ⟨(i j : ℕ) / 2, by
  have hi : (i j : ℕ) < 2 ^ n * 2 + 1 :=
    (i j).isLt.trans_le (le_of_eq (congrArg (· + 1) (pow_succ 2 n)))
  omega⟩

private theorem dist_dyadicBoxPoint_parent_le {d : ℕ} (n : ℕ)
    (i : Fin d → Fin (2 ^ (n + 1) + 1)) :
    dist (dyadicBoxPoint (n + 1) i) (dyadicBoxPoint n (dyadicBoxParent n i)) ≤
      (2 : ℝ)⁻¹ ^ (n + 1) := by
  apply (dist_pi_le_iff (by positivity)).2
  intro j
  let u : ℕ := i j
  let q : ℕ := u / 2
  rw [Subtype.dist_eq, Real.dist_eq]
  change |(u : ℝ) / (2 : ℝ) ^ (n + 1) - (q : ℝ) / (2 : ℝ) ^ n| ≤ _
  have he : (u : ℝ) - 2 * (q : ℝ) = ((u % 2 : ℕ) : ℝ) := by
    have h := congrArg (fun v : ℕ => (v : ℝ)) (Nat.mod_add_div u 2)
    push_cast at h
    change ((u % 2 : ℕ) : ℝ) + 2 * (q : ℝ) = u at h
    linarith
  rw [show (q : ℝ) / (2 : ℝ) ^ n = (2 * (q : ℝ)) / (2 : ℝ) ^ (n + 1) by
    rw [pow_succ']; exact (mul_div_mul_left _ _ (by norm_num)).symm,
    ← sub_div, he, abs_of_nonneg (by positivity), inv_pow, ← one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt u (by decide : 0 < 2))

private theorem dist_unitBox_le_one {d : ℕ} (x y : Fin d → unitInterval) : dist x y ≤ 1 := by
  apply (dist_pi_le_iff zero_le_one).2
  intro j
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  exact ⟨by linarith [(x j).2.1, (y j).2.2], by linarith [(x j).2.2, (y j).2.1]⟩

/-- The coordinatewise dyadic grids are dense in the unit box. -/
theorem denseRange_dyadicBoxPoint (d : ℕ) :
    DenseRange (fun z : Σ n : ℕ, Fin d → Fin (2 ^ n + 1) => dyadicBoxPoint z.1 z.2) := by
  intro x
  let i (n : ℕ) (j : Fin d) : Fin (2 ^ n + 1) :=
    ⟨⌊(2 : ℝ) ^ n * (x j : ℝ)⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (by
      push_cast
      exact mul_le_of_le_one_right (by positivity) (x j).2.2))⟩
  have hb (n : ℕ) : dist (dyadicBoxPoint n (i n)) x ≤ (2 : ℝ)⁻¹ ^ n := by
    apply (dist_pi_le_iff (by positivity)).2
    intro j
    set a := (2 : ℝ) ^ n
    set u := (x j : ℝ)
    have ha : 0 < a := by unfold a; positivity
    let z := ⌊a * u⌋₊
    have hlo : (z : ℝ) ≤ a * u := Nat.floor_le (mul_nonneg ha.le (x j).2.1)
    have hhi : a * u < (z : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(z : ℝ) / a - u| ≤ (2 : ℝ)⁻¹ ^ n
    have hzu : (z : ℝ) / a ≤ u := (div_le_iff₀ ha).2 (by simpa only [mul_comm] using hlo)
    rw [abs_of_nonpos (sub_nonpos.2 hzu), neg_sub, inv_pow, ← one_div]
    change u - (z : ℝ) / a ≤ 1 / a
    apply (le_div_iff₀ ha).2
    rw [sub_mul, div_mul_cancel₀ _ ha.ne']
    linarith only [hhi, mul_comm u a]
  have hlim : Tendsto (fun n => dyadicBoxPoint n (i n)) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) hb
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  exact mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ⟨⟨n, i n⟩, rfl⟩)

private theorem dyadicBox_card_rpow_mul (d n : ℕ) {p γ : ℝ} (hp : 0 < p) :
    (Fintype.card (Fin d → Fin (2 ^ n + 1)) : ℝ≥0∞) ^ p⁻¹ *
        ((2 : ℝ≥0∞)⁻¹ ^ n) ^ γ ≤
      (2 : ℝ≥0∞) ^ ((d : ℝ) / p) * ((2 : ℝ≥0∞) ^ ((d : ℝ) / p - γ)) ^ n := by
  have hc : Fintype.card (Fin d → Fin (2 ^ n + 1)) ≤ (2 ^ (n + 1)) ^ d := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    apply pow_le_pow_left'
    rw [pow_succ]
    have : 1 ≤ (2 : ℕ) ^ n := one_le_pow₀ (by norm_num)
    omega
  have hC : (((2 : ℝ≥0∞) ^ (n + 1)) ^ d) ^ p⁻¹ =
      ((2 : ℝ≥0∞) ^ ((d : ℝ) / p)) ^ (n + 1) := by
    rw [← pow_mul, Nat.mul_comm (n + 1) d, ← ENNReal.rpow_natCast_mul,
      Nat.cast_mul, mul_right_comm (d : ℝ), ENNReal.rpow_mul_natCast, div_eq_mul_inv]
  have he : ((2 : ℝ≥0∞)⁻¹ ^ n) ^ γ = ((2 : ℝ≥0∞) ^ (-γ)) ^ n := by
    rw [← ENNReal.rpow_natCast_mul, mul_comm (n : ℝ) γ, ENNReal.rpow_mul_natCast,
      ENNReal.inv_rpow, ENNReal.rpow_neg]
  calc
    _ ≤ (((2 : ℝ≥0∞) ^ (n + 1)) ^ d) ^ p⁻¹ * ((2 : ℝ≥0∞)⁻¹ ^ n) ^ γ := by
      exact mul_le_mul_left (ENNReal.rpow_le_rpow (by exact_mod_cast hc) (inv_nonneg.2 hp.le)) _
    _ = _ := by
      rw [hC, he, pow_succ', mul_assoc, ← mul_pow,
        ← ENNReal.rpow_add _ _ (by norm_num) (by simp), sub_eq_add_neg]

omit [IsProbabilityMeasure P] in
/-- Quantitative supremum bound over the unit box for an a.s. continuous version `V` of a
strongly measurable family `X` with Hölder increment moments in `L^p`. The geometric
factor is finite as soon as the moment order times the Hölder exponent exceeds the
parameter dimension. -/
theorem eLpNorm_iSup_continuous_unitBox_sub_le {E : Type*} [NormedAddCommGroup E] {d : ℕ}
    (X V : (Fin d → unitInterval) → Ω → E) (a : Fin d → unitInterval)
    (hX : ∀ x, StronglyMeasurable (X x))
    (hc : ∀ᵐ ω ∂P, Continuous (fun x => V x ω)) (he : ∀ x, V x =ᵐ[P] X x)
    {p γ C : ℝ} (hp : 1 ≤ p) (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (hmom : ∀ x y, eLpNorm (fun ω => X x ω - X y ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (C * dist x y ^ γ)) :
    AEStronglyMeasurable (fun ω => ⨆ x, ‖V x ω - V a ω‖ₑ) P ∧
      eLpNorm (fun ω => ⨆ x, ‖V x ω - V a ω‖ₑ) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal C * (2 : ℝ≥0∞) ^ ((d : ℝ) / p) *
          (1 - (2 : ℝ≥0∞) ^ ((d : ℝ) / p - γ))⁻¹ := by
  have hbase (i : Fin d → Fin (2 ^ 0 + 1)) :
      eLpNorm (fun ω => X (dyadicBoxPoint 0 i) ω - X a ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (C * ((2 : ℝ)⁻¹ ^ 0) ^ γ) := by
    refine (hmom _ _).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC))
    simpa only [pow_zero, Real.one_rpow] using
      Real.rpow_le_rpow dist_nonneg (dist_unitBox_le_one (dyadicBoxPoint 0 i) a) hγ
  have hstep (n : ℕ) (i : Fin d → Fin (2 ^ (n + 1) + 1)) :
      eLpNorm (fun ω => X (dyadicBoxPoint (n + 1) i) ω -
        X (dyadicBoxPoint n (dyadicBoxParent n i)) ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (C * ((2 : ℝ)⁻¹ ^ (n + 1)) ^ γ) :=
    (hmom _ _).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (dist_dyadicBoxPoint_parent_le n i) hγ) hC))
  obtain ⟨hm, hb⟩ := eLpNorm_iSup_continuous_grid_sub_le hX a
    dyadicBoxPoint dyadicBoxParent (denseRange_dyadicBoxPoint d) hc he hp
    (fun n => ENNReal.ofReal (C * ((2 : ℝ)⁻¹ ^ n) ^ γ)) hbase hstep
  refine ⟨hm, hb.trans ?_⟩
  calc
    _ ≤ ∑' n, (ENNReal.ofReal C * (2 : ℝ≥0∞) ^ ((d : ℝ) / p)) *
        ((2 : ℝ≥0∞) ^ ((d : ℝ) / p - γ)) ^ n := by
      apply tsum_le_tsum
      intro n
      have hR : ENNReal.ofReal (C * ((2 : ℝ)⁻¹ ^ n) ^ γ) =
          ENNReal.ofReal C * ((2 : ℝ≥0∞)⁻¹ ^ n) ^ γ := by
        rw [ENNReal.ofReal_mul hC,
          ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hγ, ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      dsimp only
      rw [hR, mul_left_comm ((Fintype.card (Fin d → Fin (2 ^ n + 1)) : ℝ≥0∞) ^ p⁻¹),
        mul_assoc (ENNReal.ofReal C)]
      exact mul_le_mul_right (dyadicBox_card_rpow_mul d n (by linarith)) _
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

omit [IsProbabilityMeasure P] in
/-- An absolute supremum bound on the unit box, obtained by adding the moment at one
base point to the bound for the centered process. -/
theorem eLpNorm_iSup_continuous_unitBox_le {E : Type*} [NormedAddCommGroup E] {d : ℕ}
    (X V : (Fin d → unitInterval) → Ω → E) (a : Fin d → unitInterval)
    (hX : ∀ x, StronglyMeasurable (X x))
    (hc : ∀ᵐ ω ∂P, Continuous (fun x => V x ω)) (he : ∀ x, V x =ᵐ[P] X x)
    {p γ C : ℝ} (hp : 1 ≤ p) (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (hmom : ∀ x y, eLpNorm (X x - X y) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (C * dist x y ^ γ)) :
    AEStronglyMeasurable (fun ω => ⨆ x, ‖V x ω‖ₑ) P ∧
      eLpNorm (fun ω => ⨆ x, ‖V x ω‖ₑ) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal C * (2 : ℝ≥0∞) ^ ((d : ℝ) / p) *
          (1 - (2 : ℝ≥0∞) ^ ((d : ℝ) / p - γ))⁻¹ + eLpNorm (X a) (ENNReal.ofReal p) P := by
  let M (ω : Ω) := ⨆ n, ⨆ i, ‖X (dyadicBoxPoint (d := d) n i) ω‖ₑ
  have hm : Measurable M := Measurable.iSup fun n => Measurable.iSup fun i => (hX _).enorm
  have hd : ∀ᵐ ω ∂P, ∀ n (i : Fin d → Fin (2 ^ n + 1)),
      V (dyadicBoxPoint n i) ω = X (dyadicBoxPoint n i) ω :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun i => he (dyadicBoxPoint n i)
  have hEq : (fun ω => ⨆ x, ‖V x ω‖ₑ) =ᵐ[P] M := by
    filter_upwards [hc, hd] with ω hω hgrid
    apply le_antisymm
    · apply iSup_le
      intro x
      have hclosed : IsClosed {x | ‖V x ω‖ₑ ≤ M ω} :=
        isClosed_le (continuous_enorm.comp hω) continuous_const
      apply closure_minimal _ hclosed (denseRange_dyadicBoxPoint d x)
      rintro _ ⟨⟨n, i⟩, rfl⟩
      change ‖V (dyadicBoxPoint n i) ω‖ₑ ≤ M ω
      rw [hgrid n i]
      exact le_iSup_of_le n (le_iSup (fun i => ‖X (dyadicBoxPoint n i) ω‖ₑ) i)
    · apply iSup_le
      intro n
      apply iSup_le
      intro i
      rw [← hgrid n i]
      exact le_iSup (fun x => ‖V x ω‖ₑ) (dyadicBoxPoint n i)
  have hsup := hm.aestronglyMeasurable.congr hEq.symm
  have hbound := (eLpNorm_iSup_continuous_unitBox_sub_le X V a hX hc he hp hγ hC hmom).2
  have ha := (hX a).aestronglyMeasurable.congr (he a).symm
  refine ⟨hsup, (eLpNorm_mono_enorm
    (g := (fun ω => ⨆ x, ‖V x ω - V a ω‖ₑ) + (fun ω => ‖V a ω‖ₑ)) hsup ?_).trans ?_⟩
  · intro ω
    simp only [enorm_eq_self, Pi.add_apply]
    apply iSup_le
    intro x
    calc
      _ = ‖(V x ω - V a ω) + V a ω‖ₑ := by rw [sub_add_cancel]
      _ ≤ _ := (enorm_add_le _ _).trans
        (add_le_add (le_iSup (fun x => ‖V x ω - V a ω‖ₑ) x) le_rfl)
  · have hp' : 1 ≤ ENNReal.ofReal p := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
    refine (eLpNorm_add_le hp').trans (add_le_add hbound ?_)
    rw [eLpNorm_enorm _ ha, eLpNorm_congr_ae (he a)]

/-- A deterministic Hölder bound in the row covariance metric gives a
quantitative supremum bound over the unit box for a continuous modification.
The geometric factor is finite as soon as the moment order times the
Hölder exponent exceeds the parameter dimension. -/
theorem IsCylindricalWiener.eLpNorm_iSup_unitBox_cylindricalVectorIntegral_sub_le
    (hW : IsCylindricalWiener 𝓕 P W) (d : ℕ)
    (F : (Fin d → unitInterval) → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (a : Fin d → unitInterval)
    (V : (Fin d → unitInterval) → Ω → Y) (hc : ∀ᵐ ω ∂P, Continuous (fun x => V x ω))
    (he : ∀ x, V x =ᵐ[P] hW.cylindricalVectorIntegral (F x))
    {p γ C : ℝ} (hp : 2 ≤ p) (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (hrow : ∀ x y, Real.sqrt (∑ j, ‖F x j - F y j‖ ^ 2) ≤ C * dist x y ^ γ) :
    AEStronglyMeasurable (fun ω => ⨆ x, ‖V x ω - V a ω‖ₑ) P ∧
      eLpNorm (fun ω => ⨆ x, ‖V x ω - V a ω‖ₑ) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Real.sqrt (p + 2) * C) * (2 : ℝ≥0∞) ^ ((d : ℝ) / p) *
          (1 - (2 : ℝ≥0∞) ^ ((d : ℝ) / p - γ))⁻¹ :=
  eLpNorm_iSup_continuous_unitBox_sub_le (C := Real.sqrt (p + 2) * C)
    (fun x => hW.cylindricalVectorIntegral (F x)) V a
    (fun x => hW.stronglyMeasurable_cylindricalVectorIntegral (F x)) hc he
    (le_trans one_le_two hp) hγ (mul_nonneg (Real.sqrt_nonneg _) hC)
    (fun x y =>
      (hW.eLpNorm_sub_cylindricalVectorIntegral_le_of_rowBound _ _ hp (hrow x y)).trans_eq
        (congrArg ENNReal.ofReal (mul_assoc _ _ _).symm))


/-- The moving-window power estimate supplies the covariance metric and
hence the Gaussian increment moment estimates for the actual closed rows. -/
theorem IsCylindricalWiener.exists_eLpNorm_sub_cylindricalVectorIntegral_varyingWindows_le
    (hW : IsCylindricalWiener 𝓕 P W) {X : Type*} [PseudoMetricSpace X] {T : ℝ}
    (l u : X → Icc (0 : ℝ) T) (hlu : ∀ x, (l x : ℝ) ≤ u x)
    (K : X → ℝ → Torus2 → Y →L[ℝ] Y)
    (F : X → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (A₁ A₂ B D R : ℝ≥0) (hl : LipschitzWith A₁ l) (hu : LipschitzWith A₂ u)
    (hR : ∀ x y : X, edist x y ≤ (R : ℝ≥0∞)) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ < 1 / 2)
    (hF : ∀ x j, (F x j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (K x) j (l x) (u x))
    (hK : ∀ x, ∀ s ∈ Ioc (l x : ℝ) (u x : ℝ), ∀ z, ‖K x s z‖ ≤ (B : ℝ) * s ^ (-γ))
    (hD : ∀ x y, ∀ s ∈ Ioc (max (l x : ℝ) (l y : ℝ)) (min (u x : ℝ) (u y : ℝ)),
      ∀ z, ‖K x s z - K y s z‖ ≤ (D : ℝ) * dist x y * s ^ (-γ)) :
    ∃ C : ℝ≥0,
      (∀ x y, Real.sqrt (∑ j, ‖F x j - F y j‖ ^ 2) ≤ (C : ℝ) * dist x y ^ (1 / 2 - γ)) ∧
      ∀ (p : ℝ), 2 ≤ p → ∀ x y,
        eLpNorm (fun ω => hW.cylindricalVectorIntegral (F x) ω -
          hW.cylindricalVectorIntegral (F y) ω) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Real.sqrt (p + 2) * ((C : ℝ) * dist x y ^ (1 / 2 - γ))) := by
  obtain ⟨c, hc⟩ := exists_holderWith_cylindricalKernelRows_varyingWindows_of_power
    l u hlu K F A₁ A₂ B D R hl hu hR hγ₀ hγ hF hK hD
  let d := Module.finrank ℝ Y
  let C := (Real.sqrt (d : ℝ) * (c : ℝ)).toNNReal
  have hα : 0 ≤ 1 / 2 - γ := sub_nonneg.2 hγ.le
  have htrace (x y : X) :
      Real.sqrt (∑ j, ‖F x j - F y j‖ ^ 2) ≤ (C : ℝ) * dist x y ^ (1 / 2 - γ) := by
    let q := (c : ℝ) * dist x y ^ (1 / 2 - γ)
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have hpoint (j : Fin d) : ‖F x j - F y j‖ ≤ q := by
      simpa only [dist_eq_norm, Real.coe_toNNReal _ hα, q] using (hc j).dist_le x y
    have hs : (∑ j, ‖F x j - F y j‖ ^ 2) ≤ (d : ℝ) * q ^ 2 := by
      calc
        _ ≤ ∑ _ : Fin d, q ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hpoint j) _
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      _ ≤ Real.sqrt ((d : ℝ) * q ^ 2) := Real.sqrt_le_sqrt hs
      _ = _ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hq]
        dsimp only [C, q]
        rw [Real.coe_toNNReal _ (by positivity), mul_assoc]
  exact ⟨C, htrace, fun p hp x y =>
    hW.eLpNorm_sub_cylindricalVectorIntegral_le_of_rowBound _ _ hp (htrace x y)⟩


private theorem IsCylindricalWiener.ae_cylindricalVectorIntegral_smul
    (hW : IsCylindricalWiener 𝓕 P W)
    (F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y) (c : ℝ) :
    hW.cylindricalVectorIntegral (fun j => c • F j) =ᵐ[P]
      fun ω => c • hW.cylindricalVectorIntegral F ω := by
  have hrows (j : Fin (Module.finrank ℝ Y)) :
      (hW.cylindricalIntegration (c • F j) : Ω → ℝ) =ᵐ[P]
        fun ω => c * hW.cylindricalIntegration (F j) ω := by
    rw [map_smul]
    exact Lp.coeFn_smul c _
  filter_upwards [ae_all_iff.2 hrows] with ω hω
  simp only [IsCylindricalWiener.cylindricalVectorIntegral, hω, Finset.smul_sum, smul_smul]

/-- A fixed spatially smooth kernel on a compact integration window,
multiplied by a Lipschitz function of the external parameter, gives
continuous sample paths and a box supremum bound for the frozen integral. -/
theorem IsCylindricalWiener.exists_eLpNorm_iSup_unitBox_noisePathIntegral_smul_le
    (hW : IsCylindricalWiener 𝓕 P W) (d : ℕ) {r t : ℝ≥0} (hrt : r ≤ t)
    (K : Torus2 → Y →L[ℝ] Y) (hK : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj))
    (c : (Fin d → unitInterval) → ℝ) {L : ℝ≥0} (hL : LipschitzWith L c)
    (a : Fin d → unitInterval) :
    ∃ F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ j, (F j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (fun _ => K) j r t) ∧
      let V (x : Fin d → unitInterval) (ω : Ω) :=
        noisePathIntegral (W ω) (fun _ y => c x • K y) r t
      (∀ ω, Continuous (fun x => V x ω)) ∧
      AEStronglyMeasurable (fun ω => ⨆ x, ‖V x ω - V a ω‖ₑ) P ∧
      ∀ (p : ℝ), 2 ≤ p →
        eLpNorm (fun ω => ⨆ x, ‖V x ω - V a ω‖ₑ) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Real.sqrt (p + 2) * ((L : ℝ) * Real.sqrt (∑ j, ‖F j‖ ^ 2))) *
            (2 : ℝ≥0∞) ^ ((d : ℝ) / p) * (1 - (2 : ℝ≥0∞) ^ ((d : ℝ) / p - 1))⁻¹ := by
  have hSmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => K (torusProj z.2))
      ((univ : Set ℝ) ×ˢ (univ : Set (Fin 2 → ℝ))) :=
    (hK.comp contDiff_snd).contDiffOn
  obtain ⟨F, hF, hpath⟩ :=
    hW.exists_ae_noisePathIntegral_eq_cylindricalVectorIntegral (K := fun _ => K)
      isOpen_univ hrt (subset_univ _) hSmooth
  let V (x : Fin d → unitInterval) (ω : Ω) :=
    noisePathIntegral (W ω) (fun _ y => c x • K y) r t
  have hV (x : Fin d → unitInterval) (ω : Ω) :
      V x ω = c x • noisePathIntegral (W ω) (fun _ => K) r t := by
    have h1 : noisePathIntegral (W ω) (fun _ => K) r t =
        pairKernel (W ω t) K - pairKernel (W ω r) K := by
      simpa only [one_smul, deriv_const, zero_smul, intervalIntegral.integral_zero, sub_zero] using
        noisePathIntegral_smul_of_contDiff (W ω) K hK (fun _ => (1 : ℝ)) contDiff_const r t
    rw [h1, smul_sub]
    simpa only [V, deriv_const, zero_smul, intervalIntegral.integral_zero, sub_zero] using
      noisePathIntegral_smul_of_contDiff (W ω) K hK (fun _ => c x) contDiff_const r t
  have hc (ω : Ω) : Continuous (fun x => V x ω) := by
    simp_rw [hV]
    exact hL.continuous.smul continuous_const
  have he (x : Fin d → unitInterval) :
      V x =ᵐ[P] hW.cylindricalVectorIntegral (fun j => c x • F j) := by
    filter_upwards [hpath, hW.ae_cylindricalVectorIntegral_smul F (c x)] with ω hω hs
    rw [hV, hω, hs]
  let C := (L : ℝ) * Real.sqrt (∑ j, ‖F j‖ ^ 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hrow (x y : Fin d → unitInterval) :
      Real.sqrt (∑ j, ‖c x • F j - c y • F j‖ ^ 2) ≤ C * dist x y ^ (1 : ℝ) := by
    simp only [← sub_smul, norm_smul, Real.norm_eq_abs, mul_pow, ← Finset.mul_sum,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _), Real.rpow_one]
    dsimp only [C]
    rw [← Real.dist_eq, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hL.dist_le_mul x y) (Real.sqrt_nonneg _)
  have hb (p : ℝ) (hp : 2 ≤ p) :=
    hW.eLpNorm_iSup_unitBox_cylindricalVectorIntegral_sub_le d (fun x j => c x • F j) a
      V (ae_of_all _ hc) he hp zero_le_one hC hrow
  exact ⟨F, hF, hc, (hb 2 le_rfl).1, fun p hp => (hb p hp).2⟩


/-- Above a fixed admissible moment order, the box supremum has square-root
growth with a constant independent of the moment order. -/
theorem IsCylindricalWiener.exists_eLpNorm_iSup_unitBox_cylindricalVectorIntegral_sub_le_sqrt
    (hW : IsCylindricalWiener 𝓕 P W) (d : ℕ)
    (F : (Fin d → unitInterval) → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (a : Fin d → unitInterval)
    (V : (Fin d → unitInterval) → Ω → Y) (hc : ∀ᵐ ω ∂P, Continuous (fun x => V x ω))
    (he : ∀ x, V x =ᵐ[P] hW.cylindricalVectorIntegral (F x))
    {p₀ γ C : ℝ} (hp₀ : 2 ≤ p₀) (hrate : (d : ℝ) / p₀ < γ) (hC : 0 ≤ C)
    (hrow : ∀ x y, Real.sqrt (∑ j, ‖F x j - F y j‖ ^ 2) ≤ C * dist x y ^ γ) :
    ∃ A : ℝ≥0, ∀ (p : ℝ), p₀ ≤ p →
      eLpNorm (fun ω => ⨆ x, ‖V x ω - V a ω‖ₑ) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Real.sqrt (p + 2) * C) * (A : ℝ≥0∞) := by
  let α := (d : ℝ) / p₀
  let A := (2 : ℝ≥0∞) ^ α * (1 - (2 : ℝ≥0∞) ^ (α - γ))⁻¹
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hγ : 0 ≤ γ := hα.trans hrate.le
  have hlt : (2 : ℝ≥0∞) ^ (α - γ) < 1 :=
    ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.2 hrate)
  have hA : A ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.rpow_lt_top_of_nonneg hα (by simp)).ne
    (ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hlt).ne')
  refine ⟨A.toNNReal, fun p hp => ?_⟩
  have ha : (d : ℝ) / p ≤ α := div_le_div_of_nonneg_left (by positivity) (by linarith) hp
  rw [ENNReal.coe_toNNReal hA]
  refine (hW.eLpNorm_iSup_unitBox_cylindricalVectorIntegral_sub_le d F a V hc he
    (hp₀.trans hp) hγ hC hrow).2.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right (mul_le_mul'
    (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) ha)
    (ENNReal.inv_le_inv' (tsub_le_tsub_left
      (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_sub_right ha γ)) _))) _


end YangMillsGlobal
