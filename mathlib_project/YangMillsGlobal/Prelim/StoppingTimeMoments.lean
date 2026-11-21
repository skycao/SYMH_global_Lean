module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.SuccPred.ENat
import YangMillsGlobal.Prelim.PerturbedSupermartingale
import YangMillsGlobal.Prelim.ZLemma.Step1
import YangMillsGlobal.Prelim.ZLemma.Step3
import YangMillsGlobal.Prelim.ZLemma.Step5
import YangMillsGlobal.Probability.CondLExp
import YangMillsGlobal.Probability.CondLExpRpow
import YangMillsGlobal.Probability.ConditionalStopping

/-! # Moments at physical-time crossings

Visits in unit time windows and the moment bounds of the stopping-time proposition
(`Yang-Mills_Global.tex`, L3843–4016). -/

public section

namespace YangMillsGlobal

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

universe u

/-- Internal definition of physical time at index `k` (L3897–3902).
The first increment is indexed by one. -/
@[expose] def stoppingTime_physicalTime (τ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range k, τ (i + 1) ω

/-- Internal successor identity for physical time (L3899–3901). -/
theorem stoppingTime_physicalTime_succ (τ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    stoppingTime_physicalTime τ (k + 1) ω = stoppingTime_physicalTime τ k ω + τ (k + 1) ω :=
  Finset.sum_range_succ _ _

/-- Internal measurability of physical time at index `k` with respect to `𝒢 k` (L3902). -/
theorem stoppingTime_measurable_physicalTime {𝒢 : Filtration ℕ mΩ} {τ : ℕ → Ω → ℝ}
    (hτ : ∀ k, Measurable[𝒢 (k + 1)] (τ (k + 1))) (k : ℕ) :
    Measurable[𝒢 k] (stoppingTime_physicalTime τ k) := by
  exact Finset.measurable_sum _ fun i hi =>
    (hτ i).mono (𝒢.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) le_rfl

/-- Internal event for a visit below `R` at index `k` in the half-open unit window
starting at `a` (L3918–3922). -/
@[expose] def stoppingTime_visitEvent (Z τ : ℕ → Ω → ℝ) (R a : ℝ) (k : ℕ) : Set Ω :=
  {ω | Z k ω ≤ R ∧ a ≤ stoppingTime_physicalTime τ k ω ∧ stoppingTime_physicalTime τ k ω < a + 1}

/-- Internal count of visits in a unit window, possibly infinite (L3918–3921). -/
@[expose] noncomputable def stoppingTime_visitCount (Z τ : ℕ → Ω → ℝ) (R a : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑' k, (stoppingTime_visitEvent Z τ R a k).indicator 1 ω

/-- Internal measurability of the visit event at index `k` with respect to `𝒢 k` (L3922). -/
theorem stoppingTime_measurableSet_visitEvent {𝒢 : Filtration ℕ mΩ} {Z τ : ℕ → Ω → ℝ}
    (hZ : ∀ k, Measurable[𝒢 k] (Z k)) (hτ : ∀ k, Measurable[𝒢 (k + 1)] (τ (k + 1)))
    (R a : ℝ) (k : ℕ) :
    MeasurableSet[𝒢 k] (stoppingTime_visitEvent Z τ R a k) := by
  have ht := stoppingTime_measurable_physicalTime hτ k
  exact (measurableSet_le (hZ k) measurable_const).inter
    ((measurableSet_le measurable_const ht).inter (measurableSet_lt ht measurable_const))

/-- Internal measurability of the count of visits in a unit window (L3918–3924). -/
theorem stoppingTime_measurable_visitCount {𝒢 : Filtration ℕ mΩ} {Z τ : ℕ → Ω → ℝ}
    (hZ : ∀ k, Measurable[𝒢 k] (Z k)) (hτ : ∀ k, Measurable[𝒢 (k + 1)] (τ (k + 1)))
    (R a : ℝ) : Measurable (stoppingTime_visitCount Z τ R a) :=
  Measurable.tsum fun k => measurable_one.indicator
    (𝒢.le k _ (stoppingTime_measurableSet_visitEvent hZ hτ R a k))

/-- Internal consequence of the excursion bound (L3888–3895).
Almost surely there is a return below `R` from every deterministic start. -/
theorem stoppingTime_ae_returns_below {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} {p r α R : ℝ}
    (hp : 0 < p) (hr0 : 0 < r) (hrp : r < p) (hα0 : 0 < α) (hαp : α ≤ p) (hR : 1 ≤ R)
    (hZ : ∀ k, Measurable[𝒢 k] (Z k))
    (hstep : ∀ k, ∀ᵐ ω ∂P, R < Z k ω →
      condLExp (𝒢 k) P (fun ω' => ENNReal.ofReal (Z (k + 1) ω' ^ p)) ω ≤
        ENNReal.ofReal (Z k ω ^ p - Z k ω ^ (p - α))) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, ∃ n : ℕ, Z (j + n) ω ≤ R := by
  obtain ⟨B, _, hB⟩ := zLemma_single_excursion hp hr0 hrp hα0 hαp hR
  have hγ : 0 < (p - r) / α := div_pos (sub_pos.mpr hrp) hα0
  refine ae_all_iff.mpr fun j => ?_
  let S := ⋂ n : ℕ, zAbove R Z j n
  have hS : MeasurableSet S := MeasurableSet.iInter fun n =>
    𝒢.le (j + n) _ (zLemma_step3_measurableSet_zAbove hZ j n)
  have hcond : ∀ n : ℕ, ∀ᵐ ω ∂P,
      condLExp (𝒢 j) P (S.indicator 1) ω ≤
        ENNReal.ofReal (B * Z j ω ^ p / ((n : ℝ) + 1) ^ ((p - r) / α)) := by
    intro n
    have hle : S.indicator (1 : Ω → ℝ≥0∞) ≤
        (zAbove R Z j n).indicator (fun ω => ENNReal.ofReal (Z (j + n) ω ^ r)) := by
      intro ω
      by_cases hω : ω ∈ S
      · have hn := mem_iInter.mp hω n
        have hz : 1 ≤ Z (j + n) ω := hR.trans ((mem_zAbove_iff.mp hn) n le_rfl).le
        rw [indicator_of_mem hω, indicator_of_mem hn]
        simpa only [ENNReal.ofReal_one, Pi.one_apply] using
          ENNReal.ofReal_le_ofReal (Real.one_le_rpow hz hr0.le)
      · rw [indicator_of_notMem hω]
        exact zero_le
    filter_upwards [condLExp_mono (mΩ := 𝒢 j) (P := P) (ae_of_all P hle),
      hB P 𝒢 Z hZ hstep j n] with ω hmono hbound
    exact hmono.trans (hbound.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
  have hzero : condLExp (𝒢 j) P (S.indicator 1) =ᵐ[P] 0 := by
    filter_upwards [ae_all_iff.mpr hcond] with ω hω
    have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hden := (tendsto_rpow_atTop hγ).comp hnat
    have hlim : Tendsto (fun n : ℕ =>
        ENNReal.ofReal (B * Z j ω ^ p / ((n : ℝ) + 1) ^ ((p - r) / α))) atTop (𝓝 0) :=
      (ENNReal.continuous_ofReal.tendsto' 0 0 ENNReal.ofReal_zero).comp
        ((tendsto_const_nhds (x := B * Z j ω ^ p)).div_atTop hden)
    exact le_antisymm (ge_of_tendsto' hlim hω) zero_le
  have hnull : P S = 0 := by
    rw [← lintegral_indicator_one hS, ← lintegral_condLExp (𝒢.le j) P]
    simpa using lintegral_congr_ae hzero
  have havoids : ∀ᵐ ω ∂P, ω ∉ S := ae_iff.mpr (by simpa using hnull)
  filter_upwards [havoids] with ω hω
  by_contra! hn
  exact hω (mem_iInter.mpr fun n => mem_zAbove_iff.mpr fun i _ => hn i)

/-- Internal bound on the lagged inverse moment from the next `p` moment
when `Z k ≤ R` (L3903–3911). -/
theorem stoppingTime_smallRegion_inverse_moment_le {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ mΩ} {Z τ : ℕ → Ω → ℝ} {p R A K q₁ q₂ : ℝ}
    (hp : 0 < p) (hA : 0 ≤ A) (hK : 0 ≤ K) (hq₂₀ : 0 ≤ q₂) (hq₂ : q₂ ≤ p) (k : ℕ)
    (hZ : Measurable[𝒢 (k + 1)] (Z (k + 1))) (hZ₀ : ∀ᵐ ω ∂P, 0 ≤ Z (k + 1) ω)
    (hsmall : ∀ᵐ ω ∂P, Z k ω ≤ R →
      condLExp (𝒢 k) P (fun ω' => ENNReal.ofReal (Z (k + 1) ω' ^ p)) ω ≤ ENNReal.ofReal (A ^ p))
    (hτmom : ∀ᵐ ω ∂P,
      condLExp (𝒢 k) P (fun ω' => ENNReal.ofReal (τ (k + 2) ω' ^ (-q₁))) ω ≤
        condLExp (𝒢 k) P (fun ω' => ENNReal.ofReal (Z (k + 1) ω' ^ q₂)) ω + ENNReal.ofReal K) :
    ∀ᵐ ω ∂P, Z k ω ≤ R →
      condLExp (𝒢 k) P (fun ω' => ENNReal.ofReal (τ (k + 2) ω' ^ (-q₁))) ω ≤
        ENNReal.ofReal (A ^ q₂ + K) := by
  have hmoment : ∀ᵐ ω ∂P, Z k ω ≤ R →
      condLExp (𝒢 k) P (fun ω' => ENNReal.ofReal (Z (k + 1) ω' ^ q₂)) ω ≤
        ENNReal.ofReal (A ^ q₂) := by
    rcases hq₂₀.eq_or_lt with heq | hpos
    · subst q₂
      simp only [Real.rpow_zero, ENNReal.ofReal_one]
      change ∀ᵐ ω ∂P, Z k ω ≤ R → condLExp (𝒢 k) P 1 ω ≤ 1
      rw [condLExp_one (𝒢.le k) P]
      exact ae_of_all P fun _ _ => le_rfl
    · have hθ := div_pos hpos hp
      have hpow (z : ℝ) (hz : 0 ≤ z) :
          ENNReal.ofReal (z ^ p) ^ (q₂ / p) = ENNReal.ofReal (z ^ q₂) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hz p) hθ.le,
          ← Real.rpow_mul hz, mul_div_cancel₀ q₂ hp.ne']
      have hconv := condLExp_congr_ae (mΩ := 𝒢 k) (X := fun ω =>
        ENNReal.ofReal (Z (k + 1) ω ^ p) ^ (q₂ / p)) (Y := fun ω =>
        ENNReal.ofReal (Z (k + 1) ω ^ q₂)) (hZ₀.mono fun ω hω => hpow _ hω)
      have hJ := condLExp_rpow_le (P := P) (𝒢.le k) hθ ((div_le_one hp).mpr hq₂)
        ((((hZ.mono (𝒢.le (k + 1)) le_rfl).pow_const p).ennreal_ofReal).aemeasurable)
      filter_upwards [hconv, hJ, hsmall] with ω hconvω hJω hsmallω hs
      rw [← hconvω, ← hpow A hA]
      exact hJω.trans (ENNReal.rpow_le_rpow (hsmallω hs) hθ.le)
  filter_upwards [hτmom, hmoment] with ω hτmomω hmω hs
  rw [ENNReal.ofReal_add (Real.rpow_nonneg hA _) hK]
  exact hτmomω.trans (add_le_add (hmω hs) le_rfl)

/-- Internal conditional Markov inequality for a positive random variable with an
inverse moment bound (L3912–3917). -/
theorem stoppingTime_condLExp_ge_threshold {m : MeasurableSpace Ω} {P : Measure[mΩ] Ω}
    [IsProbabilityMeasure P] (hm : m ≤ mΩ) {X : Ω → ℝ} {S : Set Ω} {q h C : ℝ}
    (hX : Measurable[mΩ] X) (hXpos : ∀ᵐ ω ∂P, 0 < X ω) (hq : 0 < q) (hh : 0 < h)
    (hhalf : h ^ q * C = 1 / 2)
    (hmom : ∀ᵐ ω ∂P, ω ∈ S →
      condLExp m P (fun ω' => ENNReal.ofReal (X ω' ^ (-q))) ω ≤ ENNReal.ofReal C) :
    ∀ᵐ ω ∂P, ω ∈ S →
      1 ≤ 2 * condLExp m P ({ω' | h ≤ X ω'}.indicator 1) ω := by
  let ambient : MeasurableSpace Ω := mΩ
  let F : Ω → ℝ≥0∞ := {ω | X ω < h}.indicator 1
  let G : Ω → ℝ≥0∞ := {ω | h ≤ X ω}.indicator 1
  let Y : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (X ω ^ (-q))
  let c := ENNReal.ofReal (h ^ q)
  have hF : Measurable[mΩ] F := measurable_one.indicator (measurableSet_lt hX measurable_const)
  have hFG : F + G = 1 := by
    ext ω
    by_cases hω : X ω < h <;> simp [F, G, hω, le_of_not_gt]
  have hle : F ≤ᵐ[P] fun ω => c * Y ω := by
    filter_upwards [hXpos] with ω hω
    by_cases hf : X ω < h
    · have hpow : 1 ≤ h ^ q * X ω ^ (-q) := by
        rw [Real.rpow_neg hω.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hω _),
          one_mul]
        exact Real.rpow_le_rpow hω.le hf.le hq.le
      simpa [F, hf, c, Y, ENNReal.ofReal_mul (Real.rpow_nonneg hh.le _)] using
        ENNReal.ofReal_le_ofReal hpow
    · simp [F, hf]
  have hmono := condLExp_mono (mΩ := m) hle
  have hscale := condLExp_smul (mΩ := m) (P := P) Y
    (hX.pow_const (-q)).ennreal_ofReal.aemeasurable c
  have hadd := condLExp_add_left (mΩ := m) (P := P) G hF.aemeasurable
  rw [hFG, condLExp_one hm P] at hadd
  filter_upwards [hmono, hscale, hadd, hmom] with ω hmonoω hscaleω haddω hmomω hSω
  have hFhalf : condLExp m P F ω ≤ ENNReal.ofReal (1 / 2) := by
    calc
      condLExp m P F ω ≤ condLExp m P (fun ω => c * Y ω) ω := hmonoω
      _ = c * condLExp m P Y ω := hscaleω
      _ ≤ c * ENNReal.ofReal C := mul_le_mul_right (hmomω hSω) c
      _ = ENNReal.ofReal (1 / 2) := by
        change ENNReal.ofReal (h ^ q) * ENNReal.ofReal C = _
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hh.le _), hhalf]
  have htwo : ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hsum : (1 : ℝ≥0∞) ≤ condLExp m P G ω + ENNReal.ofReal (1 / 2) := by
    calc
      _ = condLExp m P F ω + condLExp m P G ω := haddω
      _ = condLExp m P G ω + condLExp m P F ω := add_comm _ _
      _ ≤ _ := add_le_add le_rfl hFhalf
  rw [← htwo] at hsum
  have hGhalf := ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hsum
  change 1 ≤ 2 * condLExp m P G ω
  rw [two_mul, ← htwo]
  exact add_le_add hGhalf hGhalf

/-- Internal packing bound for the selected intervals `[t (k + 1), t (k + 2))` (L3929).
Clipping the time sequence to `[a, a + 3]` preserves each selected length and lets
the bound follow by telescoping over finite prefixes. -/
theorem stoppingTime_packing_bound {t u : ℕ → ℝ} {S : Set ℕ} {a h : ℝ} (hh : 0 < h)
    (hstep : ∀ k, t (k + 1) = t k + u k) (hu : ∀ k, 0 ≤ u k ∧ u k ≤ 1)
    (hS : ∀ k ∈ S, a ≤ t k ∧ t k < a + 1 ∧ h ≤ u (k + 1)) :
    (∑' k : ℕ, S.indicator (1 : ℕ → ℝ≥0∞) k) ≤ ENNReal.ofReal (3 / h) := by
  classical
  let b (k : ℕ) := max a (min (t (k + 1)) (a + 3))
  let d (k : ℕ) : ℝ := if k ∈ S then 1 else 0
  have hd (k : ℕ) : 0 ≤ d k := by by_cases hk : k ∈ S <;> simp [d, hk]
  have hmono (k : ℕ) : t k ≤ t (k + 1) := by rw [hstep]; exact le_add_of_nonneg_right (hu k).1
  have hbd (k : ℕ) : a ≤ b k ∧ b k ≤ a + 3 :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hdiff (k : ℕ) : h * d k ≤ b (k + 1) - b k := by
    by_cases hk : k ∈ S
    · obtain ⟨ha, hb, hl⟩ := hS k hk
      have hlo₁ := ha.trans (hmono k)
      have hlo₂ := hlo₁.trans (hmono (k + 1))
      have hhi₂ : t (k + 1 + 1) ≤ a + 3 := by
        rw [hstep (k + 1), hstep k]
        linarith [(hu k).2, (hu (k + 1)).2]
      have hhi₁ := (hmono (k + 1)).trans hhi₂
      simp only [d, ite_eq_left hk, mul_one, b, min_eq_left hhi₁, min_eq_left hhi₂,
        max_eq_right hlo₁, max_eq_right hlo₂]
      rw [hstep (k + 1)]
      linarith
    · simp only [d, ite_eq_right hk, mul_zero, sub_nonneg]
      exact max_le_max le_rfl (min_le_min (hmono (k + 1)) le_rfl)
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  have hsum : h * (∑ k ∈ Finset.range n, d k) ≤ 3 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ k ∈ Finset.range n, (b (k + 1) - b k) := Finset.sum_le_sum fun k _ => hdiff k
      _ = b n - b 0 := Finset.sum_range_sub b n
      _ ≤ 3 := by linarith [(hbd n).2, (hbd 0).1]
  have heq (k : ℕ) : S.indicator (1 : ℕ → ℝ≥0∞) k = ENNReal.ofReal (d k) := by
    by_cases hk : k ∈ S <;> simp [d, hk]
  simp_rw [heq]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hd k]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hh).mpr (by simpa [mul_comm] using hsum))

/-- Internal unit-window visit bound from a conditional success probability of at least
one half at each visit (L3918–3932). -/
theorem stoppingTime_visitCount_le {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ mΩ} {Z τ : ℕ → Ω → ℝ} {R h : ℝ} (hh : 0 < h)
    (hZ : ∀ k, Measurable[𝒢 k] (Z k)) (hτ : ∀ k, Measurable[𝒢 (k + 1)] (τ (k + 1)))
    (hτbounds : ∀ᵐ ω ∂P, ∀ k, 0 < τ (k + 1) ω ∧ τ (k + 1) ω ≤ 1)
    (hsuccess : ∀ k, ∀ᵐ ω ∂P, Z k ω ≤ R →
      1 ≤ 2 * condLExp (𝒢 k) P ({ω' | h ≤ τ (k + 2) ω'}.indicator 1) ω)
    (a : ℝ) :
    ∀ᵐ ω ∂P, condLExp (𝒢 0) P (stoppingTime_visitCount Z τ R a) ω ≤ ENNReal.ofReal (6 / h) := by
  let V := stoppingTime_visitEvent Z τ R a
  let S (k : ℕ) : Set Ω := {ω | h ≤ τ (k + 2) ω}
  let I (k : ℕ) : Ω → ℝ≥0∞ := (V k).indicator 1
  let J (k : ℕ) : Ω → ℝ≥0∞ := (V k ∩ S k).indicator 1
  have hV (k : ℕ) : MeasurableSet[𝒢 k] (V k) := stoppingTime_measurableSet_visitEvent hZ hτ R a k
  have hS (k : ℕ) : MeasurableSet (S k) :=
    measurableSet_le measurable_const ((hτ (k + 1)).mono (𝒢.le (k + 2)) le_rfl)
  have hI (k : ℕ) : Measurable (I k) := measurable_one.indicator (𝒢.le k _ (hV k))
  have hJ (k : ℕ) : Measurable (J k) :=
    measurable_one.indicator ((𝒢.le k _ (hV k)).inter (hS k))
  have hterm (k : ℕ) : condLExp (𝒢 0) P (I k) ≤ᵐ[P]
      fun ω => 2 * condLExp (𝒢 0) P (J k) ω := by
    have hj : J k = (V k).indicator ((S k).indicator 1) := (indicator_indicator _ _ _).symm
    have hpull := zLemma_step3_condLExp_indicator_ae_eq (P := P) (𝒢.le k) (hV k)
      (measurable_one.indicator (hS k)).aemeasurable
    rw [← hj] at hpull
    have hinner : I k ≤ᵐ[P] fun ω => 2 * condLExp (𝒢 k) P (J k) ω := by
      filter_upwards [hpull, hsuccess k] with ω hpullω hsuccessω
      by_cases hω : ω ∈ V k
      · simpa only [I, indicator_of_mem hω, Pi.one_apply, hpullω] using hsuccessω hω.1
      · simp [I, hω]
    have houter := condLExp_mono (mΩ := 𝒢 0) hinner
    have hscale := condLExp_smul (mΩ := 𝒢 0) (P := P) (condLExp (𝒢 k) P (J k))
      (measurable_condLExp' _ _ _).aemeasurable 2
    have htower := condLExp_condLExp_of_le (𝒢.mono (Nat.zero_le k)) (𝒢.le k) (P := P) (J k)
    filter_upwards [houter, hscale, htower] with ω houterω hscaleω htowerω
    exact houterω.trans ((show condLExp (𝒢 0) P (fun ω => 2 * condLExp (𝒢 k) P (J k) ω) ω =
      2 * condLExp (𝒢 0) P (condLExp (𝒢 k) P (J k)) ω from hscaleω).trans
        (congrArg (2 * ·) htowerω)).le
  have hpack : (∑' k, J k) ≤ᵐ[P] fun _ => ENNReal.ofReal (3 / h) := by
    filter_upwards [hτbounds] with ω hω
    let indices : Set ℕ := {k | ω ∈ V k ∩ S k}
    have heq (k : ℕ) : J k ω = indices.indicator (1 : ℕ → ℝ≥0∞) k := by
      by_cases hk : ω ∈ V k ∩ S k
      · rw [show J k ω = _ from indicator_of_mem hk _, indicator_of_mem (show k ∈ indices from hk)]
        rfl
      · rw [show J k ω = 0 from indicator_of_notMem hk _,
          indicator_of_notMem (show k ∉ indices from hk)]
    rw [ENNReal.tsum_apply]
    simp_rw [heq]
    exact stoppingTime_packing_bound (t := fun k => stoppingTime_physicalTime τ k ω) hh
      (fun k => stoppingTime_physicalTime_succ τ k ω) (fun k => ⟨(hω k).1.le, (hω k).2⟩)
      (fun k hk => ⟨hk.1.2.1, hk.1.2.2, hk.2⟩)
  have hcondpack := condLExp_mono (mΩ := 𝒢 0) hpack
  rw [condLExp_const (𝒢.le 0) P] at hcondpack
  have hsumI := condLExp_tsum (mΩ := 𝒢 0) (P := P) (fun k => (hI k).aemeasurable)
  have hsumJ := condLExp_tsum (mΩ := 𝒢 0) (P := P) (fun k => (hJ k).aemeasurable)
  have hcount : stoppingTime_visitCount Z τ R a = ∑' k, I k :=
    funext fun _ => ENNReal.tsum_apply.symm
  rw [hcount]
  filter_upwards [ae_all_iff.mpr hterm, hsumI, hsumJ, hcondpack] with ω htermω hsumIω hsumJω hpackω
  calc
    _ = ∑' k, condLExp (𝒢 0) P (I k) ω := hsumIω.trans ENNReal.tsum_apply
    _ ≤ ∑' k, 2 * condLExp (𝒢 0) P (J k) ω := tsum_le_tsum htermω
    _ = 2 * condLExp (𝒢 0) P (∑' k, J k) ω := by
      rw [ENNReal.tsum_mul_left, show condLExp (𝒢 0) P (∑' k, J k) ω = _ from
        hsumJω.trans ENNReal.tsum_apply]
    _ ≤ 2 * ENNReal.ofReal (3 / h) := mul_le_mul_right hpackω 2
    _ = ENNReal.ofReal (6 / h) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

/-- Internal crossing result from finite unit-window counts and recurring visits (L3933–3939).
Each fixed horizon is crossed almost surely. -/
theorem stoppingTime_ae_crossing_of_visitCount_le {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ mΩ} {Z τ : ℕ → Ω → ℝ} {R Cv : ℝ}
    (hZ : ∀ k, Measurable[𝒢 k] (Z k)) (hτ : ∀ k, Measurable[𝒢 (k + 1)] (τ (k + 1)))
    (hτ₀ : ∀ᵐ ω ∂P, ∀ k, 0 ≤ τ (k + 1) ω)
    (hreturn : ∀ᵐ ω ∂P, ∀ j : ℕ, ∃ n : ℕ, Z (j + n) ω ≤ R)
    (hcount : ∀ a : ℝ, ∀ᵐ ω ∂P,
      condLExp (𝒢 0) P (stoppingTime_visitCount Z τ R a) ω ≤ ENNReal.ofReal Cv)
    (T : ℝ) :
    ∀ᵐ ω ∂P, ∃ m : ℕ, 1 ≤ m ∧ T ≤ stoppingTime_physicalTime τ m ω := by
  have hfinite (a : ℕ) : ∀ᵐ ω ∂P, stoppingTime_visitCount Z τ R a ω < ∞ := by
    apply ae_lt_top (stoppingTime_measurable_visitCount hZ hτ R a)
    rw [← lintegral_condLExp (𝒢.le 0) P]
    exact ((lintegral_mono_ae (hcount a)).trans_lt (by simp)).ne
  filter_upwards [hτ₀, hreturn, ae_all_iff.mpr hfinite] with ω hτω hreturnω hfiniteω
  by_contra! hcross
  obtain ⟨N, hN⟩ := exists_nat_gt T
  let visits (a : Fin N) : Set ℕ := {k | ω ∈ stoppingTime_visitEvent Z τ R (a : ℕ) k}
  have hfin (a : Fin N) : (visits a).Finite := by
    by_contra h
    have heq (k : ℕ) : (stoppingTime_visitEvent Z τ R (a : ℕ) k).indicator (1 : Ω → ℝ≥0∞) ω =
        (visits a).indicator (1 : ℕ → ℝ≥0∞) k := by
      by_cases hk : ω ∈ stoppingTime_visitEvent Z τ R (a : ℕ) k <;> simp [visits, hk]
    have ht := hfiniteω a
    simp only [stoppingTime_visitCount, heq, ← tsum_subtype] at ht
    change (∑' _ : visits a, (1 : ℝ≥0∞)) < ∞ at ht
    rw [ENNReal.tsum_set_one, Set.encard_eq_top h, ENat.toENNReal_top] at ht
    exact lt_irrefl _ ht
  have hall : {k | Z k ω ≤ R}.Finite := by
    refine (Set.finite_iUnion hfin).subset fun k hk => ?_
    let t := stoppingTime_physicalTime τ k ω
    have ht₀ : 0 ≤ t := Finset.sum_nonneg fun i _ => hτω i
    have htN : t < (N : ℝ) := by
      have ht' := hcross (k + 1) (by omega)
      rw [stoppingTime_physicalTime_succ] at ht'
      exact (lt_of_le_of_lt (le_add_of_nonneg_right (hτω k)) ht').trans hN
    let a : Fin N := ⟨⌊t⌋₊, (Nat.floor_lt ht₀).mpr htN⟩
    exact mem_iUnion.mpr ⟨a, hk, Nat.floor_le ht₀, Nat.lt_floor_add_one t⟩
  obtain ⟨b, hb⟩ := hall.bddAbove
  obtain ⟨n, hn⟩ := hreturnω (b + 1)
  have hle : b + 1 + n ≤ b := hb hn
  omega

private theorem stoppingTime_threshold_pow {q C : ℝ} (hq : 0 < q) (hC : 0 < C) :
    ((2 : ℝ) ^ (-1 / q) * C ^ (-1 / q)) ^ q * C = 1 / 2 := by
  rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hC.le,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * C), div_mul_cancel₀ _ hq.ne',
    Real.rpow_neg_one]
  field_simp

/-- Internal estimates for unit-window visits and physical-time crossings (L3888–3942).
Visits below `R` in a unit time window have bounded conditional mean, and the physical
times `t_m = ∑_{k<m} τ_{k+1}` diverge almost surely. -/
theorem stoppingTime_visits_and_crossing {p r α R A K q₁ q₂ : ℝ}
    (hp : 0 < p) (hr0 : 0 < r) (hrp : r < p) (hα0 : 0 < α) (hαp : α ≤ p) (hR : 1 ≤ R)
    (hA : 0 ≤ A) (hK : 1 ≤ K) (hq₁ : 0 < q₁) (hq₂₀ : 0 ≤ q₂) (hq₂ : q₂ ≤ p) :
    ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
      [IsProbabilityMeasure P] (𝒢 : Filtration ℕ mΩ) (Z τ : ℕ → Ω → ℝ),
      (∀ m, Measurable[𝒢 m] (Z m)) →
      (∀ᵐ ω ∂P, ∀ m, 0 ≤ Z m ω) →
      (∀ m, ∀ᵐ ω ∂P, R < Z m ω →
        condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (Z (m + 1) ω' ^ p)) ω ≤
          ENNReal.ofReal (Z m ω ^ p - Z m ω ^ (p - α))) →
      (∀ m, ∀ᵐ ω ∂P, Z m ω ≤ R →
        condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (Z (m + 1) ω' ^ p)) ω ≤
          ENNReal.ofReal (A ^ p)) →
      (∀ m, Measurable[𝒢 (m + 1)] (τ (m + 1))) →
      (∀ᵐ ω ∂P, ∀ m, 0 < τ (m + 1) ω ∧ τ (m + 1) ω ≤ 1) →
      (∀ m, ∀ᵐ ω ∂P,
        condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (τ (m + 2) ω' ^ (-q₁))) ω ≤
          condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (Z (m + 1) ω' ^ q₂)) ω +
            ENNReal.ofReal K) →
      (∀ a : ℝ, ∀ᵐ ω ∂P, condLExp (𝒢 0) P (fun ω' => ∑' k : ℕ,
          {ω'' | Z k ω'' ≤ R ∧ a ≤ ∑ i ∈ Finset.range k, τ (i + 1) ω'' ∧
            ∑ i ∈ Finset.range k, τ (i + 1) ω'' < a + 1}.indicator 1 ω') ω ≤
          ENNReal.ofReal Cv) ∧
      (∀ T : ℝ, ∀ᵐ ω ∂P, ∃ m : ℕ, 1 ≤ m ∧ T ≤ ∑ k ∈ Finset.range m, τ (k + 1) ω) := by
  let C := A ^ q₂ + K
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hC : 0 < C := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hA _) (zero_lt_one.trans_le hK)
  let h := (2 : ℝ) ^ (-1 / q₁) * C ^ (-1 / q₁)
  have hh : 0 < h := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hC _)
  refine ⟨6 / h, by positivity, ?_⟩
  intro Ω mΩ P inst 𝒢 Z τ hZ hZ₀ hstep hsmall hτ hτbounds hτmom
  have hreturn := stoppingTime_ae_returns_below hp hr0 hrp hα0 hαp hR hZ hstep
  have hvisit := stoppingTime_visitCount_le hh hZ hτ hτbounds (P := P) (R := R) (fun k => by
    have hm := stoppingTime_smallRegion_inverse_moment_le hp hA hK₀ hq₂₀ hq₂ k (hZ (k + 1))
      (hZ₀.mono fun _ hω => hω (k + 1)) (hsmall k) (hτmom k)
    exact stoppingTime_condLExp_ge_threshold (P := P) (S := {ω | Z k ω ≤ R}) (𝒢.le k)
      ((hτ (k + 1)).mono (𝒢.le (k + 2)) le_rfl) (hτbounds.mono fun _ hω => (hω (k + 1)).1)
      hq₁ hh (stoppingTime_threshold_pow hq₁ hC) hm)
  exact ⟨hvisit, stoppingTime_ae_crossing_of_visitCount_le hZ hτ
    (hτbounds.mono fun _ hω k => (hω k).1.le) hreturn hvisit⟩

/-- The crossing index `M_T = inf {m ≥ 1 : ∑_{k<m} τ_{k+1} ≥ T}` of
`prelim:prop-stopping-time` (L3851). On the event where no such `m` exists, which is null
under the hypotheses of `stopping_time_moment_bound`, the value is `sInf ∅ = 0`. -/
@[expose] noncomputable def crossingIndex {Ω : Type*} (τ : ℕ → Ω → ℝ) (T : ℝ) (ω : Ω) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ T ≤ ∑ k ∈ Finset.range m, τ (k + 1) ω}

private noncomputable def crossingStoppingTime (τ : ℕ → Ω → ℝ) (T : ℝ) (ω : Ω) : ℕ∞ := by
  classical
  exact if ∃ m : ℕ, 1 ≤ m ∧ T ≤ stoppingTime_physicalTime τ m ω then ↑(crossingIndex τ T ω) else ⊤

private theorem crossingStoppingTime_le_iff {τ : ℕ → Ω → ℝ} {T : ℝ} {ω : Ω} {n : ℕ} :
    crossingStoppingTime τ T ω ≤ (n : ℕ∞) ↔
      ∃ m : ℕ, m ≤ n ∧ 1 ≤ m ∧ T ≤ stoppingTime_physicalTime τ m ω := by
  classical
  unfold crossingStoppingTime
  split_ifs with h
  · have hne : {m : ℕ | 1 ≤ m ∧ T ≤ stoppingTime_physicalTime τ m ω}.Nonempty := h
    rw [ENat.natCast_le_natCast]
    exact ⟨fun hn => ⟨_, hn, Nat.sInf_mem hne⟩, fun ⟨m, hmn, hmem⟩ =>
      (Nat.sInf_le hmem).trans hmn⟩
  · exact ⟨fun hn => (ENat.natCast_ne_top n (top_le_iff.mp hn)).elim,
      fun ⟨m, _, hm⟩ => (h ⟨m, hm⟩).elim⟩

private theorem crossingStoppingTime_measurable {𝒢 : Filtration ℕ mΩ} {τ : ℕ → Ω → ℝ}
    (hτ : ∀ k, Measurable[𝒢 (k + 1)] (τ (k + 1))) (T : ℝ) (n : ℕ) :
    MeasurableSet[𝒢 n] {ω | crossingStoppingTime τ T ω ≤ (n : ℕ∞)} := by
  rw [show {ω | crossingStoppingTime τ T ω ≤ (n : ℕ∞)} =
      ⋃ m : {m : ℕ // m ≤ n ∧ 1 ≤ m}, {ω | T ≤ stoppingTime_physicalTime τ m ω} by
    ext ω
    exact crossingStoppingTime_le_iff.trans ⟨fun ⟨m, hmn, hm, h⟩ =>
      mem_iUnion.mpr ⟨⟨m, hmn, hm⟩, h⟩, fun h => by
        obtain ⟨m, hm⟩ := mem_iUnion.mp h
        exact ⟨m, m.2.1, m.2.2, hm⟩⟩]
  exact MeasurableSet.iUnion fun m => 𝒢.mono m.2.1 _
    (measurableSet_le measurable_const (stoppingTime_measurable_physicalTime hτ m))

private theorem crossingStoppingTime_path {τ : ℕ → Ω → ℝ} {T : ℝ} (hT : 0 < T) {ω : Ω}
    (hτ : ∀ k, 0 < τ (k + 1) ω ∧ τ (k + 1) ω ≤ 1)
    (hcross : ∃ m : ℕ, 1 ≤ m ∧ T ≤ stoppingTime_physicalTime τ m ω) :
    let M := crossingStoppingTime τ T ω
    M = (crossingIndex τ T ω : ℕ∞) ∧ T ≤ (M.toNat : ℝ) ∧
      ∀ k : ℕ, (k < M.toNat ↔ stoppingTime_physicalTime τ k ω < T) ∧
        (k < M.toNat → (1 + T - stoppingTime_physicalTime τ k ω) / 2 ≤
          ((M.toNat - k : ℕ) : ℝ)) := by
  classical
  let t := fun k => stoppingTime_physicalTime τ k ω
  let m := crossingIndex τ T ω
  have hm : 1 ≤ m ∧ T ≤ t m := Nat.sInf_mem (show {k : ℕ | 1 ≤ k ∧ T ≤ t k}.Nonempty from hcross)
  have ht₀ : t 0 = 0 := rfl
  have ht : Monotone t := monotone_nat_of_le_succ fun k => by
    change t k ≤ stoppingTime_physicalTime τ (k + 1) ω
    rw [stoppingTime_physicalTime_succ]
    exact le_add_of_nonneg_right (hτ k).1.le
  have hdiff (k n : ℕ) : t (k + n) ≤ t k + (n : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      change stoppingTime_physicalTime τ ((k + n) + 1) ω ≤ _
      rw [stoppingTime_physicalTime_succ, Nat.cast_succ]
      linarith [(hτ (k + n)).2]
  have hM : crossingStoppingTime τ T ω = (m : ℕ∞) := ite_eq_left hcross
  dsimp only
  rw [hM, ENat.toNat_natCast]
  refine ⟨rfl, hm.2.trans (by simpa [ht₀] using hdiff 0 m), fun k => ⟨?_, ?_⟩⟩
  · constructor
    · intro hk
      by_contra! htk
      have hk₁ : 1 ≤ k := by
        by_contra! h
        have : k = 0 := by omega
        change T ≤ t k at htk
        exact hT.not_ge (by rwa [this, ht₀] at htk)
      exact hk.not_ge (Nat.sInf_le (show k ∈ {i : ℕ | 1 ≤ i ∧ T ≤ t i} from ⟨hk₁, htk⟩))
    · exact fun hk => lt_of_not_ge fun hmk => hk.not_ge (hm.2.trans (ht hmk))
  · intro hk
    have hd := hdiff k (m - k)
    rw [Nat.add_sub_of_le hk.le] at hd
    have h1 : (1 : ℝ) ≤ ((m - k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - k by omega)
    linarith [hm.2]

private theorem crossing_step_one_bounds {P : Measure Ω} {𝒢 : Filtration ℕ mΩ}
    {Z : ℕ → Ω → ℝ} {c K p α R A : ℝ} (hp : 0 < p)
    (hRA : ∀ z : ℝ, 10 ≤ z →
      (R < z → max (z - c * Real.sqrt z / Real.log z + K) 0 ^ p ≤ z ^ p - z ^ (p - α)) ∧
      (z ≤ R → max (z - c * Real.sqrt z / Real.log z + K) 0 ^ p ≤ A ^ p))
    (h10 : ∀ᵐ ω ∂P, ∀ m, 10 ≤ Z m ω)
    (hrec : ∀ m, ∀ᵐ ω ∂P,
      condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (Z (m + 1) ω' ^ p)) ω ^ (1 / p) ≤
        ENNReal.ofReal (Z m ω - c * Real.sqrt (Z m ω) / Real.log (Z m ω) + K)) :
    (∀ m, ∀ᵐ ω ∂P, R < Z m ω →
      condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (Z (m + 1) ω' ^ p)) ω ≤
        ENNReal.ofReal (Z m ω ^ p - Z m ω ^ (p - α))) ∧
    (∀ m, ∀ᵐ ω ∂P, Z m ω ≤ R →
      condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (Z (m + 1) ω' ^ p)) ω ≤
        ENNReal.ofReal (A ^ p)) := by
  have hpow {E : ℝ≥0∞} {g : ℝ} (h : E ^ (1 / p) ≤ ENNReal.ofReal g) :
      E ≤ ENNReal.ofReal (max g 0 ^ p) := by
    have h1 := ENNReal.rpow_le_rpow h hp.le
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one] at h1
    have e : ENNReal.ofReal g = ENNReal.ofReal (max g 0) := by
      rcases le_total g 0 with hg | hg
      · rw [max_eq_right hg, ENNReal.ofReal_of_nonpos hg, ENNReal.ofReal_zero]
      · rw [max_eq_left hg]
    rw [e, ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) hp.le] at h1
    exact h1
  constructor
  · intro m
    filter_upwards [hrec m, h10] with ω hω h10ω hz
    exact (hpow hω).trans (ENNReal.ofReal_le_ofReal ((hRA _ (h10ω m)).1 hz))
  · intro m
    filter_upwards [hrec m, h10] with ω hω h10ω hz
    exact (hpow hω).trans (ENNReal.ofReal_le_ofReal ((hRA _ (h10ω m)).2 hz))

private theorem crossing_stoppingTime_eq_measurable {𝒢 : Filtration ℕ mΩ} {M : Ω → ℕ∞}
    (hM : ∀ n : ℕ, MeasurableSet[𝒢 n] {ω | M ω ≤ (n : ℕ∞)}) (n : ℕ) :
    MeasurableSet[𝒢 n] {ω | M ω = (n : ℕ∞)} := by
  cases n with
  | zero => simpa only [ENat.natCast_zero, nonpos_iff_eq_zero] using hM 0
  | succ n =>
    have heq : {ω | M ω = (↑(n + 1) : ℕ∞)} =
        {ω | M ω ≤ (↑(n + 1) : ℕ∞)} \ {ω | M ω ≤ (n : ℕ∞)} := by
      ext ω
      simp only [mem_ofPred_eq, Set.mem_sdiff, ← lt_iff_not_ge, Nat.cast_add, Nat.cast_one,
        ← ENat.natCast_add_one_le_iff]
      exact le_antisymm_iff
    rw [heq]
    exact (hM (n + 1)).diff (𝒢.mono (Nat.le_succ n) _ (hM n))

private def crossing_excursionEvent (R : ℝ) (Z : ℕ → Ω → ℝ) (j : ℕ) (M : Ω → ℕ∞) : Set Ω :=
  {ω | M ω ≠ ⊤ ∧ ∀ k : ℕ, j ≤ k → (k : ℕ∞) ≤ M ω → R < Z k ω}

private noncomputable def crossing_excursionMoment (R r : ℝ) (Z : ℕ → Ω → ℝ)
    (j : ℕ) (M : Ω → ℕ∞) : Ω → ℝ≥0∞ :=
  (crossing_excursionEvent R Z j M).indicator fun ω => ENNReal.ofReal (Z (M ω).toNat ω ^ r)

private noncomputable def crossing_weightedExcursion (R r γ : ℝ) (Z : ℕ → Ω → ℝ)
    (j : ℕ) (M : Ω → ℕ∞) : Ω → ℝ≥0∞ :=
  (crossing_excursionEvent R Z j M).indicator fun ω =>
    ENNReal.ofReal ((((M ω).toNat - j : ℕ) + 1 : ℝ) ^ γ * Z (M ω).toNat ω ^ r)

private theorem crossing_measurable_toNat {𝒢 : Filtration ℕ mΩ} {M : Ω → ℕ∞}
    (hM : ∀ n : ℕ, MeasurableSet[𝒢 n] {ω | M ω ≤ (n : ℕ∞)}) :
    Measurable fun ω => (M ω).toNat := by
  have hmeas : Measurable M := ENat.measurable_iff.mpr fun n =>
    𝒢.le n _ (crossing_stoppingTime_eq_measurable hM n)
  exact (measurable_of_countable ENat.toNat).comp hmeas

private theorem crossing_measurable_at {E : Type*} [MeasurableSpace E]
    {𝒢 : Filtration ℕ mΩ} {M : Ω → ℕ∞} {F : ℕ → Ω → E}
    (hM : ∀ n : ℕ, MeasurableSet[𝒢 n] {ω | M ω ≤ (n : ℕ∞)})
    (hF : ∀ n, Measurable (F n)) : Measurable fun ω => F (M ω).toNat ω := by
  have h : Measurable fun x : ℕ × Ω => F x.1 x.2 := measurable_from_prod_countable_right hF
  exact h.comp ((crossing_measurable_toNat hM).prodMk measurable_id)

private theorem crossing_measurableSet_excursion {𝒢 : Filtration ℕ mΩ}
    {Z : ℕ → Ω → ℝ} {M : Ω → ℕ∞} (hZ : ∀ n, Measurable[𝒢 n] (Z n))
    (hM : ∀ n : ℕ, MeasurableSet[𝒢 n] {ω | M ω ≤ (n : ℕ∞)}) (R : ℝ) (j : ℕ) :
    MeasurableSet (crossing_excursionEvent R Z j M) := by
  rw [show crossing_excursionEvent R Z j M =
      ⋃ n : ℕ, {ω | M ω = (n : ℕ∞)} ∩ ⋂ k : {k : ℕ // j ≤ k ∧ k ≤ n},
        {ω | R < Z k ω} by
    ext ω
    simp only [crossing_excursionEvent, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨hf, hh⟩
      refine ⟨(M ω).toNat, (ENat.natCast_toNat hf).symm, fun k => hh k k.2.1 ?_⟩
      exact (ENat.natCast_le_natCast.mpr k.2.2).trans (ENat.natCast_toNat hf).le
    · rintro ⟨n, hn, hh⟩
      rw [hn]
      exact ⟨ENat.natCast_ne_top n, fun k hj hk => hh ⟨k, hj, ENat.natCast_le_natCast.mp hk⟩⟩]
  exact MeasurableSet.iUnion fun n =>
    (𝒢.le n _ (crossing_stoppingTime_eq_measurable hM n)).inter
      (MeasurableSet.iInter fun k => 𝒢.le k _ (measurableSet_lt measurable_const (hZ k)))

private theorem crossing_measurable_excursionMoment {𝒢 : Filtration ℕ mΩ}
    {Z : ℕ → Ω → ℝ} {M : Ω → ℕ∞} (hZ : ∀ n, Measurable[𝒢 n] (Z n))
    (hM : ∀ n : ℕ, MeasurableSet[𝒢 n] {ω | M ω ≤ (n : ℕ∞)}) (R r : ℝ) (j : ℕ) :
    Measurable (crossing_excursionMoment R r Z j M) :=
  (crossing_measurable_at hM fun n =>
    (((hZ n).mono (𝒢.le n) le_rfl).pow_const r).ennreal_ofReal).indicator
      (crossing_measurableSet_excursion hZ hM R j)

private theorem crossing_measurable_weightedExcursion {𝒢 : Filtration ℕ mΩ}
    {Z : ℕ → Ω → ℝ} {M : Ω → ℕ∞} (hZ : ∀ n, Measurable[𝒢 n] (Z n))
    (hM : ∀ n : ℕ, MeasurableSet[𝒢 n] {ω | M ω ≤ (n : ℕ∞)}) (R r γ : ℝ) (j : ℕ) :
    Measurable (crossing_weightedExcursion R r γ Z j M) :=
  (crossing_measurable_at hM fun n => ((measurable_const (a := (((n - j : ℕ) : ℝ) + 1) ^ γ)).mul
    (((hZ n).mono (𝒢.le n) le_rfl).pow_const r)).ennreal_ofReal).indicator
      (crossing_measurableSet_excursion hZ hM R j)

private theorem crossing_condLExp_mul_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ mΩ} {n : ℕ} {F W w U : Ω → ℝ≥0∞}
    (hw : Measurable[𝒢 n] w) (hW : Measurable W)
    (hle : F ≤ᵐ[P] fun ω => w ω * W ω)
    (hbound : condLExp (𝒢 n) P W ≤ᵐ[P] U) :
    condLExp (𝒢 n) P F ≤ᵐ[P] fun ω => w ω * U ω := by
  filter_upwards [condLExp_mono (mΩ := 𝒢 n) hle,
    condLExp_mul_of_measurable_left (𝒢.le n) hw hW.aemeasurable, hbound] with ω h₁ h₂ h₃
  exact h₁.trans (h₂.le.trans (mul_le_mul_right h₃ _))

private theorem crossing_inverse_weight_mul {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b) (hx : 0 ≤ x) :
    ENNReal.ofReal x ≤ ENNReal.ofReal (1 / a) * ENNReal.ofReal (b * x) := by
  rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ ha).mpr (by nlinarith))

/-- The first excursion retains both its unweighted and weighted moment estimates. -/
private theorem crossing_initial_excursion_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} {M : Ω → ℕ∞} {R r p γ B T : ℝ}
    (hT : 0 < T) (hγ : 0 < γ) (hR : 0 ≤ R)
    (hZ : ∀ n, Measurable[𝒢 n] (Z n))
    (hM : ∀ n : ℕ, MeasurableSet[𝒢 n] {ω | M ω ≤ (n : ℕ∞)})
    (htime : ∀ᵐ ω ∂P, T ≤ ((M ω).toNat : ℝ))
    (hplain : condLExp (𝒢 0) P (crossing_excursionMoment R r Z 0 M) ≤ᵐ[P]
      fun ω => ENNReal.ofReal (Z 0 ω ^ r))
    (hweighted : condLExp (𝒢 0) P (crossing_weightedExcursion R r γ Z 0 M) ≤ᵐ[P]
      fun ω => ENNReal.ofReal (B * Z 0 ω ^ p)) :
    condLExp (𝒢 0) P (crossing_excursionMoment R r Z 0 M) ≤ᵐ[P]
      fun ω => ENNReal.ofReal (min (Z 0 ω ^ r) (B * Z 0 ω ^ p / (1 + T) ^ γ)) := by
  have hd : 0 < (1 + T) ^ γ := Real.rpow_pos_of_pos (by linarith) _
  have hle : crossing_excursionMoment R r Z 0 M ≤ᵐ[P] fun ω =>
      ENNReal.ofReal (1 / (1 + T) ^ γ) * crossing_weightedExcursion R r γ Z 0 M ω := by
    filter_upwards [htime] with ω hω
    by_cases hE : ω ∈ crossing_excursionEvent R Z 0 M
    · have hz := hE.2 (M ω).toNat (Nat.zero_le _) (ENat.natCast_toNat hE.1).le
      have hbase : (1 + T) ^ γ ≤ (((M ω).toNat : ℝ) + 1) ^ γ :=
        Real.rpow_le_rpow (by positivity) (by linarith) hγ.le
      simpa only [crossing_excursionMoment, crossing_weightedExcursion, indicator_of_mem hE,
        Nat.sub_zero] using
          crossing_inverse_weight_mul hd hbase (Real.rpow_nonneg (hR.trans hz.le) r)
    · simp [crossing_excursionMoment, crossing_weightedExcursion, hE]
  have hdecay := crossing_condLExp_mul_bound (n := 0) measurable_const
    (crossing_measurable_weightedExcursion hZ hM R r γ 0) hle hweighted
  filter_upwards [hplain, hdecay] with ω h₁ h₂
  rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div] at h₂
  rw [ENNReal.ofReal_min]
  exact le_min h₁ h₂

private def crossing_laterEvent (Z τ : ℕ → Ω → ℝ) (R T : ℝ) (k : ℕ) : Set Ω :=
  {ω | Z k ω ≤ R ∧ stoppingTime_physicalTime τ k ω < T}

private noncomputable def crossing_laterWeight (γ : ℝ) (Z τ : ℕ → Ω → ℝ) (R T : ℝ)
    (k : ℕ) : Ω → ℝ≥0∞ :=
  (crossing_laterEvent Z τ R T k).indicator fun ω =>
    ENNReal.ofReal (1 / ((1 + T - stoppingTime_physicalTime τ k ω) / 2) ^ γ)

private theorem crossing_measurableSet_laterEvent {𝒢 : Filtration ℕ mΩ} {Z τ : ℕ → Ω → ℝ}
    (hZ : ∀ k, Measurable[𝒢 k] (Z k)) (hτ : ∀ k, Measurable[𝒢 (k + 1)] (τ (k + 1)))
    (R T : ℝ) (k : ℕ) : MeasurableSet[𝒢 k] (crossing_laterEvent Z τ R T k) :=
  (measurableSet_le (hZ k) measurable_const).inter
    (measurableSet_lt (stoppingTime_measurable_physicalTime hτ k) measurable_const)

private theorem crossing_measurable_laterWeight {𝒢 : Filtration ℕ mΩ} {Z τ : ℕ → Ω → ℝ}
    (hZ : ∀ k, Measurable[𝒢 k] (Z k)) (hτ : ∀ k, Measurable[𝒢 (k + 1)] (τ (k + 1)))
    (γ R T : ℝ) (k : ℕ) : Measurable[𝒢 k] (crossing_laterWeight γ Z τ R T k) := by
  have ht := stoppingTime_measurable_physicalTime hτ k
  exact (measurable_const.div (((measurable_const.sub ht).div_const 2).pow_const γ)
    : Measurable[𝒢 k] fun ω => 1 / ((1 + T - stoppingTime_physicalTime τ k ω) / 2) ^ γ)
    |>.ennreal_ofReal.indicator (crossing_measurableSet_laterEvent hZ hτ R T k)

private theorem crossing_max_stoppingTime {𝒢 : Filtration ℕ mΩ} {M : Ω → ℕ∞}
    (hM : ∀ n : ℕ, MeasurableSet[𝒢 n] {ω | M ω ≤ (n : ℕ∞)}) (j n : ℕ) :
    MeasurableSet[𝒢 n] {ω | max (M ω) (j : ℕ∞) ≤ (n : ℕ∞)} := by
  by_cases h : (j : ℕ∞) ≤ (n : ℕ∞)
  · simpa [max_le_iff, h] using hM n
  · simp [h]

/-- The excursion after a last visit at `k` is controlled by its remaining physical time. -/
private theorem crossing_later_excursion_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ mΩ} {Z τ : ℕ → Ω → ℝ} {M : Ω → ℕ∞} {R r p γ A B T : ℝ}
    (hγ : 0 < γ) (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hZ : ∀ n, Measurable[𝒢 n] (Z n))
    (hτ : ∀ n, Measurable[𝒢 (n + 1)] (τ (n + 1)))
    (hM : ∀ n : ℕ, MeasurableSet[𝒢 n] {ω | M ω ≤ (n : ℕ∞)}) (k : ℕ)
    (htime : ∀ᵐ ω ∂P, stoppingTime_physicalTime τ k ω < T → k < (M ω).toNat ∧
      (1 + T - stoppingTime_physicalTime τ k ω) / 2 ≤ (((M ω).toNat - k : ℕ) : ℝ))
    (hsmall : ∀ᵐ ω ∂P, Z k ω ≤ R →
      condLExp (𝒢 k) P (fun ω' => ENNReal.ofReal (Z (k + 1) ω' ^ p)) ω ≤
        ENNReal.ofReal (A ^ p))
    (hweighted : condLExp (𝒢 (k + 1)) P
      (crossing_weightedExcursion R r γ Z (k + 1) (fun ω => max (M ω) (↑(k + 1) : ℕ∞))) ≤ᵐ[P]
        fun ω => ENNReal.ofReal (B * Z (k + 1) ω ^ p)) :
    condLExp (𝒢 k) P ((crossing_laterEvent Z τ R T k).indicator
      (crossing_excursionMoment R r Z (k + 1) M)) ≤ᵐ[P] fun ω =>
        ENNReal.ofReal (A ^ p * B) * crossing_laterWeight γ Z τ R T k ω := by
  let L := crossing_laterEvent Z τ R T k
  let w := crossing_laterWeight γ Z τ R T k
  let F := L.indicator (crossing_excursionMoment R r Z (k + 1) M)
  let M₁ : Ω → ℕ∞ := fun ω => max (M ω) (↑(k + 1) : ℕ∞)
  let W := crossing_weightedExcursion R r γ Z (k + 1) M₁
  let V : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Z (k + 1) ω ^ p)
  have hw : Measurable[𝒢 k] w := crossing_measurable_laterWeight hZ hτ γ R T k
  have hW : Measurable W :=
    crossing_measurable_weightedExcursion hZ (crossing_max_stoppingTime hM _) R r γ (k + 1)
  have hle : F ≤ᵐ[P] fun ω => w ω * W ω := by
    filter_upwards [htime] with ω hω
    by_cases hL : ω ∈ L
    · obtain ⟨hk, hd⟩ := hω hL.2
      have hmax : M₁ ω = M ω := max_eq_left ((ENat.natCast_le_natCast.mpr
        (Nat.succ_le_iff.mpr hk)).trans (ENat.natCast_toNat_le_self (M ω)))
      by_cases hE : ω ∈ crossing_excursionEvent R Z (k + 1) M
      · have hz := hE.2 (M ω).toNat (Nat.succ_le_iff.mpr hk) (ENat.natCast_toNat hE.1).le
        have hbase : 0 < (1 + T - stoppingTime_physicalTime τ k ω) / 2 := by linarith [hL.2]
        have hcast : (((M ω).toNat - (k + 1) : ℕ) : ℝ) + 1 = (((M ω).toNat - k : ℕ) : ℝ) := by
          exact_mod_cast (show (M ω).toNat - (k + 1) + 1 = (M ω).toNat - k by omega)
        have hE₁ : ω ∈ crossing_excursionEvent R Z (k + 1) M₁ := by
          simpa only [crossing_excursionEvent, mem_ofPred_eq, hmax] using hE
        simpa only [F, w, W, crossing_laterWeight,
          ← show L = crossing_laterEvent Z τ R T k from rfl,
          crossing_excursionMoment, crossing_weightedExcursion, indicator_of_mem hL,
          indicator_of_mem hE, indicator_of_mem hE₁, hmax, hcast] using
            crossing_inverse_weight_mul (Real.rpow_pos_of_pos hbase γ)
              (Real.rpow_le_rpow hbase.le hd hγ.le) (Real.rpow_nonneg (hR.trans hz.le) r)
      · simp [F, hL, crossing_excursionMoment, hE]
    · simp [F, hL]
  have hfirst := crossing_condLExp_mul_bound (n := k + 1)
    (hw.mono (𝒢.mono (Nat.le_succ k)) le_rfl) hW hle hweighted
  have hfirst' : condLExp (𝒢 (k + 1)) P F ≤ᵐ[P] fun ω =>
      ENNReal.ofReal B * (w ω * V ω) := by
    simpa only [V, ENNReal.ofReal_mul hB, mul_left_comm] using hfirst
  have houter := condLExp_mono (mΩ := 𝒢 k) hfirst'
  have htower := condLExp_condLExp_of_le (P := P) (𝒢.mono (Nat.le_succ k)) (𝒢.le (k + 1)) F
  have hscale := condLExp_smul' (mΩ := 𝒢 k) (P := P) (fun ω => w ω * V ω)
    (c := ENNReal.ofReal B) ENNReal.ofReal_ne_top
  have hpull := condLExp_mul_of_measurable_left (P := P) (𝒢.le k) hw
    ((((hZ (k + 1)).mono (𝒢.le (k + 1)) le_rfl).pow_const p).ennreal_ofReal.aemeasurable :
      AEMeasurable V P)
  filter_upwards [houter, htower, hscale, hpull, hsmall] with
    ω houterω htowerω hscaleω hpullω hsmallω
  change condLExp (𝒢 k) P F ω ≤ _
  change _ ≤ condLExp (𝒢 k) P ((ENNReal.ofReal B) • fun ω => w ω * V ω) ω at houterω
  rw [htowerω, hscaleω, Pi.smul_apply, smul_eq_mul, hpullω] at houterω
  refine houterω.trans ?_
  change ENNReal.ofReal B * (w ω * condLExp (𝒢 k) P V ω) ≤ ENNReal.ofReal (A ^ p * B) * w ω
  by_cases hL : ω ∈ L
  · rw [ENNReal.ofReal_mul (Real.rpow_nonneg hA p)]
    calc
      _ ≤ ENNReal.ofReal B * (w ω * ENNReal.ofReal (A ^ p)) :=
        mul_le_mul_right (mul_le_mul_right (hsmallω hL.1) _) _
      _ = _ := by ac_rfl
  · have hwω : w ω = 0 := indicator_of_notMem hL _
    simp [hwω]

/-- The last visit below `R` determines which term covers the stopped moment. -/
private theorem crossing_excursion_cover {Z τ : ℕ → Ω → ℝ} {M : Ω → ℕ∞}
    {R r T : ℝ} (hr : 0 ≤ r) (ω : Ω) (hfin : M ω ≠ ⊤)
    (hZ₀ : ∀ n, 0 ≤ Z n ω)
    (htime : ∀ k : ℕ, k < (M ω).toNat ↔ stoppingTime_physicalTime τ k ω < T) :
    ENNReal.ofReal (Z (M ω).toNat ω ^ r) ≤ crossing_excursionMoment R r Z 0 M ω +
      (∑' k, (crossing_laterEvent Z τ R T k).indicator
        (crossing_excursionMoment R r Z (k + 1) M) ω) + ENNReal.ofReal (R ^ r) := by
  classical
  let m := (M ω).toNat
  by_cases hz : Z m ω ≤ R
  · exact le_add_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hZ₀ m) hz hr))
  by_cases hE : ω ∈ crossing_excursionEvent R Z 0 M
  · exact le_add_right (le_add_right (by rw [crossing_excursionMoment, indicator_of_mem hE]))
  have hex : ∃ k : ℕ, k ≤ m ∧ Z k ω ≤ R := by
    by_contra! hnone
    exact hE ⟨hfin, fun i _ hi => hnone i (ENat.toNat_le_toNat hi hfin)⟩
  obtain ⟨i, him, hi⟩ := hex
  let k := Nat.findGreatest (fun n => Z n ω ≤ R) m
  have hk : Z k ω ≤ R := Nat.findGreatest_spec (P := fun n => Z n ω ≤ R) him hi
  have hkm : k < m := lt_of_le_of_ne (Nat.findGreatest_le m) (fun he => hz (he ▸ hk))
  have hL : ω ∈ crossing_laterEvent Z τ R T k := ⟨hk, (htime k).mp hkm⟩
  have hE' : ω ∈ crossing_excursionEvent R Z (k + 1) M := by
    refine ⟨hfin, fun i hki hiM => ?_⟩
    have him' : i ≤ m := ENat.toNat_le_toNat hiM hfin
    exact lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun n => Z n ω ≤ R)
      (show k < i by omega) him')
  refine le_add_right (le_add_left (le_trans ?_ (le_tsum _ k)))
  rw [indicator_of_mem hL, crossing_excursionMoment, indicator_of_mem hE']

/-- Group inverse time weights into half-open unit windows before the crossing threshold. -/
private theorem crossing_weight_sum_by_windows {Z τ : ℕ → Ω → ℝ} {R T γ : ℝ}
    (hγ : 0 ≤ γ) (ω : Ω) :
    (∑' k, crossing_laterWeight γ Z τ R T k ω) ≤
      ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ γ * (1 / ((j : ℝ) + 1) ^ γ)) *
        stoppingTime_visitCount Z τ R (T - j - 1) ω := by
  let W (j k : ℕ) := ENNReal.ofReal ((2 : ℝ) ^ γ * (1 / ((j : ℝ) + 1) ^ γ)) *
    (stoppingTime_visitEvent Z τ R (T - j - 1) k).indicator 1 ω
  have hle (k : ℕ) : crossing_laterWeight γ Z τ R T k ω ≤ ∑' j, W j k := by
    by_cases hk : ω ∈ crossing_laterEvent Z τ R T k
    · let x := T - stoppingTime_physicalTime τ k ω
      have hx : 0 < x := sub_pos.mpr hk.2
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hx).ne'
      have hj₀ : (j : ℝ) < x := Nat.lt_ceil.mp (by rw [hj]; exact Nat.lt_succ_self j)
      have hj₁ : x ≤ (j : ℝ) + 1 := by simpa only [hj, Nat.cast_succ] using Nat.le_ceil x
      have hvisit : ω ∈ stoppingTime_visitEvent Z τ R (T - j - 1) k :=
        ⟨hk.1, by linarith [show x = T - stoppingTime_physicalTime τ k ω from rfl],
          by linarith [show x = T - stoppingTime_physicalTime τ k ω from rfl]⟩
      refine le_trans ?_ (le_tsum _ j)
      simp only [W, indicator_of_mem hvisit, Pi.one_apply, mul_one, crossing_laterWeight,
        indicator_of_mem hk]
      apply ENNReal.ofReal_le_ofReal
      have hbase : 0 < 1 + T - stoppingTime_physicalTime τ k ω := by linarith [hk.2]
      have hjpos : 0 < (j : ℝ) + 1 := by positivity
      rw [Real.div_rpow hbase.le (by norm_num)]
      have hbase' : (j : ℝ) + 1 ≤ 1 + T - stoppingTime_physicalTime τ k ω := by
        dsimp [x] at hj₀
        linarith
      rw [one_div_div, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hjpos γ)
          (Real.rpow_le_rpow hjpos.le hbase' hγ))
        (Real.rpow_nonneg (by norm_num) γ)
    · simp [crossing_laterWeight, hk]
  calc
    _ ≤ ∑' k, ∑' j, W j k := tsum_le_tsum hle
    _ = ∑' j, ∑' k, W j k := tsum_comm
    _ = _ := by simp only [W, ENNReal.tsum_mul_left, stoppingTime_visitCount]

/-- Sum the later-excursion bounds using conditional expectations of the visit counts. -/
private theorem crossing_later_sum_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ mΩ} {Z τ : ℕ → Ω → ℝ} {M : Ω → ℕ∞} {R r T γ C Cv : ℝ}
    (hγ : 1 < γ) (hC : 0 ≤ C) (hCv : 0 ≤ Cv)
    (hZ : ∀ n, Measurable[𝒢 n] (Z n))
    (hτ : ∀ n, Measurable[𝒢 (n + 1)] (τ (n + 1)))
    (hvisit : ∀ a : ℝ,
      condLExp (𝒢 0) P (stoppingTime_visitCount Z τ R a) ≤ᵐ[P] fun _ => ENNReal.ofReal Cv)
    (hlater : ∀ k, condLExp (𝒢 k) P ((crossing_laterEvent Z τ R T k).indicator
      (crossing_excursionMoment R r Z (k + 1) M)) ≤ᵐ[P] fun ω =>
        ENNReal.ofReal C * crossing_laterWeight γ Z τ R T k ω) :
    ∀ᵐ ω ∂P, (∑' k, condLExp (𝒢 0) P ((crossing_laterEvent Z τ R T k).indicator
      (crossing_excursionMoment R r Z (k + 1) M)) ω) ≤
        ENNReal.ofReal (C * ((2 : ℝ) ^ γ * Cv * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ γ)) := by
  let w := crossing_laterWeight γ Z τ R T
  let F k := (crossing_laterEvent Z τ R T k).indicator (crossing_excursionMoment R r Z (k + 1) M)
  let Cw := ENNReal.ofReal C
  let v (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1) ^ γ
  let b : ℝ := (2 : ℝ) ^ γ
  let N (j : ℕ) := stoppingTime_visitCount Z τ R (T - j - 1)
  let G (j : ℕ) := ENNReal.ofReal (b * v j) • N j
  have hv (j : ℕ) : 0 ≤ v j := by dsimp [v]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hw (k : ℕ) : Measurable[𝒢 k] (w k) := crossing_measurable_laterWeight hZ hτ γ R T k
  have hN (j : ℕ) : Measurable (N j) := stoppingTime_measurable_visitCount hZ hτ R (T - j - 1)
  have hterm (k : ℕ) : condLExp (𝒢 0) P (F k) ≤ᵐ[P] condLExp (𝒢 0) P (Cw • w k) := by
    have ht := condLExp_condLExp_of_le (P := P) (𝒢.mono (Nat.zero_le k)) (𝒢.le k) (F k)
    exact ht.symm.le.trans (condLExp_mono (hlater k))
  have hsum := condLExp_tsum (𝒢 0) (P := P) (X := fun k => Cw • w k) fun k =>
    (((hw k).mono (𝒢.le k) le_rfl).const_smul Cw).aemeasurable
  have hwindow : (∑' k, Cw • w k) ≤ fun ω => Cw * (∑' j, G j) ω := by
    intro ω
    simp only [ENNReal.tsum_apply, Pi.smul_apply, smul_eq_mul, ENNReal.tsum_mul_left]
    exact mul_le_mul_right (crossing_weight_sum_by_windows (zero_le_one.trans hγ.le) ω) _
  have hmono := condLExp_mono (mΩ := 𝒢 0) (ae_of_all P hwindow)
  have hscale := condLExp_smul' (mΩ := 𝒢 0) (P := P) (∑' j, G j)
    (c := Cw) ENNReal.ofReal_ne_top
  have hsum' := condLExp_tsum (𝒢 0) (P := P) (X := G) fun j =>
    ((hN j).const_smul (ENNReal.ofReal (b * v j))).aemeasurable
  have hG (j : ℕ) : condLExp (𝒢 0) P (G j) ≤ᵐ[P] fun _ =>
      ENNReal.ofReal (b * Cv * v j) := by
    filter_upwards [condLExp_smul' (mΩ := 𝒢 0) (P := P) (N j)
      (c := ENNReal.ofReal (b * v j)) ENNReal.ofReal_ne_top, hvisit (T - j - 1)] with ω h₁ h₂
    rw [show G j = _ from rfl, h₁, Pi.smul_apply, smul_eq_mul]
    calc
      _ ≤ ENNReal.ofReal (b * v j) * ENNReal.ofReal Cv := mul_le_mul_right h₂ _
      _ = _ := by rw [← ENNReal.ofReal_mul (mul_nonneg hb (hv j)), mul_right_comm b]
  have hreal : Summable (fun j => b * Cv * v j) :=
    (zLemma_summable_one_div_add_one_rpow hγ).mul_left (b * Cv)
  filter_upwards [ae_all_iff.mpr hterm, hsum, hmono, hscale, hsum', ae_all_iff.mpr hG] with
    ω htermω hsumω hmonoω hscaleω hsum'ω hGω
  change condLExp (𝒢 0) P (∑' k, Cw • w k) ω ≤
    condLExp (𝒢 0) P (Cw • (∑' j, G j)) ω at hmonoω
  simp only [ENNReal.tsum_apply, Pi.smul_apply, smul_eq_mul] at hsumω hscaleω hsum'ω
  rw [hscaleω, hsum'ω] at hmonoω
  calc
    (∑' k, condLExp (𝒢 0) P (F k) ω) ≤ ∑' k, condLExp (𝒢 0) P (Cw • w k) ω := tsum_le_tsum htermω
    _ = condLExp (𝒢 0) P (∑' k, Cw • w k) ω := hsumω.symm
    _ ≤ Cw * ∑' j, condLExp (𝒢 0) P (G j) ω := hmonoω
    _ ≤ Cw * ∑' j, ENNReal.ofReal (b * Cv * v j) := mul_le_mul_right (tsum_le_tsum hGω) _
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (mul_nonneg hb hCv) (hv j)) hreal,
        tsum_mul_left, ← ENNReal.ofReal_mul hC]

/-- Combine the first excursion, the later excursions, and the terminal value below `R`. -/
private theorem crossing_moment_at_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ mΩ} {Z τ : ℕ → Ω → ℝ} {M : Ω → ℕ∞} {R r p T γ B C : ℝ}
    (hr : 0 ≤ r) (hR : 0 ≤ R) (hT : 0 < T) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hZ : ∀ n, Measurable[𝒢 n] (Z n))
    (hτ : ∀ n, Measurable[𝒢 (n + 1)] (τ (n + 1)))
    (hM : ∀ n : ℕ, MeasurableSet[𝒢 n] {ω | M ω ≤ (n : ℕ∞)})
    (hfin : ∀ᵐ ω ∂P, M ω ≠ ⊤) (hZ₀ : ∀ᵐ ω ∂P, ∀ n, 0 ≤ Z n ω)
    (htime : ∀ᵐ ω ∂P, ∀ k : ℕ, k < (M ω).toNat ↔ stoppingTime_physicalTime τ k ω < T)
    (hinitial : condLExp (𝒢 0) P (crossing_excursionMoment R r Z 0 M) ≤ᵐ[P]
      fun ω => ENNReal.ofReal (min (Z 0 ω ^ r) (B * Z 0 ω ^ p / (1 + T) ^ γ)))
    (hlater : ∀ᵐ ω ∂P, (∑' k, condLExp (𝒢 0) P ((crossing_laterEvent Z τ R T k).indicator
      (crossing_excursionMoment R r Z (k + 1) M)) ω) ≤ ENNReal.ofReal C) :
    ∀ᵐ ω ∂P, condLExp (𝒢 0) P (fun ω' => ENNReal.ofReal (Z (M ω').toNat ω' ^ r)) ω ≤
      ENNReal.ofReal (min (Z 0 ω ^ r) (B * Z 0 ω ^ p / (1 + T) ^ γ) + C + R ^ r) := by
  let F := crossing_excursionMoment R r Z 0 M
  let G k := (crossing_laterEvent Z τ R T k).indicator (crossing_excursionMoment R r Z (k + 1) M)
  let D : Ω → ℝ≥0∞ := fun _ => ENNReal.ofReal (R ^ r)
  have hF := crossing_measurable_excursionMoment hZ hM R r 0
  have hG (k : ℕ) : Measurable (G k) :=
    (crossing_measurable_excursionMoment hZ hM R r (k + 1)).indicator
      (𝒢.le k _ (crossing_measurableSet_laterEvent hZ hτ R T k))
  have hle : (fun ω => ENNReal.ofReal (Z (M ω).toNat ω ^ r)) ≤ᵐ[P] F + (∑' k, G k) + D := by
    filter_upwards [hfin, hZ₀, htime] with ω hf hz ht
    simpa only [Pi.add_apply, ENNReal.tsum_apply] using
      crossing_excursion_cover (R := R) (r := r) hr ω hf hz ht
  have hsum := condLExp_tsum (𝒢 0) (P := P) fun k => (hG k).aemeasurable
  have hadd := condLExp_add_left (mΩ := 𝒢 0) (P := P) (∑' k, G k) hF.aemeasurable
  have hadd' := condLExp_add_right (mΩ := 𝒢 0) (P := P) (F + (∑' k, G k))
    (Y := D) measurable_const.aemeasurable
  have hconst : condLExp (𝒢 0) P D = D := condLExp_const (𝒢.le 0) P _
  filter_upwards [condLExp_mono (mΩ := 𝒢 0) hle, hsum, hadd, hadd', hinitial, hlater, hZ₀] with
    ω hleω hsumω haddω hadd'ω hinitialω hlaterω hZ₀ω
  simp only [Pi.add_apply, ENNReal.tsum_apply, hconst] at hsumω haddω hadd'ω
  rw [hadd'ω, haddω, hsumω] at hleω
  have hmin : 0 ≤ min (Z 0 ω ^ r) (B * Z 0 ω ^ p / (1 + T) ^ γ) :=
    le_min (Real.rpow_nonneg (hZ₀ω 0) _) (div_nonneg
      (mul_nonneg hB (Real.rpow_nonneg (hZ₀ω 0) _)) (by positivity))
  have hRr : 0 ≤ R ^ r := Real.rpow_nonneg hR _
  rw [ENNReal.ofReal_add (add_nonneg hmin hC) hRr, ENNReal.ofReal_add hmin hC]
  exact hleω.trans (add_le_add (add_le_add hinitialω hlaterω) le_rfl)

/-- The conditional bound for the next `r` moment, in both regions of the recursion. -/
private theorem crossing_next_moment_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} {p r α R A : ℝ}
    (hr : 0 < r) (hrp : r < p) (hA : 0 ≤ A)
    (hZ : ∀ n, Measurable[𝒢 n] (Z n)) (hZ₀ : ∀ᵐ ω ∂P, ∀ n, 0 ≤ Z n ω)
    (hlarge : ∀ n, ∀ᵐ ω ∂P, R < Z n ω →
      condLExp (𝒢 n) P (fun ω' => ENNReal.ofReal (Z (n + 1) ω' ^ p)) ω ≤
        ENNReal.ofReal (Z n ω ^ p - Z n ω ^ (p - α)))
    (hsmall : ∀ n, ∀ᵐ ω ∂P, Z n ω ≤ R →
      condLExp (𝒢 n) P (fun ω' => ENNReal.ofReal (Z (n + 1) ω' ^ p)) ω ≤ ENNReal.ofReal (A ^ p))
    (n : ℕ) :
    ∀ᵐ ω ∂P, condLExp (𝒢 n) P (fun ω' => ENNReal.ofReal (Z (n + 1) ω' ^ r)) ω ≤
      ENNReal.ofReal (Z n ω ^ r) + ENNReal.ofReal (A ^ r) := by
  have hp := hr.trans hrp
  have hθ : 0 < r / p := div_pos hr hp
  have hrpow (z : ℝ) (hz : 0 ≤ z) :
      ENNReal.ofReal (z ^ p) ^ (r / p) = ENNReal.ofReal (z ^ r) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hz _) hθ.le, ← Real.rpow_mul hz,
      mul_div_cancel₀ r hp.ne']
  have hconv := condLExp_congr_ae (mΩ := 𝒢 n) (X := fun ω =>
    ENNReal.ofReal (Z (n + 1) ω ^ p) ^ (r / p)) (Y := fun ω =>
      ENNReal.ofReal (Z (n + 1) ω ^ r)) (hZ₀.mono fun ω hω => hrpow _ (hω (n + 1)))
  have hJ := condLExp_rpow_le (P := P) (𝒢.le n) hθ ((div_le_one hp).mpr hrp.le)
    ((((hZ (n + 1)).mono (𝒢.le (n + 1)) le_rfl).pow_const p).ennreal_ofReal.aemeasurable)
  filter_upwards [hconv, hJ, hlarge n, hsmall n, hZ₀] with ω he hJω hl hs hz
  rw [← he]
  refine hJω.trans ?_
  by_cases h : R < Z n ω
  · have hle := (hl h).trans (ENNReal.ofReal_le_ofReal
      (sub_le_self _ (Real.rpow_nonneg (hz n) _)))
    exact le_add_right ((ENNReal.rpow_le_rpow hle hθ.le).trans_eq (hrpow _ (hz n)))
  · exact le_add_left ((ENNReal.rpow_le_rpow (hs (le_of_not_gt h)) hθ.le).trans_eq (hrpow _ hA))

/-- Disintegrate over the values of a finite stopping time to apply a one-step moment bound. -/
private theorem crossing_moment_succ_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ mΩ} {V : ℕ → Ω → ℝ≥0∞} {M : Ω → ℕ∞} (a : ℝ≥0∞)
    (hV : ∀ n, Measurable[𝒢 n] (V n))
    (hM : ∀ n : ℕ, MeasurableSet[𝒢 n] {ω | M ω ≤ (n : ℕ∞)})
    (hfin : ∀ᵐ ω ∂P, M ω ≠ ⊤)
    (hstep : ∀ n, ∀ᵐ ω ∂P, condLExp (𝒢 n) P (V (n + 1)) ω ≤ V n ω + a) :
    ∀ᵐ ω ∂P, condLExp (𝒢 0) P (fun ω' => V ((M ω').toNat + 1) ω') ω ≤
      condLExp (𝒢 0) P (fun ω' => V (M ω').toNat ω') ω + a := by
  let S (n : ℕ) : Set Ω := {ω | M ω = (n : ℕ∞)}
  let F n := (S n).indicator (V (n + 1))
  let G n := (S n).indicator (V n + fun _ => a)
  have hS (n : ℕ) : MeasurableSet[𝒢 n] (S n) := crossing_stoppingTime_eq_measurable hM n
  have hF (n : ℕ) : Measurable (F n) :=
    ((hV (n + 1)).mono (𝒢.le (n + 1)) le_rfl).indicator (𝒢.le n _ (hS n))
  have hG (n : ℕ) : Measurable[𝒢 n] (G n) := ((hV n).add measurable_const).indicator (hS n)
  have hle (n : ℕ) : condLExp (𝒢 0) P (F n) ≤ᵐ[P] condLExp (𝒢 0) P (G n) := by
    have hw : Measurable[𝒢 n] ((S n).indicator (1 : Ω → ℝ≥0∞)) :=
      (measurable_const (a := (1 : ℝ≥0∞))).indicator (hS n)
    have hweighted : F n = fun ω => (S n).indicator (1 : Ω → ℝ≥0∞) ω * V (n + 1) ω := by
      funext ω
      by_cases hm : ω ∈ S n <;> simp [F, hm]
    have hin : condLExp (𝒢 n) P (F n) ≤ᵐ[P] G n := by
      rw [hweighted]
      filter_upwards [condLExp_mul_of_measurable_left (𝒢.le n) hw
        (((hV (n + 1)).mono (𝒢.le (n + 1)) le_rfl).aemeasurable), hstep n] with ω hp hs
      rw [hp]
      by_cases hm : ω ∈ S n <;> simp [G, hm, hs]
    have htower := condLExp_condLExp_of_le (P := P) (𝒢.mono (Nat.zero_le n)) (𝒢.le n) (F n)
    exact htower.symm.le.trans (condLExp_mono hin)
  have hsplit (U : ℕ → Ω → ℝ≥0∞) :
      (∑' n, (S n).indicator (U n)) =ᵐ[P] fun ω => U (M ω).toNat ω := by
    filter_upwards [hfin] with ω hf
    rw [ENNReal.tsum_apply, tsum_eq_single (M ω).toNat]
    · rw [indicator_of_mem (show ω ∈ S (M ω).toNat from (ENat.natCast_toNat hf).symm)]
    · intro n hn
      apply indicator_of_notMem
      intro hn'
      apply hn
      change M ω = (n : ℕ∞) at hn'
      rw [hn', ENat.toNat_natCast]
  have hsumF := condLExp_tsum (𝒢 0) (P := P) fun n => (hF n).aemeasurable
  have hsumG := condLExp_tsum (𝒢 0) (P := P) fun n =>
    ((hG n).mono (𝒢.le n) le_rfl).aemeasurable
  have hconvF := condLExp_congr_ae (mΩ := 𝒢 0) (hsplit fun n => V (n + 1))
  have hconvG := condLExp_congr_ae (mΩ := 𝒢 0) (hsplit fun n => V n + fun _ => a)
  have hadd := condLExp_add_right (mΩ := 𝒢 0) (P := P) (fun ω => V (M ω).toNat ω)
    (Y := fun _ => a) measurable_const.aemeasurable
  filter_upwards [ae_all_iff.mpr hle, hsumF, hsumG, hconvF, hconvG, hadd] with
    ω hleω hsumFω hsumGω hconvFω hconvGω haddω
  simp only [ENNReal.tsum_apply] at hsumFω hsumGω
  rw [← hconvFω, hsumFω]
  refine (tsum_le_tsum hleω).trans_eq ?_
  rw [← hsumGω, hconvGω]
  exact haddω.trans (by simp only [Pi.add_apply, condLExp_const (𝒢.le 0) P a])

private theorem crossing_final_constants {x y z p r γ T B D C : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hxyz : z ≤ x + 2 * y)
    (hp : 0 ≤ p) (hr : 1 ≤ r) (hT : 0 < T) (hB : 0 ≤ B)
    (hCB : B ≤ C) (hCD : D ≤ C) (hCr : (3 : ℝ) ^ (r - 1) * (2 : ℝ) ^ r ≤ C) :
    min (z ^ r) (B * z ^ p / (1 + T) ^ γ) + D ≤ C * (x ^ r + y ^ r + 1) ∧
      min (z ^ r) (B * z ^ p / (1 + T) ^ γ) + D ≤ C + C * (x + 2 * y) ^ p * (1 + T) ^ (-γ) := by
  have hx₂ : 0 ≤ 2 * y := by positivity
  have hxyr : (x + 2 * y) ^ r ≤ (3 : ℝ) ^ (r - 1) * (x ^ r + (2 * y) ^ r) := by
    have hh : (x + 2 * y) ^ r ≤ (2 : ℝ) ^ (r - 1) * (x ^ r + (2 * y) ^ r) := by
      exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow (⟨x, hx⟩ : NNReal) ⟨2 * y, hx₂⟩ hr
    exact hh.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by norm_num) (by norm_num) (sub_nonneg.mpr hr)) (by positivity))
  have h₂r : 1 ≤ (2 : ℝ) ^ r := Real.one_le_rpow (by norm_num) (zero_le_one.trans hr)
  have hzbound : z ^ r ≤ C * (x ^ r + y ^ r) := by
    calc
      _ ≤ (x + 2 * y) ^ r := Real.rpow_le_rpow hz hxyz (zero_le_one.trans hr)
      _ ≤ (3 : ℝ) ^ (r - 1) * (x ^ r + (2 * y) ^ r) := hxyr
      _ ≤ (3 : ℝ) ^ (r - 1) * ((2 : ℝ) ^ r * x ^ r + (2 : ℝ) ^ r * y ^ r) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hy]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (le_mul_of_one_le_left (Real.rpow_nonneg hx r) h₂r) le_rfl) (by positivity)
      _ = ((3 : ℝ) ^ (r - 1) * (2 : ℝ) ^ r) * (x ^ r + y ^ r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCr (by positivity)
  constructor
  · calc
      _ ≤ C * (x ^ r + y ^ r) + C := add_le_add ((min_le_left _ _).trans hzbound) hCD
      _ = _ := by ring
  · rw [Real.rpow_neg (by linarith : 0 ≤ 1 + T), ← div_eq_mul_inv]
    have hnum : B * z ^ p ≤ C * (x + 2 * y) ^ p :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz hxyz hp) hB).trans
        (mul_le_mul_of_nonneg_right hCB (Real.rpow_nonneg (by positivity) _))
    have hd := div_le_div_of_nonneg_right hnum (Real.rpow_nonneg (by linarith : 0 ≤ 1 + T) γ)
    exact add_comm C _ ▸ add_le_add ((min_le_right _ _).trans hd) hCD

/-- Proposition `prelim:prop-stopping-time` (`Yang-Mills_Global.tex`, L3843–3857,
proof L3864–4016). Conditional expectations are `condLExp` (R-001). The pathwise
premises (i), (ii) and `0 < τ ≤ 1` are read almost surely. The lagged premises
for `m ≥ 1` conditioned on `𝒢 (m - 1)` are written with `m + 1` in place of `m`.

An author decided on reading (a) of item O4 of the reviewed source packet posted on
[issue #60](https://github.com/skycao/SYMH_global_Lean/issues/60#issuecomment-7049838208).

The first conjunct is the source's assertion that “`M_T` is almost surely finite.”
Under reading (a), the source's `sup_{T>0}` and `limsup_{T→∞}` are expressed as
almost-sure bounds for each `T > 0`, with constants `C'` and `γ > 0` independent
of `T` and of the data. The third conjunct, with right-hand side
`C' + C' (X_0 + 2 Y_0)^p (1+T)^{-γ}`, is the formal content of
`limsup_{T→∞} … ≤ C'`. It implies the limsup bound almost surely as `T → ∞`
through any fixed countable set of positive horizons. The quantitative decay rate
strengthens the printed statement. -/
theorem stopping_time_moment_bound (ε c p r K q₁ q₂ : ℝ) (hr : 1 ≤ r) (hp : r + 1 / 2 < p)
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hc : 0 < c) (hK : 1 ≤ K)
    (hq₁ : 0 < q₁) (hq₂₀ : 0 ≤ q₂) (hq₂ : q₂ ≤ p) :
    ∃ C' γ : ℝ, 0 < γ ∧ ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
      [IsProbabilityMeasure P] (𝒢 : Filtration ℕ mΩ) (X Y D τ : ℕ → Ω → ℝ),
      (∀ m, Measurable[𝒢 m] (X m)) → (∀ m, Measurable[𝒢 m] (Y m)) →
      (∀ m, Measurable[𝒢 m] (D m)) →
      (∀ᵐ ω ∂P, ∀ m, 10 ≤ X m ω) → (∀ᵐ ω ∂P, 0 ≤ Y 0 ω) →
      (∀ᵐ ω ∂P, ∀ m, X (m + 1) ω ≤ X m ω - D m ω + Y (m + 1) ω + K) →
      (∀ᵐ ω ∂P, ∀ m, c * Real.sqrt (X m ω) / Real.log (X m ω) ≤ D m ω) →
      (∀ m, ∀ᵐ ω ∂P,
        condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (Y (m + 2) ω' - ε * D (m + 1) ω') ^ p) ω ≤
          ENNReal.ofReal K) →
      (∀ᵐ ω ∂P,
        condLExp (𝒢 0) P (fun ω' => ENNReal.ofReal (Y 1 ω' - ε * D 0 ω') ^ p) ω ≤
          ENNReal.ofReal (Y 0 ω) ^ p) →
      (∀ m, Measurable[𝒢 (m + 1)] (τ (m + 1))) →
      (∀ᵐ ω ∂P, ∀ m, 0 < τ (m + 1) ω ∧ τ (m + 1) ω ≤ 1) →
      (∀ m, ∀ᵐ ω ∂P,
        condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (τ (m + 2) ω' ^ (-q₁))) ω ≤
          condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (X (m + 1) ω' ^ q₂)) ω +
            ENNReal.ofReal K) →
      ∀ T : ℝ, 0 < T →
        (∀ᵐ ω ∂P, ∃ m : ℕ, 1 ≤ m ∧ T ≤ ∑ k ∈ Finset.range m, τ (k + 1) ω) ∧
        (∀ᵐ ω ∂P,
          condLExp (𝒢 0) P
              (fun ω' => ENNReal.ofReal (X (crossingIndex τ T ω' + 1) ω' ^ r)) ω ≤
            ENNReal.ofReal (C' * (X 0 ω ^ r + Y 0 ω ^ r + 1))) ∧
        (∀ᵐ ω ∂P,
          condLExp (𝒢 0) P
              (fun ω' => ENNReal.ofReal (X (crossingIndex τ T ω' + 1) ω' ^ r)) ω ≤
            ENNReal.ofReal (C' + C' * (X 0 ω + 2 * Y 0 ω) ^ p * (1 + T) ^ (-γ))) := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hrp : r < p := by linarith
  have hp₁ : 1 ≤ p := by linarith
  have hp₀ := hr₀.trans hrp
  have hmin : 1 / 2 < min (p - r) 1 := lt_min (by linarith) (by norm_num)
  let α : ℝ := (1 / 2 + min (p - r) 1) / 2
  have hα : 1 / 2 < α := by dsimp [α]; linarith
  have hαmin : α < min (p - r) 1 := by dsimp [α]; linarith
  have hα₀ : 0 < α := by linarith
  have hαp : α ≤ p := by linarith [(lt_min_iff.mp hαmin).1]
  let γ := (p - r) / α
  have hγ : 1 < γ := (one_lt_div hα₀).mpr (lt_min_iff.mp hαmin).1
  let c₀ := min c 1 * (1 - ε) / Real.sqrt 3
  let K₀ := K + 2 * K ^ (1 / p)
  have hc₀ : 0 < c₀ := div_pos (mul_pos (lt_min hc one_pos) (sub_pos.mpr hε₁)) (by positivity)
  obtain ⟨R, A, hR, hA, hRA⟩ := zLemma_exists_R_A (K := K₀) hc₀ hp₀ hα
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ := zero_le_one.trans hR₁
  obtain ⟨B, hB, hBbound⟩ := zLemma_random_excursion hp₀ hr₀ hrp hα₀ hαp hR₁
  obtain ⟨Cv, hCv, hCvbound⟩ :=
    stoppingTime_visits_and_crossing hp₀ hr₀ hrp hα₀ hαp hR₁ hA hK hq₁ hq₂₀ hq₂
  let L := A ^ p * B * ((2 : ℝ) ^ γ * Cv * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ γ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let E := L + R ^ r + A ^ r
  let C' := max (max B ((3 : ℝ) ^ (r - 1) * (2 : ℝ) ^ r)) E
  have hγ₀ := zero_lt_one.trans hγ
  refine ⟨C', γ, hγ₀, ?_⟩
  intro Ω mΩ P _ 𝒢 X Y D τ hX hY hD hX10 hY0 hrec hdecay hfluct hinit hτ hτbounds hτmom T hT
  obtain ⟨Z, hZ, hXZ, hZinit, hZrec⟩ :=
    xSup_corrected_process ε c p K hp₁ hε₀ hε₁ hc hK P 𝒢 X Y D
      hX hY hD hX10 hY0 hrec hdecay hfluct hinit
  have hZ10 : ∀ᵐ ω ∂P, ∀ m, 10 ≤ Z m ω := by
    filter_upwards [hX10, hXZ] with ω hx hz m
    exact (hx m).trans (hz m)
  have hZ₀ : ∀ᵐ ω ∂P, ∀ m, 0 ≤ Z m ω :=
    hZ10.mono fun _ hz m => (by norm_num : (0 : ℝ) ≤ 10).trans (hz m)
  obtain ⟨hlarge, hsmall⟩ := crossing_step_one_bounds hp₀ hRA hZ10 hZrec
  have hτZ (m : ℕ) : ∀ᵐ ω ∂P,
      condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (τ (m + 2) ω' ^ (-q₁))) ω ≤
        condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (Z (m + 1) ω' ^ q₂)) ω + ENNReal.ofReal K := by
    have hmono := condLExp_mono (mΩ := 𝒢 m) (X := fun ω => ENNReal.ofReal (X (m + 1) ω ^ q₂))
      (Y := fun ω => ENNReal.ofReal (Z (m + 1) ω ^ q₂)) (by
        filter_upwards [hX10, hXZ] with ω hx hz
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by linarith [hx (m + 1)]) (hz _) hq₂₀))
    filter_upwards [hτmom m, hmono] with ω hh hm
    exact hh.trans (add_le_add hm le_rfl)
  obtain ⟨hvisit, hcross⟩ := hCvbound P 𝒢 Z τ hZ hZ₀ hlarge hsmall hτ hτbounds hτZ
  let M := crossingStoppingTime τ T
  have hM := crossingStoppingTime_measurable hτ T
  have hpath := (hτbounds.and (hcross T)).mono fun _ h => crossingStoppingTime_path hT h.1 h.2
  have hfin : ∀ᵐ ω ∂P, M ω ≠ ⊤ := by
    filter_upwards [hpath] with ω h
    rw [show M ω = (crossingIndex τ T ω : ℕ∞) from h.1]
    exact ENat.natCast_ne_top _
  have htime := hpath.mono fun _ h k => (h.2.2 k).1
  have hexc := hBbound P 𝒢 Z hZ hlarge
  obtain ⟨hplain, hweighted⟩ := hexc 0 M hM fun _ => zero_le
  have hinitial := crossing_initial_excursion_bound hT hγ₀ hR₀ hZ hM
    (hpath.mono fun _ h => h.2.1) hplain hweighted
  have hlater (k : ℕ) := crossing_later_excursion_bound hγ₀ hR₀ hA hB hZ hτ hM k
    (hpath.mono fun _ h ht => ⟨(h.2.2 k).1.mpr ht, (h.2.2 k).2 ((h.2.2 k).1.mpr ht)⟩)
    (hsmall k) (hexc (k + 1) (fun ω => max (M ω) (↑(k + 1) : ℕ∞))
      (crossing_max_stoppingTime hM _) fun _ => le_max_right _ _).2
  have hsum := crossing_later_sum_bound hγ (mul_nonneg (Real.rpow_nonneg hA p) hB)
    hCv hZ hτ hvisit hlater
  have hstop := crossing_moment_at_bound hr₀.le hR₀ hT hB hL hZ hτ hM hfin hZ₀ htime hinitial hsum
  have hshift := crossing_moment_succ_bound (V := fun n ω => ENNReal.ofReal (Z n ω ^ r))
    (ENNReal.ofReal (A ^ r)) (fun n => ((hZ n).pow_const r).ennreal_ofReal)
    hM hfin (crossing_next_moment_bound hr₀ hrp hA hZ hZ₀ hlarge hsmall)
  have htransfer := condLExp_congr_ae (mΩ := 𝒢 0) (P := P)
    (X := fun ω => ENNReal.ofReal (X (crossingIndex τ T ω + 1) ω ^ r))
    (Y := fun ω => ENNReal.ofReal (X ((M ω).toNat + 1) ω ^ r)) (by
      filter_upwards [hpath] with ω hh
      rw [show M ω = (crossingIndex τ T ω : ℕ∞) from hh.1, ENat.toNat_natCast])
  have hmono := condLExp_mono (mΩ := 𝒢 0) (P := P)
    (X := fun ω => ENNReal.ofReal (X ((M ω).toNat + 1) ω ^ r))
    (Y := fun ω => ENNReal.ofReal (Z ((M ω).toNat + 1) ω ^ r)) (by
      filter_upwards [hX10, hXZ] with ω hx hz
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by linarith [hx ((M ω).toNat + 1)])
        (hz _) hr₀.le))
  let Q := condLExp (𝒢 0) P (fun ω => ENNReal.ofReal (X (crossingIndex τ T ω + 1) ω ^ r))
  have hfinal : ∀ᵐ ω ∂P,
      Q ω ≤ ENNReal.ofReal (C' * (X 0 ω ^ r + Y 0 ω ^ r + 1)) ∧
      Q ω ≤ ENNReal.ofReal (C' + C' * (X 0 ω + 2 * Y 0 ω) ^ p * (1 + T) ^ (-γ)) := by
    filter_upwards [htransfer, hmono, hshift, hstop, hX10, hY0, hZ₀, hZinit] with
      ω htransferω hmonoω hshiftω hstopω hx hy hz hzi
    have hmin₀ : 0 ≤ min (Z 0 ω ^ r) (B * Z 0 ω ^ p / (1 + T) ^ γ) :=
      le_min (Real.rpow_nonneg (hz 0) _) (div_nonneg
        (mul_nonneg hB (Real.rpow_nonneg (hz 0) _)) (by positivity))
    have hstopped := add_le_add hstopω (le_rfl (a := ENNReal.ofReal (A ^ r)))
    rw [← ENNReal.ofReal_add (add_nonneg (add_nonneg hmin₀ hL) (Real.rpow_nonneg hR₀ _))
      (Real.rpow_nonneg hA _)] at hstopped
    have hpow : Q ω ≤ ENNReal.ofReal (min (Z 0 ω ^ r) (B * Z 0 ω ^ p / (1 + T) ^ γ) + E) := by
      dsimp only [Q]
      rw [htransferω]
      exact hmonoω.trans (hshiftω.trans (hstopped.trans_eq
        (congrArg ENNReal.ofReal (by dsimp [E]; ring))))
    have hh := crossing_final_constants (C := C') (D := E) (γ := γ)
      (by linarith [hx 0]) hy (hz 0) hzi hp₀.le hr hT hB
      ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)
      ((le_max_right _ _).trans (le_max_left _ _))
    exact ⟨hpow.trans (ENNReal.ofReal_le_ofReal hh.1), hpow.trans (ENNReal.ofReal_le_ofReal hh.2)⟩
  exact ⟨hcross T, hfinal.mono fun _ h => h.1, hfinal.mono fun _ h => h.2⟩

end YangMillsGlobal

end
