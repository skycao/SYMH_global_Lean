/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Local.TimeRegLrENorm
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import YangMillsGlobal.Stochastic.WickBandSum
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Dyadic cutoff sums of Banach-valued Hölder primitives (L11540–11548)

Internal deterministic step: from summable cutoff suprema, a zero range and a plateau, the
cutoff band sums of time primitives converge in the Hölder norm with an explicit tail.
The limit is only a primitive, so the limiting object may be a time distribution. -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

section BandPrimitive

variable {B : Type*} [NormedAddCommGroup B]

/-- Internal: the Banach-valued analogue of `timeHolderLrENorm` on `[0, T]`. -/
@[expose] noncomputable def timeHolderENorm (T γ : ℝ) (f : ℝ → B) : ℝ≥0∞ :=
  (⨆ t ∈ Icc (0 : ℝ) T, ‖f t‖ₑ) +
    ⨆ s ∈ Icc (0 : ℝ) T, ⨆ t ∈ Ioc s T, ‖f t - f s‖ₑ / ENNReal.ofReal ((t - s) ^ γ)

private theorem timeHolder_enorm_sub_le (a b : B) : ‖a - b‖ₑ ≤ ‖a‖ₑ + ‖b‖ₑ := by
  simpa only [sub_eq_add_neg, enorm_neg] using enorm_add_le a (-b)

/-- Internal: the extended norm of a series is at most the series of extended norms
(no completeness or summability needed). -/
private theorem timeHolder_enorm_tsum_le {ι : Type*} (f : ι → B) :
    ‖∑' i, f i‖ₑ ≤ ∑' i, ‖f i‖ₑ := by
  by_cases h : ∑' i, ‖f i‖ₑ = ⊤
  · rw [h]
    exact le_top
  have hn : Summable (fun i => ‖f i‖₊) :=
    ENNReal.tsum_coe_ne_top_iff_summable.1 (by simpa only [enorm_eq_nnnorm] using h)
  simp only [enorm_eq_nnnorm]
  rw [← ENNReal.coe_tsum hn]
  exact ENNReal.coe_le_coe.2 (nnnorm_tsum_le hn)

/-- Internal: a family with finite extended-norm series is summable in a complete space. -/
private theorem timeHolder_summable_of_tsum_enorm_ne_top [CompleteSpace B] {ι : Type*} {f : ι → B}
    (h : ∑' i, ‖f i‖ₑ ≠ ⊤) : Summable f := by
  have hn : Summable (fun i => ‖f i‖₊) :=
    ENNReal.tsum_coe_ne_top_iff_summable.1 (by simpa only [enorm_eq_nnnorm] using h)
  exact Summable.of_norm (by simpa only [coe_nnnorm] using NNReal.summable_coe.2 hn)

private theorem enorm_le_timeHolderENorm {T γ : ℝ} {f : ℝ → B} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖f t‖ₑ ≤ timeHolderENorm T γ f := by
  unfold timeHolderENorm
  exact (le_iSup₂ (f := fun t (_ : t ∈ Icc (0 : ℝ) T) => ‖f t‖ₑ) t ht).trans le_self_add

private theorem timeHolderENorm_eq_zero {T γ : ℝ} {f : ℝ → B} (hf : ∀ t ∈ Icc (0 : ℝ) T, f t = 0) :
    timeHolderENorm T γ f = 0 := by
  have h₁ : (⨆ t ∈ Icc (0 : ℝ) T, ‖f t‖ₑ) = 0 :=
    le_antisymm (iSup₂_le fun t ht => by simp [hf t ht]) zero_le
  have h₂ : (⨆ s ∈ Icc (0 : ℝ) T, ⨆ t ∈ Ioc s T,
      ‖f t - f s‖ₑ / ENNReal.ofReal ((t - s) ^ γ)) = 0 :=
    le_antisymm (iSup₂_le fun s hs => iSup₂_le fun t ht => by
      simp [hf t ⟨hs.1.trans ht.1.le, ht.2⟩, hf s hs, ENNReal.zero_div]) zero_le
  rw [timeHolderENorm, h₁, h₂, add_zero]

private theorem timeHolderENorm_sub_le {T γ : ℝ} (f g : ℝ → B) :
    timeHolderENorm T γ (f - g) ≤ timeHolderENorm T γ f + timeHolderENorm T γ g := by
  have hSup : (⨆ t ∈ Icc (0 : ℝ) T, ‖(f - g) t‖ₑ) ≤
      (⨆ t ∈ Icc (0 : ℝ) T, ‖f t‖ₑ) + ⨆ t ∈ Icc (0 : ℝ) T, ‖g t‖ₑ := by
    refine iSup₂_le fun t ht => (timeHolder_enorm_sub_le (f t) (g t)).trans ?_
    exact add_le_add (le_iSup_of_le t (le_iSup_of_le ht le_rfl))
      (le_iSup_of_le t (le_iSup_of_le ht le_rfl))
  have hOsc : (⨆ s ∈ Icc (0 : ℝ) T, ⨆ t ∈ Ioc s T,
        ‖(f - g) t - (f - g) s‖ₑ / ENNReal.ofReal ((t - s) ^ γ)) ≤
      (⨆ s ∈ Icc (0 : ℝ) T, ⨆ t ∈ Ioc s T, ‖f t - f s‖ₑ / ENNReal.ofReal ((t - s) ^ γ)) +
        ⨆ s ∈ Icc (0 : ℝ) T, ⨆ t ∈ Ioc s T,
          ‖g t - g s‖ₑ / ENNReal.ofReal ((t - s) ^ γ) := by
    refine iSup₂_le fun s hs => iSup₂_le fun t ht => ?_
    have h : (f - g) t - (f - g) s = (f t - f s) - (g t - g s) :=
      sub_sub_sub_comm (f t) (g t) (f s) (g s)
    rw [h]
    simp only [div_eq_mul_inv]
    refine (mul_le_mul_left (timeHolder_enorm_sub_le (f t - f s) (g t - g s)) _).trans ?_
    rw [add_mul]
    exact add_le_add
      (le_iSup_of_le s (le_iSup_of_le hs (le_iSup_of_le t (le_iSup_of_le ht le_rfl))))
      (le_iSup_of_le s (le_iSup_of_le hs (le_iSup_of_le t (le_iSup_of_le ht le_rfl))))
  unfold timeHolderENorm
  exact (add_le_add hSup hOsc).trans_eq (add_add_add_comm _ _ _ _)

/-- Internal: pointwise domination of values and increments by series gives the
Hölder norm bound by the series of Hölder norms. -/
private theorem timeHolderENorm_le_tsum {ι : Type*} {T γ : ℝ} (g : ℝ → B) (f : ι → ℝ → B)
    (hv : ∀ t ∈ Icc (0 : ℝ) T, ‖g t‖ₑ ≤ ∑' i, ‖f i t‖ₑ)
    (hd : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Ioc s T, ‖g t - g s‖ₑ ≤ ∑' i, ‖f i t - f i s‖ₑ) :
    timeHolderENorm T γ g ≤ ∑' i, timeHolderENorm T γ (f i) := by
  have h₁ : (⨆ t ∈ Icc (0 : ℝ) T, ‖g t‖ₑ) ≤ ∑' i, ⨆ t ∈ Icc (0 : ℝ) T, ‖f i t‖ₑ :=
    iSup₂_le fun t ht => (hv t ht).trans
      (tsum_le_tsum fun i => le_iSup_of_le t (le_iSup_of_le ht le_rfl))
  have h₂ : (⨆ s ∈ Icc (0 : ℝ) T, ⨆ t ∈ Ioc s T,
        ‖g t - g s‖ₑ / ENNReal.ofReal ((t - s) ^ γ)) ≤
      ∑' i, ⨆ s ∈ Icc (0 : ℝ) T, ⨆ t ∈ Ioc s T,
        ‖f i t - f i s‖ₑ / ENNReal.ofReal ((t - s) ^ γ) := by
    refine iSup₂_le fun s hs => iSup₂_le fun t ht => ?_
    simp only [div_eq_mul_inv]
    refine (mul_le_mul_left (hd s hs t ht) _).trans ?_
    rw [← ENNReal.tsum_mul_right]
    exact tsum_le_tsum fun i =>
      le_iSup_of_le s (le_iSup_of_le hs (le_iSup_of_le t (le_iSup_of_le ht le_rfl)))
  unfold timeHolderENorm
  rw [tsum_add]
  exact add_le_add h₁ h₂

/-- Internal (L11540–11548, deterministic part): cutoff band sums of primitives with a zero
range, a plateau and summable cutoff suprema. They converge in the Hölder norm to a
limit primitive, with an explicit tail, a Cauchy bound and pointwise convergence. -/
theorem timeHolderENorm_dyadic_cutoff_tail [CompleteSpace B] {T γ : ℝ}
    (U : ℕ × ℕ → ℕ → ℝ → B)
    (hZero : ∀ ij k, k + 2 ≤ max ij.1 ij.2 → ∀ t ∈ Icc (0 : ℝ) T, U ij k t = 0)
    (hPlateau : ∀ ij k, max ij.1 ij.2 + 3 ≤ k → ∀ t ∈ Icc (0 : ℝ) T,
      U ij k t = U ij (max ij.1 ij.2 + 3) t)
    (hSum : ∑' ij, ⨆ k, timeHolderENorm T γ (U ij k) ≠ ⊤) :
    let b (ij : ℕ × ℕ) := ⨆ k, timeHolderENorm T γ (U ij k)
    let S (k : ℕ) (t : ℝ) := ∑ ij ∈ Finset.range (k + 2) ×ˢ Finset.range (k + 2), U ij k t
    let V (t : ℝ) := ∑' ij, U ij (max ij.1 ij.2 + 3) t
    (∀ k, ∀ t ∈ Icc (0 : ℝ) T, S k t = ∑' ij, U ij k t) ∧
    (∀ k, timeHolderENorm T γ (S k) ≤ ∑' ij, b ij) ∧
    timeHolderENorm T γ V ≤ ∑' ij, b ij ∧
    (∀ k, timeHolderENorm T γ (S k - V) ≤
      ∑' ij, if max ij.1 ij.2 + 3 ≤ k then 0 else 2 * b ij) ∧
    Tendsto (fun k => timeHolderENorm T γ (S k - V)) atTop (𝓝 0) ∧
    (∀ k l, timeHolderENorm T γ (S k - S l) ≤
      timeHolderENorm T γ (S k - V) + timeHolderENorm T γ (S l - V)) ∧
    (∀ t ∈ Icc (0 : ℝ) T, Tendsto (fun k => S k t) atTop (𝓝 (V t))) ∧
    ((∀ ij k, U ij k 0 = 0) → V 0 = 0 ∧ ∀ k, S k 0 = 0) := by
  intro b S V
  have hb (ij : ℕ × ℕ) (k : ℕ) : timeHolderENorm T γ (U ij k) ≤ b ij :=
    le_iSup (fun k => timeHolderENorm T γ (U ij k)) k
  have hSummable (κ : ℕ × ℕ → ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      Summable (fun ij => U ij (κ ij) t) :=
    timeHolder_summable_of_tsum_enorm_ne_top (ne_top_of_le_ne_top hSum
      (tsum_le_tsum fun ij =>
        (enorm_le_timeHolderENorm (γ := γ) (f := U ij (κ ij)) ht).trans (hb ij (κ ij))))
  have hSumK (k : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : Summable (fun ij => U ij k t) :=
    hSummable (fun _ => k) t ht
  have hSumL (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      Summable (fun ij => U ij (max ij.1 ij.2 + 3) t) :=
    hSummable (fun ij => max ij.1 ij.2 + 3) t ht
  have hS (k : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : S k t = ∑' ij, U ij k t := by
    change (∑ ij ∈ Finset.range (k + 2) ×ˢ Finset.range (k + 2), U ij k t) = _
    refine (tsum_eq_sum fun ij hij => hZero ij k ?_ t ht).symm
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hij
    rcases hij with h | h
    · exact h.trans (le_max_left _ _)
    · exact h.trans (le_max_right _ _)
  have hUnifS (k : ℕ) : timeHolderENorm T γ (S k) ≤ ∑' ij, b ij := by
    refine (timeHolderENorm_le_tsum (S k) (fun ij => U ij k) (fun t ht => ?_)
      (fun s hs t ht => ?_)).trans (tsum_le_tsum fun ij => hb ij k)
    · rw [hS k t ht]
      exact timeHolder_enorm_tsum_le _
    · have ht' : t ∈ Icc (0 : ℝ) T := ⟨hs.1.trans ht.1.le, ht.2⟩
      rw [hS k t ht', hS k s hs, ← (hSumK k t ht').tsum_sub (hSumK k s hs)]
      exact timeHolder_enorm_tsum_le _
  have hUnifV : timeHolderENorm T γ V ≤ ∑' ij, b ij := by
    refine (timeHolderENorm_le_tsum V (fun ij => U ij (max ij.1 ij.2 + 3)) (fun t _ => ?_)
      (fun s hs t ht => ?_)).trans (tsum_le_tsum fun ij => hb ij _)
    · change ‖∑' ij, U ij (max ij.1 ij.2 + 3) t‖ₑ ≤ _
      exact timeHolder_enorm_tsum_le _
    · have ht' : t ∈ Icc (0 : ℝ) T := ⟨hs.1.trans ht.1.le, ht.2⟩
      change ‖(∑' ij, U ij (max ij.1 ij.2 + 3) t) - ∑' ij, U ij (max ij.1 ij.2 + 3) s‖ₑ ≤ _
      rw [← (hSumL t ht').tsum_sub (hSumL s hs)]
      exact timeHolder_enorm_tsum_le _
  have hDiff (k : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      (S k - V) t = ∑' ij, (U ij k t - U ij (max ij.1 ij.2 + 3) t) := by
    rw [Pi.sub_apply, hS k t ht]
    exact ((hSumK k t ht).tsum_sub (hSumL t ht)).symm
  have hTailBound (k : ℕ) : timeHolderENorm T γ (S k - V) ≤
      ∑' ij, if max ij.1 ij.2 + 3 ≤ k then 0 else 2 * b ij := by
    refine (timeHolderENorm_le_tsum (S k - V) (fun ij => U ij k - U ij (max ij.1 ij.2 + 3))
      (fun t ht => ?_) (fun s hs t ht => ?_)).trans (tsum_le_tsum fun ij => ?_)
    · rw [hDiff k t ht]
      exact timeHolder_enorm_tsum_le _
    · have ht' : t ∈ Icc (0 : ℝ) T := ⟨hs.1.trans ht.1.le, ht.2⟩
      rw [hDiff k t ht', hDiff k s hs, ← ((hSumK k t ht').sub (hSumL t ht')).tsum_sub
        ((hSumK k s hs).sub (hSumL s hs))]
      exact timeHolder_enorm_tsum_le _
    · split_ifs with h
      · exact (timeHolderENorm_eq_zero (f := U ij k - U ij (max ij.1 ij.2 + 3))
          fun t ht => by rw [Pi.sub_apply, hPlateau ij k h t ht, sub_self]).le
      · calc timeHolderENorm T γ (U ij k - U ij (max ij.1 ij.2 + 3))
            ≤ timeHolderENorm T γ (U ij k) +
                timeHolderENorm T γ (U ij (max ij.1 ij.2 + 3)) := timeHolderENorm_sub_le _ _
          _ ≤ b ij + b ij := add_le_add (hb ij k) (hb ij _)
          _ = 2 * b ij := (two_mul _).symm
  have hTail : Tendsto (fun k => ∑' ij : ℕ × ℕ,
      if max ij.1 ij.2 + 3 ≤ k then (0 : ℝ≥0∞) else 2 * b ij) atTop (𝓝 0) := by
    have hle (k : ℕ) :
        (fun ij : ℕ × ℕ => if max ij.1 ij.2 + 3 ≤ k then (0 : ℝ≥0∞) else 2 * b ij)
          ≤ᵐ[Measure.count] fun ij => 2 * b ij :=
      ae_of_all _ fun ij => by
        change (if max ij.1 ij.2 + 3 ≤ k then (0 : ℝ≥0∞) else 2 * b ij) ≤ 2 * b ij
        split_ifs
        · exact zero_le
        · exact le_rfl
    have hfin : ∫⁻ ij, 2 * b ij ∂(Measure.count : Measure (ℕ × ℕ)) ≠ ⊤ := by
      rw [lintegral_count, ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top (by simp) hSum
    have hlim : ∀ᵐ ij ∂(Measure.count : Measure (ℕ × ℕ)), Tendsto
        (fun k => if max ij.1 ij.2 + 3 ≤ k then (0 : ℝ≥0∞) else 2 * b ij) atTop (𝓝 0) :=
      ae_of_all _ fun ij => by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop (max ij.1 ij.2 + 3)] with k hk
        exact (ite_eq_left hk).symm
    have h := tendsto_lintegral_of_dominated_convergence (μ := Measure.count)
      (F := fun k (ij : ℕ × ℕ) => if max ij.1 ij.2 + 3 ≤ k then (0 : ℝ≥0∞) else 2 * b ij)
      (f := fun _ => 0) (fun ij => 2 * b ij) (fun k => measurable_of_countable _) hle hfin hlim
    simpa only [lintegral_count, tsum_zero] using h
  have hTendsto : Tendsto (fun k => timeHolderENorm T γ (S k - V)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTail (fun _ => zero_le)
      hTailBound
  have hCauchy (k l : ℕ) : timeHolderENorm T γ (S k - S l) ≤
      timeHolderENorm T γ (S k - V) + timeHolderENorm T γ (S l - V) := by
    have h : S k - S l = (S k - V) - (S l - V) := (sub_sub_sub_cancel_right _ _ _).symm
    rw [h]
    exact timeHolderENorm_sub_le _ _
  have hPoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      Tendsto (fun k => S k t) atTop (𝓝 (V t)) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTendsto
      (fun _ => zero_le) fun k => ?_
    change edist (S k t) (V t) ≤ timeHolderENorm T γ (S k - V)
    rw [edist_eq_enorm_sub]
    exact enorm_le_timeHolderENorm (f := S k - V) ht
  refine ⟨hS, hUnifS, hUnifV, hTailBound, hTendsto, hCauchy, hPoint, fun h0 => ⟨?_, fun k => ?_⟩⟩
  · change (∑' ij, U ij (max ij.1 ij.2 + 3) 0) = 0
    simp only [h0, tsum_zero]
  · change (∑ ij ∈ Finset.range (k + 2) ×ˢ Finset.range (k + 2), U ij k 0) = 0
    simp only [h0, Finset.sum_const_zero]

end BandPrimitive

/-- The frozen spatial Hölder norm agrees with the Hölder norm in `Lp`. -/
theorem timeHolderLrENorm_eq_timeHolderENorm_Lp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T γ : ℝ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {f : ℝ → Torus2 → E}
    (G : ℝ → Lp E r (volume : Measure Torus2))
    (hG : ∀ t ∈ Icc (0 : ℝ) T, (G t : Torus2 → E) =ᵐ[volume] f t) :
    timeHolderLrENorm T γ r f = timeHolderENorm T γ G := by
  unfold timeHolderLrENorm timeHolderENorm
  congr 1
  · refine iSup_congr fun t => iSup_congr fun ht => ?_
    rw [Lp.enorm_def, eLpNorm_congr_ae (hG t ht)]
  · refine iSup_congr fun s => iSup_congr fun hs => iSup_congr fun t => iSup_congr fun ht => ?_
    rw [Lp.enorm_def, eLpNorm_congr_ae ((Lp.coeFn_sub (G t) (G s)).trans
      ((hG t ⟨hs.1.trans ht.1.le, ht.2⟩).sub (hG s hs)))]

section LpPrimitives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On the time slab a field of finite negative temporal norm has
an `L^r`-valued primitive represented by the pointwise spatial sections. -/
theorem exists_Lp_primitive_of_timeRegLrENorm_ne_top
    {T a : ℝ} {r : ℝ≥0∞} (ha : a < 0) {f : ℝ → Torus2 → E}
    (hNorm : timeRegLrENorm T a r f ≠ ∞) :
    timeRegLrENorm T a r f = timeHolderLrENorm T (1 + a) r (fun t x => ∫ s in 0..t, f s x) ∧
    (∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => f s x) (Ioc 0 T)) ∧
      ∃ F : ℝ → Lp E r (volume : Measure Torus2), ∀ t ∈ Icc (0 : ℝ) T,
        (F t : Torus2 → E) =ᵐ[volume] fun x => ∫ s in 0..t, f s x := by
  have hGood : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Ioc (0 : ℝ) T)).prod (volume : Measure Torus2)) ∧
      ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => f s x) (Ioc 0 T) := by
    by_contra h
    exact hNorm (by rw [timeRegLrENorm, ite_eq_left ha, ite_eq_right h])
  have hEq : timeRegLrENorm T a r f =
      timeHolderLrENorm T (1 + a) r (fun t x => ∫ s in 0..t, f s x) := by
    rw [timeRegLrENorm, ite_eq_left ha, ite_eq_left hGood]
  let G (t : ℝ) (x : Torus2) := ∫ s in 0..t, f s x
  have hG (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : MemLp (G t) r volume := by
    have hle : eLpNorm (G t) r volume ≤ timeRegLrENorm T a r f := by
      rw [hEq]
      change _ ≤ timeHolderLrENorm T (1 + a) r G
      unfold timeHolderLrENorm
      exact (le_iSup₂ (f := fun t (_ : t ∈ Icc (0 : ℝ) T) => eLpNorm (G t) r volume)
        t ht).trans le_self_add
    exact hle.trans_lt (lt_top_iff_ne_top.2 hNorm)
  classical
  let F (t : ℝ) : Lp E r (volume : Measure Torus2) :=
    if ht : t ∈ Icc 0 T then (hG t ht).toLp (G t) else 0
  refine ⟨hEq, hGood.2, F, fun t ht => ?_⟩
  simp only [F, dite_eq_left ht]
  exact (hG t ht).coeFn_toLp

end LpPrimitives

section MeasurableBands

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {P : Measure Ω} [SFinite P] {T a : ℝ} {r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- The time primitives of the finite cutoff sums converge almost surely in
spatial `Lp` with the positive time Hölder norm. The bound uses the tail of
the series of cutoff suprema of the negative norms. -/
theorem ae_exists_Lp_dyadic_cutoff_limit (hT : 0 ≤ T) (ha : a < 0)
    (Q : (ℕ × ℕ) → ℕ → ℝ → Torus2 → Ω → E)
    (hQ : ∀ ij k, Measurable (fun z : (ℝ × Torus2) × Ω => Q ij k z.1.1 z.1.2 z.2))
    (hZero : ∀ ij k, k + 2 ≤ max ij.1 ij.2 → ∀ t ∈ Ioc (0 : ℝ) T, ∀ x,
      (fun ω => Q ij k t x ω) =ᵐ[P] 0)
    (hPlateau : ∀ ij k, max ij.1 ij.2 + 3 ≤ k → ∀ t ∈ Ioc (0 : ℝ) T, ∀ x,
      (fun ω => Q ij k t x ω) =ᵐ[P] fun ω => Q ij (max ij.1 ij.2 + 3) t x ω)
    (hFinite : ∀ᵐ ω ∂P,
      (∑' ij, ⨆ k, timeRegLrENorm T a r (fun t x => Q ij k t x ω)) < ∞) :
    ∀ᵐ ω ∂P,
      ∃ (S : ℕ → ℝ → Lp E r (volume : Measure Torus2)) (V : ℝ → Lp E r volume),
        (∀ k t, t ∈ Icc (0 : ℝ) T → (S k t : Torus2 → E) =ᵐ[volume] fun x =>
          ∫ s in (0 : ℝ)..t, ∑ ij ∈ Finset.range (k + 2) ×ˢ Finset.range (k + 2), Q ij k s x ω) ∧
        V 0 = 0 ∧
        timeHolderENorm T (1 + a) V ≤
          ∑' ij, ⨆ k, timeRegLrENorm T a r (fun t x => Q ij k t x ω) ∧
        (∀ k, timeHolderENorm T (1 + a) (S k - V) ≤
          ∑' ij, if max ij.1 ij.2 + 3 ≤ k then 0 else
            2 * ⨆ l, timeRegLrENorm T a r (fun t x => Q ij l t x ω)) ∧
        Tendsto (fun k => timeHolderENorm T (1 + a) (S k - V)) atTop (𝓝 0) := by
  have hZ : ∀ᵐ ω ∂P, ∀ ij k, k + 2 ≤ max ij.1 ij.2 → ∀ t ∈ Icc (0 : ℝ) T,
      (fun x => ∫ s in (0 : ℝ)..t, Q ij k s x ω) =ᵐ[volume] 0 := by
    refine ae_all_iff.2 fun ij => ae_all_iff.2 fun k => ?_
    by_cases hk : k + 2 ≤ max ij.1 ij.2
    · have h := ae_timePrimitive_congr (T := T) (G := fun _ _ _ => 0)
        (hQ ij k) measurable_const (hZero ij k hk)
      filter_upwards [h] with ω hω _ t ht
      filter_upwards [hω t ht] with x hx
      change (∫ s in (0 : ℝ)..t, Q ij k s x ω) = (0 : E)
      simpa only [intervalIntegral.integral_zero] using hx
    · exact ae_of_all _ fun _ h => (hk h).elim
  have hP : ∀ᵐ ω ∂P, ∀ ij k, max ij.1 ij.2 + 3 ≤ k → ∀ t ∈ Icc (0 : ℝ) T,
      (fun x => ∫ s in (0 : ℝ)..t, Q ij k s x ω) =ᵐ[volume]
        fun x => ∫ s in (0 : ℝ)..t, Q ij (max ij.1 ij.2 + 3) s x ω := by
    refine ae_all_iff.2 fun ij => ae_all_iff.2 fun k => ?_
    by_cases hk : max ij.1 ij.2 + 3 ≤ k
    · exact (ae_timePrimitive_congr (T := T) (hQ ij k) (hQ ij (max ij.1 ij.2 + 3))
        (hPlateau ij k hk)).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => (hk h).elim
  filter_upwards [hFinite, hZ, hP] with ω hω hz hp
  let f (ij : ℕ × ℕ) (k : ℕ) (t : ℝ) (x : Torus2) := Q ij k t x ω
  let b (ij : ℕ × ℕ) (k : ℕ) := timeRegLrENorm T a r (f ij k)
  have hData (ij : ℕ × ℕ) (k : ℕ) :=
    exists_Lp_primitive_of_timeRegLrENorm_ne_top (r := r) ha (f := f ij k)
      (ne_top_of_le_ne_top hω.ne
        ((le_iSup (b ij) k).trans (le_tsum (fun ij => ⨆ l, b ij l) ij)))
  choose U hU using fun ij k => (hData ij k).2.2
  have hBound (ij : ℕ × ℕ) (k : ℕ) : timeHolderENorm T (1 + a) (U ij k) = b ij k :=
    (timeHolderLrENorm_eq_timeHolderENorm_Lp (U ij k) (hU ij k)).symm.trans
      (hData ij k).1.symm
  have hUS (ij : ℕ × ℕ) (k : ℕ) (hk : k + 2 ≤ max ij.1 ij.2)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : U ij k t = 0 :=
    Lp.ext ((hU ij k t ht).trans ((hz ij k hk t ht).trans (Lp.coeFn_zero _ _ _).symm))
  have hUP (ij : ℕ × ℕ) (k : ℕ) (hk : max ij.1 ij.2 + 3 ≤ k)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : U ij k t = U ij (max ij.1 ij.2 + 3) t :=
    Lp.ext ((hU ij k t ht).trans ((hp ij k hk t ht).trans
      (hU ij (max ij.1 ij.2 + 3) t ht).symm))
  let S (k : ℕ) (t : ℝ) := ∑ ij ∈ Finset.range (k + 2) ×ˢ Finset.range (k + 2), U ij k t
  let V (t : ℝ) := ∑' ij, U ij (max ij.1 ij.2 + 3) t
  have hN : (∑' ij, ⨆ k, timeHolderENorm T (1 + a) (U ij k)) ≠ ∞ := by
    simp only [hBound]
    exact hω.ne
  obtain ⟨_, _, hV, hTail, hConv, _, _, hInitial⟩ :=
    timeHolderENorm_dyadic_cutoff_tail U hUS hUP hN
  have hU₀ (ij : ℕ × ℕ) (k : ℕ) : U ij k 0 = 0 := by
    apply Lp.ext
    refine (hU ij k 0 ⟨le_rfl, hT⟩).trans ?_
    filter_upwards [Lp.coeFn_zero E r (volume : Measure Torus2)] with x hx
    exact (intervalIntegral.integral_same).trans hx.symm
  refine ⟨S, V, ?_, (hInitial hU₀).1, ?_, ?_, hConv⟩
  · intro k t ht
    let I := Finset.range (k + 2) ×ˢ Finset.range (k + 2)
    change ((∑ ij ∈ I, U ij k t : Lp E r volume) : Torus2 → E) =ᵐ[volume] _
    refine (Lp.coeFn_fun_finsetSum I (fun ij => U ij k t)).trans ?_
    have hRep : ∀ᵐ x ∂(volume : Measure Torus2), ∀ ij ∈ I,
        U ij k t x = ∫ s in (0 : ℝ)..t, f ij k s x :=
      (ae_ball_iff I.finite_toSet.countable).2 (fun ij _ => hU ij k t ht)
    have hs : ∀ᵐ x ∂(volume : Measure Torus2), ∀ ij,
        IntegrableOn (fun s => f ij k s x) (Ioc (0 : ℝ) T) :=
      ae_all_iff.2 fun ij => (hData ij k).2.1
    filter_upwards [hRep, hs] with x hEq hx
    rw [intervalIntegral.integral_finsetSum fun ij _ =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
        ((hx ij).mono_set (Ioc_subset_Ioc_right ht.2))]
    exact Finset.sum_congr rfl hEq
  · simpa only [hBound] using hV
  · intro k
    simpa only [hBound] using hTail k

end MeasurableBands

end YangMillsGlobal

end
