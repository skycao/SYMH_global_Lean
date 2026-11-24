module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import YangMillsGlobal.Stochastic.CylindricalKernelChaining

/-!
# Dyadic aggregation of heat-rectangle supremum moments

The supremum over `Ioc 0 S ×ˢ Icc 0 T` is the countable supremum of the suprema over the closed
bands `Icc (r n) (2 * r n) ×ˢ Icc 0 T`, with `r n = 2⁻¹ ^ (n + 1) * S`. Band moment bounds
`B * ofReal (r n) ^ α` therefore sum to a geometric series.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

/-- The dyadic radius `S / 2 ^ (n + 1)`. -/
@[expose] noncomputable def cylindricalDyadicRadius (S : ℝ) (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (n + 1) * S

/-- The closed band `[r n, 2 r n] × [0, T]`. -/
@[expose] noncomputable def cylindricalDyadicBand (S T : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  Icc (cylindricalDyadicRadius S n) (2 * cylindricalDyadicRadius S n) ×ˢ Icc (0 : ℝ) T

theorem cylindricalDyadicRadius_pos {S : ℝ} (hS : 0 < S) (n : ℕ) :
    0 < cylindricalDyadicRadius S n := by
  unfold cylindricalDyadicRadius
  positivity

theorem two_mul_cylindricalDyadicRadius (S : ℝ) (n : ℕ) :
    2 * cylindricalDyadicRadius S n = (2 : ℝ)⁻¹ ^ n * S := by
  simp only [cylindricalDyadicRadius, pow_succ]
  ring

theorem two_mul_cylindricalDyadicRadius_le {S : ℝ} (hS : 0 < S) (n : ℕ) :
    2 * cylindricalDyadicRadius S n ≤ S := by
  rw [two_mul_cylindricalDyadicRadius]
  exact mul_le_of_le_one_left hS.le (pow_le_one₀ (by norm_num) (by norm_num))

private theorem tendsto_cylindricalDyadicRadius (S : ℝ) :
    Tendsto (cylindricalDyadicRadius S) atTop (𝓝 0) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ < 1)).comp (tendsto_add_atTop_nat 1)).mul_const S
  rw [zero_mul] at h
  exact h

/-- Exact coverage of the rectangle by the closed dyadic bands. -/
theorem Ioc_prod_Icc_eq_iUnion_cylindricalDyadicBand {S : ℝ} (hS : 0 < S) (T : ℝ) :
    Ioc 0 S ×ˢ Icc 0 T = ⋃ n, cylindricalDyadicBand S T n := by
  classical
  ext ⟨s, t⟩
  simp only [mem_prod, mem_iUnion, mem_Ioc, mem_Icc, cylindricalDyadicBand]
  constructor
  · rintro ⟨⟨hs0, hsS⟩, ht⟩
    have hex : ∃ n, cylindricalDyadicRadius S n ≤ s :=
      ((tendsto_cylindricalDyadicRadius S).eventually (gt_mem_nhds hs0)).exists.imp
        fun _ h => h.le
    obtain ⟨m, hm, hmin⟩ : ∃ m, cylindricalDyadicRadius S m ≤ s ∧
        ∀ k < m, ¬ cylindricalDyadicRadius S k ≤ s :=
      ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
    refine ⟨m, ⟨hm, ?_⟩, ht⟩
    cases m with
    | zero =>
      simpa only [two_mul_cylindricalDyadicRadius, pow_zero, one_mul] using hsS
    | succ k =>
      have hk := not_le.1 (hmin k (Nat.lt_succ_self k))
      rw [two_mul_cylindricalDyadicRadius]
      exact hk.le
  · rintro ⟨n, ⟨h1, h2⟩, ht⟩
    exact ⟨⟨(cylindricalDyadicRadius_pos hS n).trans_le h1,
      h2.trans (two_mul_cylindricalDyadicRadius_le hS n)⟩, ht⟩

/-- The geometric sum of the band bounds. -/
private theorem tsum_cylindricalDyadicRadius_rpow {S α : ℝ} (hα : 0 < α) (B : ℝ≥0∞) :
    ∑' n : ℕ, B * ENNReal.ofReal (cylindricalDyadicRadius S n) ^ α =
      B * ENNReal.ofReal S ^ α * ((2 : ℝ≥0∞) ^ (-α) * (1 - (2 : ℝ≥0∞) ^ (-α))⁻¹) := by
  set q : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-α) with hqdef
  have hComm (b : ℝ≥0∞) (n : ℕ) (x : ℝ) : (b ^ n) ^ x = (b ^ x) ^ n := by
    rw [← ENNReal.rpow_natCast_mul, mul_comm (n : ℝ) x, ENNReal.rpow_mul_natCast]
  have hq : ((2 : ℝ≥0∞)⁻¹) ^ α = q := by
    rw [hqdef, ENNReal.rpow_neg, ← ENNReal.inv_rpow]
  have hterm (n : ℕ) :
      ENNReal.ofReal (cylindricalDyadicRadius S n) ^ α = ENNReal.ofReal S ^ α * q ^ (n + 1) := by
    have h1 : ENNReal.ofReal (cylindricalDyadicRadius S n) =
        (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * ENNReal.ofReal S := by
      rw [cylindricalDyadicRadius, ENNReal.ofReal_mul (pow_nonneg (by norm_num) _),
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹),
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    rw [h1, ENNReal.mul_rpow_of_nonneg _ _ hα.le, hComm, hq, mul_comm]
  calc
    _ = ∑' n : ℕ, (B * ENNReal.ofReal S ^ α) * (q * q ^ n) :=
      tsum_congr fun n => by rw [hterm]; ring
    _ = (B * ENNReal.ofReal S ^ α) * (q * ∑' n : ℕ, q ^ n) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ = _ := by rw [ENNReal.tsum_geometric]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Dyadic aggregation: moment bounds `B * ofReal (r n) ^ α` for the suprema over the closed
bands `[r n, 2 r n] × [0, T]` give measurability and a moment bound for the supremum over
`Ioc 0 S ×ˢ Icc 0 T`, with the exact geometric factor `2 ^ (-α) * (1 - 2 ^ (-α))⁻¹`. -/
theorem eLpNorm_iSup_dyadic_bands_le {E : Type*} [ENorm E] {V : ℝ × ℝ → Ω → E}
    {p α S : ℝ} (hp : 1 ≤ p) (hS : 0 < S) (T : ℝ) (hα : 0 < α) (B : ℝ≥0∞)
    (hmeas : ∀ n, AEStronglyMeasurable
      (fun ω => ⨆ x ∈ cylindricalDyadicBand S T n, ‖V x ω‖ₑ) P)
    (hB : ∀ n, eLpNorm (fun ω => ⨆ x ∈ cylindricalDyadicBand S T n, ‖V x ω‖ₑ)
      (ENNReal.ofReal p) P ≤ B * ENNReal.ofReal (cylindricalDyadicRadius S n) ^ α) :
    AEStronglyMeasurable (fun ω => ⨆ x ∈ Ioc 0 S ×ˢ Icc 0 T, ‖V x ω‖ₑ) P ∧
      eLpNorm (fun ω => ⨆ x ∈ Ioc 0 S ×ˢ Icc 0 T, ‖V x ω‖ₑ) (ENNReal.ofReal p) P ≤
        B * ENNReal.ofReal S ^ α * ((2 : ℝ≥0∞) ^ (-α) * (1 - (2 : ℝ≥0∞) ^ (-α))⁻¹) := by
  let Mk (n : ℕ) : Ω → ℝ≥0∞ := (hmeas n).mk _
  have hMk (n : ℕ) : Measurable (Mk n) := (hmeas n).stronglyMeasurable_mk.measurable
  have hae : ∀ᵐ ω ∂P, ∀ n, (⨆ x ∈ cylindricalDyadicBand S T n, ‖V x ω‖ₑ) = Mk n ω :=
    ae_all_iff.2 fun n => (hmeas n).ae_eq_mk
  have hcover := Ioc_prod_Icc_eq_iUnion_cylindricalDyadicBand hS T
  have hsup (ω : Ω) : (⨆ x ∈ Ioc 0 S ×ˢ Icc 0 T, ‖V x ω‖ₑ) =
      ⨆ n, ⨆ x ∈ cylindricalDyadicBand S T n, ‖V x ω‖ₑ := by
    refine le_antisymm (iSup_le fun x => iSup_le fun hx => ?_)
      (iSup_le fun n => iSup_le fun x => iSup_le fun hx => ?_)
    · rw [hcover, mem_iUnion] at hx
      obtain ⟨n, hn⟩ := hx
      exact le_iSup_of_le n (le_iSup₂_of_le x hn le_rfl)
    · exact le_iSup₂_of_le x (by rw [hcover]; exact mem_iUnion.2 ⟨n, hx⟩) le_rfl
  have hTm : Measurable (fun ω => ⨆ n, Mk n ω) := Measurable.iSup hMk
  have hT : AEStronglyMeasurable (fun ω => ⨆ x ∈ Ioc 0 S ×ˢ Icc 0 T, ‖V x ω‖ₑ) P := by
    refine hTm.aestronglyMeasurable.congr ?_
    filter_upwards [hae] with ω hω
    rw [hsup ω]
    exact iSup_congr fun n => (hω n).symm
  have hbk (n : ℕ) : eLpNorm (Mk n) (ENNReal.ofReal p) P ≤
      B * ENNReal.ofReal (cylindricalDyadicRadius S n) ^ α :=
    (eLpNorm_congr_ae (hmeas n).ae_eq_mk.symm).le.trans (hB n)
  have hsum : eLpNorm (fun ω => ∑' n, Mk n ω) (ENNReal.ofReal p) P ≤
      ∑' n, B * ENNReal.ofReal (cylindricalDyadicRadius S n) ^ α := by
    have h := eLpNorm_tsum_weighted_iSup_ennreal_le (P := P) (ι := fun _ => Unit)
      (D := fun n _ => Mk n) (fun n _ => hMk n) hp (fun _ => 1)
      (fun n => B * ENNReal.ofReal (cylindricalDyadicRadius S n) ^ α)
      (fun _ => ENNReal.one_ne_top) (fun n _ => hbk n)
    simpa only [iSup_unique, one_mul, Fintype.card_unit, Nat.cast_one, ENNReal.one_rpow] using h
  refine ⟨hT, ?_⟩
  calc
    _ ≤ eLpNorm (fun ω => ∑' n, Mk n ω) (ENNReal.ofReal p) P := by
      refine eLpNorm_mono_enorm_ae hT ?_
      filter_upwards [hae] with ω hω
      simp only [enorm_eq_self]
      rw [hsup ω]
      exact iSup_le fun n => (hω n).le.trans (le_tsum (fun k => Mk k ω) n)
    _ ≤ _ := hsum
    _ = _ := tsum_cylindricalDyadicRadius_rpow hα B

end YangMillsGlobal

end
