/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.SYMHEps.IsSYMHEpsSol
import YangMillsGlobal.SYMHEps.ZeroTimeHeatPairing
import YangMillsGlobal.SYMHEps.UniformAdjointEnergy
import YangMillsGlobal.SYMHEps.CoefficientGrowth
import YangMillsGlobal.Heat.PositiveTimeEvolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Provider for the frozen anchor `isSYMHEpsSol_unique_v1`

For the uniqueness assertion in `Yang-Mills_Global.tex` L1716, pair the
coupled difference with its reversed positive-slab adjoint. Compare its
starting value to the flat heat flow from the cutoff. The uniform energy
and dissipation bound controls the derivative of this pairing, and both
negative Hölder trace differences tend to zero. Testing with the actual
difference proves equality at every positive time.

The registered provider is quarantined while the anchor is `DRAFT_SORRY`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval InnerProductSpace NNReal Topology

namespace YangMillsGlobal

private theorem eq_zero_of_abs_le_mul_of_tendsto_zeroTime {T b K : ℝ}
    (hT : 0 < T) (hb : 0 < b) (hK : 0 ≤ K) (x : ℝ) (fA fΦ : ℝ → ℝ≥0∞)
    (hA : Tendsto fA (𝓝[Ioc 0 T] 0) (𝓝 0))
    (hΦ : Tendsto fΦ (𝓝[Ioc 0 T] 0) (𝓝 0))
    (hbound : ∀ a ∈ Ioc 0 (b / 2), ∀ ηA ηΦ : ℝ, 0 ≤ ηA → 0 ≤ ηΦ →
      fA a ≤ ENNReal.ofReal ηA → fΦ a ≤ ENNReal.ofReal ηΦ → |x| ≤ K * (ηA + ηΦ)) :
    x = 0 := by
  have : (𝓝[Ioc 0 T] (0 : ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hT.ne]
    exact ⟨le_rfl, hT.le⟩
  have hsmall (ε : ℝ) (hε : 0 < ε) : |x| ≤ ε := by
    let δ := ε / (2 * (K + 1))
    have hdenom : 0 < 2 * (K + 1) := by positivity
    have hδ : 0 < δ := div_pos hε hdenom
    have hd : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.2 hδ
    have eA : ∀ᶠ a in 𝓝[Ioc 0 T] (0 : ℝ), fA a ≤ ENNReal.ofReal δ :=
      hA.eventually (ge_mem_nhds hd)
    have eΦ : ∀ᶠ a in 𝓝[Ioc 0 T] (0 : ℝ), fΦ a ≤ ENNReal.ofReal δ :=
      hΦ.eventually (ge_mem_nhds hd)
    have eT : ∀ᶠ a in 𝓝[Ioc 0 T] (0 : ℝ), a ∈ Ioc 0 T := self_mem_nhdsWithin
    have eb : ∀ᶠ a in 𝓝[Ioc 0 T] (0 : ℝ), a < b / 2 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hb))
    obtain ⟨a, h1, h2, h3, h4⟩ := (eA.and (eΦ.and (eT.and eb))).exists
    calc
      |x| ≤ K * (δ + δ) := hbound a ⟨h3.1, h4.le⟩ δ δ hδ.le hδ.le h1 h2
      _ ≤ (K + 1) * (2 * δ) := by nlinarith only [hδ.le]
      _ = ε := by
        change (K + 1) * (2 * (ε / (2 * (K + 1)))) = ε
        field_simp [hdenom.ne', (show K + 1 ≠ 0 by linarith)]
  by_contra hx
  have hp := abs_pos.2 hx
  have h := hsmall (|x| / 2) (half_pos hp)
  linarith only [hp, h]

private theorem eq_zero_of_integral_inner_self_eq_zero_torus
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Torus2 → E) (hf : Continuous f) (h : ∫ x, inner ℝ (f x) (f x) = 0) :
    ∀ x, f x = 0 := by
  have hc : Continuous (fun x => ‖f x‖ ^ 2) := hf.norm.pow 2
  have hi : Integrable (fun x => ‖f x‖ ^ 2) volume :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h0 : ∫ x, ‖f x‖ ^ 2 = 0 := by simpa only [real_inner_self_eq_norm_sq] using h
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hi).mp h0
  have hz : (fun x => ‖f x‖ ^ 2) = fun _ => (0 : ℝ) :=
    (hc.ae_eq_iff_eq volume continuous_const).mp hae
  intro x
  have hx := congrFun hz x
  simpa using hx

private theorem abs_integral_inner_le_of_flatHeatLag_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f g : C(Torus2, E)) (K : ℝ) (hK : ∀ x, ‖f x‖ ≤ K) :
    |∫ x, inner ℝ (f x) (g x)| ≤ K * ‖g‖ * (volume : Measure Torus2).real univ := by
  have h₀ : 0 ≤ K := (norm_nonneg (f 0)).trans (hK 0)
  have hc : Continuous (fun x => inner ℝ (f x) (g x)) := f.continuous.inner g.continuous
  have hI : Integrable (fun x => inner ℝ (f x) (g x)) volume :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ x, |inner ℝ (f x) (g x)| := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Torus2, K * ‖g‖ := integral_mono hI.abs (integrable_const _)
      fun x => (abs_real_inner_le_norm _ _).trans (mul_le_mul (hK x)
        (g.norm_coe_le_norm x) (norm_nonneg _) h₀)
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]

section ActualPairing

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem exists_smooth_symhDiff_slice (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {Φ₀ : TestDual V} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {CA : 𝔤 →ₗ[ℝ] 𝔤} {CΦ : V →ₗ[ℝ] V} {ξε : ℝ → Torus2 → OneFormVal 𝔤}
    {ζε : ℝ → Torus2 → V} {A A' : ℝ → Torus2 → OneFormVal 𝔤} {Φ Φ' : ℝ → Torus2 → V}
    (h : IsSYMHEpsSol S κ T A₀ Φ₀ B CA CΦ ξε ζε A Φ)
    (h' : IsSYMHEpsSol S κ T A₀ Φ₀ B CA CΦ ξε ζε A' Φ') {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ∃ f : C(Torus2, WithLp 2 (OneFormVal 𝔤 × V)), ContDiff ℝ ∞ (f ∘ torusProj) ∧
      ∀ x, f x = WithLp.toLp 2 (A t x - A' t x, Φ t x - Φ' t x) := by
  let L : OneFormVal 𝔤 × V →L[ℝ] WithLp 2 (OneFormVal 𝔤 × V) :=
    LinearMap.toContinuousLinearMap (WithLp.linearEquiv 2 ℝ (OneFormVal 𝔤 × V)).symm.toLinearMap
  let f (x : Torus2) := L (A t x - A' t x, Φ t x - Φ' t x)
  have hA := contDiff_torusLift_slice h.2.1 ht
  have hA' := contDiff_torusLift_slice h'.2.1 ht
  have hΦ := contDiff_torusLift_slice h.2.2.1 ht
  have hΦ' := contDiff_torusLift_slice h'.2.2.1 ht
  have hf : ContDiff ℝ ∞ (f ∘ torusProj) :=
    L.contDiff.comp ((hA.sub hA').prodMk (hΦ.sub hΦ'))
  exact ⟨⟨f, continuous_of_continuous_comp_torusProj hf.continuous⟩, hf, fun _ => rfl⟩

/-- The actual terminal pairing against any smooth test datum is bounded by
the two negative Hölder differences at a positive cutoff. The constant
is independent of the cutoff. -/
private theorem exists_abs_integral_inner_symhDiff_le_negHolder
    (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {Φ₀ : TestDual V} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {CA : 𝔤 →ₗ[ℝ] 𝔤} {CΦ : V →ₗ[ℝ] V} {ξε : ℝ → Torus2 → OneFormVal 𝔤}
    {ζε : ℝ → Torus2 → V} {A A' : ℝ → Torus2 → OneFormVal 𝔤} {Φ Φ' : ℝ → Torus2 → V}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hB : IsInitialClassFlow S κ T A₀ B)
    (h : IsSYMHEpsSol S κ T A₀ Φ₀ B CA CΦ ξε ζε A Φ)
    (h' : IsSYMHEpsSol S κ T A₀ Φ₀ B CA CΦ ξε ζε A' Φ')
    {aA aA' : ℝ → TestDual (OneFormVal 𝔤)} {aΦ aΦ' : ℝ → TestDual V}
    (haA : IsContNegHolderOn (-κ) (Icc 0 T) aA)
    (haA' : IsContNegHolderOn (-κ) (Icc 0 T) aA')
    (haΦ : IsContNegHolderOn (-κ) (Icc 0 T) aΦ)
    (haΦ' : IsContNegHolderOn (-κ) (Icc 0 T) aΦ')
    (hrA : ∀ t ∈ Ioc 0 T, IsRepresentedBy (aA t) (A t))
    (hrA' : ∀ t ∈ Ioc 0 T, IsRepresentedBy (aA' t) (A' t))
    (hrΦ : ∀ t ∈ Ioc 0 T, IsRepresentedBy (aΦ t) (Φ t))
    (hrΦ' : ∀ t ∈ Ioc 0 T, IsRepresentedBy (aΦ' t) (Φ' t))
    {b : ℝ} (hb : b ∈ Ioc 0 T) (g : C(Torus2, WithLp 2 (OneFormVal 𝔤 × V)))
    (hg : ContDiff ℝ ∞ (g ∘ torusProj)) :
    ∃ C, 0 ≤ C ∧ ∀ a ∈ Ioc 0 (b / 2), ∀ {ηA ηΦ : ℝ}, 0 ≤ ηA → 0 ≤ ηΦ →
      negHolderNorm (-κ) (aA a - aA' a) ≤ ENNReal.ofReal ηA →
      negHolderNorm (-κ) (aΦ a - aΦ' a) ≤ ENNReal.ofReal ηΦ →
      |∫ x, inner ℝ (WithLp.toLp 2 (A b x - A' b x, Φ b x - Φ' b x)) (g x)| ≤
        C * (ηA + ηΦ) := by
  let Y := WithLp 2 (OneFormVal 𝔤 × V)
  obtain ⟨M, hM, hAdjoint⟩ :=
    exists_smooth_symhDiffAdjoint_slab_uniform_energy S hκ (by linarith) hB h h' hb.2 g hg
  obtain ⟨K, hK, hWeight⟩ := exists_symhAdjustedCoeff_energyWeight_le S hκ hB h h'
  obtain ⟨C, hC, hHeat⟩ :=
    exists_symhDiff_flatHeat_negHolder_bounds S hκ h h' haA haA' haΦ haΦ' hrA hrA' hrΦ hrΦ'
  let H := M * ∫ x, ‖g x‖ ^ 2
  let W := K * (1 + T ^ κ)
  let L := Real.sqrt (2 * W) + W
  let D := (max 1 T) ^ (κ / 2) * (2 : ℝ) ^ ((1 + κ) / 2) * C
  let ν := (volume : Measure Torus2).real univ
  let J (e : ℝ) := T ^ (1 - e) / (1 - e)
  let U := (ν + H) * (J (3 * κ / 2) + 2 * J ((1 + 2 * κ) / 2)) + ν * J (2 * κ) + H
  let B₀ := (b / 2) ^ (-(κ / 2)) * ‖g‖ * ν
  have hH : 0 ≤ H := mul_nonneg hM.le (integral_nonneg fun x => sq_nonneg ‖g x‖)
  have hW : 0 ≤ W := mul_nonneg hK
    (add_nonneg zero_le_one (Real.rpow_nonneg h.1.le _))
  have hL : 0 ≤ L := add_nonneg (Real.sqrt_nonneg _) hW
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hν : 0 ≤ ν := ENNReal.toReal_nonneg
  have hJ (e : ℝ) (he : e < 1) : 0 ≤ J e :=
    div_nonneg (Real.rpow_nonneg h.1.le _) (sub_nonneg.mpr he.le)
  have hU : 0 ≤ U := add_nonneg (add_nonneg
    (mul_nonneg (add_nonneg hν hH) (add_nonneg (hJ _ (by linarith))
      (mul_nonneg zero_le_two (hJ _ (by linarith)))))
    (mul_nonneg hν (hJ _ (by linarith)))) hH
  have hB₀ : 0 ≤ B₀ := mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (half_pos hb.1).le _) (norm_nonneg _)) hν
  refine ⟨D * (L * U + B₀), mul_nonneg hD (add_nonneg (mul_nonneg hL hU) hB₀), ?_⟩
  intro a ha ηA ηΦ hηA hηΦ hεA hεΦ
  have hab : a < b := ha.2.trans_lt (half_lt_self hb.1)
  have haT : a ∈ Ioc 0 T := ⟨ha.1, hab.le.trans hb.2⟩
  obtain ⟨φ, hφ, hφval⟩ := exists_smooth_symhDiff_slice S h h' haT
  obtain ⟨v, hDatum, hv, hPDE, hDual, hEnergy⟩ := hAdjoint ha.1 hab
  let w (r : ℝ) : C(Torus2, Y) := IccExtend (neg_le_neg hab.le) (⇑v) r
  let P (r : ℝ) (j : Fin 2) (x : Torus2) : Y →L[ℝ] Y :=
    symhDiffDivCoeff (V := V) S (B (-r)) j x + symhDiffShiftCoeff S (A (-r)) (B (-r)) (Φ (-r)) j x
  let Q (r : ℝ) (j : Fin 2) (x : Torus2) : Y →L[ℝ] Y :=
    symhDiffDriftCoeff S (A' (-r)) (Φ' (-r)) j x - symhDiffShiftCoeff S (A (-r)) (B
      (-r)) (Φ (-r)) j x
  let R (r : ℝ) : Torus2 → Y →L[ℝ] Y :=
    symhDiffReducedZerothCoeff S CA CΦ (A (-r)) (A' (-r)) (B (-r)) (Φ (-r)) (Φ' (-r))
  have hSlice : Icc a b ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (fun _ ht => ⟨ha.1.trans_le ht.1, ht.2.trans hb.2⟩) Subset.rfl
  obtain ⟨hPc, hQc, hRc⟩ := symhDiffAdjustedCoeff_reversed_regularity S CA CΦ hab
    (h.2.1.mono hSlice) (h'.2.1.mono hSlice) (hB.1.2.1.1.mono hSlice)
    (h.2.2.1.mono hSlice) (h'.2.2.1.mono hSlice)
  let η := D * (ηA + ηΦ)
  have hη : 0 ≤ η := mul_nonneg hD (add_nonneg hηA hηΦ)
  have hLag (r : ℝ) (hr : r ∈ Ioo (-b) (-a)) :
      0 < -a - r ∧ -a - r ≤ -r ∧ -r ∈ Ioc 0 T := by
    refine ⟨sub_pos.mpr hr.2, by linarith [ha.1], ?_, ?_⟩
    · linarith [hr.2, ha.1]
    · exact (by linarith [hr.1] : -r ≤ b).trans hb.2
  have hCoeffs (r : ℝ) (hr : r ∈ Ioo (-b) (-a)) (x : Torus2) :
      (∀ j, ‖P r j x‖ + ‖Q r j x‖ ≤ L * (-a - r) ^ (-(κ / 2))) ∧
        ‖R r x‖ ≤ L * (-a - r) ^ (-κ) := by
    obtain ⟨h₁, h₂, h₃⟩ := hLag r hr
    obtain ⟨h₄, h₅⟩ := adjoint_coefficient_lag_bounds_of_energyWeight hκ.le hK h₁ h₂ h₃.2
      (fun j => norm_nonneg (P r j x)) (fun j => norm_nonneg (Q r j x))
      (norm_nonneg (R r x)) (hWeight (-r) h₃ x)
    refine ⟨fun j => (h₄ j).trans ?_, h₅.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hW) (Real.rpow_nonneg h₁.le _)
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.sqrt_nonneg _))
        (Real.rpow_nonneg h₁.le _)
  have hHeatRate {τ : ℝ} (hτ : a < τ) (hτT : τ ≤ T) (x : Torus2) :
      ‖flatHeatEvolution (Real.toNNReal (τ - a)) φ x‖ ≤ η * (τ - a) ^ (-(κ / 2)) ∧
      ∀ j, ‖torusPartial j (flatHeatEvolution (Real.toNNReal (τ - a)) φ) x‖ ≤
        η * (τ - a) ^ (-((1 + κ) / 2)) := by
    obtain ⟨hF, hDF⟩ := hHeat a haT hηA hηΦ hεA hεΦ φ hφval τ hτ x
    have hσ : 0 < τ - a := sub_pos.mpr hτ
    have hσT : τ - a ≤ T := (sub_le_self _ ha.1.le).trans hτT
    have hPow : (1 : ℝ) ≤ 2 ^ ((1 + κ) / 2) := Real.one_le_rpow one_le_two (by linarith)
    have hD' : max 1 T ^ (κ / 2) * (C * (ηA + ηΦ)) ≤ η := by
      calc
        _ ≤ (max 1 T ^ (κ / 2) * 2 ^ ((1 + κ) / 2)) * (C * (ηA + ηΦ)) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hPow)
            (mul_nonneg hC (add_nonneg hηA hηΦ))
        _ = η := by dsimp only [η, D]; ring
    have hF' := (heatLag_value_and_partial_le_rpow hκ.le hσ hσT
      (norm_nonneg _) (norm_nonneg _) hF (hDF 0)).1
    refine ⟨hF'.trans (mul_le_mul_of_nonneg_right hD' (Real.rpow_nonneg hσ.le _)), fun j => ?_⟩
    simpa only [η, D, mul_assoc] using (heatLag_value_and_partial_le_rpow hκ.le hσ hσT
      (norm_nonneg _) (norm_nonneg _) hF (hDF j)).2
  have hEnergy' (r : ℝ) (hr : r ∈ Icc (-b) (-a)) : (∫ x, ‖w r x‖ ^ 2) ≤ H :=
    (le_add_of_nonneg_right (intervalIntegral.integral_nonneg hr.1 fun _ _ =>
      integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hEnergy r hr)
  have hDiss : (∫ r in (-b)..(-a), ∫ x, ∑ j, ‖torusPartial j (w r) x‖ ^ 2) ≤ H :=
    (le_add_of_nonneg_left (integral_nonneg fun x => sq_nonneg ‖w (-a) x‖)).trans
      (hEnergy (-a) ⟨neg_le_neg hab.le, le_rfl⟩)
  have hNorm (r : ℝ) (hr : r ∈ Ioo (-b) (-a)) (x : Torus2) :
      ‖flatHeatEvolution (Real.toNNReal (-a - r)) φ x‖ ≤ η * (-a - r) ^ (-(κ / 2)) ∧
      ∀ j, ‖torusPartial j (flatHeatEvolution (Real.toNNReal (-a - r)) φ) x‖ ≤
        η * (-a - r) ^ (-((1 + κ) / 2)) := by
    have hτ : a < -r := by linarith [hr.2]
    simpa only [show -r - a = -a - r by ring] using hHeatRate hτ (hLag r hr).2.2.2 x
  have hSpan : -a - -b ≤ T := by linarith [hb.2, ha.1]
  have hGap := abs_flatHeatLagPairing_sub_le_of_slab_energy (neg_lt_neg hab) hSpan hκ'
    hη hL hH (P := P) (Q := Q) (R := R) (w := fun r => ⇑(w r))
    φ (hφ.of_le (by simp)) hPc hQc hRc (hv.of_le (by simp)) hPDE hEnergy' hDiss
    (fun r hr x => (hNorm r hr x).1) (fun r hr j x => (hNorm r hr x).2 j)
    (fun r hr j x => (le_add_of_nonneg_right (norm_nonneg (Q r j x))).trans ((hCoeffs r hr x).1 j))
    (fun r hr j x => (le_add_of_nonneg_left (norm_nonneg (P r j x))).trans ((hCoeffs r hr x).1 j))
    (fun r hr x => (hCoeffs r hr x).2)
  have hwLeft : w (-b) = g :=
    (IccExtend_of_mem (neg_le_neg hab.le) (⇑v) ⟨le_rfl, neg_le_neg hab.le⟩).trans hDatum
  have hwRight : w (-a) = v ⟨-a, neg_le_neg hab.le, le_rfl⟩ :=
    IccExtend_of_mem (neg_le_neg hab.le) (⇑v) ⟨neg_le_neg hab.le, le_rfl⟩
  let f := flatHeatEvolution (Real.toNNReal (b - a)) φ
  have hStart (x : Torus2) : ‖f x‖ ≤ η * (b / 2) ^ (-(κ / 2)) :=
    (hHeatRate hab hb.2 x).1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (half_pos hb.1) (by linarith [ha.2]) (by linarith)) hη)
  have hStartInt : |∫ x, inner ℝ (f x) (g x)| ≤ η * B₀ := by
    simpa only [B₀, mul_assoc] using abs_integral_inner_le_of_flatHeatLag_norm f g _ hStart
  let z := ∫ x, inner ℝ (WithLp.toLp 2 (A b x - A' b x, Φ b x - Φ' b x)) (g x)
  let y := ∫ x, inner ℝ (f x) (g x)
  have hGap' : |z - y| ≤ η * L * U := by
    dsimp only at hGap
    rw [hwLeft, hwRight, show -a - -b = b - a by ring] at hGap
    simp only [hφval] at hGap
    dsimp only [z]
    rw [hDual]
    exact hGap
  calc
    |z| = |(z - y) + y| := by rw [sub_add_cancel]
    _ ≤ |z - y| + |y| := abs_add_le _ _
    _ ≤ η * L * U + η * B₀ := add_le_add hGap' hStartInt
    _ = D * (L * U + B₀) * (ηA + ηΦ) := by
      dsimp only [η]
      ring

end ActualPairing

namespace Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Uniqueness of regularized Yang–Mills–Higgs solutions with common data. -/
theorem isSYMHEpsSol_unique (S : YMHSetting n 𝔤 V) {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {Φ₀ : TestDual V} {B : ℝ → Torus2 → OneFormVal 𝔤} {CA : 𝔤 →ₗ[ℝ] 𝔤} {CΦ : V →ₗ[ℝ] V}
    {ξε : ℝ → Torus2 → OneFormVal 𝔤} {ζε : ℝ → Torus2 → V}
    {A A' : ℝ → Torus2 → OneFormVal 𝔤} {Φ Φ' : ℝ → Torus2 → V}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hB : IsInitialClassFlow S κ T A₀ B)
    (h : IsSYMHEpsSol S κ T A₀ Φ₀ B CA CΦ ξε ζε A Φ)
    (h' : IsSYMHEpsSol S κ T A₀ Φ₀ B CA CΦ ξε ζε A' Φ') :
    ∀ t ∈ Ioc 0 T, A t = A' t ∧ Φ t = Φ' t := by
  intro b hb
  obtain ⟨aA, haA, hA₀, hrA⟩ := h.2.2.2.2.1
  obtain ⟨aA', haA', hA₀', hrA'⟩ := h'.2.2.2.2.1
  obtain ⟨aΦ, haΦ, hΦ₀, hrΦ⟩ := h.2.2.2.2.2.1
  obtain ⟨aΦ', haΦ', hΦ₀', hrΦ'⟩ := h'.2.2.2.2.2.1
  obtain ⟨g, hg, hVal⟩ := exists_smooth_symhDiff_slice S h h' hb
  obtain ⟨C, hC, hBound⟩ := exists_abs_integral_inner_symhDiff_le_negHolder
    S hκ hκ' hB h h' haA haA' haΦ haΦ' hrA hrA' hrΦ hrΦ' hb g hg
  have hLim : (∫ x, inner ℝ (g x) (g x)) = 0 := by
    apply eq_zero_of_abs_le_mul_of_tendsto_zeroTime h.1 hb.1 hC _
      (fun s => negHolderNorm (-κ) (aA s - aA' s))
      (fun s => negHolderNorm (-κ) (aΦ s - aΦ' s))
      (tendsto_negHolderNorm_sub_of_sameTrace_zeroTime hκ h.1.le aA aA' haA haA'
        (hA₀.trans hA₀'.symm))
      (tendsto_negHolderNorm_sub_of_sameTrace_zeroTime hκ h.1.le aΦ aΦ' haΦ haΦ'
        (hΦ₀.trans hΦ₀'.symm))
    intro a ha ηA ηΦ hηA hηΦ hεA hεΦ
    simpa only [hVal] using hBound a ha hηA hηΦ hεA hεΦ
  have hZero := eq_zero_of_integral_inner_self_eq_zero_torus g g.continuous hLim
  have hPair (x : Torus2) :
      (A b x - A' b x, Φ b x - Φ' b x) = (0, 0) := by
    have hx := hZero x
    rw [hVal] at hx
    exact (WithLp.toLp_injective 2) hx
  exact ⟨funext fun x => sub_eq_zero.mp (congrArg Prod.fst (hPair x)),
    funext fun x => sub_eq_zero.mp (congrArg Prod.snd (hPair x))⟩

end Proofs


end YangMillsGlobal

end
