/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.CurvatureHeatEvolution
import YangMillsGlobal.Heat.CurvatureMidpointRestart
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Rough-start: terminal curvature against the earlier spatial suprema

Also the monotonicity of the curvature in every `Lᵖ`, `1 ≤ p ≤ ∞`, along the flow, on open and
closed time intervals and in the supremum form used by `curvNorm` (TeX L4299–4304), and the
factorial bound for `curvNorm` on a translated slab (TeX L4447–4452, L12853–12864).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Terminal curvature is below the earlier spatial supremum (diamagnetic domination of the
actual adjoint scalar kernel). -/
private theorem ofReal_norm_curvature01_le_iSup_of_flow
    (S : YMHSetting n 𝔤 V) {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (x : Torus2) :
    ENNReal.ofReal ‖curvature S (B t) x 0 1‖ ≤
      ⨆ z : Torus2, ENNReal.ofReal ‖curvature S (B s) z 0 1‖ := by
  obtain ⟨⟨p, hp⟩, -⟩ := exists_isCovHeatKernel_bracket_and_unique_on S hB
  have hSub : Icc s t ⊆ Ioc 0 T := fun r hr => ⟨hs.trans_le hr.1, hr.2.trans ht⟩
  have hBc : IsYMFlowOn S (Icc s t) B :=
    ⟨hB.1.mono (prod_mono hSub Subset.rfl),
      fun r hr z => hB.2 r (interior_mono hSub hr) z⟩
  have hrep := curvature_eq_integral_isCovHeatKernel_bracket S hs hst ht hBc hp
    (t := t) ⟨hst, le_rfl⟩ x
  have hB₁ : ∀ r ∈ Ioo s t, ContDiff ℝ 1 (B r ∘ torusProj) := fun r hr =>
    contDiff_torusLift_slice (hB.1.of_le (by simp)) ⟨hs.trans hr.1, hr.2.le.trans ht⟩
  set M : ENNReal := ⨆ z : Torus2, ENNReal.ofReal ‖curvature S (B s) z 0 1‖
  rcases eq_top_or_lt_top M with hM | hM
  · rw [hM]; exact le_top
  have hz : ∀ z, ‖curvature S (B s) z 0 1‖ ≤ M.toReal := fun z =>
    (ENNReal.ofReal_le_iff_le_toReal hM.ne).mp
      (le_iSup (fun z => ENNReal.ofReal ‖curvature S (B s) z 0 1‖) z)
  have hlag : 0 < t - s := sub_pos.mpr hst
  have hKrow : Continuous (fun y => torusHeatKernel (t - s) (x - y)) :=
    (continuous_torusHeatKernel hlag).comp (continuous_const.sub continuous_id)
  have hrow : ∫ y, torusHeatKernel (t - s) (x - y) = 1 := by
    rw [integral_sub_left_eq_self (torusHeatKernel (t - s)) volume x,
      integral_torusHeatKernel hlag]
  have hnorm : ‖curvature S (B t) x 0 1‖ ≤ M.toReal := by
    rw [hrep]
    calc _ ≤ ∫ y, torusHeatKernel (t - s) (x - y) * M.toReal :=
          norm_integral_le_of_norm_le
            ((hKrow.mul continuous_const).integrable_of_hasCompactSupport
              (.of_compactSpace _))
            (Filter.Eventually.of_forall fun y =>
              ((p s y t x).le_opNorm _).trans
                (mul_le_mul
                  (Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew S.bracket
                    S.inner_bracket_left hp hs hst ht hB₁ y x)
                  (hz y) (norm_nonneg _) (torusHeatKernel_pos hlag _).le))
      _ = M.toReal := by rw [integral_mul_const, hrow, one_mul]
  exact (ENNReal.ofReal_le_ofReal hnorm).trans ENNReal.ofReal_toReal_le

/-- The terminal curvature is controlled by the zeroth-order time integral on the
last half of the positive slab. -/
theorem ofReal_mul_norm_curvature_le_two_mul_curvNorm_of_isYMFlowOn
    (S : YMHSetting n 𝔤 V) {T t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (ht : t ∈ Ioc 0 T) (x : Torus2) :
    ENNReal.ofReal (t * ‖curvature S (B t) x 0 1‖) ≤
      2 * curvNorm S B (fun r => curvature S (B r)) (t / 2) t 0 := by
  have ht0 : 0 < t := ht.1
  have hpt : ∀ r ∈ Ico (t / 2) t, ENNReal.ofReal ‖curvature S (B t) x 0 1‖ ≤
      ⨆ z : Torus2, ENNReal.ofReal (twoFormNorm (curvature S (B r) z)) := fun r hr => by
    simp_rw [twoFormNorm_curvature_eq_norm]
    exact ofReal_norm_curvature01_le_iSup_of_flow S hB (by linarith [hr.1]) hr.2 ht.2 x
  have hlow : ENNReal.ofReal ‖curvature S (B t) x 0 1‖ * ENNReal.ofReal (t / 2) ≤
      twoFormL1LinfNorm (fun r => curvature S (B r)) (t / 2) t := by
    calc ENNReal.ofReal ‖curvature S (B t) x 0 1‖ * ENNReal.ofReal (t / 2)
        = ∫⁻ _ in Ico (t / 2) t, ENNReal.ofReal ‖curvature S (B t) x 0 1‖ := by
          rw [setLIntegral_const, Real.volume_Ico, show t - t / 2 = t / 2 by ring, mul_comm]
      _ ≤ ∫⁻ r in Ico (t / 2) t,
            ⨆ z : Torus2, ENNReal.ofReal (twoFormNorm (curvature S (B r) z)) :=
          setLIntegral_mono' measurableSet_Ico hpt
      _ ≤ twoFormL1LinfNorm (fun r => curvature S (B r)) (t / 2) t :=
          lintegral_mono_set Ico_subset_Icc_self
  have h0 := twoFormL1LinfNorm_le_curvNorm S B (fun r => curvature S (B r)) (t / 2) t 0
  have heq : t * ‖curvature S (B t) x 0 1‖ = 2 * (‖curvature S (B t) x 0 1‖ * (t / 2)) := by
    ring
  rw [heq, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (norm_nonneg _),
    ENNReal.ofReal_ofNat]
  exact mul_le_mul_of_nonneg_left (hlow.trans h0) zero_le

namespace Proofs

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

/-- TeX L4299–4304. Represent the curvature by the adjoint-action scalar
kernel and apply its all-exponent contraction, including the essential
supremum on the full-support torus. -/
theorem antitoneOn_eLpNorm_curvature_of_isYMFlowOn
    (S : YMHSetting n 𝔤 V) :
  ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
    ∀ {p : ℝ≥0∞}, 1 ≤ p →
      AntitoneOn (fun r => eLpNorm (fun x => curvature S (B r) x 0 1) p volume) (Ioc 0 T) := by
  intro T B hB p hp s hs t ht hst
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  obtain ⟨⟨K, hK⟩, -⟩ := exists_isCovHeatKernel_bracket_and_unique_on S hB
  have hSub : Icc s t ⊆ Ioc 0 T := fun r hr => ⟨hs.1.trans_le hr.1, hr.2.trans ht.2⟩
  have hBc : IsYMFlowOn S (Icc s t) B :=
    ⟨hB.1.mono (prod_mono hSub Subset.rfl),
      fun r hr x => hB.2 r (interior_mono hSub hr) x⟩
  have hBs := contDiff_torusLift_slice hB.1 hs
  let g : C(Torus2, 𝔤) := ⟨fun x => curvature S (B s) x 0 1,
    continuous_of_continuous_comp_torusProj
      (contDiff_curvature S (m := (⊤ : ℕ∞)) (by simpa using hBs) 0 1).continuous⟩
  have hrep : (fun x => curvature S (B t) x 0 1) = (fun x => ∫ y, K s y t x (g y)) :=
    funext (curvature_eq_integral_isCovHeatKernel_bracket S hs.1 hst ht.2 hBc hK
      ⟨hst, le_rfl⟩)
  change eLpNorm (fun x => curvature S (B t) x 0 1) p volume ≤ eLpNorm g p volume
  rw [hrep]
  exact eLpNorm_integral_covHeatKernel_apply_le S S.bracket S.inner_bracket_left
    hB hK hs.1 hst ht.2 g hp

/-- TeX L4299–4304. At a smooth initial face, take the limit of the positive
slice inequalities using uniform convergence of curvature on the torus. -/
theorem antitoneOn_eLpNorm_curvature_of_isYMFlowOn_closed
    (S : YMHSetting n 𝔤 V) :
  ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
    ∀ {p : ℝ≥0∞}, 1 ≤ p →
      AntitoneOn (fun r => eLpNorm (fun x => curvature S (B r) x 0 1) p volume) (Icc 0 T) := by
  intro T B hB p hp s hs t ht hst
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  have hT : 0 < T := (hs.1.trans_lt hst).trans_le ht.2
  have hSub : Ioc 0 T ⊆ Icc 0 T := Ioc_subset_Icc_self
  have hBo : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (prod_mono hSub Subset.rfl),
      fun r hr x => hB.2 r (interior_mono hSub hr) x⟩
  have hmono := antitoneOn_eLpNorm_curvature_of_isYMFlowOn S hBo hp
  rcases hs.1.eq_or_lt with heq | hs₀
  · subst s
    have hF : Continuous (fun q : Icc (0 : ℝ) T × Torus2 => curvature S (B q.1) q.2 0 1) :=
      continuous_torusLift_slab (f := fun r x => curvature S (B r) x 0 1)
        (contDiffOn_curvature S hT (m := (⊤ : ℕ∞)) (by simpa using hB.1)).continuousOn
    let F : C(Icc (0 : ℝ) T × Torus2, 𝔤) := ⟨_, hF⟩
    let : Fact (1 ≤ p) := ⟨hp⟩
    let L : C(Torus2, 𝔤) →L[ℝ] Lp 𝔤 p volume := ContinuousMap.toLp p volume ℝ
    have hEq (r : Icc (0 : ℝ) T) :
        ‖L (F.curry r)‖ₑ = eLpNorm (F.curry r) p volume :=
      (Lp.enorm_def _).trans
        (eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℝ) volume (F.curry r)))
    have hcont : ContinuousOn (fun r => eLpNorm (fun x => curvature S (B r) x 0 1) p volume)
        (Icc 0 T) := by
      rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun r : Icc (0 : ℝ) T => eLpNorm (F.curry r) p volume)
      simp only [← hEq]
      exact (L.continuous.comp F.curry.continuous).enorm
    have hSub' : Ioc 0 t ⊆ Icc 0 T := fun r hr => ⟨hr.1.le, hr.2.trans ht.2⟩
    have hlim := (hcont 0 ⟨le_rfl, hT.le⟩).mono hSub'
    rw [ContinuousWithinAt, nhdsWithin_Ioc_eq_nhdsGT hst] at hlim
    apply ge_of_tendsto hlim
    rw [← nhdsWithin_Ioc_eq_nhdsGT hst]
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hmono ⟨hr.1, hr.2.trans ht.2⟩ ⟨hst, ht.2⟩ hr.2
  · exact hmono ⟨hs₀, hs.2⟩ ⟨hs₀.trans hst, ht.2⟩ hst.le

/-- TeX L4299–4304, in the supremum form used by `curvNorm`. -/
theorem antitoneOn_iSup_twoFormNorm_curvature_of_isYMFlowOn
    (S : YMHSetting n 𝔤 V) :
  ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
    AntitoneOn (fun r => ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (curvature S (B r) x)))
      (Ioc 0 T) := by
  intro T B hB s hs t ht hst
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  simp only [twoFormNorm_curvature_eq_norm]
  exact iSup_le (ofReal_norm_curvature01_le_iSup_of_flow S hB hs.1 hst ht.2)

/-- TeX L4447–4452 and L12853–12864. Translate the time origin to the left
endpoint, apply the factorial estimate at that origin, and translate the
frozen curvature norm back using its lag weights. -/
theorem exists_curvNorm_curvature_le_factorial_on_slab
    (S : YMHSetting n 𝔤 V) (k : ℕ) :
  ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ}, a < b → b - a ≤ 1 →
    ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc a b) B →
      let F := fun r => curvature S (B r)
      let A := curvNorm S B F a b 0
      curvNorm S B F a b k ≤ ENNReal.ofReal C * (A + A ^ (k + 1).factorial) := by
  obtain ⟨C, hC, hFactorial⟩ := exists_curvNorm_curvature_le_factorial S k
  refine ⟨C, hC, ?_⟩
  intro a b hab hlen B hB F A
  let B' (u : ℝ) := B (a + u)
  let F' (u : ℝ) := curvature S (B' u)
  let e : ℝ ≃ₜ ℝ := Homeomorph.addLeft a
  have hPreimage : e ⁻¹' Ioc a b = Ioc 0 (b - a) := by
    ext u
    change a + u ∈ Ioc a b ↔ u ∈ Ioc 0 (b - a)
    simp only [mem_Ioc, lt_add_iff_pos_right, le_sub_iff_add_le']
  have hFlow : IsYMFlowOn S (Ioc 0 (b - a)) B' := by
    rw [← hPreimage]
    refine ⟨hB.1.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun _ hz => ⟨hz.1, hz.2⟩), fun u hu x => ?_⟩
    rw [← e.preimage_interior] at hu
    simpa only [Function.comp_def, one_smul] using
      (hB.2 (a + u) hu x).scomp u ((hasDerivAt_id u).const_add a)
  have hTranslate (f : ℝ → ℝ≥0∞) :
      (∫⁻ u in Ioc 0 (b - a), f (a + u)) = ∫⁻ r in Ioc a b, f r := by
    have hPreserving : MeasurePreserving e volume volume :=
      measurePreserving_add_left (volume : Measure ℝ) a
    rw [← hPreimage]
    exact hPreserving.setLIntegral_comp_preimage_emb e.measurableEmbedding f (Ioc a b)
  have hWeight (w : List (Fin 2)) (c u : ℝ) :
      weightedTwoFormSup S B' F' w c 0 u = weightedTwoFormSup S B F w c a (a + u) := by
    unfold weightedTwoFormSup
    rw [sub_zero, add_sub_cancel_left]
    rfl
  have hIntegral (w : List (Fin 2)) (c : ℝ) (φ : ℝ≥0∞ → ℝ≥0∞) :
      (∫⁻ u in Ioc 0 (b - a), φ (weightedTwoFormSup S B' F' w c 0 u)) =
        ∫⁻ r in Ioc a b, φ (weightedTwoFormSup S B F w c a r) := by
    calc
      _ = ∫⁻ u in Ioc 0 (b - a), φ (weightedTwoFormSup S B F w c a (a + u)) :=
        lintegral_congr fun u => congrArg φ (hWeight w c u)
      _ = _ := hTranslate (fun r => φ (weightedTwoFormSup S B F w c a r))
  have hNorm (m : ℕ) :
      curvNorm S B' F' 0 (b - a) m = curvNorm S B F a b m := by
    -- Switching to Ioc removes the null left endpoint from both integrals.
    rw [curvNorm_eq_Ioc S B' F' 0 (b - a) m, curvNorm_eq_Ioc S B F a b m]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine congrArg List.sum (List.map_congr_left fun w _ => ?_)
    exact congrArg₂ (fun x y : ℝ≥0∞ => x ^ (1 / 2 : ℝ) + y)
      (hIntegral w (((j : ℝ) + 1) / 2) fun x => x ^ (2 : ℝ))
      (hIntegral w ((j : ℝ) / 2) id)
  have hBound := hFactorial (B := B') (sub_pos.mpr hab) hlen hFlow
  change curvNorm S B' F' 0 (b - a) k ≤ ENNReal.ofReal C *
    (curvNorm S B' F' 0 (b - a) 0 + curvNorm S B' F' 0 (b - a) 0 ^ (k + 1).factorial) at hBound
  rw [hNorm k, hNorm 0] at hBound
  exact hBound

end Proofs
end YangMillsGlobal
end
