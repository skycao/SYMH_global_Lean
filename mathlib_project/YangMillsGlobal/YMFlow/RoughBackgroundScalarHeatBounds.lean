/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.CovariantHolderNormBounds
public import YangMillsGlobal.YMFlow.RoughBackgroundSmoothHeatComparison

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.CovariantSchauder
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-! # The scalar heat comparison on the prescribed rough-gauge horizon -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The full scalar forcing after pulling back the rough heat equation
to the smooth background, as in TeX L6652–6654. -/
@[expose] noncomputable def scalarHeat_differenceForcing (S : YMHSetting n 𝔤 V)
    (B u : ℝ → Torus2 → OneFormVal 𝔤) (w : ℝ → Torus2 → V) (s : ℝ) (x : Torus2) : V :=
  (2 : ℝ) • ∑ j : Fin 2, covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B s) j
    (fun y => S.ρStar (u s y j) (w s y)) x + scalarHeat_lowerOrderForcing S B u w s x

omit [FiniteDimensional ℝ V] in
private theorem isClassicalSolOn_congr_Ioc {L : ℝ → (Torus2 → V) → Torus2 → V} {T : ℝ}
    {f g : ℝ → Torus2 → V} (hf : IsClassicalSolOn L (Ioc 0 T) f)
    (hEq : EqOn g f (Ioc 0 T)) : IsClassicalSolOn L (Ioc 0 T) g := by
  refine ⟨hf.1.congr fun z hz => congrFun (hEq hz.1) _, ?_⟩
  intro s hs x
  rw [hEq (interior_subset hs)]
  have hNear : Ioc (0 : ℝ) T ∈ 𝓝 s := mem_interior_iff_mem_nhds.mp hs
  refine (hf.2 s hs x).congr_of_eventuallyEq ?_
  filter_upwards [hNear] with _ ht
  exact congrFun (hEq ht) x

/-- Taking the supremum of a pointwise weighted estimate over the slab
allows its difference term to be absorbed when the coefficient is at most one half. -/
private theorem scalarHeat_absorb_difference {T A M : ℝ} (hT : 0 < T)
    (hSmall : A ≤ 1 / 2) {v : ℝ → Torus2 → ℝ}
    (hV₀ : ∀ s ∈ Ioc 0 T, ∀ x, 0 ≤ v s x)
    (hVbd : ∃ N : ℝ, ∀ s ∈ Ioc 0 T, ∀ x, v s x ≤ N)
    (hStep : ∀ N : ℝ, 0 ≤ N → (∀ s ∈ Ioc 0 T, ∀ x, v s x ≤ N) →
      ∀ s ∈ Ioc 0 T, ∀ x, v s x ≤ A * (M + N)) :
    ∀ s ∈ Ioc 0 T, ∀ x, v s x ≤ (2 * A) * M := by
  let X : Set ℝ := {r | ∃ s ∈ Ioc 0 T, ∃ x : Torus2, r = v s x}
  obtain ⟨N₀, hN₀⟩ := hVbd
  have hBdd : BddAbove X := by
    refine ⟨N₀, ?_⟩
    rintro _ ⟨s, hs, x, rfl⟩
    exact hN₀ s hs x
  have hTmem : T ∈ Ioc 0 T := ⟨hT, le_rfl⟩
  have hX : X.Nonempty := ⟨v T 0, T, hTmem, 0, rfl⟩
  have hSup (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) : v s x ≤ sSup X :=
    le_csSup hBdd ⟨s, hs, x, rfl⟩
  have hSup₀ : 0 ≤ sSup X := (hV₀ T hTmem 0).trans (hSup T hTmem 0)
  have hAbs : sSup X ≤ A * (M + sSup X) := by
    apply csSup_le hX
    rintro _ ⟨s, hs, x, rfl⟩
    exact hStep (sSup X) hSup₀ hSup s hs x
  have hHalf := mul_le_mul_of_nonneg_right hSmall hSup₀
  have hBound : sSup X ≤ (2 * A) * M := by
    rw [mul_add] at hAbs
    linarith
  exact fun s hs x => (hSup s hs x).trans hBound

private theorem continuousOn_positive_torusLift_of_closed_subslabs {G : Type*}
    [TopologicalSpace G] {f : ℝ → Torus2 → G} {t : ℝ}
    (h : ∀ a, 0 < a → a < t → ContinuousOn
      (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2)) (Icc a t ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2)) (Ioc 0 t ×ˢ univ) := by
  apply continuousOn_of_locally_continuousOn
  rintro ⟨s, y⟩ ⟨hs, -⟩
  have ha : s / 2 < s := half_lt_self hs.1
  refine ⟨Ioi (s / 2) ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨ha, mem_univ _⟩, ?_⟩
  exact (h (s / 2) (half_pos hs.1) (ha.trans_le hs.2)).mono
    (fun _ hz => ⟨⟨hz.2.1.le, hz.1.1.2⟩, mem_univ _⟩)

private theorem continuousOn_torus_of_torusLift {G : Type*} [TopologicalSpace G]
    {I : Set ℝ} {f : ℝ → Torus2 → G}
    (h : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2)) (I ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × Torus2 => f z.1 z.2) (I ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let v (z : (I ×ˢ (univ : Set Torus2) : Set (ℝ × Torus2))) : I × Torus2 :=
    (⟨z.val.1, z.property.1⟩, z.val.2)
  have hv : Continuous v :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk fun z => z.property.1).prodMk
      (continuous_snd.comp continuous_subtype_val)
  exact (continuous_torusLift_slab (f := f) h).comp hv

/-- The time-integrated bound for both source directions and the lower-order
part of the same scalar forcing, in the spatial supremum norm. -/
theorem exists_norm_scalarHeat_differenceForcingDuhamel_le (S : YMHSetting n 𝔤 V)
    {α κ : ℝ} (hκ : κ < 1) (hακ : α + κ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Icc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
      IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
      0 < t → t ≤ T → t ≤ 1 →
      ∀ {u : ℝ → Torus2 → OneFormVal 𝔤} {w : ℝ → Torus2 → V} {K M : ℝ},
      0 ≤ K → 0 ≤ M →
      ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2)) (Ioc 0 t ×ˢ univ) →
      ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => w z.1 (torusProj z.2)) (Ioc 0 t ×ˢ univ) →
      (∀ s ∈ Ioo 0 t, ∀ y, ‖u s y‖ ≤ K * s ^ (-(κ / 2))) →
      (∀ s ∈ Ioo 0 t, ∀ y (j : Fin 2),
        ‖covD S.bracket (B s) j (fun z => u s z j) y‖ ≤ K * s ^ (-((1 + κ) / 2))) →
      (∀ s ∈ Ioo 0 t, ∀ y, ‖w s y‖ ≤ M * s ^ (-(α / 2))) →
      let F := scalarHeat_differenceForcing S B u w
      ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => F z.1 (torusProj z.2)) (Ioc 0 t ×ˢ univ) ∧
      ∀ x : Torus2, IntervalIntegrable (fun s => ∫ y, p s y t x (F s y)) volume 0 t ∧
        t ^ (α / 2) * ‖∫ s in 0..t, ∫ y, p s y t x (F s y)‖ ≤
          C * M * (1 + (curvNorm S B (fun r => curvature S (B r)) 0 t 1).toReal) *
            (K * t ^ ((1 - κ) / 2) + (K * t ^ ((1 - κ) / 2)) ^ 2) := by
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  obtain ⟨C₁, hC₁, hSource⟩ := exists_norm_scalarHeat_sourceDerivativeDuhamel_le
    (n := n) (𝔤 := 𝔤) (E := V) (V := V) hακ
  obtain ⟨C₂, hC₂, hLower⟩ := exists_norm_scalarHeat_lowerOrderDuhamel_le S hκ hακ
  obtain ⟨C₀, hC₀, hCurv⟩ := sqrt_one_add_sourceCovariantGradientControlSq_le_curvNorm S act
  let R := ‖S.ρStar.toContinuousLinearMap‖
  have hR : 0 ≤ R := norm_nonneg _
  let C := 4 * C₁ * R * (C₀ + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C + C₂, add_pos_of_nonneg_of_pos hC hC₂, ?_⟩
  intro t T B hB p hp ht htT ht₁ u w K M hK hM hu hw hU hDU hW F
  let U (j : Fin 2) (s : ℝ) (y : Torus2) := S.ρStar (u s y j) (w s y)
  let G (j : Fin 2) (s : ℝ) := covD act (B s) j (U j s)
  let L := scalarHeat_lowerOrderForcing S B u w
  have hBpos : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (prod_mono_left Ioc_subset_Icc_self),
      fun s hs => hB.2 s (interior_mono Ioc_subset_Icc_self hs)⟩
  have hus (j : Fin 2) : ContDiffOn ℝ 1
      (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2) j) (Ioc 0 t ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hu
  have hU₁ (j : Fin 2) : ContDiffOn ℝ 1
      (fun z : ℝ × (Fin 2 → ℝ) => U j z.1 (torusProj z.2)) (Ioc 0 t ×ˢ univ) :=
    (S.ρStar.toContinuousLinearMap.contDiff.comp_contDiffOn (hus j)).clm_apply hw
  have hSlab (a : ℝ) (ha : 0 < a) : Icc a t ⊆ Ioc (0 : ℝ) t :=
    fun _ hs => ⟨ha.trans_le hs.1, hs.2⟩
  have hBslab (a : ℝ) (ha : 0 < a) : ContDiffOn ℝ 0
      (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc a t ×ˢ univ) := by
    have hSub : Icc a t ⊆ Icc 0 T := fun _ hs => ⟨ha.le.trans hs.1, hs.2.trans htT⟩
    exact (hB.1.mono (prod_mono_left hSub)).of_le (by simp)
  have hG (j : Fin 2) : ContinuousOn
      (fun z : ℝ × (Fin 2 → ℝ) => G j z.1 (torusProj z.2)) (Ioc 0 t ×ˢ univ) := by
    apply continuousOn_positive_torusLift_of_closed_subslabs (f := G j)
    intro a ha hat
    exact (contDiffOn_covD_torusLift act hat (hBslab a ha)
      ((hU₁ j).mono (prod_mono_left (hSlab a ha))) j).continuousOn
  have hDiv : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) =>
      backgroundCovDivergence S (B z.1) (u z.1) (torusProj z.2)) (Ioc 0 t ×ˢ univ) := by
    apply continuousOn_positive_torusLift_of_closed_subslabs
      (f := fun s => backgroundCovDivergence S (B s) (u s))
    intro a ha hat
    unfold backgroundCovDivergence
    refine continuousOn_finsetSum _ fun j _ => ?_
    exact (contDiffOn_covD_torusLift S.bracket hat (m := 0) (u := fun s y => u s y j)
      (hBslab a ha) ((hus j).mono (prod_mono_left (hSlab a ha))) j).continuousOn
  have hL : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => L z.1 (torusProj z.2)) (Ioc 0 t ×ˢ univ) := by
    let ρ := S.ρStar.toContinuousLinearMap
    dsimp only [L, scalarHeat_lowerOrderForcing]
    refine (((ρ.continuous.comp_continuousOn hDiv).clm_apply hw.continuousOn).const_smul _).add ?_
    refine continuousOn_finsetSum _ fun j _ => ?_
    have hρ := ρ.continuous.comp_continuousOn (hus j).continuousOn
    exact hρ.clm_apply (hρ.clm_apply hw.continuousOn)
  have hF : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => F z.1 (torusProj z.2)) (Ioc 0 t ×ˢ univ) := by
    dsimp only [F, scalarHeat_differenceForcing]
    exact ((continuousOn_finsetSum _ fun j _ => hG j).const_smul _).add hL
  refine ⟨hF, fun x => ?_⟩
  let Q := 1 + (curvNorm S B (fun r => curvature S (B r)) 0 t 1).toReal
  have hQ : 1 ≤ Q := le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  let V₀ := (C₀ + 1) * Q
  have hV₀ : 1 ≤ V₀ := one_le_mul_of_one_le_of_one_le (by linarith) hQ
  let D := V₀ ^ 2 - 1
  have hD₀ : 0 ≤ D := sub_nonneg.mpr (one_le_pow₀ hV₀)
  have hD : Real.sqrt (1 + D) = V₀ := by
    rw [show 1 + D = V₀ ^ 2 by dsimp [D]; ring, Real.sqrt_sq (zero_le_one.trans hV₀)]
  have hCtrl (s : ℝ) (hs : s ∈ Ioo 0 t) : sourceCovariantGradientControlSq S act B s t ≤ D := by
    have h := (hCurv hB hs.1 hs.2 htT).trans <|
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hQ₀
    have hh := (Real.sqrt_le_iff.mp h).2
    dsimp only [D]
    linarith
  have hUbd (j : Fin 2) (s : ℝ) (hs : s ∈ Ioo 0 t) (y : Torus2) :
      ‖U j s y‖ ≤ (R * K * M) * s ^ (-((α + κ) / 2)) := by
    have hj := (PiLp.norm_apply_le (u s y) j).trans (hU s hs y)
    have hjS := ((S.ρStar (u s y j)).le_opNorm (w s y)).trans
      (mul_le_mul_of_nonneg_right (S.ρStar.toContinuousLinearMap.le_opNorm _) (norm_nonneg _))
    have hKu : 0 ≤ R * (K * s ^ (-(κ / 2))) :=
      mul_nonneg hR (mul_nonneg hK (Real.rpow_nonneg hs.1.le _))
    calc
      _ ≤ (R * ‖u s y j‖) * ‖w s y‖ := hjS
      _ ≤ (R * (K * s ^ (-(κ / 2)))) * (M * s ^ (-(α / 2))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hj hR) (hW s hs y) (norm_nonneg _) hKu
      _ = _ := by
        rw [show -((α + κ) / 2) = -(κ / 2) + -(α / 2) by ring, Real.rpow_add hs.1]
        ring
  let Z := K * t ^ ((1 - κ) / 2)
  have hZ : 0 ≤ Z := mul_nonneg hK (Real.rpow_nonneg ht.le _)
  let J (j : Fin 2) (s : ℝ) := ∫ y, p s y t x (G j s y)
  let Jl (s : ℝ) := ∫ y, p s y t x (L s y)
  have hSrc (j : Fin 2) := hSource S act S.ρStar_act S.inner_rhoStar_left hBpos hp ht htT ht₁ j
    (mul_nonneg (mul_nonneg hR hK) hM) hD₀ (hU₁ j) (hUbd j) hCtrl x
  have hLow : ContinuousOn (fun z : ℝ × Torus2 => L z.1 z.2) (Ioo 0 t ×ˢ univ) :=
    (continuousOn_torus_of_torusLift (f := L) hL).mono (prod_mono_left Ioo_subset_Ioc_self)
  have hLowerEval := hLower hBpos hp ht htT hK hM hU hDU hW hLow x
  have hSplit : EqOn (fun s => ∫ y, p s y t x (F s y))
      (fun s => (2 : ℝ) • (J 0 s + J 1 s) + Jl s) (Ioo 0 t) := by
    intro s hs
    have hAux (f : ℝ → Torus2 → V) (hc : Continuous (fun z : Ioc 0 t × Torus2 => f z.1 z.2)) :
        Integrable (fun y => p s y t x (f s y)) volume := by
      have hfs : Continuous (f s) := hc.comp
        (continuous_const.prodMk continuous_id : Continuous (fun y : Torus2 =>
          ((⟨s, Ioo_subset_Ioc_self hs⟩ : Ioc 0 t), y)))
      exact (integrable_and_norm_integral_covHeatKernel_apply_le S act S.inner_rhoStar_left
        hBpos hp hs.1 hs.2 htT ⟨_, hfs⟩ x).1
    have hI0 := hAux (G 0) (continuous_torusLift_slab (hG 0))
    have hI1 := hAux (G 1) (continuous_torusLift_slab (hG 1))
    have hIl := hAux L (continuous_torusLift_slab hL)
    dsimp only [F, scalarHeat_differenceForcing, J, Jl]
    simp only [Fin.sum_univ_two, map_add, map_smul]
    let J₀ (y : Torus2) := p s y t x (G 0 s y)
    let J₁ (y : Torus2) := p s y t x (G 1 s y)
    let D₀ (y : Torus2) := p s y t x (L s y)
    have hJ : Integrable (fun y => (2 : ℝ) • (J₀ y + J₁ y)) volume :=
      (hI0.add hI1).smul (2 : ℝ)
    change (∫ y, (2 : ℝ) • (J₀ y + J₁ y) + D₀ y) =
      (2 : ℝ) • ((∫ y, J₀ y) + ∫ y, J₁ y) + ∫ y, D₀ y
    have hJ₀ : Integrable J₀ volume := hI0
    have hJ₁ : Integrable J₁ volume := hI1
    have hD₀ : Integrable D₀ volume := hIl
    rw [integral_add hJ hD₀, integral_smul, integral_add hJ₀ hJ₁]
  have hJ₀ : IntervalIntegrable (J 0) volume 0 t := (hSrc 0).1
  have hJ₁ : IntervalIntegrable (J 1) volume 0 t := (hSrc 1).1
  have hJl : IntervalIntegrable Jl volume 0 t := hLowerEval.1
  have hJsum : IntervalIntegrable (fun s => (2 : ℝ) • (J 0 s + J 1 s)) volume 0 t :=
    (hJ₀.add hJ₁).smul (2 : ℝ)
  have hSum : IntervalIntegrable (fun s => (2 : ℝ) • (J 0 s + J 1 s) + Jl s) volume 0 t :=
    hJsum.add hJl
  refine ⟨hSum.congr_uIoo (by rw [uIoo_of_le ht.le]; exact hSplit.symm), ?_⟩
  have hIntEq : (∫ s in 0..t, (2 : ℝ) • (J 0 s + J 1 s) + Jl s) =
      (2 : ℝ) • ((∫ s in 0..t, J 0 s) + ∫ s in 0..t, J 1 s) + ∫ s in 0..t, Jl s := by
    rw [intervalIntegral.integral_add hJsum hJl, intervalIntegral.integral_smul,
      intervalIntegral.integral_add hJ₀ hJ₁]
  rw [intervalIntegral.integral_congr_Ioo_of_le ht.le hSplit, hIntEq]
  let U₀ := ∫ s in 0..t, J 0 s
  let U₁ := ∫ s in 0..t, J 1 s
  let U₂ := ∫ s in 0..t, Jl s
  let τ := t ^ (α / 2)
  have hτ : 0 ≤ τ := Real.rpow_nonneg ht.le _
  change τ * ‖(2 : ℝ) • (U₀ + U₁) + U₂‖ ≤ (C + C₂) * M * Q * (Z + Z ^ 2)
  have hNorm : ‖(2 : ℝ) • (U₀ + U₁) + U₂‖ ≤ 2 * (‖U₀‖ + ‖U₁‖) + ‖U₂‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
  have hSrcBound (j : Fin 2) : τ * ‖∫ s in 0..t, J j s‖ ≤ C₁ * (R * K * M) * V₀ *
      t ^ ((1 - κ) / 2) := by simpa only [hD] using (hSrc j).2
  have hZSum : 0 ≤ Z + Z ^ 2 := add_nonneg hZ (sq_nonneg _)
  calc
    _ ≤ τ * (2 * (‖U₀‖ + ‖U₁‖) + ‖U₂‖) := mul_le_mul_of_nonneg_left hNorm hτ
    _ = 2 * (τ * ‖U₀‖ + τ * ‖U₁‖) + τ * ‖U₂‖ := by ring
    _ ≤ 2 * (C₁ * (R * K * M) * V₀ * t ^ ((1 - κ) / 2) +
        C₁ * (R * K * M) * V₀ * t ^ ((1 - κ) / 2)) + C₂ * M * (Z + Z ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hSrcBound 0) (hSrcBound 1)) (by norm_num))
        hLowerEval.2
    _ = C * M * Q * Z + C₂ * M * (Z + Z ^ 2) := by dsimp [C, V₀, Z]; ring
    _ ≤ C * M * Q * (Z + Z ^ 2) + C₂ * M * Q * (Z + Z ^ 2) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hQ) hZSum)
    _ = _ := by ring

local notation "GaugeMatrixDerivWithinAt" =>
  @HasDerivWithinAt ℝ _ (GaugeMatrixSpace _)
    Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
    (@UniformSpace.toTopologicalSpace _
      Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace) _

open scoped Matrix.Norms.Elementwise in
/-- The difference between the pulled-back rough scalar propagation and
the smooth scalar propagation is the Duhamel integral of its forcing.
The initial term vanishes because the two initial data are gauge-related. -/
theorem scalarHeat_difference_eq_duhamel (S : YMHSetting n 𝔤 V)
    {κ T b : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) (hb : 0 < b) (hbT : b ≤ T)
    {B u : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    {g : ℝ → Torus2 → S.G} (hg : ∀ t ∈ Icc 0 T, IsHolderGauge S (1 - κ) (g t))
    (hgSmooth : ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hgLim : Tendsto (fun t => holderNormLtOne (1 - κ)
      (gaugeMatrix S (g 0) - gaugeMatrix S (g t))) (𝓝[Icc 0 T] 0) (𝓝 0))
    (hgDeriv : ∀ t ∈ Ioc 0 T, ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
      (S.matrixOf (g t x) * S.ι (backgroundCovDivergence S (B t) (u t) x)) (Ioc 0 T) t)
    {Φ Ψ : TestDual V} (hAct : IsGaugeActionHiggs S κ (g 0) Φ Ψ)
    {φ₁ φ₂ : ℝ → Torus2 → V}
    (hφ₁ : IsPropagationFrom (fun s => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      (S.matrixGaugeActionConn (g s) (B s + u s))) κ T Ψ φ₁)
    (hφ₂ : IsPropagationFrom (fun s => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B s))
      κ T Φ φ₂)
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hp : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p) :
    let w (s : ℝ) (x : Torus2) := S.ρ (g s x)⁻¹ (φ₁ s x)
    let F := scalarHeat_differenceForcing S B u w
    ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => F z.1 (torusProj z.2)) (Ioc 0 b ×ˢ univ) →
    ∀ x : Torus2, IntervalIntegrable (fun s => ∫ y, p s y b x (F s y)) volume 0 b →
      w b x - φ₂ b x = ∫ s in 0..b, ∫ y, p s y b x (F s y) := by
  intro w F hF x hInt
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  have hT : 0 < T := hb.trans_le hbT
  have hBslice (s : ℝ) (hs : s ∈ interior (Ioc 0 T)) : ContDiff ℝ 1 (B s ∘ torusProj) :=
    (contDiff_torusLift_slice hB.1 (Ioc_subset_Icc_self (interior_subset hs))).of_le (by simp)
  have hUslice (s : ℝ) (hs : s ∈ interior (Ioc 0 T)) : ContDiff ℝ 1 (u s ∘ torusProj) :=
    (contDiff_torusLift_slice hu (interior_subset hs)).of_le (by simp)
  have hClass := S.isClassicalSolOn_gaugeInv_sub_background_forced hφ₁.1 hφ₂.1
    hgSmooth hBslice hUslice (fun s hs => hgDeriv s (interior_subset hs))
  have hEq : IsClassicalSolOn (fun s v y => covLap act (B s) v y + F s y) (Ioc 0 T)
      (fun s => w s - φ₂ s) := by
    refine ⟨hClass.1, fun s hs y => ?_⟩
    refine (hClass.2 s hs y).congr_deriv ?_
    simp only [Pi.sub_apply, sub_add_cancel]
    dsimp only [F, scalarHeat_differenceForcing, scalarHeat_lowerOrderForcing, w, act]
    rw [neg_smul]
    abel
  obtain ⟨v, W, hv, hRep, hLim⟩ := S.exists_gaugeInv_higgs_difference_zeroTrace hT
    hAct hg hgLim hφ₁ hφ₂
  have hvEq : EqOn (fun s y => v s y) (fun s => w s - φ₂ s) (Ioc 0 T) :=
    fun s hs => funext (hv s hs)
  have hCls := isClassicalSolOn_congr_Ioc hEq hvEq
  have hSub : Ioc (0 : ℝ) b ⊆ Ioc 0 T := Ioc_subset_Ioc_right hbT
  have hClsB : IsClassicalSolOn (fun s v y => covLap act (B s) v y + F s y) (Ioc 0 b)
      (fun s y => v s y) :=
    ⟨hCls.1.mono (prod_mono_left hSub), fun s hs => hCls.2 s (interior_mono hSub hs)⟩
  rw [← hv b ⟨hb, hbT⟩ x]
  exact eq_scalarDuhamel_of_zero_negHolderTrace S act S.inner_rhoStar_left hκ hκ₂ hb hbT hB hp
    hClsB hF W (fun s hs => hRep s (hSub hs)) hLim x hInt

/-- The terminal derivative is controlled by the scalar field at the
positive midpoint and the order-zero curvature norm of the rough flow
(TeX L6675–6698). -/
theorem exists_norm_scalarHeat_midpointGradient_le (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
      IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
      0 < t → t ≤ T → T ≤ 1 → curvNorm S B (fun s => curvature S (B s)) 0 T 0 ≠ ⊤ →
      ∀ {v : ℝ → Torus2 → V} {M : ℝ},
        IsClassicalSolOn (fun s => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B s))
          (Ioc 0 T) v →
        (∀ y, ‖v (t / 2) y‖ ≤ M) → ∀ x : Torus2,
        ‖covariantGradient ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) (v t) x‖ ≤
          C * (1 + (curvNorm S B (fun s => curvature S (B s)) 0 T 0).toReal) * M /
            Real.sqrt (t / 2) := by
  obtain ⟨C, hC, hGrad⟩ := exists_norm_covariantGradient_integral_covHeatKernel_le
    (n := n) (𝔤 := 𝔤) (E := V) (V := V)
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  let R := 2 * ‖act.toContinuousBilinearMap‖
  have hR : 0 ≤ R := mul_nonneg (by norm_num) (norm_nonneg _)
  refine ⟨C * (1 + R), mul_pos hC (by positivity), ?_⟩
  intro T t B hB p hp ht htT hT₁ hFin v M hv hM x
  have hhalf : 0 < t / 2 := half_pos ht
  have hlt : t / 2 < t := half_lt_self ht
  have hSub : Icc (t / 2) t ⊆ Ioc (0 : ℝ) T :=
    fun _ hs => ⟨hhalf.trans_le hs.1, hs.2.trans htT⟩
  have hvMid : IsClassicalSolOn (fun s => covLap act (B s)) (Icc (t / 2) t) v :=
    ⟨hv.1.mono (prod_mono_left hSub), fun s hs => hv.2 s (interior_mono hSub hs)⟩
  have hvMid' : IsClassicalSolOn (fun s f y => covLap act (B s) f y + 0) (Icc (t / 2) t) v := by
    simpa only [add_zero] using hvMid
  let g : C(Torus2, V) := ⟨v (t / 2), continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hv.1 ⟨hhalf, hlt.le.trans htT⟩).continuous⟩
  have hRep : v t = fun y => ∫ z, p (t / 2) z t y (g z) := by
    funext y
    change v t y = ∫ z, p (t / 2) z t y (v (t / 2) z)
    simpa only [map_zero, integral_zero, intervalIntegral.integral_zero, add_zero] using
      eq_integral_isCovHeatKernel_add_duhamel_of_isClassicalSolOn_act S act S.inner_rhoStar_left
        hB hp hhalf hlt htT (f := fun _ _ => 0) continuousOn_const hvMid' y
  have hGnorm : ‖g‖ ≤ M := (ContinuousMap.norm_le _ ((norm_nonneg _).trans (hM 0))).2 hM
  let Q := (curvNorm S B (fun s => curvature S (B s)) 0 T 0).toReal
  have hQ : 0 ≤ Q := ENNReal.toReal_nonneg
  have hF : Real.sqrt (weightedCurvature01L2Sq S B (t / 2) t) ≤ Q :=
    (ENNReal.ofReal_le_iff_le_toReal hFin).mp
      (ofReal_sqrt_weightedCurvature01L2Sq_le_curvNorm S B hhalf.le hlt.le htT)
  have hPref : 1 + R * Real.sqrt (weightedCurvature01L2Sq S B (t / 2) t) ≤ (1 + R) * (1 + Q) := by
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hF hR)).trans ?_
    nlinarith
  rw [hRep]
  have h := hGrad S act S.ρStar_act S.inner_rhoStar_left hB hp hhalf hlt htT
    ((sub_le_self _ hhalf.le).trans (htT.trans hT₁)) g x
  rw [show t - t / 2 = t / 2 by ring] at h
  have hFactor : C * (1 + R * Real.sqrt (weightedCurvature01L2Sq S B (t / 2) t)) ≤
      (C * (1 + R)) * (1 + Q) :=
    (mul_le_mul_of_nonneg_left hPref hC.le).trans_eq (by ring)
  exact h.trans (div_le_div_of_nonneg_right
    (mul_le_mul hFactor hGnorm (norm_nonneg _) (by positivity)) (Real.sqrt_nonneg _))

/-- A bound on the weighted values of a scalar heat solution gives its full
negative covariant Hölder bound, using the scalar kernel from the midpoint. -/
theorem exists_covHolderNormOf_le_of_scalarHeat_weighted_value (S : YMHSetting n 𝔤 V)
    {κ : ℝ} (hκ : κ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
      IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
      T ≤ 1 → curvNorm S B (fun s => curvature S (B s)) 0 T 0 ≠ ⊤ →
      ∀ {v : ℝ → Torus2 → V} {M : ℝ}, 0 ≤ M →
        IsClassicalSolOn (fun s => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B s))
          (Ioc 0 T) v →
        (∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖v t x‖ ≤ M) →
        covHolderNormOf (fun s i => covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B s) i)
          (-κ) T v ≤
          ENNReal.ofReal
            (C * (1 + (curvNorm S B (fun s => curvature S (B s)) 0 T 0).toReal) * M) := by
  obtain ⟨C, hC, hGrad⟩ := exists_norm_scalarHeat_midpointGradient_le S
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  refine ⟨1 + 4 * C, by positivity, ?_⟩
  intro T B hB p hp hT₁ hFin v M hM hv hVal
  let Q := 1 + (curvNorm S B (fun s => curvature S (B s)) 0 T 0).toReal
  have hQ : 1 ≤ Q := le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  let e := (1 + κ) / 2
  let G := 2 * C * Q * M
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hTwo : (2 : ℝ) ^ e ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (show e ≤ 1 by dsimp only [e]; linarith only [hκ])
  have hWeighted (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      t ^ e * ‖covariantGradient act (B t) (v t) x‖ ≤ G := by
    let s := t / 2
    have hs : 0 < s := half_pos ht.1
    have hsT : s ∈ Ioc 0 T := ⟨hs, (half_lt_self ht.1).le.trans ht.2⟩
    have hPow : 0 < s ^ (κ / 2) := Real.rpow_pos_of_pos hs _
    have hSlice (y : Torus2) : ‖v s y‖ ≤ M / s ^ (κ / 2) := by
      apply (le_div_iff₀ hPow).2
      rw [mul_comm]
      exact hVal s hsT y
    have hBound := hGrad hB hp ht.1 ht.2 hT₁ hFin hv hSlice x
    have hDen : s ^ (κ / 2) * Real.sqrt s = s ^ e := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs]
      congr 1
      dsimp only [e]
      ring
    have hPower : t ^ e = (2 : ℝ) ^ e * s ^ e := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs.le]
      congr 1
      dsimp only [s]
      ring
    calc
      _ ≤ t ^ e * (C * Q * (M / s ^ (κ / 2)) / Real.sqrt s) :=
        mul_le_mul_of_nonneg_left hBound (Real.rpow_nonneg ht.1.le _)
      _ = C * Q * M * (t ^ e / (s ^ (κ / 2) * Real.sqrt s)) := by
        field_simp [hPow.ne', (Real.sqrt_pos.2 hs).ne']
      _ = C * Q * M * (2 : ℝ) ^ e := by
        rw [hDen, hPower]
        field_simp [(Real.rpow_pos_of_pos hs e).ne']
      _ ≤ G := (mul_le_mul_of_nonneg_left hTwo (by positivity : 0 ≤ C * Q * M)).trans_eq
        (by dsimp only [G]; ring)
  have hDir (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) (i : Fin 2) :
      t ^ e * ‖covD act (B t) i (v t) x‖ ≤ G :=
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (covariantGradient act (B t) (v t) x) i)
      (Real.rpow_nonneg ht.1.le _)).trans (hWeighted t ht x)
  refine (covHolderNormOf_le_of_weighted_value_derivative hVal hDir).trans (max_le ?_ ?_)
  · apply ENNReal.ofReal_le_ofReal
    have hC₁ : 1 ≤ 1 + 4 * C := by linarith
    have hProd : 1 ≤ (1 + 4 * C) * Q := by
      simpa only [one_mul] using mul_le_mul hC₁ hQ (by norm_num) (by positivity : 0 ≤ 1 + 4 * C)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hProd hM
  · rw [← ENNReal.ofReal_add hG hG]
    apply ENNReal.ofReal_le_ofReal
    calc
      G + G = (4 * C) * Q * M := by dsimp only [G]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hQ₀) hM

open scoped Matrix.Norms.Elementwise in
/-- Supremum-norm comparison of the actual scalar propagations on the
prescribed rough-gauge horizon (TeX L6656–6677, with exponent `α = κ`). -/
theorem exists_scalarHeat_gaugeInv_difference_le (S : YMHSetting n 𝔤 V)
    {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {B u : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
      ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
        (Ioc 0 T ×ˢ univ) →
      ∀ {g : ℝ → Torus2 → S.G}, (∀ t ∈ Icc 0 T, IsHolderGauge S (1 - κ) (g t)) →
      ContDiffOn ℝ ∞
        (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2)) (Ioc 0 T ×ˢ univ) →
      Tendsto (fun t => holderNormLtOne (1 - κ) (gaugeMatrix S (g 0) - gaugeMatrix S (g t)))
        (𝓝[Icc 0 T] 0) (𝓝 0) →
      (∀ t ∈ Ioc 0 T, ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
        (S.matrixOf (g t x) * S.ι (backgroundCovDivergence S (B t) (u t) x)) (Ioc 0 T) t) →
      ∀ {Φ Ψ : TestDual V}, IsGaugeActionHiggs S κ (g 0) Φ Ψ →
      ∀ {φ₁ φ₂ : ℝ → Torus2 → V},
      IsPropagationFrom (fun s => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
        (S.matrixGaugeActionConn (g s) (B s + u s))) κ T Ψ φ₁ →
      IsPropagationFrom (fun s => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B s))
        κ T Φ φ₂ →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
      IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
      ∀ {K M : ℝ}, 0 ≤ K → 0 ≤ M →
      (∀ s ∈ Ioc 0 T, ∀ x, ‖u s x‖ ≤ K * s ^ (-(κ / 2))) →
      (∀ s ∈ Ioc 0 T, ∀ x (j : Fin 2),
        ‖covD S.bracket (B s) j (fun y => u s y j) x‖ ≤ K * s ^ (-((1 + κ) / 2))) →
      (∀ s ∈ Ioc 0 T, ∀ x, s ^ (κ / 2) * ‖φ₂ s x‖ ≤ M) →
      let Q := 1 + (curvNorm S B (fun s => curvature S (B s)) 0 T 1).toReal
      let Z := K * T ^ ((1 - κ) / 2)
      Q * Z ≤ c → ∀ s ∈ Ioc 0 T, ∀ x : Torus2,
        s ^ (κ / 2) * ‖S.ρ (g s x)⁻¹ (φ₁ s x) - φ₂ s x‖ ≤ C * M * Q * Z ∧
        s ^ (κ / 2) * ‖φ₁ s x‖ ≤ 2 * M := by
  have hκlt : κ < 1 := by linarith
  obtain ⟨D, hD, hForcing⟩ := exists_norm_scalarHeat_differenceForcingDuhamel_le S
    (α := κ) hκlt (by linarith)
  let C := D + 1
  have hC₁ : 1 ≤ C := by dsimp [C]; linarith
  have hC : 0 < C := zero_lt_one.trans_le hC₁
  let c := (4 * C)⁻¹
  have hc : 0 < c := inv_pos.2 (by positivity)
  refine ⟨4 * C, c, by positivity, hc, ?_⟩
  intro T hT hT₁ B u hB hu g hg hgSmooth hgLim hgDeriv Φ Ψ hAct φ₁ φ₂ hφ₁ hφ₂ p hp
    K M hK hM hU hDU hΦ Q Z hSmall
  let w (s : ℝ) (x : Torus2) := S.ρ (g s x)⁻¹ (φ₁ s x)
  let ψ (s : ℝ) (x : Torus2) := w s x - φ₂ s x
  have hw : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => w z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ) :=
    S.contDiffOn_ρ_gaugeInv_apply_lift hgSmooth hφ₁.1.1
  have hQ : 1 ≤ Q := le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have hZ₀ : 0 ≤ Z := mul_nonneg hK (Real.rpow_nonneg hT.le _)
  have hc₁ : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hZ : Z ≤ 1 :=
    ((le_mul_of_one_le_left hZ₀ hQ).trans hSmall).trans hc₁
  have hZsq : Z ^ 2 ≤ Z := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hZ hZ₀
  let A := C * Q * (Z + Z ^ 2)
  have hALin : A ≤ (2 * C) * (Q * Z) := calc
    _ ≤ C * Q * (Z + Z) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hZsq)
      (mul_nonneg hC.le hQ₀)
    _ = _ := by ring
  have hUnit : 4 * C * c = 1 := mul_inv_cancel₀ (by positivity)
  have hAHalf : A ≤ 1 / 2 := by
    have h := hALin.trans (mul_le_mul_of_nonneg_left hSmall (by positivity : 0 ≤ 2 * C))
    linarith
  have hFin : curvNorm S B (fun s => curvature S (B s)) 0 T 1 ≠ ⊤ :=
    ne_top_of_le_ne_top (curvNorm_ne_top_of_isYMFlowOn S hT hB)
      (curvNorm_mono_k S B (fun s => curvature S (B s)) 0 T (by decide : (1 : ℕ) ≤ 2))
  have hWNorm (s : ℝ) (x : Torus2) : ‖w s x‖ = ‖φ₁ s x‖ := (S.ρ (g s x)⁻¹).norm_map _
  have hTriangle (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) :
      s ^ (κ / 2) * ‖w s x‖ ≤ s ^ (κ / 2) * ‖ψ s x‖ + s ^ (κ / 2) * ‖φ₂ s x‖ := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [ψ, sub_add_cancel] using norm_add_le (w s x - φ₂ s x) (φ₂ s x))
      (Real.rpow_nonneg hs.1.le _)
  have hBound : ∃ N : ℝ, ∀ s ∈ Ioc 0 T, ∀ x, s ^ (κ / 2) * ‖ψ s x‖ ≤ N := by
    obtain ⟨M₁, hM₁⟩ := hφ₁.2.2
    refine ⟨M₁ + M, fun s hs x => ?_⟩
    calc
      _ ≤ s ^ (κ / 2) * (‖w s x‖ + ‖φ₂ s x‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.rpow_nonneg hs.1.le _)
      _ = s ^ (κ / 2) * ‖φ₁ s x‖ + s ^ (κ / 2) * ‖φ₂ s x‖ := by rw [mul_add, hWNorm]
      _ ≤ _ := add_le_add (hM₁ s hs x) (hΦ s hs x)
  have hStep (N : ℝ) (hN : 0 ≤ N)
      (hNbd : ∀ s ∈ Ioc 0 T, ∀ x, s ^ (κ / 2) * ‖ψ s x‖ ≤ N)
      (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) : s ^ (κ / 2) * ‖ψ s x‖ ≤ A * (M + N) := by
    have hMtotal : 0 ≤ M + N := add_nonneg hM hN
    have hW (r : ℝ) (hr : r ∈ Ioo 0 s) (y : Torus2) :
        ‖w r y‖ ≤ (M + N) * r ^ (-(κ / 2)) := by
      have hrT : r ∈ Ioc 0 T := ⟨hr.1, hr.2.le.trans hs.2⟩
      rw [Real.rpow_neg hr.1.le, ← div_eq_mul_inv]
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hr.1 _)).2
      rw [mul_comm, add_comm M N]
      exact (hTriangle r hrT y).trans (add_le_add (hNbd r hrT y) (hΦ r hrT y))
    have hSub : Ioc (0 : ℝ) s ⊆ Ioc 0 T := Ioc_subset_Ioc_right hs.2
    have hSub' : Ioo (0 : ℝ) s ⊆ Ioc 0 T := Ioo_subset_Ioc_self.trans hSub
    have hF := hForcing hB hp hs.1 hs.2 (hs.2.trans hT₁) (K := K) (M := M + N)
      hK hMtotal ((hu.of_le (by simp)).mono (prod_mono_left hSub))
      ((hw.of_le (by simp)).mono (prod_mono_left hSub))
      (fun r hr => hU r (hSub' hr)) (fun r hr => hDU r (hSub' hr)) hW
    have hEq := scalarHeat_difference_eq_duhamel S hκ (by linarith) hs.1 hs.2 hB hu
      hg hgSmooth hgLim hgDeriv hAct hφ₁ hφ₂ hp hF.1 x (hF.2 x).1
    let Qs := 1 + (curvNorm S B (fun r => curvature S (B r)) 0 s 1).toReal
    let Zs := K * s ^ ((1 - κ) / 2)
    have hQs : Qs ≤ Q := add_le_add le_rfl (ENNReal.toReal_mono hFin
      (curvNorm_mono_interval S B (fun r => curvature S (B r)) le_rfl hs.2 1))
    have hZs₀ : 0 ≤ Zs := mul_nonneg hK (Real.rpow_nonneg hs.1.le _)
    have hZs : Zs ≤ Z := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs.1.le hs.2 (by linarith)) hK
    have hFirst : D * (M + N) * Qs ≤ C * (M + N) * Q :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hMtotal)
        hQs (by dsimp [Qs]; positivity) (mul_nonneg hC.le hMtotal)
    calc
      _ ≤ D * (M + N) * Qs * (Zs + Zs ^ 2) := by
        change s ^ (κ / 2) * ‖w s x - φ₂ s x‖ ≤ _
        rw [hEq]
        exact (hF.2 x).2
      _ ≤ C * (M + N) * Q * (Z + Z ^ 2) :=
        mul_le_mul hFirst (add_le_add hZs (pow_le_pow_left₀ hZs₀ hZs 2))
          (add_nonneg hZs₀ (sq_nonneg _)) (mul_nonneg (mul_nonneg hC.le hMtotal) hQ₀)
      _ = _ := by dsimp only [A]; ring
  have hDiff := scalarHeat_absorb_difference hT hAHalf
    (v := fun s x => s ^ (κ / 2) * ‖ψ s x‖)
    (fun s hs _ => mul_nonneg (Real.rpow_nonneg hs.1.le _) (norm_nonneg _)) hBound hStep
  have hGain : (2 * A) * M ≤ (4 * C) * M * Q * Z := calc
    _ ≤ (2 * (2 * C * (Q * Z))) * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hALin (by norm_num)) hM
    _ = _ := by ring
  have hGainM : (4 * C) * M * Q * Z ≤ M := calc
    _ = ((4 * C) * (Q * Z)) * M := by ring
    _ ≤ ((4 * C) * c) * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSmall (by positivity)) hM
    _ = _ := by rw [hUnit, one_mul]
  intro s hs x
  have hψ := (hDiff s hs x).trans hGain
  refine ⟨hψ, ?_⟩
  rw [← hWNorm]
  exact (hTriangle s hs x).trans <|
    (add_le_add (hψ.trans hGainM) (hΦ s hs x)).trans_eq (by ring)

end YangMillsGlobal.Proofs

end
