/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.FlatHeat.FirstJet
public import YangMillsGlobal.Heat.RoughPropagation

import YangMillsGlobal.Heat.PositiveTimeKernel
import YangMillsGlobal.YMFlow.AdmissibleTimeScale
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Contracting

/-! # Weighted mild perturbations of a smooth Yang–Mills background -/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The value and derivative fields of a periodic first jet, before imposing
the compatibility relation between them. -/
abbrev TorusJetFields (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  C(Torus2, E) × C(Torus2, (Fin 2 → ℝ) →L[ℝ] E)

noncomputable local instance roughMildJetGroup :
    NormedAddCommGroup (torusC1Submodule E) := inferInstance

noncomputable local instance roughMildJetSpace :
    NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1

noncomputable local instance roughMildValueSpace :
    NormedSpace ℝ C(Torus2, E) := inferInstance

noncomputable local instance roughMildDirectionGroup :
    NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance roughMildDirectionSpace :
    NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

noncomputable local instance roughMildDerivativeGroup :
    NormedAddCommGroup C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) := inferInstance

noncomputable local instance roughMildDerivativeSpace :
    NormedSpace ℝ C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) := inferInstance

local instance roughMildDerivativeNormSMul :
    NormSMulClass ℝ C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) :=
  @NormedSpace.toNormSMulClass ℝ (C(Torus2, (Fin 2 → ℝ) →L[ℝ] E)) _ _ roughMildDerivativeSpace

noncomputable local instance roughMildJetFieldsGroup :
    NormedAddCommGroup (TorusJetFields E) := inferInstance

noncomputable local instance roughMildJetFieldsSpace :
    NormedSpace ℝ (TorusJetFields E) := inferInstance

noncomputable local instance roughMildInputSpace (T : ℝ) :
    NormedSpace ℝ C(Icc (0 : ℝ) T, C(Torus2, E)) := inferInstance

noncomputable local instance roughMildOutputGroup (T : ℝ) :
    NormedAddCommGroup C(Icc (0 : ℝ) T, TorusJetFields E) := inferInstance

noncomputable local instance roughMildOutputSpace (T : ℝ) :
    NormedSpace ℝ C(Icc (0 : ℝ) T, TorusJetFields E) := inferInstance

section WeightedDuhamel

private noncomputable def roughJetDerivativeCLM :
    torusC1Submodule E →L[ℝ] C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) :=
  (ContinuousLinearMap.snd ℝ _ _).comp (torusC1Submodule E).subtypeL

omit [CompleteSpace E] in
private theorem roughJetDerivativeCLM_apply (z : torusC1Submodule E) :
    roughJetDerivativeCLM z = z.1.2 := rfl

private theorem norm_flatHeatSmoothing_le_of_le_one {A : ℝ}
    (hK : ∀ r : ℝ, 0 < r → ‖flatHeatSmoothing E r‖ ≤ 1 + A * r ^ (-(1 : ℝ) / 2))
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    ‖flatHeatSmoothing E r‖ ≤ (1 + A) * r ^ (-(1 : ℝ) / 2) := by
  have h := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr₁
    (show -(1 : ℝ) / 2 ≤ 0 by norm_num)
  rw [add_mul, one_mul]
  exact (hK r hr).trans (add_le_add_left h _)

/-- The two decay weights used for a rough first jet. The spatial graph
relation applies to the jet before the two weights are applied. -/
@[expose] noncomputable def roughJetWeight (γ t : ℝ)
    (z : torusC1Submodule E) : TorusJetFields E :=
  (t ^ γ • z.1.1, t ^ (γ + 1 / 2) • z.1.2)

omit [CompleteSpace E] in
private theorem roughJetWeight_add (γ t : ℝ) (z w : torusC1Submodule E) :
    roughJetWeight γ t (z + w) = roughJetWeight γ t z + roughJetWeight γ t w := by
  apply Prod.ext <;> change _ • (_ + _) = _ <;> rw [smul_add] <;> rfl

omit [CompleteSpace E] in
private theorem roughJetWeight_smul (γ t m : ℝ) (z : torusC1Submodule E) :
    roughJetWeight γ t (m • z) = m • roughJetWeight γ t z := by
  apply Prod.ext <;> change _ • m • _ = m • _ • _ <;> rw [smul_comm]

/-- The actual jet-valued convolution of the flat heat operator with a
forcing obtained by undoing the single time weight on a continuous path. -/
@[expose] noncomputable def roughFlatJetDuhamel {T : ℝ} (hT : 0 ≤ T) (b : ℝ)
    (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (t : ℝ) : torusC1Submodule E :=
  ∫ s in 0..t, flatHeatSmoothing E (t - s) (s ^ (-b) • IccExtend hT f s)

private theorem continuousOn_roughFlatJetIntegrand {T : ℝ} (hT : 0 ≤ T) (b : ℝ)
    (f : C(Icc (0 : ℝ) T, C(Torus2, E))) :
    ContinuousOn (fun q : ℝ × ℝ => flatHeatSmoothing E (q.1 - q.2)
      (q.2 ^ (-b) • IccExtend hT f q.2)) {q | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 ≤ T} := by
  apply ContinuousOn.clm_apply
  · exact (continuousOn_flatHeatSmoothing E).comp
      (continuous_fst.sub continuous_snd).continuousOn (fun q hq => sub_pos.mpr hq.2.1)
  · have hPow : ContinuousOn (fun q : ℝ × ℝ => q.2 ^ (-b))
        {q | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 ≤ T} :=
      continuous_snd.continuousOn.rpow_const fun q hq => Or.inl (ne_of_gt hq.1)
    exact hPow.smul (((f.continuous.Icc_extend' (h := hT)).comp continuous_snd).continuousOn)

private theorem norm_flatHeatSmoothing_value_le {r : ℝ} (hr : 0 < r) (g : C(Torus2, E)) :
    ‖(flatHeatSmoothing E r g).1.1‖ ≤ ‖g‖ := by
  rw [flatHeatSmoothing_value hr]
  exact ((flatHeatOperator (E := E) r).le_opNorm g).trans
    (mul_le_of_le_one_left (norm_nonneg g) (norm_flatHeatOperator_le_one (E := E) r))

private theorem exists_roughFlatJetIntegrandBounds :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {T : ℝ} (hT : 0 ≤ T), T ≤ 1 → ∀ (b : ℝ)
      (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (t s : ℝ), 0 < s → s < t → t ≤ T →
      let q := flatHeatSmoothing E (t - s) (s ^ (-b) • IccExtend hT f s)
      ‖q‖ ≤ (A * ‖f‖) * (s ^ (-b) * (t - s) ^ (-(1 / 2 : ℝ))) ∧
      ‖q.1.1‖ ≤ ‖f‖ * (s ^ (-b) * (t - s) ^ (-(0 : ℝ))) := by
  obtain ⟨A, hA, hK⟩ := exists_norm_flatHeatSmoothing_le E
  refine ⟨1 + A, add_nonneg zero_le_one hA, ?_⟩
  intro T hT hT₁ b f t s hs hst ht
  have hδ : 0 < t - s := sub_pos.mpr hst
  have hδ₁ : t - s ≤ 1 := (sub_le_self t hs.le).trans (ht.trans hT₁)
  have hτ : 0 ≤ s ^ (-b) := Real.rpow_nonneg hs.le _
  have hF : ‖s ^ (-b) • IccExtend hT f s‖ ≤ s ^ (-b) * ‖f‖ := by
    rw [norm_smul, Real.norm_of_nonneg hτ]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) hτ
  dsimp only
  constructor
  · calc
      _ ≤ ‖flatHeatSmoothing E (t - s)‖ * ‖s ^ (-b) • IccExtend hT f s‖ :=
        (flatHeatSmoothing E (t - s)).le_opNorm _
      _ ≤ ((1 + A) * (t - s) ^ (-(1 : ℝ) / 2)) * (s ^ (-b) * ‖f‖) :=
        mul_le_mul (norm_flatHeatSmoothing_le_of_le_one hK hδ hδ₁) hF (norm_nonneg _)
          (mul_nonneg (add_nonneg zero_le_one hA) (Real.rpow_nonneg hδ.le _))
      _ = _ := by rw [neg_div]; ring
  · rw [neg_zero, Real.rpow_zero, mul_one, mul_comm ‖f‖]
    exact (norm_flatHeatSmoothing_value_le hδ
      (s ^ (-b) • IccExtend hT f s)).trans hF

/-- The weighted flat Duhamel operator gives a value continuous down to
the initial time and a spatial derivative after weighting. On each strictly
positive time slice both coordinates come from the same genuine spatial jet. -/
theorem exists_roughFlatJetDuhamelCLM (γ b : ℝ) (hγ : 0 ≤ γ) (hb : b < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} (hT : 0 ≤ T), T ≤ 1 →
      ∃ Q : C(Icc (0 : ℝ) T, C(Torus2, E)) →L[ℝ] C(Icc (0 : ℝ) T, TorusJetFields E),
        ‖Q‖ ≤ C * T ^ (1 + γ - b) ∧
        ∀ f (t : Icc (0 : ℝ) T), Q f t = roughJetWeight γ t (roughFlatJetDuhamel hT b f t) := by
  obtain ⟨A, hA, hBound⟩ := exists_roughFlatJetIntegrandBounds (E := E)
  obtain ⟨C₀, hC₀, hI₀⟩ := exists_norm_volterraIntegral_le (a := 0) (b := b) zero_lt_one hb
  obtain ⟨C₁, hC₁, hI₁⟩ := exists_norm_volterraIntegral_le
    (a := (1 : ℝ) / 2) (b := b) (by norm_num) hb
  let C := max C₀ (A * C₁)
  let α := 1 + γ - b
  have hα : 0 < α := by dsimp only [α]; linarith only [hγ, hb]
  have hC : 0 ≤ C := hC₀.trans (le_max_left ..)
  refine ⟨C, hC, ?_⟩
  intro T hT hT₁
  let X := C(Icc (0 : ℝ) T, C(Torus2, E))
  let fJet (f : X) (q : ℝ × ℝ) :=
    flatHeatSmoothing E (q.1 - q.2) (q.2 ^ (-b) • IccExtend hT f q.2)
  let j₀ := torusC1ValueCLM (E := E)
  let j₁ := roughJetDerivativeCLM (E := E)
  let W (f : X) (t : ℝ) := roughJetWeight γ t (roughFlatJetDuhamel hT b f t)
  have hP (f : X) := continuousOn_roughFlatJetIntegrand hT b f
  have hR (f : X) (t s : ℝ) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :=
    hBound hT hT₁ b f t s hs hst ht
  have hcontSlice (f : X) (t : ℝ) (ht : t ≤ T) : ContinuousOn (fun s => fJet f (t, s)) (Ioo 0 t) :=
    (hP f).comp (continuousOn_const.prodMk continuousOn_id)
      (show MapsTo (fun s => (t, s)) (Ioo 0 t) _ from fun s hs => ⟨hs.1, hs.2, ht⟩)
  have hInt (f : X) (t : ℝ) (ht : t ∈ Icc 0 T) :
      IntervalIntegrable (fun s => fJet f (t, s)) volume 0 t := by
    rcases ht.1.eq_or_lt with h₀ | hpos
    · rw [← h₀]
    · exact (hI₁ hpos (hcontSlice f t ht.2) fun s hs => (hR f t s hs.1 hs.2 ht.2).1).1
  have hNorm₁ (f : X) (t : ℝ) (ht : t ∈ Ioc 0 T) :
      ‖roughFlatJetDuhamel hT b f t‖ ≤ (A * ‖f‖) * C₁ * t ^ (1 - 1 / 2 - b) :=
    (hI₁ ht.1 (hcontSlice f t ht.2) fun s hs => (hR f t s hs.1 hs.2 ht.2).1).2
  have hNorm₀ (f : X) (t : ℝ) (ht : t ∈ Ioc 0 T) :
      ‖j₀ (roughFlatJetDuhamel hT b f t)‖ ≤ ‖f‖ * C₀ * t ^ (1 - 0 - b) := by
    change ‖j₀ (∫ s in 0..t, fJet f (t, s))‖ ≤ _
    rw [← j₀.intervalIntegral_comp_comm (hInt f t ⟨ht.1.le, ht.2⟩)]
    refine (hI₀ ht.1 (j₀.continuous.comp_continuousOn (hcontSlice f t ht.2)) ?_).2
    intro s hs
    change ‖j₀ (fJet f (t, s))‖ ≤ _
    rw [show j₀ (fJet f (t, s)) = (fJet f (t, s)).1.1 from torusC1ValueCLM_apply _]
    exact (hR f t s hs.1 hs.2 ht.2).2
  have hZero (f : X) : W f 0 = 0 := by
    simp only [W, roughFlatJetDuhamel, intervalIntegral.integral_same, roughJetWeight]
    exact Prod.ext (smul_zero _) (smul_zero _)
  have hCont (f : X) : ContinuousOn (W f) (Icc 0 T) := by
    have hb₀ (t s : ℝ) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
        ‖j₀ (fJet f (t, s))‖ ≤ ‖f‖ * (s ^ (-b) * (t - s) ^ (-(0 : ℝ))) := by
      rw [show j₀ (fJet f (t, s)) = (fJet f (t, s)).1.1 from torusC1ValueCLM_apply _]
      exact (hR f t s hs hst ht).2
    have hb₁ (t s : ℝ) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
        ‖j₁ (fJet f (t, s))‖ ≤ (A * ‖f‖) * (s ^ (-b) * (t - s) ^ (-(1 / 2 : ℝ))) := by
      rw [show j₁ (fJet f (t, s)) = (fJet f (t, s)).1.2 from roughJetDerivativeCLM_apply _]
      have hP : ‖(fJet f (t, s)).1.2‖ ≤ ‖fJet f (t, s)‖ := le_max_right ..
      exact hP.trans (hR f t s hs hst ht).1
    have hVal := continuousOn_weightedVolterraIntegral_of_norm_le (a := 0) (b := b) (c := γ)
      zero_lt_one hb (by simpa only [sub_zero] using hα) (norm_nonneg f)
      (j₀.continuous.comp_continuousOn (hP f)) hb₀
    have hDer := continuousOn_weightedVolterraIntegral_of_norm_le
      (a := (1 : ℝ) / 2) (b := b) (c := γ + 1 / 2)
      (F := fun q => j₁ (fJet f q)) (T := T)
      (by norm_num) hb (by dsimp only [α] at hα; linarith only [hα])
      (mul_nonneg hA (norm_nonneg f)) (j₁.continuous.comp_continuousOn (hP f)) hb₁
    apply (hVal.prodMk hDer).congr
    intro t ht
    rcases ht.1.eq_or_lt with h₀ | hpos
    · rw [← h₀, hZero]
      simp only [lt_irrefl, ite_false]
      rfl
    · simp only [ite_eq_left hpos]
      change roughJetWeight γ t _ =
        (t ^ γ • ∫ s in 0..t, j₀ (fJet f (t, s)),
          t ^ (γ + 1 / 2) • ∫ s in 0..t, j₁ (fJet f (t, s)))
      rw [j₀.intervalIntegral_comp_comm (hInt f t ht),
        j₁.intervalIntegral_comp_comm (hInt f t ht)]
      simp only [roughJetWeight, roughFlatJetDuhamel, fJet, j₀, j₁,
        torusC1ValueCLM_apply, roughJetDerivativeCLM_apply]
  let L : X →ₗ[ℝ] C(Icc (0 : ℝ) T, TorusJetFields E) :=
    { toFun := fun f => ⟨fun t => W f t, (hCont f).domRestrict⟩
      map_add' := by
        intro f g
        apply ContinuousMap.ext
        intro t
        change W (f + g) t = W f t + W g t
        have hEq : (fun s => fJet (f + g) (t, s)) =
            (fun s => fJet f (t, s) + fJet g (t, s)) := by
          funext s
          change (flatHeatSmoothing E (t - s)) (s ^ (-b) •
              (f (projIcc 0 T hT s) + g (projIcc 0 T hT s))) = _
          rw [smul_add, map_add]
          rfl
        change roughJetWeight γ t (∫ s in 0..(t : ℝ), fJet (f + g) (t, s)) = _
        rw [hEq, intervalIntegral.integral_add (hInt f t t.property) (hInt g t t.property)]
        exact roughJetWeight_add γ t _ _
      map_smul' := by
        intro m f
        apply ContinuousMap.ext
        intro t
        change W (m • f) t = m • W f t
        have hEq : (fun s => fJet (m • f) (t, s)) = (fun s => m • fJet f (t, s)) := by
          funext s
          change flatHeatSmoothing E (t - s) (s ^ (-b) • m • f (projIcc 0 T hT s)) = _
          rw [smul_comm (s ^ (-b)) m, map_smul]
          rfl
        change roughJetWeight γ t (∫ s in 0..(t : ℝ), fJet (m • f) (t, s)) = _
        let P := m • ContinuousLinearMap.id ℝ (torusC1Submodule E)
        have hS := P.intervalIntegral_comp_comm (hInt f t t.property)
        change (∫ s in 0..(t : ℝ), m • fJet f (t, s)) =
          m • ∫ s in 0..(t : ℝ), fJet f (t, s) at hS
        rw [hEq, hS]
        exact roughJetWeight_smul γ t m _ }
  have hL : ∀ f, ‖L f‖ ≤ (C * T ^ α) * ‖f‖ := by
    intro f
    have hNC : 0 ≤ (C * T ^ α) * ‖f‖ :=
      mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hT _)) (norm_nonneg f)
    refine (ContinuousMap.norm_le _ hNC).mpr fun t => ?_
    change ‖W f t‖ ≤ _
    rcases t.property.1.eq_or_lt with h₀ | ht
    · rw [← h₀, hZero, norm_zero]
      exact hNC
    · have hpos (r : ℝ) := Real.rpow_nonneg ht.le r
      have hScale : (t : ℝ) ^ α ≤ T ^ α :=
        Real.rpow_le_rpow ht.le t.property.2 hα.le
      change max ‖(t : ℝ) ^ γ • (roughFlatJetDuhamel hT b f t).1.1‖
        ‖(t : ℝ) ^ (γ + 1 / 2) • (roughFlatJetDuhamel hT b f t).1.2‖ ≤ _
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (hpos γ),
        Real.norm_of_nonneg (hpos (γ + 1 / 2))]
      apply max_le
      · calc
          _ ≤ (t : ℝ) ^ γ * (‖f‖ * C₀ * (t : ℝ) ^ (1 - 0 - b)) :=
            mul_le_mul_of_nonneg_left
              (by simpa only [j₀, torusC1ValueCLM_apply] using hNorm₀ f t ⟨ht, t.property.2⟩)
              (hpos γ)
          _ = C₀ * (t : ℝ) ^ α * ‖f‖ := by
            rw [show α = γ + (1 - 0 - b) by dsimp only [α]; ring,
              Real.rpow_add ht γ (1 - 0 - b)]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul (le_max_left ..) hScale (hpos α) hC) (norm_nonneg _)
      · calc
          _ ≤ (t : ℝ) ^ (γ + 1 / 2) * ((A * ‖f‖) * C₁ * (t : ℝ) ^ (1 - 1 / 2 - b)) :=
            mul_le_mul_of_nonneg_left
              ((le_max_right ..).trans (hNorm₁ f t ⟨ht, t.property.2⟩)) (hpos _)
          _ = (A * C₁) * (t : ℝ) ^ α * ‖f‖ := by
            rw [show α = (γ + 1 / 2) + (1 - 1 / 2 - b) by dsimp only [α]; ring,
              Real.rpow_add ht (γ + 1 / 2) (1 - 1 / 2 - b)]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul (le_max_right ..) hScale (hpos α) hC) (norm_nonneg _)
  let Q := L.mkContinuous (C * T ^ α) hL
  exact ⟨Q, L.mkContinuous_norm_le (mul_nonneg hC (Real.rpow_nonneg hT _)) hL, fun _ _ => rfl⟩

/-- The Duhamel correction in the unweighted continuous spatial norm
vanishes at time zero. Consequently it preserves the little Hölder trace
of the free evolution. -/
theorem exists_roughFlatDuhamel_valuePath {T b : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hb : b < 1)
    (f : C(Icc (0 : ℝ) T, C(Torus2, E))) :
    ∃ R : C(Icc (0 : ℝ) T, C(Torus2, E)), R ⟨0, le_rfl, hT⟩ = 0 ∧
      ∀ t : Icc (0 : ℝ) T, R t = (roughFlatJetDuhamel hT b f t).1.1 := by
  obtain ⟨_, _, hQ⟩ := exists_roughFlatJetDuhamelCLM (E := E) 0 b le_rfl hb
  obtain ⟨Q, _, hEq⟩ := hQ hT hT₁
  let R : C(Icc (0 : ℝ) T, C(Torus2, E)) := ⟨fun t => (Q f t).1, (Q f).continuous.fst⟩
  have hR (t : Icc (0 : ℝ) T) : R t = (roughFlatJetDuhamel hT b f t).1.1 := by
    change (Q f t).1 = _
    rw [hEq, roughJetWeight, Real.rpow_zero, one_smul]
  refine ⟨R, ?_, hR⟩
  rw [hR]
  change (↑(∫ s in 0..(0 : ℝ), flatHeatSmoothing E (0 - s)
    (s ^ (-b) • IccExtend hT f s)) : TorusJetFields E).1 = 0
  rw [intervalIntegral.integral_same]
  rfl

/-- The frozen Fourier heat flow on little negative Hölder data has a
continuous weighted first jet at the initial face. The jet is obtained by
applying flat smoothing to the actual Fourier flow at half the time. -/
theorem exists_weighted_flatHeatFirstJetDatum {κ T : ℝ}
    (hκ : 0 < κ) (hT : 0 ≤ T) (hT₁ : T ≤ 1) {u : TestDual E}
    (hu : u ∈ negHolderSpace (-κ)) :
    ∃ J : Icc (0 : ℝ) T → torusC1Submodule E,
      ∃ F : C(Icc (0 : ℝ) T, TorusJetFields E),
        F ⟨0, le_rfl, hT⟩ = 0 ∧
        (∀ t : Icc (0 : ℝ) T, F t = roughJetWeight (κ / 2) t (J t)) ∧
        ∀ (t : Icc (0 : ℝ) T), 0 < (t : ℝ) → ∀ x, (J t).1.1 x = heatFlow t u x := by
  obtain ⟨G, hG₀, hG⟩ := exists_weighted_flatHeatDatum hκ hT hT₁ hu
  obtain ⟨_, _, _, g, hg, hGrep⟩ := exists_contNegHolderOn_flatHeatTrace hκ hT hT₁ hu
  obtain ⟨A, hA, hK⟩ := exists_norm_flatHeatSmoothing_le E
  let I := Icc (0 : ℝ) T
  let γ := κ / 2
  let δ := γ + 1 / 2
  let init : I := ⟨0, le_rfl, hT⟩
  let half (t : I) : I := ⟨(t : ℝ) / 2, div_nonneg t.property.1 (by norm_num),
    (half_le_self t.property.1).trans t.property.2⟩
  let J (t : I) := flatHeatSmoothing E ((t : ℝ) / 2) (g ((t : ℝ) / 2))
  let D (t : I) := (t : ℝ) ^ δ • (J t).1.2
  have hHalf : Continuous half := (continuous_subtype_val.div_const 2).subtype_mk _
  have hHalf₀ : half init = init := Subtype.ext (zero_div _)
  have hGInit : G init = 0 := hG₀
  have hgPos (t : I) (ht : 0 < (t : ℝ)) : (t : ℝ) / 2 ∈ Ioc 0 T :=
    ⟨half_pos ht, (half t).property.2⟩
  have hEq (t : I) (ht : 0 < (t : ℝ)) : (J t).1.1 = g t := by
    have hrt : 0 < (t : ℝ) / 2 := half_pos ht
    have hsub : (t : ℝ) - (t : ℝ) / 2 = (t : ℝ) / 2 := by ring
    have hRestart := flatHeatEvolution_heatFlow_restart hκ hrt (half_le_self ht.le)
      (t.property.2.trans hT₁) hu (g ((t : ℝ) / 2)) (g t)
      (hGrep _ (hgPos t ht)).1 (hGrep _ ⟨ht, t.property.2⟩).1
    rw [hsub] at hRestart
    change (flatHeatSmoothing E ((t : ℝ) / 2) (g ((t : ℝ) / 2))).1.1 = _
    rw [flatHeatSmoothing_value hrt]
    exact hRestart
  have hGValue (t : I) (ht : 0 < (t : ℝ)) : G t = (t : ℝ) ^ γ • g t := by
    apply ContinuousMap.ext
    intro x
    rw [ContinuousMap.smul_apply, hG t x, (hGrep t ⟨ht, t.property.2⟩).1 x]
  have hJ₀ : J init = 0 := by
    have hLag : (init : ℝ) / 2 = 0 := zero_div _
    simp only [J, hLag, flatHeatSmoothing_nonpos E le_rfl, zero_apply]
  have hD₀ : D init = 0 := by
    change (init : ℝ) ^ δ • (J init).1.2 = 0
    rw [hJ₀]
    exact smul_zero _
  have hBound (t : I) : ‖D t‖ ≤ ((1 + A) * (2 : ℝ) ^ δ) * ‖G (half t)‖ := by
    rcases t.property.1.eq_or_lt with h₀ | ht
    · have ht' : t = init := Subtype.ext h₀.symm
      simp only [ht', hD₀, hHalf₀, hGInit, norm_zero, mul_zero, le_refl]
    · let r := (t : ℝ) / 2
      have hr : 0 < r := half_pos ht
      have hr₁ : r ≤ 1 := (half t).property.2.trans hT₁
      have hgr : ‖g r‖ = r ^ (-γ) * ‖G (half t)‖ := by
        have hEqG : G (half t) = r ^ γ • g r := hGValue (half t) hr
        rw [hEqG, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _),
          ← mul_assoc, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]
      have hK₁ : ‖(J t).1.2‖ ≤ ((1 + A) * r ^ (-(1 : ℝ) / 2)) * ‖g r‖ :=
        (le_max_right ‖(J t).1.1‖ ‖(J t).1.2‖).trans
          (((flatHeatSmoothing E r).le_opNorm (g r)).trans
            (mul_le_mul_of_nonneg_right (norm_flatHeatSmoothing_le_of_le_one hK hr hr₁)
              (norm_nonneg _)))
      have hScale : (t : ℝ) ^ δ * (r ^ (-(1 : ℝ) / 2) * r ^ (-γ)) = (2 : ℝ) ^ δ := by
        rw [← Real.rpow_add hr, show -(1 : ℝ) / 2 + -γ = -δ by dsimp only [δ]; ring,
          Real.rpow_neg hr.le]
        dsimp only [r]
        rw [Real.div_rpow ht.le (by norm_num : (0 : ℝ) ≤ 2)]
        have h₂ : 0 < (2 : ℝ) := by norm_num
        field_simp [(Real.rpow_pos_of_pos ht δ).ne', (Real.rpow_pos_of_pos h₂ δ).ne']
      change ‖(t : ℝ) ^ δ • (J t).1.2‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
      calc
        _ ≤ (t : ℝ) ^ δ * (((1 + A) * r ^ (-(1 : ℝ) / 2)) * ‖g r‖) :=
          mul_le_mul_of_nonneg_left hK₁ (Real.rpow_nonneg ht.le _)
        _ = (1 + A) * ((t : ℝ) ^ δ * (r ^ (-(1 : ℝ) / 2) * r ^ (-γ))) * ‖G (half t)‖ := by
          rw [hgr]
          ring
        _ = _ := by rw [hScale]
  have hD : Continuous D := by
    apply continuous_iff_continuousAt.mpr
    intro t
    rcases t.property.1.eq_or_lt with h₀ | ht
    · have ht' : t = init := Subtype.ext h₀.symm
      subst t
      change Tendsto D (𝓝 init) (𝓝 (D init))
      rw [hD₀]
      apply squeeze_zero_norm hBound
      have hLimit : Continuous (fun t : I => ((1 + A) * (2 : ℝ) ^ δ) * ‖G (half t)‖) :=
        (G.continuous.comp hHalf).norm.const_mul _
      simpa only [hHalf₀, hGInit, norm_zero, mul_zero] using hLimit.tendsto init
    · let Ip := {s : I | (0 : ℝ) < s}
      have hLag : Continuous (fun s : I => (s : ℝ) / 2) := continuous_subtype_val.div_const _
      have hJ : ContinuousOn J Ip := by
        apply ContinuousOn.clm_apply
        · exact (continuousOn_flatHeatSmoothing E).comp hLag.continuousOn
            (fun s hs => half_pos hs)
        · exact hg.comp hLag.continuousOn
            (fun s hs => hgPos s hs)
      have hWeight : Continuous (fun s : I => (s : ℝ) ^ δ) :=
        (Real.continuous_rpow_const (show 0 ≤ δ from
          add_nonneg (div_nonneg hκ.le (by norm_num)) (by norm_num))).comp continuous_subtype_val
      have hField := (roughJetDerivativeCLM (E := E)).continuous.comp_continuousOn hJ
      have hCD : ContinuousOn D Ip := by
        apply (hWeight.continuousOn.smul hField).congr
        intro s _
        change (s : ℝ) ^ δ • (J s).1.2 = (s : ℝ) ^ δ • roughJetDerivativeCLM (J s)
        rw [roughJetDerivativeCLM_apply]
      have hOpen : IsOpen Ip := isOpen_Ioi.preimage continuous_subtype_val
      exact hCD.continuousAt (hOpen.mem_nhds ht)
  let F : C(I, TorusJetFields E) := ⟨fun t => (G t, D t), G.continuous.prodMk hD⟩
  refine ⟨J, F, Prod.ext hGInit hD₀, ?_, fun t ht x => ?_⟩
  · intro t
    apply Prod.ext
    · change G t = (t : ℝ) ^ γ • (J t).1.1
      rcases t.property.1.eq_or_lt with ht | ht
      · have ht' : t = init := Subtype.ext ht.symm
        rw [ht', hGInit, hJ₀]
        exact (smul_zero _).symm
      · rw [hEq t ht]
        exact hGValue t ht
    · rfl
  · rw [hEq t ht]
    exact (hGrep t ⟨ht, t.property.2⟩).1 x

end WeightedDuhamel

section NonlinearContraction

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The compact-slab Picard argument for a time-dependent normalized
forcing. The actual convolution bound is represented by the operator norm
of the linear map from forcing paths to weighted solution paths. -/
theorem existsUnique_slabMildPath_of_lipschitz {T R L : ℝ}
    (hR : 0 ≤ R) (hL : 0 ≤ L)
    (Q : C(Icc (0 : ℝ) T, X) →L[ℝ] C(Icc (0 : ℝ) T, Y))
    (a : C(Icc (0 : ℝ) T, Y)) (N : C(Icc (0 : ℝ) T × Y, X))
    (hN₀ : ∀ t, N (t, 0) = 0)
    (hLip : ∀ t u v, ‖u‖ ≤ R → ‖v‖ ≤ R → ‖N (t, u) - N (t, v)‖ ≤ L * ‖u - v‖)
    (hBall : ‖a‖ + (‖Q‖ * L) * R ≤ R) (hSmall : ‖Q‖ * L < 1) :
    ∃! u : C(Icc (0 : ℝ) T, Y), ‖u‖ ≤ R ∧
      u = a + Q (N.comp ((ContinuousMap.id _).prodMk u)) := by
  let P := C(Icc (0 : ℝ) T, Y)
  let f (u : P) := N.comp ((ContinuousMap.id _).prodMk u)
  let Φ (u : P) := a + Q (f u)
  let D := Metric.closedBall (0 : P) R
  have hD (u : P) : u ∈ D ↔ ‖u‖ ≤ R := by
    simp only [D, Metric.mem_closedBall, dist_eq_norm, sub_zero]
  have hNorm (u : P) (hu : ‖u‖ ≤ R) (t : Icc (0 : ℝ) T) : ‖u t‖ ≤ R :=
    (u.norm_coe_le_norm t).trans hu
  have hForce (u : P) (hu : ‖u‖ ≤ R) : ‖f u‖ ≤ L * R := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hL hR)).2
    intro t
    change ‖N (t, u t)‖ ≤ _
    have h := hLip t (u t) 0 (hNorm u hu t) (by simpa only [norm_zero] using hR)
    rw [hN₀, sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hNorm u hu t) hL)
  have hDiff (u v : P) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
      ‖f u - f v‖ ≤ L * ‖u - v‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hL (norm_nonneg _))).2
    intro t
    change ‖N (t, u t) - N (t, v t)‖ ≤ _
    exact (hLip t (u t) (v t) (hNorm u hu t) (hNorm v hv t)).trans
      (mul_le_mul_of_nonneg_left ((u - v).norm_coe_le_norm t) hL)
  have hMaps : MapsTo Φ D D := by
    intro u hu
    apply (hD _).2
    calc
      _ ≤ ‖a‖ + ‖Q (f u)‖ := norm_add_le _ _
      _ ≤ ‖a‖ + ‖Q‖ * (L * R) := add_le_add_right
        ((Q.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hForce u ((hD u).1 hu)) (norm_nonneg Q))) _
      _ ≤ _ := by rw [← mul_assoc]; exact hBall
  let q : ℝ≥0 := ⟨‖Q‖ * L, mul_nonneg (norm_nonneg Q) hL⟩
  have hContr : ContractingWith q (hMaps.restrict Φ D D) := by
    refine ⟨hSmall, LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    change dist (Φ u.1) (Φ v.1) ≤ (‖Q‖ * L) * dist u.1 v.1
    simp only [Φ, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub]
    calc
      _ ≤ ‖Q‖ * ‖f u.1 - f v.1‖ := Q.le_opNorm _
      _ ≤ ‖Q‖ * (L * ‖u.1 - v.1‖) := mul_le_mul_of_nonneg_left
        (hDiff _ _ ((hD _).1 u.2) ((hD _).1 v.2)) (norm_nonneg Q)
      _ = _ := (mul_assoc _ _ _).symm
  obtain ⟨u, hu, hFix, _⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hMaps hContr
    ((hD 0).2 (by simpa only [norm_zero] using hR)) (edist_ne_top _ _)
  refine ⟨u, ⟨(hD u).1 hu, hFix.symm⟩, ?_⟩
  intro v hv
  have hv' : v ∈ D := (hD v).2 hv.1
  have hVFix : Function.IsFixedPt (hMaps.restrict Φ D D) ⟨v, hv'⟩ :=
    Subtype.ext hv.2.symm
  have hUFix : Function.IsFixedPt (hMaps.restrict Φ D D) ⟨u, hu⟩ :=
    Subtype.ext hFix
  exact congrArg Subtype.val (hContr.fixedPoint_unique' hVFix hUFix)

end NonlinearContraction

section RoughMildTrace

/-- Local first-jet mild evolution for a normalized semilinear forcing,
with the genuine little negative Hölder trace. The forcing is applied to the
two weighted fields and is unweighted by (s^{-b}) inside Duhamel. -/
theorem exists_roughFlatMild_of_lipschitz {κ b T₀ L : ℝ}
    (hκ : 0 < κ) (hb : b < 1) (hT₀ : 0 < T₀) (hT₁ : T₀ ≤ 1) (hL : 0 ≤ L)
    {u₀ : TestDual E} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (N : C(Icc (0 : ℝ) T₀ × TorusJetFields E, C(Torus2, E)))
    (hN₀ : ∀ t, N (t, 0) = 0)
    (hLip : ∀ t u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖N (t, u) - N (t, v)‖ ≤ L * ‖u - v‖) :
    ∃ T : Ioc (0 : ℝ) T₀, ∃ U : C(Icc (0 : ℝ) (T : ℝ), TorusJetFields E),
      ∃ f : C(Icc (0 : ℝ) (T : ℝ), C(Torus2, E)),
      ∃ J : Icc (0 : ℝ) (T : ℝ) → torusC1Submodule E,
      ∃ W : ℝ → TestDual E,
        U ⟨0, le_rfl, T.property.1.le⟩ = 0 ∧ ‖U‖ ≤ 1 ∧
        (∀ t : Icc (0 : ℝ) (T : ℝ),
          U t = roughJetWeight (κ / 2) t (J t) ∧
          f t = N (⟨t, t.property.1, t.property.2.trans T.property.2⟩, U t)) ∧
        (∀ t : Ioc (0 : ℝ) (T : ℝ), ∀ x : Torus2,
          let qt : Icc (0 : ℝ) (T : ℝ) := ⟨t, t.property.1.le, t.property.2⟩
          (J qt).1.1 x = heatFlow t u₀ x +
            (roughFlatJetDuhamel T.property.1.le b f t).1.1 x) ∧
        IsContNegHolderOn (-κ) (Icc 0 (T : ℝ)) W ∧ W 0 = u₀ ∧
        ∀ t : Ioc (0 : ℝ) (T : ℝ),
          IsRepresentedBy (W t) (J ⟨t, t.property.1.le, t.property.2⟩).1.1 := by
  let γ := κ / 2
  let α := 1 + γ - b
  have hγ : 0 ≤ γ := div_nonneg hκ.le (by norm_num)
  have hα : 0 < α := by dsimp only [α]; linarith only [hb, hγ]
  obtain ⟨J₀, A₀, hA₀, hAJ, hJ₀⟩ := exists_weighted_flatHeatFirstJetDatum hκ hT₀.le hT₁ hu₀
  obtain ⟨C, hC, hDuh⟩ := exists_roughFlatJetDuhamelCLM (E := E) γ b hγ hb
  let AExt := IccExtend hT₀.le A₀
  have hCont : Continuous AExt := A₀.continuous.Icc_extend'
  have hAtZero : AExt 0 = 0 := by
    change IccExtend hT₀.le A₀ 0 = 0
    rw [IccExtend_left, hA₀]
  have hNearZero : ContinuousAt AExt 0 := hCont.continuousAt
  obtain ⟨δ, hδ, hSmallDatum⟩ := Metric.continuousAt_iff.mp hNearZero
    (1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
  have hSmallKernel : ∀ᶠ t : ℝ in 𝓝[>] 0, C * t ^ α * L < 1 / 2 := by
    have hCw : Continuous (fun t : ℝ => C * t ^ α * L) :=
      ((Real.continuous_rpow_const hα.le).const_mul C).mul_const L
    have hLim : Tendsto (fun t : ℝ => C * t ^ α * L) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.zero_rpow hα.ne', mul_zero, zero_mul] using
        (hCw.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hLim.eventually_lt_const (by norm_num)
  have hI : Ioc 0 (min (δ / 2) T₀) ∈ 𝓝[>] (0 : ℝ) :=
    Ioc_mem_nhdsGT (lt_min (half_pos hδ) hT₀)
  obtain ⟨T, hT, hTK⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 (min (δ / 2) T₀)
    from hI).and hSmallKernel).exists
  let tEnd : Ioc (0 : ℝ) T₀ := ⟨T, hT.1, hT.2.trans (min_le_right _ _)⟩
  let I := Icc (0 : ℝ) T
  let ρ : C(I, Icc (0 : ℝ) T₀) :=
    ⟨fun t => ⟨t, t.property.1, t.property.2.trans tEnd.property.2⟩,
      continuous_subtype_val.subtype_mk _⟩
  let A := A₀.comp ρ
  have hA : ‖A‖ ≤ 1 / 2 := by
    refine (ContinuousMap.norm_le _ (by norm_num)).2 fun t => ?_
    have hDist : dist (t : ℝ) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
      exact t.property.2.trans_lt
        ((hT.2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ))
    have hloc := hSmallDatum hDist
    rw [hAtZero, dist_zero_right] at hloc
    change ‖IccExtend hT₀.le A₀ t‖ < 1 / 2 at hloc
    have ht₀ : (t : ℝ) ∈ Icc 0 T₀ := (ρ t).property
    rw [IccExtend_of_mem hT₀.le A₀ ht₀] at hloc
    exact hloc.le
  let JMap : C(I × TorusJetFields E, Icc (0 : ℝ) T₀ × TorusJetFields E) :=
    ⟨fun p => (ρ p.1, p.2), (ρ.continuous.comp continuous_fst).prodMk continuous_snd⟩
  let N' := N.comp JMap
  have hTle₁ : T ≤ 1 := tEnd.property.2.trans hT₁
  have hPos : 0 < T := hT.1
  obtain ⟨Q, hQ, hQeq⟩ := hDuh hPos.le hTle₁
  have hQsmall : ‖Q‖ * L ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hQ hL).trans hTK.le
  obtain ⟨U, ⟨hU, hUEq⟩, _⟩ := existsUnique_slabMildPath_of_lipschitz zero_le_one hL Q A N'
    (fun t => hN₀ (ρ t)) (fun t => hLip (ρ t))
    (by rw [mul_one]; exact (add_le_add hA hQsmall).trans (by norm_num))
    (hQsmall.trans_lt (by norm_num))
  let f := N'.comp ((ContinuousMap.id _).prodMk U)
  let J (t : I) := J₀ (ρ t) + roughFlatJetDuhamel hPos.le b f t
  have hUJ (t : I) : U t = roughJetWeight γ t (J t) := by
    conv_lhs => rw [hUEq]
    change A₀ (ρ t) + Q f t = roughJetWeight γ t (J₀ (ρ t) + roughFlatJetDuhamel hPos.le b f t)
    rw [hAJ, hQeq, roughJetWeight_add]
    rfl
  have hU₀ : U ⟨0, le_rfl, hPos.le⟩ = 0 := by
    rw [hUEq]
    change A₀ ⟨0, le_rfl, hT₀.le⟩ + Q f ⟨0, le_rfl, hPos.le⟩ = 0
    rw [hA₀, zero_add, hQeq]
    simp only [roughFlatJetDuhamel, intervalIntegral.integral_same, roughJetWeight]
    exact Prod.ext (smul_zero _) (smul_zero _)
  obtain ⟨R, hR₀, hR⟩ := exists_roughFlatDuhamel_valuePath hPos.le hTle₁ hb f
  obtain ⟨W, hW, hW₀, hRep⟩ :=
    exists_contNegHolderOn_flatHeatTrace_add_correction hκ hPos.le hTle₁ hu₀ R hR₀
  have hVal (t : Ioc (0 : ℝ) T) (x : Torus2) :
      (J ⟨t, t.property.1.le, t.property.2⟩).1.1 x =
        heatFlow t u₀ x + (roughFlatJetDuhamel hPos.le b f t).1.1 x := by
    let q : I := ⟨t, t.property.1.le, t.property.2⟩
    change (J₀ (ρ q)).1.1 x + (roughFlatJetDuhamel hPos.le b f t).1.1 x = _
    rw [hJ₀ (ρ q) t.property.1 x]
    rfl
  refine ⟨tEnd, U, f, J, W, hU₀, hU, fun t => ⟨hUJ t, rfl⟩, hVal, hW, hW₀, ?_⟩
  intro t
  have h := hRep t
  have hEq : (J ⟨t, t.property.1.le, t.property.2⟩).1.1 =
      (fun x => heatFlow t u₀ x + R ⟨t, t.property.1.le, t.property.2⟩ x) := by
    funext x
    rw [hVal t x, hR]
  rwa [hEq]

end RoughMildTrace

end YangMillsGlobal

end
