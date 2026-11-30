/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.DeTurck.Nonlinear
public import YangMillsGlobal.YMFlow.DeTurck.TimeConvolution
public import YangMillsGlobal.YMFlow.FlatHeat.FirstJet

/-! # A uniform positive lifespan for the mild DeTurck equation -/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable section

local instance mildJetGroup : NormedAddCommGroup (torusC1Submodule (OneFormVal 𝔤)) := inferInstance
local instance mildJetSpace : NormedSpace ℝ (torusC1Submodule (OneFormVal 𝔤)) :=
  instNormedSpaceTorusC1
local instance mildFieldGroup : NormedAddCommGroup C(Torus2, OneFormVal 𝔤) := inferInstance
local instance mildFieldSpace : NormedSpace ℝ C(Torus2, OneFormVal 𝔤) := inferInstance

noncomputable def freeHeatPath (T : ℝ) (A : torusC1Submodule E) :
    C(Icc (0:ℝ) T, torusC1Submodule E) :=
  ⟨fun t => flatHeatC1 t A, ((continuousOn_flatHeatC1 A).mono
    (show Icc 0 T ⊆ Ici 0 from fun _ ht => ht.1)).domRestrict⟩

theorem norm_freeHeatPath_le (T : ℝ) (A : torusC1Submodule E) : ‖freeHeatPath T A‖ ≤ ‖A‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 (fun t => norm_flatHeatC1_le t A)

theorem freeHeatPath_apply (T : ℝ) (A : torusC1Submodule E) (t : Icc (0 : ℝ) T) :
    freeHeatPath T A t = flatHeatC1 t A := by unfold freeHeatPath; rfl

noncomputable def freeHeatPathCLM (T : ℝ) :
    torusC1Submodule E →L[ℝ] C(Icc (0:ℝ) T, torusC1Submodule E) :=
  let L : torusC1Submodule E →ₗ[ℝ] C(Icc (0:ℝ) T, torusC1Submodule E) :=
    { toFun := freeHeatPath T
      map_add' := fun f g => by
        ext t : 1
        apply torusC1_ext_value
        intro x
        change (flatHeatC1 t (f+g)).1.1 x = (flatHeatC1 t f).1.1 x + (flatHeatC1 t g).1.1 x
        simp only [flatHeatC1_value]
        exact congrArg (fun q : C(Torus2,E) => q x) ((flatHeatOperator t).map_add f.1.1 g.1.1)
      map_smul' := fun r f => by
        ext t : 1
        apply torusC1_ext_value
        intro x
        change (flatHeatC1 t (r • f)).1.1 x = r • (flatHeatC1 t f).1.1 x
        simp only [flatHeatC1_value]
        exact congrArg (fun q : C(Torus2,E) => q x) ((flatHeatOperator t).map_smul r f.1.1) }
  L.mkContinuous 1 (fun f => by
    change ‖freeHeatPath T f‖ ≤ 1 * ‖f‖
    simpa only [one_mul] using norm_freeHeatPath_le T f)

theorem freeHeatPathCLM_apply (T : ℝ) (A : torusC1Submodule E) :
    freeHeatPathCLM T A = freeHeatPath T A := by unfold freeHeatPathCLM; rfl

noncomputable def deturckForcingMap (S : YMHSetting n 𝔤 V) :
    C(torusC1Submodule (OneFormVal 𝔤), C(Torus2, OneFormVal 𝔤)) :=
  ⟨deturckNonlinearC1 S, (contDiff_deturckNonlinearC1 S).continuous⟩

theorem deturckForcingMap_apply (S : YMHSetting n 𝔤 V) (A : torusC1Submodule (OneFormVal 𝔤)) :
    deturckForcingMap S A = deturckNonlinearC1 S A := by unfold deturckForcingMap; rfl

/-- The bounded-ball Lipschitz constant of the DeTurck polynomial. -/
@[expose] noncomputable def deturckLip (S : YMHSetting n 𝔤 V) (R : ℝ) : ℝ :=
  2 * ‖deturckQuadratic S‖ * R + 3 * ‖deturckCubic S‖ * R^2

private noncomputable def forcingBound (S : YMHSetting n 𝔤 V) (R : ℝ) : ℝ :=
  ‖deturckQuadratic S‖ * R^2 + ‖deturckCubic S‖ * R^3

private theorem forcingBound_nonneg (S : YMHSetting n 𝔤 V) (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ forcingBound S R := by unfold forcingBound; positivity

private theorem deturckLip_nonneg (S : YMHSetting n 𝔤 V) (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ deturckLip S R := by unfold deturckLip; positivity

private theorem choose_mild_time (mass : ℝ → ℝ) (hmass : Tendsto mass (𝓝[>] 0) (𝓝 0))
    (M B L : ℝ) : ∃ T ∈ Ioc (0:ℝ) 1, M + mass T * B < M+1 ∧ mass T * L < 1 := by
  have hb : ∀ᶠ t in 𝓝[>] (0:ℝ), M + mass t * B < M+1 := by
    apply (tendsto_const_nhds.add (hmass.mul_const B)).eventually_lt_const
    simp
  have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), mass t * L < 1 := by
    apply (hmass.mul_const L).eventually_lt_const
    simp
  have htime : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 1 := Ioc_mem_nhdsGT (by norm_num)
  exact (htime.and (hb.and hl)).exists

private theorem exists_mild_at (S : YMHSetting n 𝔤 V) {T M R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    (A : torusC1Submodule (OneFormVal 𝔤)) (hA : ‖A‖ ≤ M)
    (hball : M + (∫ s in Ioc 0 T, ‖flatHeatSmoothing (OneFormVal 𝔤) s‖) * forcingBound S R ≤ R)
    (hlip : (∫ s in Ioc 0 T, ‖flatHeatSmoothing (OneFormVal 𝔤) s‖) * deturckLip S R < 1) :
    ∃ u : C(Icc (0:ℝ) T, torusC1Submodule (OneFormVal 𝔤)), ‖u‖ ≤ R ∧
      u = freeHeatPath T A + duhamelTimeCLM hT (flatHeatSmoothing (OneFormVal 𝔤))
        (integrableOn_flatHeatSmoothing _ T) ((deturckForcingMap S).comp u) := by
  have hu := exists_mildPath hT (flatHeatSmoothing (OneFormVal 𝔤))
    (integrableOn_flatHeatSmoothing _ T) (freeHeatPath T A) (deturckForcingMap S)
    hR (forcingBound_nonneg S R hR) (deturckLip_nonneg S R hR)
    (fun _ hv => norm_deturckNonlinearC1_le S hR hv)
    (fun _ _ hv hw => norm_deturckNonlinearC1_sub_le S hR hv hw)
    ((add_le_add ((norm_freeHeatPath_le T A).trans hA) le_rfl).trans hball) hlip
  simpa only [duhamelTimeCLM_apply] using hu

/-- A single positive time works for all data in a C¹ ball. The contraction estimate
also holds on a strictly larger ball for differentiating the solution map. -/
theorem exists_mildDeTurckPath (S : YMHSetting n 𝔤 V) (M : ℝ) (hM : 0 ≤ M) :
    ∃ T : ℝ, ∃ hT : 0 < T, T ≤ 1 ∧
      (∫ s in Ioc 0 T, ‖flatHeatSmoothing (OneFormVal 𝔤) s‖) * deturckLip S (2*(M+1)) < 1 ∧
      ∀ A : torusC1Submodule (OneFormVal 𝔤), ‖A‖ ≤ M →
      ∃ u : C(Icc (0:ℝ) T, torusC1Submodule (OneFormVal 𝔤)), ‖u‖ ≤ M+1 ∧
        u = freeHeatPath T A + duhamelTimeCLM hT.le (flatHeatSmoothing (OneFormVal 𝔤))
          (integrableOn_flatHeatSmoothing _ T) ((deturckForcingMap S).comp u) := by
  let mass (t : ℝ) := ∫ s in Ioc 0 t, ‖flatHeatSmoothing (OneFormVal 𝔤) s‖
  let L := max (deturckLip S (M+1)) (deturckLip S (2*(M+1)))
  obtain ⟨T, ht, hb, hl⟩ := choose_mild_time mass (tendsto_integral_flatHeatSmoothing_norm _)
    M (forcingBound S (M+1)) L
  have hmass : 0 ≤ mass T := integral_nonneg fun _ => norm_nonneg _
  refine ⟨T, ht.1, ht.2, (mul_le_mul_of_nonneg_left (le_max_right _ _) hmass).trans_lt hl, ?_⟩
  exact fun A hA => exists_mild_at S ht.1.le (by linarith) A hA hb.le
    ((mul_le_mul_of_nonneg_left (le_max_left _ _) hmass).trans_lt hl)

end

end YangMillsGlobal

end
