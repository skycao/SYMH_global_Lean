/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundNormalizedForce
public import YangMillsGlobal.YMFlow.FlatHeat.MildSolution
public import YangMillsGlobal.Heat.PositiveTimeParametrix

import YangMillsGlobal.Heat.PositiveTimeKernel
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.AdmissibleTimeScale
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Positive-time regularity of rough background DeTurck evolution -/

public section

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance roughRegularityJetGroup :
    NormedAddCommGroup (torusC1Submodule E) := inferInstance

noncomputable local instance roughRegularityJetSpace :
    NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1

noncomputable local instance roughRegularityValueSpace :
    NormedSpace ℝ C(Torus2, E) := inferInstance

omit [CompleteSpace E] in
private theorem continuousOn_roughRegularityUnweight {T b : ℝ} (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, C(Torus2, E))) :
    ContinuousOn (roughHeatUnweight hT b f) (Ioc 0 T) := by
  have hP : ContinuousOn (fun s : ℝ => s ^ (-b)) (Ioc 0 T) :=
    continuousOn_id.rpow_const fun _ hs => Or.inl hs.1.ne'
  exact hP.smul (f.continuous.Icc_extend' (h := hT)).continuousOn

omit [CompleteSpace E] in
private theorem norm_roughRegularityUnweight_le {T b s : ℝ} (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (hs : 0 ≤ s) :
    ‖roughHeatUnweight hT b f s‖ ≤ s ^ (-b) * ‖f‖ := by
  have hpow := Real.rpow_nonneg hs (-b)
  rw [roughHeatUnweight, norm_smul, Real.norm_of_nonneg hpow]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) hpow

/-- The weighted forcing is integrable in the first-jet graph on each positive heat window. -/
theorem intervalIntegrable_roughFlatJetDuhamel {T b t : ℝ} (hT : 0 ≤ T)
    (hT₁ : T ≤ 1) (hb : b < 1) (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (ht : t ∈ Ioc 0 T) :
    IntervalIntegrable (fun s => flatHeatSmoothing E (t - s) (roughHeatUnweight hT b f s))
      volume 0 t := by
  have hF := continuousOn_roughRegularityUnweight (b := b) hT f
  have hDom : ContinuousOn
      (fun s => flatHeatSmoothing E (t - s) (roughHeatUnweight hT b f s)) (Ioo 0 t) := by
    apply ContinuousOn.clm_apply _
      (hF.mono fun _ (hs : _ ∈ Ioo 0 t) => ⟨hs.1, hs.2.le.trans ht.2⟩)
    exact (continuousOn_flatHeatSmoothing E).comp (continuousOn_const.sub continuousOn_id)
      (show MapsTo (fun s : ℝ => t - s) (Ioo 0 t) (Ioi 0) from fun s hs => sub_pos.mpr hs.2)
  obtain ⟨A, _, hK⟩ := exists_norm_flatHeatSmoothing_le E
  obtain ⟨_, _, hInt⟩ := exists_norm_volterraIntegral_le (a := (1 / 2 : ℝ)) (b := b)
    (by norm_num) hb
  refine (hInt (M := (1 + A) * ‖f‖) ht.1 hDom fun s hs => ?_).1
  have hd : 0 < t - s := sub_pos.mpr hs.2
  have hd₁ : t - s ≤ 1 := (sub_le_self _ hs.1.le).trans (ht.2.trans hT₁)
  have hD : 1 ≤ (t - s) ^ (-(1 : ℝ) / 2) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd₁ (by norm_num)
  have hOp : ‖flatHeatSmoothing E (t - s)‖ ≤ (1 + A) * (t - s) ^ (-(1 : ℝ) / 2) :=
    (hK _ hd).trans (by rw [add_mul, one_mul]; exact add_le_add_left hD _)
  calc
    _ ≤ ‖flatHeatSmoothing E (t - s)‖ * ‖roughHeatUnweight hT b f s‖ :=
      (flatHeatSmoothing E (t - s)).le_opNorm _
    _ ≤ ((1 + A) * (t - s) ^ (-(1 : ℝ) / 2)) * (s ^ (-b) * ‖f‖) :=
      mul_le_mul hOp (norm_roughRegularityUnweight_le hT f hs.1.le) (norm_nonneg _)
        ((norm_nonneg (flatHeatSmoothing E (t - s))).trans hOp)
    _ = _ := by rw [neg_div]; ring

private theorem intervalIntegrable_roughFlatValueDuhamel {T b t : ℝ} (hT : 0 ≤ T)
    (hb : b < 1) (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (ht : t ∈ Ioc 0 T) :
    IntervalIntegrable (fun s => flatHeatOperator (t - s) (roughHeatUnweight hT b f s))
      volume 0 t := by
  have hF := continuousOn_roughRegularityUnweight (b := b) hT f
  have hτ : Continuous (fun s : ℝ => Real.toNNReal (t - s)) :=
    continuous_real_toNNReal.comp (continuous_const.sub continuous_id)
  have hDom : ContinuousOn
      (fun s => flatHeatOperator (t - s) (roughHeatUnweight hT b f s)) (Ioo 0 t) := by
    exact continuous_flatHeatEvolution_apply.comp_continuousOn
      (hτ.continuousOn.prodMk (hF.mono fun _ (hs : _ ∈ Ioo 0 t) =>
        ⟨hs.1, hs.2.le.trans ht.2⟩))
  obtain ⟨_, _, hInt⟩ := exists_norm_volterraIntegral_le (a := 0) (b := b) zero_lt_one hb
  refine (hInt (M := ‖f‖) ht.1 hDom fun s hs => ?_).1
  rw [neg_zero, Real.rpow_zero, mul_one, mul_comm ‖f‖]
  exact ((flatHeatOperator (E := E) (t - s)).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_flatHeatOperator_le_one (E := E) _)).trans
      (norm_roughRegularityUnweight_le hT f hs.1.le))

/-- The value of the actual graph-valued Duhamel integral is the ordinary
flat heat integral with unweighted forcing. -/
theorem roughFlatJetDuhamel_value_eq_integral {T b t : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1)
    (hb : b < 1) (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (ht : t ∈ Ioc 0 T) :
    (roughFlatJetDuhamel hT b f t).1.1 =
      ∫ s in 0..t, flatHeatOperator (t - s) (roughHeatUnweight hT b f s) := by
  let L := torusC1ValueCLM (E := E)
  rw [← torusC1ValueCLM_apply]
  change L (∫ s in 0..t, flatHeatSmoothing E (t - s) (roughHeatUnweight hT b f s)) = _
  rw [← L.intervalIntegral_comp_comm (intervalIntegrable_roughFlatJetDuhamel hT hT₁ hb f ht)]
  exact intervalIntegral.integral_congr_Ioo_of_le ht.1.le fun s hs =>
    (torusC1ValueCLM_apply _).trans (flatHeatSmoothing_value (sub_pos.mpr hs.2) _)

private theorem flatHeatOperator_comp_add_nonneg {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (g : C(Torus2, E)) :
    flatHeatOperator r (flatHeatOperator s g) = flatHeatOperator (r + s) g := by
  simp only [flatHeatOperator]
  rw [← flatHeatEvolution_add, Real.toNNReal_add_toNNReal hr hs]

/-- Restart the actual rough Duhamel value at any strictly positive time,
with no initial-endpoint restriction on the restarting field. -/
theorem roughFlatJetDuhamel_value_restart {T b r t : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1)
    (hb : b < 1) (f : C(Icc (0 : ℝ) T, C(Torus2, E)))
    (hr : 0 < r) (hrt : r ≤ t) (ht : t ≤ T) :
    (roughFlatJetDuhamel hT b f t).1.1 =
      flatHeatOperator (t - r) (roughFlatJetDuhamel hT b f r).1.1 +
        ∫ s in r..t, flatHeatOperator (t - s) (roughHeatUnweight hT b f s) := by
  have ht' : t ∈ Ioc 0 T := ⟨hr.trans_le hrt, ht⟩
  have hr' : r ∈ Ioc 0 T := ⟨hr, hrt.trans ht⟩
  have hI := intervalIntegrable_roughFlatValueDuhamel hT (b := b) hb f ht'
  have hi₀ := hI.mono_set (show [[(0 : ℝ), r]] ⊆ [[0, t]] from by
    rw [uIcc_of_le hr.le, uIcc_of_le ht'.1.le]
    exact Icc_subset_Icc le_rfl hrt)
  have hi₁ := hI.mono_set (show [[r, t]] ⊆ [[(0 : ℝ), t]] from by
    rw [uIcc_of_le hrt, uIcc_of_le ht'.1.le]
    exact Icc_subset_Icc hr.le le_rfl)
  have hIr := intervalIntegrable_roughFlatValueDuhamel hT (b := b) hb f hr'
  rw [roughFlatJetDuhamel_value_eq_integral hT hT₁ hb f ht',
    roughFlatJetDuhamel_value_eq_integral hT hT₁ hb f hr',
    ← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁,
    ← (flatHeatOperator (E := E) (t - r)).intervalIntegral_comp_comm hIr]
  apply congrArg (fun g : C(Torus2, E) =>
    g + ∫ s in r..t, flatHeatOperator (t - s) (roughHeatUnweight hT b f s))
  apply intervalIntegral.integral_congr_Ioo_of_le hr.le
  intro s hs
  change flatHeatOperator (t - s) (roughHeatUnweight hT b f s) =
    flatHeatOperator (t - r) (flatHeatOperator (r - s) (roughHeatUnweight hT b f s))
  rw [flatHeatOperator_comp_add_nonneg (sub_nonneg.mpr hrt) (sub_nonneg.mpr hs.2.le),
    sub_add_sub_cancel]

/-- A rough mild path restarts at every positive left endpoint in the
spatial first-jet graph. The assertion includes the terminal slice. -/
theorem roughMildFirstJet_restart {κ b T : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T) (hT₁ : T ≤ 1)
    (hb : b < 1) {u₀ : TestDual E} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (J : Icc (0 : ℝ) T → torusC1Submodule E)
    (hJ : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
      (J ⟨t, t.property.1.le, t.property.2⟩).1.1 x =
        heatFlow t u₀ x + (roughFlatJetDuhamel hT b f t).1.1 x)
    (r t : Ioc (0 : ℝ) T) (hrt : (r : ℝ) ≤ t) :
    J ⟨t, t.property.1.le, t.property.2⟩ =
      flatHeatC1 ((t : ℝ) - r) (J ⟨r, r.property.1.le, r.property.2⟩) +
        ∫ s in (r : ℝ)..(t : ℝ), flatHeatSmoothing E ((t : ℝ) - s)
          (roughHeatUnweight hT b f s) := by
  obtain ⟨_, _, _, g, _, hg⟩ := exists_contNegHolderOn_flatHeatTrace hκ hT hT₁ hu₀
  have hFree : flatHeatOperator ((t : ℝ) - r) (g r) = g t :=
    flatHeatEvolution_heatFlow_restart hκ r.property.1 hrt (t.property.2.trans hT₁) hu₀
      (g r) (g t) (hg r r.property).1 (hg t t.property).1
  have hV (p : Ioc (0 : ℝ) T) :
      (J ⟨p, p.property.1.le, p.property.2⟩).1.1 =
        g p + (roughFlatJetDuhamel hT b f p).1.1 := by
    apply ContinuousMap.ext
    intro x
    rw [ContinuousMap.add_apply, hJ p x, (hg p p.property).1 x]
  have hInt := (intervalIntegrable_roughFlatJetDuhamel hT hT₁ hb f t.property).mono_set
    (show [[(r : ℝ), (t : ℝ)]] ⊆ [[(0 : ℝ), (t : ℝ)]] from by
      rw [uIcc_of_le hrt, uIcc_of_le t.property.1.le]
      exact Icc_subset_Icc r.property.1.le le_rfl)
  apply torusC1ValueCLM_injective (E := E)
  rw [map_add, ← (torusC1ValueCLM (E := E)).intervalIntegral_comp_comm hInt]
  simp only [torusC1ValueCLM_apply, flatHeatC1_value, hV]
  have hi : (∫ s in (r : ℝ)..(t : ℝ),
        (flatHeatSmoothing E ((t : ℝ) - s) (roughHeatUnweight hT b f s)).1.1) =
      ∫ s in (r : ℝ)..(t : ℝ), flatHeatOperator ((t : ℝ) - s)
        (roughHeatUnweight hT b f s) :=
    intervalIntegral.integral_congr_Ioo_of_le hrt fun s hs =>
      flatHeatSmoothing_value (sub_pos.mpr hs.2) _
  rw [hi, map_add, hFree,
    roughFlatJetDuhamel_value_restart hT hT₁ hb f r.property.1 hrt t.property.2]
  abel

omit [CompleteSpace E] in
/-- The two weighted continuous fields recover a continuous path in the
actual spatial first-jet graph at every strictly positive time. -/
theorem continuous_roughMildFirstJet {γ T : ℝ}
    (U : C(Icc (0 : ℝ) T, TorusJetFields E)) (J : Icc (0 : ℝ) T → torusC1Submodule E)
    (hU : ∀ t : Icc (0 : ℝ) T, U t = roughJetWeight γ t (J t)) :
    Continuous (fun t : Ioc (0 : ℝ) T => J ⟨t, t.property.1.le, t.property.2⟩) := by
  let I := Ioc (0 : ℝ) T
  let ρ (t : I) : Icc (0 : ℝ) T := ⟨t, t.property.1.le, t.property.2⟩
  have hρ : Continuous ρ := continuous_subtype_val.subtype_mk _
  have h := U.continuous.comp hρ
  have hW (a : ℝ) : Continuous (fun t : I => (t : ℝ) ^ (-a)) :=
    continuous_subtype_val.rpow_const fun t => Or.inl t.property.1.ne'
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  apply (((hW γ).smul h.fst).prodMk ((hW (γ + 1 / 2)).smul h.snd)).congr
  intro t
  change ((t : ℝ) ^ (-γ) • (U (ρ t)).1,
    (t : ℝ) ^ (-(γ + 1 / 2)) • (U (ρ t)).2) = _
  rw [hU (ρ t)]
  change ((t : ℝ) ^ (-γ) • (t : ℝ) ^ γ • (J (ρ t)).1.1,
    (t : ℝ) ^ (-(γ + 1 / 2)) • (t : ℝ) ^ (γ + 1 / 2) • (J (ρ t)).1.2) = _
  simp only [smul_smul, ← Real.rpow_add t.property.1, neg_add_cancel, Real.rpow_zero, one_smul]
  rfl

private theorem hasDerivWithinAt_of_integral_increment {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {I : Set ℝ} {t : ℝ} {u : ℝ → X} {G : ℝ → ℝ → X}
    (hG : Continuous (Function.uncurry G))
    (hinc : ∀ s ∈ I, u s - u t = ∫ r in t..s, G s r) :
    HasDerivWithinAt u (G t t) I t := by
  let A (s r : ℝ) := G s ((s - t) * r + t)
  have hA : Continuous (Function.uncurry A) :=
    hG.comp (continuous_fst.prodMk
      (((continuous_fst.sub continuous_const).mul continuous_snd).add continuous_const))
  have hP : Continuous (fun s => ∫ r in (0 : ℝ)..1, A s r) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hA 0 1
  have hPt : (∫ r in (0 : ℝ)..1, A t r) = G t t := by
    simp only [A, sub_self, zero_mul, zero_add, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hlim := hP.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := I \ {t}) (a := t))
  rw [hPt] at hlim
  apply hlim.congr'
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  have hne : s ≠ t := fun he => hs.2 (he ▸ mem_singleton t)
  have hchange := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1)
    (G s) (sub_ne_zero.mpr hne) t
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at hchange
  rw [slope_def_module, hinc s hs.1]
  exact hchange

/-- A restarted flat mild equation has the expected time derivative once
the spatial Laplacian of the solution is continuous. Only continuity is
required of the forcing, and the derivative is sided at the slab faces. -/
theorem hasDerivWithinAt_of_flatMild_restart {a b : ℝ} (hab : a ≤ b)
    {u Δ F : ℝ → C(Torus2, E)}
    (hU₂ : ∀ t ∈ Icc a b, ContDiff ℝ 2 (u t ∘ torusProj))
    (hLap : ∀ t (ht : t ∈ Icc a b), Δ t = flatLaplacianMap (u t) (hU₂ t ht))
    (hΔ : ContinuousOn Δ (Icc a b)) (hF : ContinuousOn F (Icc a b))
    (hR : ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, r ≤ s →
      u s = flatHeatOperator (s - r) (u r) + ∫ v in r..s, flatHeatOperator (s - v) (F v))
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt u (Δ t + F t) (Icc a b) t := by
  let Δc : C(Icc a b, C(Torus2, E)) := ⟨fun q => Δ q, hΔ.domRestrict⟩
  let Fc : C(Icc a b, C(Torus2, E)) := ⟨fun q => F q, hF.domRestrict⟩
  let D := IccExtend hab Δc
  let H := IccExtend hab Fc
  have hD : Continuous D := Δc.continuous.Icc_extend'
  have hH : Continuous H := Fc.continuous.Icc_extend'
  have hDq (q : ℝ) (hq : q ∈ Icc a b) : D q = Δ q := IccExtend_of_mem hab Δc hq
  have hHq (q : ℝ) (hq : q ∈ Icc a b) : H q = F q := IccExtend_of_mem hab Fc hq
  have hinc (r s : ℝ) (hr : r ∈ Icc a b) (hs : s ∈ Icc a b) (hrs : r ≤ s) :
      u s - u r = ∫ v in r..s, flatHeatOperator (s - v) (D r + H v) := by
    have hR' : u s = flatHeatOperator (s - r) (u r) +
        ∫ v in r..s, flatHeatOperator (s - v) (H v) := by
      rw [hR r hr s hs hrs]
      apply congrArg (fun g : C(Torus2, E) => flatHeatOperator (s - r) (u r) + g)
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hrs] at hv
      change flatHeatOperator (s - v) (F v) = flatHeatOperator (s - v) (H v)
      rw [hHq v ⟨hr.1.trans hv.1, hv.2.trans hs.2⟩]
    have hA := flatHeatOperator_eq_add_integral_laplacian (u r) (hU₂ r hr) (sub_nonneg.mpr hrs)
    rw [← hLap r hr, ← hDq r hr] at hA
    have hSub : (∫ v in r..s, flatHeatOperator (s - v) (D r)) =
        ∫ v in 0..(s - r), flatHeatOperator v (D r) := by
      simpa only [sub_self] using
        (intervalIntegral.integral_comp_sub_left (a := r) (b := s)
          (f := fun v => flatHeatOperator v (D r)) s)
    have hLag : Continuous (fun v : ℝ => Real.toNNReal (s - v)) :=
      continuous_real_toNNReal.comp (continuous_const.sub continuous_id)
    have hC₀ : Continuous (fun v : ℝ => flatHeatOperator (s - v) (D r)) :=
      continuous_flatHeatEvolution_apply.comp (hLag.prodMk continuous_const)
    have hC₁ : Continuous (fun v : ℝ => flatHeatOperator (s - v) (H v)) :=
      continuous_flatHeatEvolution_apply.comp (hLag.prodMk hH)
    simp only [map_add]
    rw [intervalIntegral.integral_add (hC₀.intervalIntegrable _ _) (hC₁.intervalIntegrable _ _),
      hSub, hR', hA]
    abel
  let G (s r : ℝ) := flatHeatOperator (max t s - r) (D (min t s) + H r)
  have hG : Continuous (Function.uncurry G) := by
    have hLag : Continuous (fun p : ℝ × ℝ => Real.toNNReal (max t p.1 - p.2)) :=
      continuous_real_toNNReal.comp ((continuous_const.max continuous_fst).sub continuous_snd)
    have hF : Continuous (fun p : ℝ × ℝ => D (min t p.1) + H p.2) :=
      (hD.comp (continuous_const.min continuous_fst)).add (hH.comp continuous_snd)
    exact continuous_flatHeatEvolution_apply.comp (hLag.prodMk hF)
  have hAt : G t t = Δ t + F t := by
    simp only [G, max_self, min_self, sub_self, flatHeatOperator_zero, ContinuousLinearMap.id_apply,
      hDq t ht, hHq t ht]
  rw [← hAt]
  apply hasDerivWithinAt_of_integral_increment hG
  intro s hs
  rcases le_total t s with hts | hst
  · simpa only [G, max_eq_right hts, min_eq_left hts] using hinc t s ht hs hts
  · have hRev := congrArg (fun g : C(Torus2, E) => -g) (hinc s t hs ht hst)
    simp only [neg_sub, ← intervalIntegral.integral_symm] at hRev
    simpa only [G, max_eq_left hst, min_eq_right hst] using hRev

section DifferentiatedDrift

noncomputable local instance roughRegularityEndGroup :
    NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance roughRegularityEndSpace :
    NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

/-- A continuous field of operators acting pointwise on a continuous field. -/
@[expose] noncomputable def torusFieldApply
    (A : C(Torus2, E →L[ℝ] E)) (u : C(Torus2, E)) : C(Torus2, E) :=
  ⟨fun x => A x (u x), A.continuous.clm_apply u.continuous⟩

omit [CompleteSpace E] in
private theorem continuous_torusFieldApply (A : C(Torus2, E →L[ℝ] E)) :
    Continuous (torusFieldApply A) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (A.continuous.comp continuous_snd).clm_apply continuous_eval

/-- A coordinate of the derivative in the periodic spatial first-jet graph. -/
@[expose] noncomputable def torusFirstJetPartialCLM (j : Fin 2) :
    torusC1Submodule E →L[ℝ] C(Torus2, E) := by
  let e : Fin 2 → ℝ := Pi.single j 1
  exact ((ContinuousLinearMap.apply ℝ E e).compLeftContinuous ℝ Torus2).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (torusC1Submodule E).subtypeL)

omit [CompleteSpace E] in
theorem torusFirstJetPartialCLM_apply (u : torusC1Submodule E) (j : Fin 2) (x : Torus2) :
    torusFirstJetPartialCLM j u x = torusPartial j u.1.1 x :=
  (torusPartial_eq_torusC1Submodule_snd u j x).symm

omit [CompleteSpace E] in
private theorem contDiff_torusFirstJetPartial_lift (u : torusC1Submodule E)
    (hu : ContDiff ℝ 2 (u.1.1 ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ 1 (torusFirstJetPartialCLM j u ∘ torusProj) := by
  let e : Fin 2 → ℝ := Pi.single j 1
  let L := ContinuousLinearMap.apply ℝ E e
  have h : ContDiff ℝ 1 (fderiv ℝ (u.1.1 ∘ torusProj)) :=
    hu.fderiv_right (m := 1) (by norm_num)
  have hEq : torusFirstJetPartialCLM j u ∘ torusProj =
      L ∘ fderiv ℝ (u.1.1 ∘ torusProj) := by
    funext y
    change torusFirstJetPartialCLM j u (torusProj y) = _
    rw [torusFirstJetPartialCLM_apply, torusPartial_torusProj (u.2 y).differentiableAt]
    rfl
  rw [hEq]
  exact L.contDiff.comp h

omit [CompleteSpace E] in
private theorem torusPartial_torusFieldApply (A : C(Torus2, E →L[ℝ] E))
    (u : C(Torus2, E)) (hA : ContDiff ℝ 1 (A ∘ torusProj))
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (i : Fin 2) (x : Torus2) :
    torusPartial i (torusFieldApply A u) x =
      torusPartial i A x (u x) + A x (torusPartial i u x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hdA := hA.differentiable (by norm_num) y
  have hdu := hu.differentiable (by norm_num) y
  have h := hdA.hasFDerivAt.clm_apply hdu.hasFDerivAt
  change HasFDerivAt (torusFieldApply A u ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, h.fderiv,
    torusPartial_torusProj hdA, torusPartial_torusProj hdu]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Function.comp_apply]
  exact add_comm _ _

private theorem flatHeatEvolutionPartial_torusFieldApply_partial_of_contDiff
    {r : ℝ≥0} (hr : (0 : ℝ) < r) (A : C(Torus2, E →L[ℝ] E))
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (u : torusC1Submodule E)
    (hu : ContDiff ℝ 2 (u.1.1 ∘ torusProj)) (i j : Fin 2) :
    flatHeatEvolutionPartial i r (torusFieldApply A (torusFirstJetPartialCLM j u)) =
      flatHeatEvolutionPartial j r (torusFieldApply A (torusFirstJetPartialCLM i u)) +
      flatHeatEvolution r
        (torusFieldApply ⟨torusPartial i A, continuous_torusPartial hA i⟩
            (torusFirstJetPartialCLM j u) -
          torusFieldApply ⟨torusPartial j A, continuous_torusPartial hA j⟩
            (torusFirstJetPartialCLM i u)) := by
  have hAP (k : Fin 2) :
      ContDiff ℝ 1 (torusFieldApply A (torusFirstJetPartialCLM k u) ∘ torusProj) :=
    hA.clm_apply (contDiff_torusFirstJetPartial_lift u hu k)
  rw [← flatHeatEvolution_torusPartial_eq i hr _ (hAP j),
    ← flatHeatEvolution_torusPartial_eq j hr _ (hAP i), ← map_add]
  apply congrArg (flatHeatEvolution r)
  apply ContinuousMap.ext
  intro x
  simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, ContinuousMap.sub_apply]
  rw [torusPartial_torusFieldApply A _ hA (contDiff_torusFirstJetPartial_lift u hu j),
    torusPartial_torusFieldApply A _ hA (contDiff_torusFirstJetPartial_lift u hu i)]
  simp only [torusFieldApply, ContinuousMap.coe_mk]
  have hP (k : Fin 2) : (torusFirstJetPartialCLM k u : Torus2 → E) = torusPartial k u.1.1 :=
    funext (torusFirstJetPartialCLM_apply u k)
  rw [hP i, hP j, torusPartial_commute_lift hu i j x]
  abel

/-- Move a spatial derivative of the drift through flat heat convolution
while keeping the drift coefficient at first spatial order. The mixed
derivative is transferred without requiring a second derivative of the
input jet. -/
theorem flatHeatEvolutionPartial_torusFieldApply_partial
    {r : ℝ≥0} (hr : (0 : ℝ) < r) (A : C(Torus2, E →L[ℝ] E))
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (u : torusC1Submodule E) (i j : Fin 2) :
    flatHeatEvolutionPartial i r (torusFieldApply A (torusFirstJetPartialCLM j u)) =
      flatHeatEvolutionPartial j r (torusFieldApply A (torusFirstJetPartialCLM i u)) +
      flatHeatEvolution r
        (torusFieldApply ⟨torusPartial i A, continuous_torusPartial hA i⟩
            (torusFirstJetPartialCLM j u) -
          torusFieldApply ⟨torusPartial j A, continuous_torusPartial hA j⟩
            (torusFirstJetPartialCLM i u)) := by
  let Ai : C(Torus2, E →L[ℝ] E) := ⟨torusPartial i A, continuous_torusPartial hA i⟩
  let Aj : C(Torus2, E →L[ℝ] E) := ⟨torusPartial j A, continuous_torusPartial hA j⟩
  let F (v : torusC1Submodule E) :=
    flatHeatEvolutionPartial i r (torusFieldApply A (torusFirstJetPartialCLM j v))
  let G (v : torusC1Submodule E) :=
    flatHeatEvolutionPartial j r (torusFieldApply A (torusFirstJetPartialCLM i v)) +
      flatHeatEvolution r (torusFieldApply Ai (torusFirstJetPartialCLM j v) -
        torusFieldApply Aj (torusFirstJetPartialCLM i v))
  have hc (K : C(Torus2, E →L[ℝ] E)) (k : Fin 2) :
      Continuous (fun v : torusC1Submodule E => torusFieldApply K (torusFirstJetPartialCLM k v)) :=
    (continuous_torusFieldApply K).comp (torusFirstJetPartialCLM k).continuous
  have hF : Continuous F := (flatHeatEvolutionPartial i r).continuous.comp (hc A j)
  have hG : Continuous G := ((flatHeatEvolutionPartial j r).continuous.comp (hc A i)).add
    ((flatHeatEvolution r).continuous.comp ((hc Ai j).sub (hc Aj i)))
  have hLim : Tendsto (fun s : ℝ => flatHeatC1 s u) (𝓝[>] 0) (𝓝 u) := by
    have h := (continuousOn_flatHeatC1 u).continuousWithinAt (show (0 : ℝ) ∈ Ici 0 from le_rfl)
    rw [ContinuousWithinAt, flatHeatC1_zero] at h
    exact h.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hEq : (fun s : ℝ => F (flatHeatC1 s u)) =ᶠ[𝓝[>] 0] fun s => G (flatHeatC1 s u) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hu : ContDiff ℝ 2 ((flatHeatC1 s u).1.1 ∘ torusProj) := by
      rw [flatHeatC1_value]
      exact (contDiff_flatHeatOperator_apply (show 0 < s from hs) u.1.1).of_le (by simp)
    exact flatHeatEvolutionPartial_torusFieldApply_partial_of_contDiff hr A hA _ hu i j
  exact tendsto_nhds_unique_of_eventuallyEq
    (hF.continuousAt.tendsto.comp hLim) (hG.continuousAt.tendsto.comp hLim) hEq

private theorem torusFirstJetPartialCLM_flatHeatSmoothing {r : ℝ}
    (hr : 0 < r) (g : C(Torus2, E)) (i : Fin 2) :
    torusFirstJetPartialCLM i (flatHeatSmoothing E r g) = flatHeatEvolutionPartial i r g := by
  apply ContinuousMap.ext
  intro x
  rw [torusFirstJetPartialCLM_apply, flatHeatSmoothing_value hr]
  have hpos : (0 : ℝ) < Real.toNNReal r := by
    simpa only [Real.coe_toNNReal _ hr.le] using hr
  simpa only [flatHeatOperator, Real.coe_toNNReal _ hr.le] using
    (flatHeatEvolutionPartial_eq_torusPartial i hpos g x).symm

private theorem torusFirstJetPartialCLM_flatHeatC1 (r : ℝ) (u : torusC1Submodule E)
    (i : Fin 2) : torusFirstJetPartialCLM i (flatHeatC1 r u) =
      flatHeatOperator r (torusFirstJetPartialCLM i u) := by
  apply ContinuousMap.ext
  intro x
  rw [torusFirstJetPartialCLM_apply, flatHeatC1_value,
    torusPartial_flatHeatOperator u.1.1 (contDiff_torusC1Value u) r i x]
  apply congrArg (fun v : C(Torus2, E) => flatHeatOperator r v x)
  apply ContinuousMap.ext
  intro y
  exact (torusFirstJetPartialCLM_apply u i y).symm

/-- The spatial derivative of a restarted rough mild path obeys a
divergence-form mild equation when its first-order forcing is expressed
using (C^1) drift and zeroth-order fields. The remaining source uses
only the already available first jets. -/
theorem roughMildFirstJetPartial_restart_divergence {κ b T : ℝ}
    (hκ : 0 < κ) (hT : 0 ≤ T) (hT₁ : T ≤ 1)
    (hb : b < 1) {u₀ : TestDual E} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (J : Icc (0 : ℝ) T → torusC1Submodule E)
    (hJ : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
      (J ⟨t, t.property.1.le, t.property.2⟩).1.1 x =
        heatFlow t u₀ x + (roughFlatJetDuhamel hT b f t).1.1 x)
    (A : Fin 2 → ℝ → torusC1Submodule (E →L[ℝ] E))
    (V : ℝ → torusC1Submodule E)
    (hF : ∀ s ∈ Ioc 0 T, roughHeatUnweight hT b f s =
      (∑ j, torusFieldApply (A j s).1.1
        (torusFirstJetPartialCLM j (J (projIcc 0 T hT s)))) + (V s).1.1)
    (r t : Ioc (0 : ℝ) T) (hrt : (r : ℝ) ≤ t) (i : Fin 2) :
    torusFirstJetPartialCLM i (J ⟨t, t.property.1.le, t.property.2⟩) =
      flatHeatOperator ((t : ℝ) - r)
        (torusFirstJetPartialCLM i (J ⟨r, r.property.1.le, r.property.2⟩)) +
        ∫ s in (r : ℝ)..(t : ℝ),
          (∑ j, flatHeatEvolutionPartial j ((t : ℝ) - s) (torusFieldApply (A j s).1.1
            (torusFirstJetPartialCLM i (J (projIcc 0 T hT s))))) +
          flatHeatOperator ((t : ℝ) - s)
            ((∑ j, (torusFieldApply (torusFirstJetPartialCLM i (A j s))
                (torusFirstJetPartialCLM j (J (projIcc 0 T hT s))) -
              torusFieldApply (torusFirstJetPartialCLM j (A j s))
                (torusFirstJetPartialCLM i (J (projIcc 0 T hT s))))) +
              torusFirstJetPartialCLM i (V s)) := by
  have hInt := (intervalIntegrable_roughFlatJetDuhamel hT hT₁ hb f t.property).mono_set
    (show [[(r : ℝ), (t : ℝ)]] ⊆ [[(0 : ℝ), (t : ℝ)]] from by
      rw [uIcc_of_le hrt, uIcc_of_le t.property.1.le]
      exact Icc_subset_Icc r.property.1.le le_rfl)
  have hRest := roughMildFirstJet_restart hκ hT hT₁ hb hu₀ f J hJ r t hrt
  conv_lhs => rw [hRest, map_add, torusFirstJetPartialCLM_flatHeatC1,
    ← (torusFirstJetPartialCLM (E := E) i).intervalIntegral_comp_comm hInt]
  apply congrArg (fun v : C(Torus2, E) => flatHeatOperator ((t : ℝ) - r)
    (torusFirstJetPartialCLM i (J ⟨r, r.property.1.le, r.property.2⟩)) + v)
  apply intervalIntegral.integral_congr_Ioo_of_le hrt
  intro s hs
  have hs' : s ∈ Ioc 0 T := ⟨r.property.1.trans hs.1, hs.2.le.trans t.property.2⟩
  let d := (t : ℝ) - s
  have hd : 0 < d := sub_pos.mpr hs.2
  let p := J (projIcc 0 T hT s)
  have hpos : (0 : ℝ) < Real.toNNReal d := by
    simpa only [Real.coe_toNNReal _ hd.le] using hd
  have hCoef (j : Fin 2) := contDiff_torusC1Value (A j s)
  have hTransfer (j : Fin 2) :
      flatHeatEvolutionPartial i d (torusFieldApply (A j s).1.1 (torusFirstJetPartialCLM j p)) =
        flatHeatEvolutionPartial j d (torusFieldApply (A j s).1.1 (torusFirstJetPartialCLM i p)) +
          flatHeatOperator d (torusFieldApply (torusFirstJetPartialCLM i (A j s))
              (torusFirstJetPartialCLM j p) -
            torusFieldApply (torusFirstJetPartialCLM j (A j s)) (torusFirstJetPartialCLM i p)) := by
    have hPart (k : Fin 2) : (⟨torusPartial k (A j s).1.1,
        continuous_torusPartial (hCoef j) k⟩ : C(Torus2, E →L[ℝ] E)) =
        torusFirstJetPartialCLM k (A j s) := by
      apply ContinuousMap.ext
      intro x
      exact (torusFirstJetPartialCLM_apply (A j s) k x).symm
    simpa only [Real.coe_toNNReal _ hd.le, hPart, flatHeatOperator] using
      flatHeatEvolutionPartial_torusFieldApply_partial hpos (A j s).1.1 (hCoef j) p i j
  have hV : flatHeatEvolutionPartial i d (V s).1.1 =
      flatHeatOperator d (torusFirstJetPartialCLM i (V s)) := by
    have hv := contDiff_torusC1Value (V s)
    have hPart : (⟨torusPartial i (V s).1.1, continuous_torusPartial hv i⟩ : C(Torus2, E)) =
        torusFirstJetPartialCLM i (V s) := by
      apply ContinuousMap.ext
      intro x
      exact (torusFirstJetPartialCLM_apply (V s) i x).symm
    simpa only [Real.coe_toNNReal _ hd.le, hPart, flatHeatOperator] using
      (flatHeatEvolution_torusPartial_eq i hpos (V s).1.1 hv).symm
  change torusFirstJetPartialCLM i (flatHeatSmoothing E d (roughHeatUnweight hT b f s)) =
    (∑ j, flatHeatEvolutionPartial j d
      (torusFieldApply (A j s).1.1 (torusFirstJetPartialCLM i p))) +
      flatHeatOperator d
        ((∑ j, (torusFieldApply (torusFirstJetPartialCLM i (A j s))
              (torusFirstJetPartialCLM j p) -
            torusFieldApply (torusFirstJetPartialCLM j (A j s))
              (torusFirstJetPartialCLM i p))) + torusFirstJetPartialCLM i (V s))
  have hForce : roughHeatUnweight hT b f s =
      (∑ j, torusFieldApply (A j s).1.1 (torusFirstJetPartialCLM j p)) + (V s).1.1 :=
    hF s hs'
  rw [torusFirstJetPartialCLM_flatHeatSmoothing hd, hForce, map_add, map_sum, hV]
  simp only [hTransfer, Finset.sum_add_distrib, map_add, map_sum]
  abel

end DifferentiatedDrift

section ContinuousDatum

noncomputable local instance roughRegularityDirectionGroup :
    NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance roughRegularityDirectionSpace :
    NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

noncomputable local instance roughRegularityDerivativeFieldGroup :
    NormedAddCommGroup C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) := inferInstance

noncomputable local instance roughRegularityDerivativeFieldSpace :
    NormedSpace ℝ C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) := inferInstance

private theorem scaled_norm_flatHeatSmoothing {r A : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1)
    (hK : ‖flatHeatSmoothing E r‖ ≤ 1 + A * r ^ (-(1 : ℝ) / 2)) :
    r ^ (1 / 2 : ℝ) * ‖flatHeatSmoothing E r‖ ≤ 1 + A := by
  have h := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr₁
    (show -(1 : ℝ) / 2 ≤ 0 by norm_num)
  have h' : ‖flatHeatSmoothing E r‖ ≤ (1 + A) * r ^ (-(1 : ℝ) / 2) := by
    rw [add_mul, one_mul]
    exact hK.trans (add_le_add_left h _)
  refine (mul_le_mul_of_nonneg_left h' (Real.rpow_nonneg hr.le _)).trans_eq ?_
  calc
    _ = (1 + A) * (r ^ (1 / 2 : ℝ) * r ^ (-(1 : ℝ) / 2)) := by ring
    _ = _ := by rw [neg_div, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, mul_one]

/-- Flat heat evolution of any continuous datum has a continuous weighted
first-jet path with (t^{1/2}) on its derivative. The initial derivative
coordinate is zero by strong approximation in the continuous value norm. -/
theorem exists_weighted_flatHeatFirstJet_of_continuous {T : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1)
    (g : C(Torus2, E)) :
    ∃ U : C(Icc (0 : ℝ) T, TorusJetFields E), U ⟨0, le_rfl, hT⟩ = (g, 0) ∧
      ∀ (t : Icc (0 : ℝ) T), 0 < (t : ℝ) →
        U t = roughJetWeight 0 t (flatHeatSmoothing E t g) := by
  obtain ⟨A, hA, hK⟩ := exists_norm_flatHeatSmoothing_le E
  let I := Icc (0 : ℝ) T
  let z : I := ⟨0, le_rfl, hT⟩
  let D (t : I) := (t : ℝ) ^ (1 / 2 : ℝ) • (flatHeatSmoothing E t g).1.2
  have hPow : Continuous (fun t : I => (t : ℝ) ^ (1 / 2 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num)).comp continuous_subtype_val
  have hD0 : D z = 0 := by
    change (0 : ℝ) ^ (1 / 2 : ℝ) • (flatHeatSmoothing E 0 g).1.2 = 0
    rw [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), zero_smul]
  have hHeat : Continuous (fun r : ℝ => flatHeatOperator r g) :=
    continuous_flatHeatEvolution_apply.comp (continuous_real_toNNReal.prodMk continuous_const)
  have hD : Continuous D := by
    apply continuous_iff_continuousAt.mpr
    intro t
    by_cases ht : 0 < (t : ℝ)
    · let P : torusC1Submodule E →L[ℝ] C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) :=
        (ContinuousLinearMap.snd ℝ _ _).comp (torusC1Submodule E).subtypeL
      let J := {s : I | (0 : ℝ) < s}
      have hKc : ContinuousOn (fun s : I => flatHeatSmoothing E s g) J :=
        ((continuousOn_flatHeatSmoothing E).comp continuous_subtype_val.continuousOn
          (fun s hs => hs)).clm_apply continuousOn_const
      have hCD : ContinuousOn D J :=
        hPow.continuousOn.smul (P.continuous.comp_continuousOn hKc)
      exact hCD.continuousAt ((isOpen_Ioi.preimage continuous_subtype_val).mem_nhds ht)
    · have ht₀ : t = z := Subtype.ext (le_antisymm (le_of_not_gt ht) t.property.1)
      subst t
      change Tendsto D (𝓝 z) (𝓝 (D z))
      rw [hD0, Metric.tendsto_nhds]
      intro ε hε
      have hA₁ : 0 < 1 + A := by linarith only [hA]
      have hApprox : ∀ᶠ s : ℝ in 𝓝[>] 0,
          dist (flatHeatOperator s g) g < ε / 2 / (1 + A) := by
        have hLim := hHeat.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
        rw [flatHeatOperator_zero, ContinuousLinearMap.id_apply] at hLim
        exact Metric.tendsto_nhds.mp hLim _ (div_pos (half_pos hε) hA₁)
      obtain ⟨s, hs, hSmall⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioi (0 : ℝ)
        from self_mem_nhdsWithin).and hApprox).exists
      let v := flatHeatSmoothing E s g
      have hv : (1 + A) * ‖g - v.1.1‖ < ε / 2 := by
        rw [flatHeatSmoothing_value (show 0 < s from hs), norm_sub_rev, ← dist_eq_norm]
        exact (mul_comm _ _).trans_lt ((lt_div_iff₀ hA₁).mp hSmall)
      have hWlim : Tendsto (fun t : I => (t : ℝ) ^ (1 / 2 : ℝ) * ‖v‖) (𝓝 z) (𝓝 0) := by
        have h := (hPow.mul_const ‖v‖).tendsto z
        simpa only [z, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), zero_mul] using h
      filter_upwards [hWlim.eventually_lt_const (half_pos hε)] with t hWsmall
      rw [dist_zero_right]
      rcases t.property.1.eq_or_lt with ht₀ | ht
      · rw [show t = z from Subtype.ext ht₀.symm, hD0, norm_zero]
        exact hε
      · let K := flatHeatSmoothing E t
        have hKf : K v.1.1 = flatHeatC1 t v := by
          apply torusC1ValueCLM_injective (E := E)
          simp only [K, torusC1ValueCLM_apply, flatHeatSmoothing_value ht, flatHeatC1_value]
        have hDom : ‖K g‖ ≤ ‖K‖ * ‖g - v.1.1‖ + ‖v‖ := by
          calc
            _ = ‖K (g - v.1.1) + K v.1.1‖ := by rw [map_sub, sub_add_cancel]
            _ ≤ _ := (norm_add_le _ _).trans (add_le_add (K.le_opNorm _)
              (hKf ▸ norm_flatHeatC1_le t v))
        have hW : 0 ≤ (t : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht.le _
        have hS := scaled_norm_flatHeatSmoothing ht (t.property.2.trans hT₁) (hK t ht)
        have hDle : ‖D t‖ ≤ (1 + A) * ‖g - v.1.1‖ + (t : ℝ) ^ (1 / 2 : ℝ) * ‖v‖ := by
          calc
            _ ≤ (t : ℝ) ^ (1 / 2 : ℝ) * ‖(K g).1.2‖ := by
              refine (norm_smul_le _ _).trans_eq ?_
              rw [Real.norm_of_nonneg hW]
            _ ≤ (t : ℝ) ^ (1 / 2 : ℝ) * (‖K‖ * ‖g - v.1.1‖ + ‖v‖) :=
              mul_le_mul_of_nonneg_left ((le_max_right ..).trans hDom) hW
            _ ≤ _ := by
              rw [mul_add, ← mul_assoc]
              exact add_le_add_left
                (mul_le_mul_of_nonneg_right hS (norm_nonneg (g - v.1.1))) _
        exact hDle.trans_lt ((add_lt_add hv hWsmall).trans_eq (add_halves ε))
  let U : C(I, TorusJetFields E) :=
    ⟨fun t => (flatHeatOperator t g, D t), (hHeat.comp continuous_subtype_val).prodMk hD⟩
  refine ⟨U, ?_, ?_⟩
  · change (flatHeatOperator 0 g, D z) = (g, 0)
    rw [flatHeatOperator_zero, ContinuousLinearMap.id_apply, hD0]
  · intro t ht
    apply Prod.ext
    · change flatHeatOperator t g = (t : ℝ) ^ (0 : ℝ) • (flatHeatSmoothing E t g).1.1
      rw [Real.rpow_zero, one_smul, flatHeatSmoothing_value ht]
    · change D t = (t : ℝ) ^ ((0 : ℝ) + 1 / 2) • (flatHeatSmoothing E t g).1.2
      rw [zero_add]

end ContinuousDatum

end YangMillsGlobal

end

public section

open MeasureTheory Set
open scoped Interval

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance roughPositiveRestartC1Space :
    NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1

/-- The genuine spatial first jet of a weighted rough mild path, restricted
to a positive-time window, obeys the unweighted shifted mild equation. -/
theorem exists_roughMildFirstJet_positive_restart_shift {κ b T m ℓ γ : ℝ}
    (hκ : 0 < κ) (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hb : b < 1)
    {u₀ : TestDual E} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (f : C(Icc (0 : ℝ) T, C(Torus2, E)))
    (U : C(Icc (0 : ℝ) T, TorusJetFields E))
    (J : Icc (0 : ℝ) T → torusC1Submodule E)
    (hU : ∀ t : Icc (0 : ℝ) T, U t = roughJetWeight γ t (J t))
    (hJ : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
      (J ⟨t, t.property.1.le, t.property.2⟩).1.1 x =
        heatFlow t u₀ x + (roughFlatJetDuhamel hT b f t).1.1 x)
    (hm : 0 < m) (hℓ : 0 ≤ ℓ) (hmℓ : m + ℓ ≤ T) :
    ∃ v : C(Icc (0 : ℝ) ℓ, torusC1Submodule E),
    ∃ g : C(Icc (0 : ℝ) ℓ, C(Torus2, E)),
      (∀ t : Icc (0 : ℝ) ℓ, v t =
        J ⟨m + (t : ℝ), add_nonneg hm.le t.2.1, (add_le_add le_rfl t.2.2).trans hmℓ⟩) ∧
      (∀ t : Icc (0 : ℝ) ℓ, g t = roughHeatUnweight hT b f (m + (t : ℝ))) ∧
      ∀ t : Icc (0 : ℝ) ℓ, v t =
        flatHeatC1 (t : ℝ) (J ⟨m, hm.le, (le_add_of_nonneg_right hℓ).trans hmℓ⟩) +
          roughFlatJetDuhamel hℓ 0 g (t : ℝ) := by
  let m₀ : Ioc (0 : ℝ) T := ⟨m, hm, (le_add_of_nonneg_right hℓ).trans hmℓ⟩
  let shift (t : Icc (0 : ℝ) ℓ) : Ioc (0 : ℝ) T :=
    ⟨m + (t : ℝ), add_pos_of_pos_of_nonneg hm t.2.1, (add_le_add le_rfl t.2.2).trans hmℓ⟩
  have hShift : Continuous shift := (continuous_const.add continuous_subtype_val).subtype_mk _
  let positiveJet (t : Ioc (0 : ℝ) T) := J ⟨t, t.2.1.le, t.2.2⟩
  let v : C(Icc (0 : ℝ) ℓ, torusC1Submodule E) :=
    ⟨positiveJet ∘ shift, (continuous_roughMildFirstJet U J hU).comp hShift⟩
  let fTime (t : Icc (0 : ℝ) ℓ) : Icc (0 : ℝ) T :=
    ⟨m + (t : ℝ), add_nonneg hm.le t.2.1, (add_le_add le_rfl t.2.2).trans hmℓ⟩
  have hTime : Continuous (fun t : Icc (0 : ℝ) ℓ => m + (t : ℝ)) :=
    continuous_const.add continuous_subtype_val
  have hFTime : Continuous fTime := hTime.subtype_mk _
  have hPow : Continuous (fun t : Icc (0 : ℝ) ℓ => (m + (t : ℝ)) ^ (-b)) :=
    hTime.rpow_const (fun t => Or.inl (add_pos_of_pos_of_nonneg hm t.2.1).ne')
  let g : C(Icc (0 : ℝ) ℓ, C(Torus2, E)) :=
    ⟨fun t => (m + (t : ℝ)) ^ (-b) • f (fTime t),
      hPow.smul (f.continuous.comp hFTime)⟩
  have hg (t : Icc (0 : ℝ) ℓ) :
      g t = roughHeatUnweight hT b f (m + (t : ℝ)) := by
    unfold roughHeatUnweight
    rw [IccExtend_of_mem hT f (fTime t).2]
    rfl
  refine ⟨v, g, fun _ => rfl, hg, ?_⟩
  intro t
  have hmt : (m₀ : ℝ) ≤ shift t := le_add_of_nonneg_right t.2.1
  have hRestart := roughMildFirstJet_restart hκ hT hT₁ hb hu₀ f J hJ m₀ (shift t) hmt
  change v t = flatHeatC1 (m + (t : ℝ) - m) (positiveJet m₀) +
    ∫ s in m..m + (t : ℝ), flatHeatSmoothing E (m + (t : ℝ) - s)
      (roughHeatUnweight hT b f s) at hRestart
  rw [add_sub_cancel_left] at hRestart
  rw [hRestart]
  congr 1
  have hIntegral : (∫ s in (0 : ℝ)..(t : ℝ), flatHeatSmoothing E (m + (t : ℝ) - (s + m))
      (roughHeatUnweight hT b f (s + m))) =
      ∫ s in m..m + (t : ℝ), flatHeatSmoothing E (m + (t : ℝ) - s)
        (roughHeatUnweight hT b f s) := by
    simpa only [zero_add, add_comm (t : ℝ) m] using
      intervalIntegral.integral_comp_add_right (a := 0) (b := (t : ℝ))
        (f := fun s => flatHeatSmoothing E (m + (t : ℝ) - s) (roughHeatUnweight hT b f s)) m
  rw [← hIntegral]
  unfold roughFlatJetDuhamel
  refine intervalIntegral.integral_congr_Ioo_of_le t.2.1 fun s hs => ?_
  have hsℓ : s ∈ Icc (0 : ℝ) ℓ := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
  have hUnweight : roughHeatUnweight hℓ 0 g s = roughHeatUnweight hT b f (m + s) := by
    change s ^ (-(0 : ℝ)) • IccExtend hℓ g s = _
    rw [neg_zero, Real.rpow_zero, one_smul, IccExtend_of_mem hℓ g hsℓ]
    exact hg ⟨s, hsℓ⟩
  change flatHeatSmoothing E (m + (t : ℝ) - (s + m)) (roughHeatUnweight hT b f (s + m)) =
    flatHeatSmoothing E ((t : ℝ) - s) (roughHeatUnweight hℓ 0 g s)
  rw [hUnweight, add_comm s m, show m + (t : ℝ) - (m + s) = (t : ℝ) - s by ring]

end YangMillsGlobal

open Set MeasureTheory

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance roughInitialWindowC1Space :
    NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1

/-- Restricting the forcing of a rough mild trajectory does not change its
Duhamel term at times in the retained initial window. -/
theorem roughFlatJetDuhamel_comp_Icc_initialWindow {T L b : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hLT : L ≤ T) (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (t : Icc (0 : ℝ) L) :
    let incl : C(Icc (0 : ℝ) L, Icc (0 : ℝ) T) :=
      ⟨fun z => ⟨z, z.2.1, z.2.2.trans hLT⟩, continuous_subtype_val.subtype_mk _⟩
    roughFlatJetDuhamel hL b (f.comp incl) (t : ℝ) =
      roughFlatJetDuhamel hT b f (t : ℝ) := by
  intro incl
  unfold roughFlatJetDuhamel
  apply intervalIntegral.integral_congr_Ioo_of_le t.2.1
  intro s hs
  have hsL : s ∈ Icc (0 : ℝ) L := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hsL.1, hsL.2.trans hLT⟩
  dsimp only
  rw [IccExtend_of_mem hL (f.comp incl) hsL, IccExtend_of_mem hT f hsT]
  rfl

end YangMillsGlobal

section RoughRestartOverlap

open Set
open scoped ContDiff

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable local instance :
    NormedSpace ℝ (torusC1Submodule (OneFormVal 𝔤)) := instNormedSpaceTorusC1

omit [FiniteDimensional ℝ 𝔤] in
private theorem torusPartial_component_of_contDiff {u : Torus2 → OneFormVal 𝔤}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (j i : Fin 2) (x : Torus2) :
    torusPartial j u x i = torusPartial j (fun y => u y i) x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have hud := hu.differentiable (by simp) y
  have hd := L.hasFDerivAt.comp y hud.hasFDerivAt
  change HasFDerivAt ((fun z => u z i) ∘ torusProj) _ y at hd
  rw [torusPartial_torusProj hud, torusPartial_torusProj hd.differentiableAt, hd.fderiv]
  rfl

/-- Weighted value and covariant derivative bounds on a tail beginning at `a > 0`
supply a bound for the flat first jet independent of the time of the slice. -/
theorem norm_torusFirstJet_le_of_weighted_covD (S : YMHSetting n 𝔤 V) {a t κ K A : ℝ}
    (ha : 0 < a) (hat : a ≤ t) (hκ : 0 ≤ κ) (hK : 0 ≤ K) (hA : 0 ≤ A)
    {u B : Torus2 → OneFormVal 𝔤} (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (hB : ∀ x i, ‖B x i‖ ≤ A)
    (hv : ∀ x, t ^ (κ / 2) * ‖u x‖ ≤ K)
    (hg : ∀ x i j, t ^ ((1 + κ) / 2) *
      ‖covD S.bracket B j (fun y => u y i) x‖ ≤ K) :
    ‖torusFirstJet u hu‖ ≤ 2 * (K / a ^ (κ / 2) + 2 * (K / a ^ ((1 + κ) / 2) +
      ‖S.bracket.toContinuousBilinearMap‖ * A * (K / a ^ (κ / 2)))) := by
  set b := ‖S.bracket.toContinuousBilinearMap‖ with hb
  have hb0 : 0 ≤ b := norm_nonneg S.bracket.toContinuousBilinearMap
  set V := K / a ^ (κ / 2) with hVdef
  set G := K / a ^ ((1 + κ) / 2) with hGdef
  have hat0 : 0 < t := ha.trans_le hat
  have hp1 : 0 < a ^ (κ / 2) := Real.rpow_pos_of_pos ha _
  have hp2 : 0 < a ^ ((1 + κ) / 2) := Real.rpow_pos_of_pos ha _
  have hq1 : 0 < t ^ (κ / 2) := Real.rpow_pos_of_pos hat0 _
  have hq2 : 0 < t ^ ((1 + κ) / 2) := Real.rpow_pos_of_pos hat0 _
  have hV0 : 0 ≤ V := div_nonneg hK hp1.le
  have hG0 : 0 ≤ G := div_nonneg hK hp2.le
  have hVx (x : Torus2) : ‖u x‖ ≤ V :=
    ((le_div_iff₀ hq1).2 (by rw [mul_comm]; exact hv x)).trans
      (div_le_div_of_nonneg_left hK hp1 (Real.rpow_le_rpow ha.le hat (by positivity)))
  have hGx (x : Torus2) (i j : Fin 2) : ‖covD S.bracket B j (fun y => u y i) x‖ ≤ G :=
    ((le_div_iff₀ hq2).2 (by rw [mul_comm]; exact hg x i j)).trans
      (div_le_div_of_nonneg_left hK hp2 (Real.rpow_le_rpow ha.le hat (by positivity)))
  have hact (x : Torus2) (j : Fin 2) (w : 𝔤) : ‖S.bracket (B x j) w‖ ≤ b * A * ‖w‖ :=
    calc ‖S.bracket (B x j) w‖ = ‖S.bracket.toContinuousBilinearMap (B x j) w‖ := rfl
      _ ≤ b * ‖B x j‖ * ‖w‖ := S.bracket.toContinuousBilinearMap.le_opNorm₂ _ _
      _ ≤ b * A * ‖w‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hB x j) hb0) (norm_nonneg _)
  have hcomp (x : Torus2) (i j : Fin 2) : ‖torusPartial j u x i‖ ≤ G + b * A * V := by
    rw [torusPartial_component_of_contDiff hu j i x]
    have hdef : torusPartial j (fun y => u y i) x =
        covD S.bracket B j (fun y => u y i) x - S.bracket (B x j) (u x i) := by
      simp [covD]
    rw [hdef]
    refine (norm_sub_le _ _).trans (add_le_add (hGx x i j) ((hact x j _).trans ?_))
    exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ i).trans (hVx x))
      (mul_nonneg hb0 hA)
  have hfin2 (w : OneFormVal 𝔤) : ‖w‖ ≤ ‖w 0‖ + ‖w 1‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    nlinarith [norm_nonneg (w 0), norm_nonneg (w 1)]
  have hM : 0 ≤ V + 2 * (G + b * A * V) := by positivity
  have h := norm_torusFirstJet_le hu hM (fun x => by
      refine (hVx x).trans ?_
      nlinarith [mul_nonneg (mul_nonneg hb0 hA) hV0, hG0])
    (fun x j => by
      refine (hfin2 _).trans ?_
      nlinarith [hcomp x 0 j, hcomp x 1 j])
  calc ‖torusFirstJet u hu‖ ≤ 2 * (V + 2 * (G + b * A * V)) := h
    _ = _ := by ring

/-- One restart length for all mild histories of the actual rough background whose
jets are bounded by `M` on a positive tail. -/
theorem exists_backgroundFlatMild_uniform_restart_agrees
    (S : YMHSetting n 𝔤 V) {T₀ M : ℝ} (hT₀ : 0 < T₀) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 T₀ ×ˢ univ)) (hM : 0 ≤ M) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧
      ∀ {κ b γ T a : ℝ} (_hκ : 0 < κ) (hT : 0 ≤ T) (_hT₁ : T ≤ 1) (_hb : b < 1)
      (_hTT₀ : T ≤ T₀) (ha : 0 < a) {u₀ : TestDual (OneFormVal 𝔤)}
      (_hu₀ : u₀ ∈ negHolderSpace (-κ))
      (f : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)))
      (U : C(Icc (0 : ℝ) T, TorusJetFields (OneFormVal 𝔤)))
      (J : Icc (0 : ℝ) T → torusC1Submodule (OneFormVal 𝔤))
      (_hU : ∀ t : Icc (0 : ℝ) T, U t = roughJetWeight γ t (J t))
      (_hJ : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
        (J ⟨t, t.2.1.le, t.2.2⟩).1.1 x =
          heatFlow t u₀ x + (roughFlatJetDuhamel hT b f t).1.1 x)
      (_hForce : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
        roughHeatUnweight hT b f t x =
          backgroundFlatForcing S (B t) (J ⟨t, t.2.1.le, t.2.2⟩).1.1 x)
      (_hJM : ∀ (t : ℝ) (hat : a ≤ t) (htT : t ≤ T),
        ‖J ⟨t, (ha.trans_le hat).le, htT⟩‖ ≤ M)
      (m τ : ℝ) (ham : a ≤ m) (hmT : m ≤ T) (hτ : 0 ≤ τ),
      τ ≤ τ₀ → m + τ ≤ T₀ →
      ∃ v : C(Icc (0 : ℝ) τ, torusC1Submodule (OneFormVal 𝔤)),
      ∃ g : C(Icc (0 : ℝ) τ, C(Torus2, OneFormVal 𝔤)),
        (∀ s x, g s x = backgroundFlatForcing S (B (m + s)) (v s).1.1 x) ∧
        (∀ s, v s = flatHeatC1 (s : ℝ) (J ⟨m, (ha.trans_le ham).le, hmT⟩) +
          roughFlatJetDuhamel hτ 0 g s) ∧
        ∀ (s : Icc (0 : ℝ) τ) (hs : m + (s : ℝ) ≤ T),
          v s = J ⟨m + (s : ℝ), add_nonneg (ha.trans_le ham).le s.2.1, hs⟩ := by
  let E := OneFormVal 𝔤
  obtain ⟨τ₀, hτ₀, hτ₀₁, hRestart⟩ := exists_backgroundFlatMild_restart S hT₀ hB M hM
  refine ⟨τ₀, hτ₀, hτ₀₁, ?_⟩
  intro κ b γ T a hκ hT hT₁ hb hTT₀ ha u₀ hu₀ f U J hU hJ hForce hJM m τ ham hmT hτ
    hτLength hmτT₀
  have hm : 0 < m := ha.trans_le ham
  let J₀ := J ⟨m, hm.le, hmT⟩
  have hJ₀ : ‖J₀‖ ≤ M := hJM m ham hmT
  obtain ⟨v, g, hVnorm, hVforce, hVmild, _⟩ :=
    hRestart hm.le hτ hτLength hmτT₀ J₀ hJ₀
  refine ⟨v, g, hVforce, hVmild, ?_⟩
  let ℓ := min τ (T - m)
  have hℓ : 0 ≤ ℓ := le_min hτ (sub_nonneg.mpr hmT)
  have hℓτ : ℓ ≤ τ := min_le_left _ _
  have hmℓ : m + ℓ ≤ T := by
    have h := min_le_right τ (T - m)
    linarith
  obtain ⟨old, oldForce, hOld, hOldForce, hOldMild⟩ :=
    exists_roughMildFirstJet_positive_restart_shift hκ hT hT₁ hb hu₀ f U J hU hJ hm hℓ hmℓ
  let incl : C(Icc (0 : ℝ) ℓ, Icc (0 : ℝ) τ) :=
    ⟨fun s => ⟨s, s.2.1, s.2.2.trans hℓτ⟩, continuous_subtype_val.subtype_mk _⟩
  let vShort := v.comp incl
  let gShort := g.comp incl
  have hVShort : ‖vShort‖ ≤ M + 1 :=
    (ContinuousMap.norm_le _ (by linarith)).2 fun s =>
      (v.norm_coe_le_norm (incl s)).trans (hVnorm.trans (by linarith))
  have hOldNorm : ‖old‖ ≤ M := (ContinuousMap.norm_le _ hM).2 fun s => by
    rw [hOld s]
    exact hJM (m + (s : ℝ)) (ham.trans (le_add_of_nonneg_right s.2.1))
      ((add_le_add le_rfl s.2.2).trans hmℓ)
  have hOldPhysical (s : Icc (0 : ℝ) ℓ) (x : Torus2) :
      oldForce s x = backgroundFlatForcing S (B (m + s)) (old s).1.1 x := by
    let q : Ioc (0 : ℝ) T :=
      ⟨m + (s : ℝ), add_pos_of_pos_of_nonneg hm s.2.1, (add_le_add le_rfl s.2.2).trans hmℓ⟩
    rw [hOldForce s, hOld s]
    exact hForce q x
  have hVShortMild (s : Icc (0 : ℝ) ℓ) :
      vShort s = flatHeatC1 (s : ℝ) J₀ + roughFlatJetDuhamel hℓ 0 gShort s := by
    change v (incl s) = _
    rw [hVmild (incl s)]
    exact congrArg (fun z => flatHeatC1 (s : ℝ) J₀ + z)
      (roughFlatJetDuhamel_comp_Icc_initialWindow hτ hℓ hℓτ g s).symm
  obtain ⟨u, k, _, _, _, hUni⟩ :=
    hRestart hm.le hℓ (hℓτ.trans hτLength) (hmℓ.trans hTT₀) J₀ hJ₀
  have hVeq := hUni vShort gShort hVShort (fun s x => hVforce (incl s) x) hVShortMild
  have hOldEq := hUni old oldForce (hOldNorm.trans (by linarith)) hOldPhysical hOldMild
  intro s hs
  let p : Icc (0 : ℝ) ℓ := ⟨s, s.2.1, le_min s.2.2 (by linarith)⟩
  have heq := congrArg (fun w : C(Icc (0 : ℝ) ℓ, torusC1Submodule E) => w p)
    (hVeq.trans hOldEq.symm)
  exact heq.trans (hOld p)

/-- There is one restart length on a compact positive tail of the actual
rough background mild path. The restarted solution agrees with the original
jet throughout their common time interval. -/
theorem exists_backgroundFlatMild_positive_restart_agrees
    (S : YMHSetting n 𝔤 V) {κ b γ T T₀ a : ℝ}
    (hκ : 0 < κ) (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hb : b < 1)
    (hT₀ : 0 < T₀) (hTT₀ : T ≤ T₀) (ha : 0 < a)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 T₀ ×ˢ univ))
    {u₀ : TestDual (OneFormVal 𝔤)} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (f : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)))
    (U : C(Icc (0 : ℝ) T, TorusJetFields (OneFormVal 𝔤)))
    (J : Icc (0 : ℝ) T → torusC1Submodule (OneFormVal 𝔤))
    (hU : ∀ t : Icc (0 : ℝ) T, U t = roughJetWeight γ t (J t))
    (hJ : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
      (J ⟨t, t.2.1.le, t.2.2⟩).1.1 x =
        heatFlow t u₀ x + (roughFlatJetDuhamel hT b f t).1.1 x)
    (hForce : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
      roughHeatUnweight hT b f t x =
        backgroundFlatForcing S (B t) (J ⟨t, t.2.1.le, t.2.2⟩).1.1 x) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧
      ∀ (m τ : ℝ) (ham : a ≤ m) (hmT : m ≤ T) (hτ : 0 ≤ τ),
      τ ≤ τ₀ → m + τ ≤ T₀ →
      ∃ v : C(Icc (0 : ℝ) τ, torusC1Submodule (OneFormVal 𝔤)),
      ∃ g : C(Icc (0 : ℝ) τ, C(Torus2, OneFormVal 𝔤)),
        (∀ s x, g s x = backgroundFlatForcing S (B (m + s)) (v s).1.1 x) ∧
        (∀ s, v s = flatHeatC1 (s : ℝ) (J ⟨m, (ha.trans_le ham).le, hmT⟩) +
          roughFlatJetDuhamel hτ 0 g s) ∧
        ∀ (s : Icc (0 : ℝ) τ) (hs : m + (s : ℝ) ≤ T),
          v s = J ⟨m + (s : ℝ), add_nonneg (ha.trans_le ham).le s.2.1, hs⟩ := by
  let positiveJet (t : Ioc (0 : ℝ) T) := J ⟨t, t.2.1.le, t.2.2⟩
  let inclusion (t : Icc a T) : Ioc (0 : ℝ) T := ⟨t, ha.trans_le t.2.1, t.2.2⟩
  have hIn : Continuous inclusion := continuous_subtype_val.subtype_mk _
  let tail : C(Icc a T, torusC1Submodule (OneFormVal 𝔤)) :=
    ⟨positiveJet ∘ inclusion, (continuous_roughMildFirstJet U J hU).comp hIn⟩
  obtain ⟨τ₀, hτ₀, hτ₀₁, h⟩ :=
    exists_backgroundFlatMild_uniform_restart_agrees S hT₀ hB (norm_nonneg tail)
  exact ⟨τ₀, hτ₀, hτ₀₁, fun m τ ham hmT hτ hτL hmτ =>
    h hκ hT hT₁ hb hTT₀ ha hu₀ f U J hU hJ hForce
      (fun t hat htT => tail.norm_coe_le_norm ⟨t, hat, htT⟩) m τ ham hmT hτ hτL hmτ⟩

end YangMillsGlobal

end RoughRestartOverlap

end

public section

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

namespace YangMillsGlobal

section GlueGeneric

private theorem exists_weightedForcing_glue {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T m τ b : ℝ} (hT : 0 ≤ T) (hm : 0 < m) (hmT : m ≤ T) (hτ : 0 ≤ τ)
    (f : C(Icc (0 : ℝ) T, X)) (g : C(Icc (0 : ℝ) τ, X))
    (hJoin : f ⟨m, hm.le, hmT⟩ = m ^ b • g ⟨0, le_rfl, hτ⟩) :
    ∃ F : C(Icc (0 : ℝ) (m + τ), X),
      (∀ t : Icc (0 : ℝ) (m + τ), (t : ℝ) ≤ m → F t = IccExtend hT f t) ∧
      ∀ s : Icc (0 : ℝ) τ,
        F ⟨m + (s : ℝ), add_nonneg hm.le s.2.1, add_le_add le_rfl s.2.2⟩ =
          (m + (s : ℝ)) ^ b • g s := by
  let G (t : ℝ) : X := IccExtend hT f (min t m) +
    (max t m ^ b • IccExtend hτ g (max t m - m) - m ^ b • IccExtend hτ g 0)
  have hMax : Continuous (fun t : ℝ => max t m) := continuous_id.max continuous_const
  have hF₁ : Continuous (fun t : ℝ => IccExtend hT f (min t m)) :=
    (f.continuous.Icc_extend' (h := hT)).comp (continuous_id.min continuous_const)
  have hPow : Continuous (fun t : ℝ => max t m ^ b) :=
    hMax.rpow_const fun t => Or.inl (hm.trans_le (le_max_right t m)).ne'
  have hG₁ : Continuous (fun t : ℝ => IccExtend hτ g (max t m - m)) :=
    (g.continuous.Icc_extend' (h := hτ)).comp (hMax.sub continuous_const)
  have hG : Continuous G := hF₁.add ((hPow.smul hG₁).sub continuous_const)
  let F : C(Icc (0 : ℝ) (m + τ), X) := ⟨fun t => G t, hG.comp continuous_subtype_val⟩
  have hg0 : IccExtend hτ g 0 = g ⟨0, le_rfl, hτ⟩ := IccExtend_of_mem hτ g ⟨le_rfl, hτ⟩
  refine ⟨F, fun t ht => ?_, fun s => ?_⟩
  · change IccExtend hT f (min (t : ℝ) m) +
      (max (t : ℝ) m ^ b • IccExtend hτ g (max (t : ℝ) m - m) - m ^ b • IccExtend hτ g 0) = _
    simp only [min_eq_left ht, max_eq_right ht, sub_self, add_zero]
  · have hs : m ≤ m + (s : ℝ) := le_add_of_nonneg_right s.2.1
    have hgs : IccExtend hτ g (s : ℝ) = g s := IccExtend_of_mem hτ g s.2
    change IccExtend hT f (min (m + (s : ℝ)) m) +
      (max (m + (s : ℝ)) m ^ b • IccExtend hτ g (max (m + (s : ℝ)) m - m) -
        m ^ b • IccExtend hτ g 0) = _
    rw [min_eq_right hs, max_eq_left hs, add_sub_cancel_left, hg0,
      IccExtend_of_mem hT f ⟨hm.le, hmT⟩, hJoin, hgs]
    abel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance glueJetSpace : NormedSpace ℝ (torusC1Submodule E) :=
  instNormedSpaceTorusC1

private theorem roughFlatJetDuhamel_congr_initial {T T' b t : ℝ} (hT : 0 ≤ T) (hT' : 0 ≤ T')
    (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (F : C(Icc (0 : ℝ) T', C(Torus2, E)))
    (ht : 0 ≤ t) (hEq : ∀ s ∈ Ioo 0 t, IccExtend hT' F s = IccExtend hT f s) :
    roughFlatJetDuhamel hT' b F t = roughFlatJetDuhamel hT b f t := by
  unfold roughFlatJetDuhamel
  refine intervalIntegral.integral_congr_Ioo_of_le ht fun s hs => ?_
  simp only [hEq s hs]

private theorem roughMild_glue_value {κ b T m τ : ℝ}
    (hκ : 0 < κ) (hT : 0 ≤ T) (hb : b < 1)
    {u₀ : TestDual E} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (J : Icc (0 : ℝ) T → torusC1Submodule E)
    (hJ : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
      (J ⟨t, t.2.1.le, t.2.2⟩).1.1 x =
        heatFlow t u₀ x + (roughFlatJetDuhamel hT b f t).1.1 x)
    (hm : 0 < m) (hmT : m ≤ T) (hτ : 0 ≤ τ) (hT' : 0 ≤ m + τ) (hmτ : m + τ ≤ 1)
    (v : Icc (0 : ℝ) τ → torusC1Submodule E) (g : C(Icc (0 : ℝ) τ, C(Torus2, E)))
    (hv : ∀ s, v s = flatHeatC1 (s : ℝ) (J ⟨m, hm.le, hmT⟩) + roughFlatJetDuhamel hτ 0 g s)
    (F : C(Icc (0 : ℝ) (m + τ), C(Torus2, E)))
    (hFf : ∀ t : Icc (0 : ℝ) (m + τ), (t : ℝ) ≤ m → F t = IccExtend hT f t)
    (hFg : ∀ s : Icc (0 : ℝ) τ,
      F ⟨m + (s : ℝ), add_nonneg hm.le s.2.1, add_le_add le_rfl s.2.2⟩ =
        (m + (s : ℝ)) ^ b • g s) :
    (∀ t : Ioc (0 : ℝ) T, (t : ℝ) ≤ m → ∀ x : Torus2,
      (J ⟨t, t.2.1.le, t.2.2⟩).1.1 x =
        heatFlow t u₀ x + (roughFlatJetDuhamel hT' b F t).1.1 x) ∧
    ∀ (s : Icc (0 : ℝ) τ) (x : Torus2),
      (v s).1.1 x = heatFlow (m + (s : ℝ)) u₀ x +
        (roughFlatJetDuhamel hT' b F (m + (s : ℝ))).1.1 x := by
  have hτ₁ : τ ≤ 1 := by linarith
  have hInit (t : ℝ) (ht : 0 ≤ t) (htm : t ≤ m) :
      roughFlatJetDuhamel hT' b F t = roughFlatJetDuhamel hT b f t := by
    refine roughFlatJetDuhamel_congr_initial hT hT' f F ht fun s hs => ?_
    have hsI : s ∈ Icc (0 : ℝ) (m + τ) := ⟨hs.1.le, by linarith [hs.2]⟩
    rw [IccExtend_of_mem hT' F hsI]
    exact hFf ⟨s, hsI⟩ (hs.2.le.trans htm)
  refine ⟨fun t htm x => by rw [hJ t x, hInit t t.2.1.le htm], fun s x => ?_⟩
  obtain ⟨_, _, _, G, _, hG⟩ := exists_contNegHolderOn_flatHeatTrace hκ hT' hmτ hu₀
  have hs₀ : (0 : ℝ) ≤ s := s.2.1
  have hmI : m ∈ Ioc (0 : ℝ) (m + τ) := ⟨hm, le_add_of_nonneg_right hτ⟩
  have hmsI : m + (s : ℝ) ∈ Ioc (0 : ℝ) (m + τ) :=
    ⟨add_pos_of_pos_of_nonneg hm hs₀, add_le_add le_rfl s.2.2⟩
  have hFree : flatHeatOperator (s : ℝ) (G m) = G (m + s) := by
    have h := flatHeatEvolution_heatFlow_restart hκ hm (le_add_of_nonneg_right hs₀)
      (hmsI.2.trans hmτ) hu₀ (G m) (G (m + s)) (hG m hmI).1 (hG _ hmsI).1
    rw [add_sub_cancel_left] at h
    exact h
  have hJm : (J ⟨m, hm.le, hmT⟩).1.1 = G m + (roughFlatJetDuhamel hT' b F m).1.1 := by
    apply ContinuousMap.ext
    intro x
    rw [ContinuousMap.add_apply, (hG m hmI).1 x, hInit m hm.le le_rfl]
    exact hJ ⟨m, hm, hmT⟩ x
  have hvVal : (v s).1.1 = flatHeatOperator (s : ℝ) (J ⟨m, hm.le, hmT⟩).1.1 +
      (roughFlatJetDuhamel hτ 0 g s).1.1 := by
    rw [← torusC1ValueCLM_apply (v s), hv s, map_add, torusC1ValueCLM_apply,
      torusC1ValueCLM_apply, flatHeatC1_value]
  have hDuh : (roughFlatJetDuhamel hτ 0 g s).1.1 =
      ∫ r in m..m + (s : ℝ), flatHeatOperator (m + (s : ℝ) - r)
        (roughHeatUnweight hT' b F r) := by
    rcases hs₀.eq_or_lt with h0 | hpos
    · have hz : (s : ℝ) = 0 := h0.symm
      rw [hz, add_zero, intervalIntegral.integral_same]
      unfold roughFlatJetDuhamel
      rw [intervalIntegral.integral_same]
      rfl
    · rw [roughFlatJetDuhamel_value_eq_integral hτ hτ₁ zero_lt_one g ⟨hpos, s.2.2⟩]
      have hShift := intervalIntegral.integral_comp_add_right (a := 0) (b := (s : ℝ))
        (f := fun r => flatHeatOperator (m + (s : ℝ) - r) (roughHeatUnweight hT' b F r)) m
      rw [zero_add, add_comm (s : ℝ) m] at hShift
      rw [← hShift]
      refine intervalIntegral.integral_congr_Ioo_of_le hpos.le fun r hr => ?_
      have hrI : r ∈ Icc (0 : ℝ) τ := ⟨hr.1.le, hr.2.le.trans s.2.2⟩
      have hmr : 0 < m + r := add_pos_of_pos_of_nonneg hm hr.1.le
      have hU : roughHeatUnweight hT' b F (r + m) = roughHeatUnweight hτ 0 g r := by
        have hF' : F ⟨m + r, add_nonneg hm.le hrI.1, add_le_add le_rfl hrI.2⟩ =
            (m + r) ^ b • g ⟨r, hrI⟩ := hFg ⟨r, hrI⟩
        rw [add_comm r m]
        unfold roughHeatUnweight
        rw [IccExtend_of_mem hT' F ⟨add_nonneg hm.le hrI.1, add_le_add le_rfl hrI.2⟩, hF',
          IccExtend_of_mem hτ g hrI, smul_smul, ← Real.rpow_add hmr, neg_add_cancel,
          Real.rpow_zero, one_smul, neg_zero, Real.rpow_zero, one_smul]
      change flatHeatOperator ((s : ℝ) - r) (roughHeatUnweight hτ 0 g r) =
        flatHeatOperator (m + (s : ℝ) - (r + m)) (roughHeatUnweight hT' b F (r + m))
      rw [hU, show m + (s : ℝ) - (r + m) = (s : ℝ) - r by ring]
  have hRestart := roughFlatJetDuhamel_value_restart hT' hmτ hb F hm
    (le_add_of_nonneg_right hs₀) hmsI.2
  rw [add_sub_cancel_left m (s : ℝ)] at hRestart
  have hVal : (v s).1.1 = G (m + s) + (roughFlatJetDuhamel hT' b F (m + s)).1.1 := by
    rw [hvVal, hJm, map_add, hFree, hDuh, hRestart, add_assoc]
  rw [hVal, ContinuousMap.add_apply, (hG _ hmsI).1 x]

end GlueGeneric

section GlueBackground

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable local instance glueBackgroundJetSpace :
    NormedSpace ℝ (torusC1Submodule (OneFormVal 𝔤)) := instNormedSpaceTorusC1

noncomputable local instance glueBackgroundDirectionGroup :
    NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance glueBackgroundDirectionSpace :
    NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

noncomputable local instance glueBackgroundDerivativeSpace :
    NormedSpace ℝ C(Torus2, (Fin 2 → ℝ) →L[ℝ] OneFormVal 𝔤) := inferInstance

noncomputable local instance glueBackgroundFieldsSpace :
    NormedSpace ℝ (TorusJetFields (OneFormVal 𝔤)) := inferInstance

private theorem backgroundFlatMild_glue_restart
    (S : YMHSetting n 𝔤 V) {κ b γ T a m τ : ℝ}
    (hκ : 0 < κ) (hT : 0 ≤ T) (hb : b < 1) (ha : 0 < a)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    {u₀ : TestDual (OneFormVal 𝔤)} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (f : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)))
    (U : C(Icc (0 : ℝ) T, TorusJetFields (OneFormVal 𝔤)))
    (J : Icc (0 : ℝ) T → torusC1Submodule (OneFormVal 𝔤))
    (hU : ∀ t : Icc (0 : ℝ) T, U t = roughJetWeight γ t (J t))
    (hJ : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
      (J ⟨t, t.2.1.le, t.2.2⟩).1.1 x =
        heatFlow t u₀ x + (roughFlatJetDuhamel hT b f t).1.1 x)
    (hForce : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
      roughHeatUnweight hT b f t x =
        backgroundFlatForcing S (B t) (J ⟨t, t.2.1.le, t.2.2⟩).1.1 x)
    (ham : a ≤ m) (hmT : m ≤ T) (hτ : 0 ≤ τ) (hmτ : m + τ ≤ 1)
    (v : C(Icc (0 : ℝ) τ, torusC1Submodule (OneFormVal 𝔤)))
    (g : C(Icc (0 : ℝ) τ, C(Torus2, OneFormVal 𝔤)))
    (hVforce : ∀ s x, g s x = backgroundFlatForcing S (B (m + s)) (v s).1.1 x)
    (hVmild : ∀ s, v s = flatHeatC1 (s : ℝ) (J ⟨m, (ha.trans_le ham).le, hmT⟩) +
      roughFlatJetDuhamel hτ 0 g s)
    (hVagree : ∀ (s : Icc (0 : ℝ) τ) (hs : m + (s : ℝ) ≤ T),
      v s = J ⟨m + (s : ℝ), add_nonneg (ha.trans_le ham).le s.2.1, hs⟩) :
    ∃ F : C(Icc (0 : ℝ) (m + τ), C(Torus2, OneFormVal 𝔤)),
    ∃ U' : C(Icc (0 : ℝ) (m + τ), TorusJetFields (OneFormVal 𝔤)),
    ∃ J' : Icc (0 : ℝ) (m + τ) → torusC1Submodule (OneFormVal 𝔤),
      (∀ t, U' t = roughJetWeight γ t (J' t)) ∧
      (∀ (t : Icc (0 : ℝ) (m + τ)) (ht : (t : ℝ) ≤ T), J' t = J ⟨t, t.2.1, ht⟩) ∧
      (∀ t : Ioc (0 : ℝ) (m + τ), ∀ x : Torus2,
        (J' ⟨t, t.2.1.le, t.2.2⟩).1.1 x = heatFlow t u₀ x +
          (roughFlatJetDuhamel (add_nonneg (ha.trans_le ham).le hτ) b F t).1.1 x) ∧
      ∀ t : Ioc (0 : ℝ) (m + τ), ∀ x : Torus2,
        roughHeatUnweight (add_nonneg (ha.trans_le ham).le hτ) b F t x =
          backgroundFlatForcing S (B t) (J' ⟨t, t.2.1.le, t.2.2⟩).1.1 x := by
  have hm : 0 < m := ha.trans_le ham
  have hT' : 0 ≤ m + τ := add_nonneg hm.le hτ
  have hgAgree (s : Icc (0 : ℝ) τ) (hs : m + (s : ℝ) ≤ T) :
      g s = roughHeatUnweight hT b f (m + (s : ℝ)) := by
    apply ContinuousMap.ext
    intro x
    rw [hVforce s x, hVagree s hs]
    exact (hForce ⟨m + (s : ℝ), add_pos_of_pos_of_nonneg hm s.2.1, hs⟩ x).symm
  have hJoin : f ⟨m, hm.le, hmT⟩ = m ^ b • g ⟨0, le_rfl, hτ⟩ := by
    have h0 := hgAgree ⟨0, le_rfl, hτ⟩ (by change m + 0 ≤ T; rw [add_zero]; exact hmT)
    rw [h0]
    change f ⟨m, hm.le, hmT⟩ = m ^ b • roughHeatUnweight hT b f (m + 0)
    rw [add_zero, roughHeatUnweight, IccExtend_of_mem hT f ⟨hm.le, hmT⟩, smul_smul,
      ← Real.rpow_add hm, add_neg_cancel, Real.rpow_zero, one_smul]
  obtain ⟨F, hFf, hFg⟩ := exists_weightedForcing_glue hT hm hmT hτ f g hJoin
  obtain ⟨hPart₁, hPart₂⟩ := roughMild_glue_value hκ hT hb hu₀ f J hJ hm hmT hτ hT' hmτ
    (fun s => v s) g hVmild F hFf hFg
  let J' : Icc (0 : ℝ) (m + τ) → torusC1Submodule (OneFormVal 𝔤) := fun t =>
    if h : (t : ℝ) ≤ m then J ⟨t, t.2.1, h.trans hmT⟩
    else v ⟨(t : ℝ) - m, sub_nonneg.mpr (not_le.mp h).le, by linarith [t.2.2]⟩
  have hTime : Continuous (fun s : Icc (0 : ℝ) τ => m + (s : ℝ)) :=
    continuous_const.add continuous_subtype_val
  have hPow (c : ℝ) : Continuous (fun s : Icc (0 : ℝ) τ => (m + (s : ℝ)) ^ c) :=
    hTime.rpow_const fun s => Or.inl (add_pos_of_pos_of_nonneg hm s.2.1).ne'
  have hv : Continuous (fun s : Icc (0 : ℝ) τ => (v s).1) :=
    continuous_subtype_val.comp v.continuous
  let W : C(Icc (0 : ℝ) τ, TorusJetFields (OneFormVal 𝔤)) :=
    ⟨fun s => roughJetWeight γ (m + (s : ℝ)) (v s),
      ((hPow γ).smul hv.fst).prodMk ((hPow (γ + 1 / 2)).smul hv.snd)⟩
  have hWJoin : U ⟨m, hm.le, hmT⟩ = m ^ (0 : ℝ) • W ⟨0, le_rfl, hτ⟩ := by
    have h0 := hVagree ⟨0, le_rfl, hτ⟩ (by simpa only [add_zero] using hmT)
    rw [Real.rpow_zero, one_smul]
    change U ⟨m, hm.le, hmT⟩ = roughJetWeight γ (m + 0) (v ⟨0, le_rfl, hτ⟩)
    rw [h0]
    simpa only [add_zero] using hU ⟨m, hm.le, hmT⟩
  obtain ⟨U', hUOld, hUNew⟩ := exists_weightedForcing_glue hT hm hmT hτ U W hWJoin
  refine ⟨F, U', J', ?_, fun t ht => ?_, fun t x => ?_, fun t x => ?_⟩
  · intro t
    by_cases ht : (t : ℝ) ≤ m
    · rw [hUOld t ht, IccExtend_of_mem hT U ⟨t.2.1, ht.trans hmT⟩,
        hU, (show J' t = J ⟨t, t.2.1, ht.trans hmT⟩ by simp only [J', dite_eq_left ht])]
    · let s : Icc (0 : ℝ) τ :=
        ⟨(t : ℝ) - m, sub_nonneg.2 (not_le.mp ht).le, by linarith [t.2.2]⟩
      have he : m + (s : ℝ) = (t : ℝ) := by
        dsimp only [s]
        ring
      have ht' : (⟨m + (s : ℝ), add_nonneg hm.le s.2.1, add_le_add le_rfl s.2.2⟩ :
          Icc (0 : ℝ) (m + τ)) = t := Subtype.ext he
      have h := hUNew s
      rw [ht', Real.rpow_zero, one_smul] at h
      rw [h, (show J' t = v s by simp only [J', dite_eq_right ht, s])]
      change roughJetWeight γ (m + (s : ℝ)) (v s) = roughJetWeight γ t (v s)
      rw [he]
  · by_cases h : (t : ℝ) ≤ m
    · simp only [J', dite_eq_left h]
    · simp only [J', dite_eq_right h]
      have key := hVagree ⟨(t : ℝ) - m, sub_nonneg.mpr (not_le.mp h).le, by linarith [t.2.2]⟩
        (by change m + ((t : ℝ) - m) ≤ T; linarith)
      rw [key]
      exact congrArg J (Subtype.ext (by change m + ((t : ℝ) - m) = t; ring))
  · by_cases h : (t : ℝ) ≤ m
    · simp only [J', dite_eq_left h]
      exact hPart₁ ⟨t, t.2.1, h.trans hmT⟩ h x
    · simp only [J', dite_eq_right h]
      have p₁ : 0 ≤ (t : ℝ) - m := sub_nonneg.mpr (not_le.mp h).le
      have p₂ : (t : ℝ) - m ≤ τ := by linarith [t.2.2]
      have h2 : (v ⟨(t : ℝ) - m, p₁, p₂⟩).1.1 x = heatFlow (m + ((t : ℝ) - m)) u₀ x +
          (roughFlatJetDuhamel hT' b F (m + ((t : ℝ) - m))).1.1 x :=
        hPart₂ ⟨(t : ℝ) - m, p₁, p₂⟩ x
      have e : m + ((t : ℝ) - m) = t := by ring
      rw [e] at h2
      exact h2
  · by_cases h : (t : ℝ) ≤ m
    · simp only [J', dite_eq_left h]
      have hEq : roughHeatUnweight hT' b F t = roughHeatUnweight hT b f t := by
        unfold roughHeatUnweight
        rw [IccExtend_of_mem hT' F ⟨t.2.1.le, t.2.2⟩, hFf ⟨t, t.2.1.le, t.2.2⟩ h]
      rw [hEq]
      exact hForce ⟨t, t.2.1, h.trans hmT⟩ x
    · simp only [J', dite_eq_right h]
      have p₁ : 0 ≤ (t : ℝ) - m := sub_nonneg.mpr (not_le.mp h).le
      have p₂ : (t : ℝ) - m ≤ τ := by linarith [t.2.2]
      let s : Icc (0 : ℝ) τ := ⟨(t : ℝ) - m, p₁, p₂⟩
      have e : m + (s : ℝ) = (t : ℝ) := by change m + ((t : ℝ) - m) = t; ring
      have hpt : (⟨(t : ℝ), t.2.1.le, t.2.2⟩ : Icc (0 : ℝ) (m + τ)) =
          ⟨m + (s : ℝ), add_nonneg hm.le s.2.1, add_le_add le_rfl s.2.2⟩ := Subtype.ext e.symm
      have hEq : roughHeatUnweight hT' b F t = g s := by
        unfold roughHeatUnweight
        rw [IccExtend_of_mem hT' F ⟨t.2.1.le, t.2.2⟩, hpt, hFg s, smul_smul, e,
          ← Real.rpow_add t.2.1, neg_add_cancel, Real.rpow_zero, one_smul]
      rw [hEq, hVforce s x, e]

theorem exists_backgroundFlatMild_positive_restart_glue
    (S : YMHSetting n 𝔤 V) {κ b γ T T₀ a : ℝ}
    (hκ : 0 < κ) (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hb : b < 1)
    (hT₀ : 0 < T₀) (hTT₀ : T ≤ T₀) (ha : 0 < a)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 T₀ ×ˢ univ))
    {u₀ : TestDual (OneFormVal 𝔤)} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (f : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)))
    (U : C(Icc (0 : ℝ) T, TorusJetFields (OneFormVal 𝔤)))
    (J : Icc (0 : ℝ) T → torusC1Submodule (OneFormVal 𝔤))
    (hU : ∀ t : Icc (0 : ℝ) T, U t = roughJetWeight γ t (J t))
    (hJ : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
      (J ⟨t, t.2.1.le, t.2.2⟩).1.1 x =
        heatFlow t u₀ x + (roughFlatJetDuhamel hT b f t).1.1 x)
    (hForce : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
      roughHeatUnweight hT b f t x =
        backgroundFlatForcing S (B t) (J ⟨t, t.2.1.le, t.2.2⟩).1.1 x) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧
      ∀ (m τ : ℝ) (ham : a ≤ m) (_hmT : m ≤ T) (hτ : 0 ≤ τ),
      τ ≤ τ₀ → m + τ ≤ T₀ → m + τ ≤ 1 →
      ∃ F : C(Icc (0 : ℝ) (m + τ), C(Torus2, OneFormVal 𝔤)),
      ∃ U' : C(Icc (0 : ℝ) (m + τ), TorusJetFields (OneFormVal 𝔤)),
      ∃ J' : Icc (0 : ℝ) (m + τ) → torusC1Submodule (OneFormVal 𝔤),
        (∀ t, U' t = roughJetWeight γ t (J' t)) ∧
        (∀ (t : Icc (0 : ℝ) (m + τ)) (ht : (t : ℝ) ≤ T), J' t = J ⟨t, t.2.1, ht⟩) ∧
        (∀ t : Ioc (0 : ℝ) (m + τ), ∀ x : Torus2,
          (J' ⟨t, t.2.1.le, t.2.2⟩).1.1 x = heatFlow t u₀ x +
            (roughFlatJetDuhamel (add_nonneg (ha.trans_le ham).le hτ) b F t).1.1 x) ∧
        ∀ t : Ioc (0 : ℝ) (m + τ), ∀ x : Torus2,
          roughHeatUnweight (add_nonneg (ha.trans_le ham).le hτ) b F t x =
            backgroundFlatForcing S (B t) (J' ⟨t, t.2.1.le, t.2.2⟩).1.1 x := by
  obtain ⟨τ₀, hτ₀, hτ₀₁, hAgree⟩ := exists_backgroundFlatMild_positive_restart_agrees S hκ hT
    hT₁ hb hT₀ hTT₀ ha hB hu₀ f U J hU hJ hForce
  refine ⟨τ₀, hτ₀, hτ₀₁, ?_⟩
  intro m τ ham hmT hτ hτLength hmτT₀ hmτ
  obtain ⟨v, g, hVforce, hVmild, hVagree⟩ := hAgree m τ ham hmT hτ hτLength hmτT₀
  exact backgroundFlatMild_glue_restart S hκ hT hb ha hu₀ f U J hU hJ hForce ham hmT hτ hmτ
    v g hVforce hVmild hVagree

/-- A weighted rough mild trajectory extends past any positive endpoint
strictly inside the background slab, with the original trajectory retained. -/
theorem exists_backgroundFlatMild_extend_past
    (S : YMHSetting n 𝔤 V) {κ b γ T T₀ : ℝ}
    (hκ : 0 < κ) (hT : 0 < T) (hb : b < 1) (hTT₀ : T < T₀) (hT₀₁ : T₀ ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 T₀ ×ˢ univ))
    {u₀ : TestDual (OneFormVal 𝔤)} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (f : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)))
    (U : C(Icc (0 : ℝ) T, TorusJetFields (OneFormVal 𝔤)))
    (J : Icc (0 : ℝ) T → torusC1Submodule (OneFormVal 𝔤))
    (hU : ∀ t : Icc (0 : ℝ) T, U t = roughJetWeight γ t (J t))
    (hJ : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
      (J ⟨t, t.2.1.le, t.2.2⟩).1.1 x =
        heatFlow t u₀ x + (roughFlatJetDuhamel hT.le b f t).1.1 x)
    (hForce : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
      roughHeatUnweight hT.le b f t x =
        backgroundFlatForcing S (B t) (J ⟨t, t.2.1.le, t.2.2⟩).1.1 x) :
    ∃ (T' : ℝ) (hT' : T' ∈ Ioc T T₀),
      ∃ F : C(Icc (0 : ℝ) T', C(Torus2, OneFormVal 𝔤)),
      ∃ U' : C(Icc (0 : ℝ) T', TorusJetFields (OneFormVal 𝔤)),
      ∃ J' : Icc (0 : ℝ) T' → torusC1Submodule (OneFormVal 𝔤),
        (∀ t, U' t = roughJetWeight γ t (J' t)) ∧
        (∀ (t : Icc (0 : ℝ) T') (ht : (t : ℝ) ≤ T), J' t = J ⟨t, t.2.1, ht⟩) ∧
        (∀ t : Ioc (0 : ℝ) T', ∀ x : Torus2,
          (J' ⟨t, t.2.1.le, t.2.2⟩).1.1 x = heatFlow t u₀ x +
            (roughFlatJetDuhamel (hT.trans hT'.1).le b F t).1.1 x) ∧
        ∀ t : Ioc (0 : ℝ) T', ∀ x : Torus2,
          roughHeatUnweight (hT.trans hT'.1).le b F t x =
            backgroundFlatForcing S (B t) (J' ⟨t, t.2.1.le, t.2.2⟩).1.1 x := by
  obtain ⟨τ₀, hτ₀, _, hGlue⟩ := exists_backgroundFlatMild_positive_restart_glue S hκ hT.le
    (hTT₀.le.trans hT₀₁) hb (hT.trans hTT₀) hTT₀.le (a := T) hT hB hu₀ f U J hU hJ hForce
  let τ := min τ₀ (T₀ - T)
  have hτ : 0 < τ := lt_min hτ₀ (sub_pos.2 hTT₀)
  have hEnd : T + τ ≤ T₀ := by
    have h := min_le_right τ₀ (T₀ - T)
    linarith
  refine ⟨T + τ, ⟨lt_add_of_pos_right T hτ, hEnd⟩, ?_⟩
  exact hGlue T τ le_rfl le_rfl hτ.le (min_le_left _ _) hEnd (hEnd.trans hT₀₁)

/-- One extension length for every actual weighted mild history with jets bounded by `M`
on a positive tail. -/
theorem exists_backgroundFlatMild_uniform_extend
    (S : YMHSetting n 𝔤 V) {T₀ M : ℝ} (hT₀ : 0 < T₀) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 T₀ ×ˢ univ)) (hM : 0 ≤ M) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧
      ∀ {κ b γ T a : ℝ} (_hκ : 0 < κ) (hT : 0 ≤ T) (_hT₁ : T ≤ 1) (_hb : b < 1)
      (_hTT₀ : T ≤ T₀) (ha : 0 < a) (haT : a ≤ T) {u₀ : TestDual (OneFormVal 𝔤)}
      (_hu₀ : u₀ ∈ negHolderSpace (-κ))
      (f : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)))
      (U : C(Icc (0 : ℝ) T, TorusJetFields (OneFormVal 𝔤)))
      (J : Icc (0 : ℝ) T → torusC1Submodule (OneFormVal 𝔤))
      (_hU : ∀ t : Icc (0 : ℝ) T, U t = roughJetWeight γ t (J t))
      (_hJ : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
        (J ⟨t, t.2.1.le, t.2.2⟩).1.1 x =
          heatFlow t u₀ x + (roughFlatJetDuhamel hT b f t).1.1 x)
      (_hForce : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
        roughHeatUnweight hT b f t x =
          backgroundFlatForcing S (B t) (J ⟨t, t.2.1.le, t.2.2⟩).1.1 x)
      (_hJM : ∀ (t : ℝ) (hat : a ≤ t) (htT : t ≤ T),
        ‖J ⟨t, (ha.trans_le hat).le, htT⟩‖ ≤ M)
      (τ : ℝ) (hτ : 0 ≤ τ), τ ≤ τ₀ → T + τ ≤ T₀ → T + τ ≤ 1 →
      ∃ F : C(Icc (0 : ℝ) (T + τ), C(Torus2, OneFormVal 𝔤)),
      ∃ U' : C(Icc (0 : ℝ) (T + τ), TorusJetFields (OneFormVal 𝔤)),
      ∃ J' : Icc (0 : ℝ) (T + τ) → torusC1Submodule (OneFormVal 𝔤),
        (∀ t, U' t = roughJetWeight γ t (J' t)) ∧
        (∀ (t : Icc (0 : ℝ) (T + τ)) (ht : (t : ℝ) ≤ T), J' t = J ⟨t, t.2.1, ht⟩) ∧
        (∀ t : Ioc (0 : ℝ) (T + τ), ∀ x : Torus2,
          (J' ⟨t, t.2.1.le, t.2.2⟩).1.1 x = heatFlow t u₀ x +
            (roughFlatJetDuhamel (add_nonneg (ha.trans_le haT).le hτ) b F t).1.1 x) ∧
        ∀ t : Ioc (0 : ℝ) (T + τ), ∀ x : Torus2,
          roughHeatUnweight (add_nonneg (ha.trans_le haT).le hτ) b F t x =
            backgroundFlatForcing S (B t) (J' ⟨t, t.2.1.le, t.2.2⟩).1.1 x := by
  obtain ⟨τ₀, hτ₀, hτ₀₁, hAgree⟩ :=
    exists_backgroundFlatMild_uniform_restart_agrees S hT₀ hB hM
  refine ⟨τ₀, hτ₀, hτ₀₁, ?_⟩
  intro κ b γ T a hκ hT hT₁ hb hTT₀ ha haT u₀ hu₀ f U J hU hJ hForce hJM τ hτ hτL hTτ₀ hTτ₁
  obtain ⟨v, g, hVforce, hVmild, hVagree⟩ :=
    hAgree hκ hT hT₁ hb hTT₀ ha hu₀ f U J hU hJ hForce hJM T τ haT le_rfl hτ hτL hTτ₀
  exact backgroundFlatMild_glue_restart S hκ hT hb ha hu₀ f U J hU hJ hForce haT le_rfl hτ hTτ₁
    v g hVforce hVmild hVagree

end GlueBackground

end YangMillsGlobal

end
