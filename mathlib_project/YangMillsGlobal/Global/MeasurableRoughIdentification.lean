/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.MeasurableRoughSlab
public import YangMillsGlobal.YMFlow.RoughBackgroundJetRecurrence

import YangMillsGlobal.YMFlow.RoughBackgroundNormalizedForce
import YangMillsGlobal.YMFlow.RoughBackgroundRegularity
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothMild
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.Heat.PositiveTimeKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.Cauchy

/-! # Uniqueness of the background DeTurck history -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- Internal (#100; H7 measurable preparation). A classical background DeTurck perturbation
on a time slab, with its time derivative within the slab. -/
@[expose] def IsBackgroundClassicalOn_internal (S : YMHSetting n 𝔤 V) (I : Set ℝ)
    (B u : ℝ → Torus2 → Conn) : Prop :=
  ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2)) (I ×ˢ univ) ∧
    ∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => B s x + u s x)
      (backgroundDeturckRhs S (B t) (u t) x) I t

/-- Internal (#100; H7 measurable preparation). Recover the classical equation from the
physical flat mild certificate, including the terminal time. -/
theorem backgroundClassical_of_roughFlatMild_internal (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Icc 0 T) B)
    {u₀ : TestDual Conn} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    {u : ℝ → Torus2 → Conn} (hu : HasBackgroundRoughFlatMildJet_internal S κ T hT B u₀ u) :
    IsBackgroundClassicalOn_internal S (Ioc 0 T) B u := by
  obtain ⟨U, f, J, _, hU, hMild⟩ := hu
  have hb : κ + 1 / 2 < 1 := by linarith
  let j (s : ℝ) : Torus2 → Conn := (J (projIcc 0 T hT.le s)).1.1
  have hj : EqOn u j (Ioc 0 T) := by
    intro s hs
    funext x
    change u s x = (J (projIcc 0 T hT.le s)).1.1 x
    rw [projIcc_of_mem hT.le (Ioc_subset_Icc_self hs)]
    exact (hMild ⟨s, hs⟩ x).1
  obtain ⟨hSmooth, hTime⟩ := smooth_and_hasDerivWithinAt_backgroundRoughMild_positiveSlab S
    hκ hT hT₁ hb hB.1 hu₀ f U J hU (fun t x => (hMild t x).2.2) (fun t x => by
      rw [roughHeatUnweight, IccExtend_of_mem hT.le f ⟨t.2.1.le, t.2.2⟩]
      exact (hMild t x).2.1)
  refine ⟨hSmooth.congr (fun q hq => congrFun (hj hq.1) _), fun t ht x => ?_⟩
  have hB₂ : ContDiff ℝ 2 (B t ∘ torusProj) :=
    (contDiff_torusLift_slice hB.1 ⟨ht.1.le, ht.2⟩).of_le (by simp)
  have hj₂ : ContDiff ℝ 2 (j t ∘ torusProj) :=
    (contDiff_torusLift_slice (f := j) hSmooth ht).of_le (by simp)
  have hSum := ((hasDerivWithinAt_backgroundYM S hT hB ⟨ht.1.le, ht.2⟩ x).mono
    Ioc_subset_Icc_self).add (hTime t ht x)
  change HasDerivWithinAt (fun s => B s x + j s x)
    (-covDivCurvature S (B t) x + (flatLap (j t) x + backgroundFlatForcing S (B t) (j t) x))
    (Ioc 0 T) t at hSum
  rw [flatLap_add_backgroundFlatForcing_eq S (hB₂.of_le (by simp)) hj₂,
    ← add_assoc, ← backgroundDeturckRhs_eq S hB₂ hj₂, ← hj ht] at hSum
  exact hSum.congr_of_mem (fun s hs => by rw [hj hs]) ht

/-- Internal (#100; H7 measurable preparation). A continuous path vanishing at zero
has arbitrarily small supremum norm on sufficiently short initial intervals. -/
private theorem norm_restrict_initial_le {E : Type*} [NormedAddCommGroup E] {T c : ℝ}
    (hT : 0 ≤ T) (hc : 0 < c) (F : C(Icc (0 : ℝ) T, E))
    (hF : F ⟨0, le_rfl, hT⟩ = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {d : ℝ} (hdT : d ≤ T), d < δ →
      ‖F.comp (⟨fun t => ⟨t, t.2.1, t.2.2.trans hdT⟩,
        continuous_subtype_val.subtype_mk _⟩ : C(Icc (0 : ℝ) d, Icc (0 : ℝ) T))‖ ≤ c := by
  have hExt : Continuous (IccExtend hT F) := F.continuous.Icc_extend'
  have hAt : ContinuousAt (IccExtend hT F) (0 : ℝ) := hExt.continuousAt
  obtain ⟨δ, hδ, hNear⟩ := Metric.continuousAt_iff.mp hAt c hc
  refine ⟨δ, hδ, fun {d} hdT hdδ => (ContinuousMap.norm_le _ hc.le).mpr fun t => ?_⟩
  have ht : dist (t : ℝ) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
    exact t.2.2.trans_lt hdδ
  have h := hNear ht
  rw [IccExtend_left, hF, dist_zero_right,
    IccExtend_of_mem hT F ⟨t.2.1, t.2.2.trans hdT⟩] at h
  exact h.le

/-- Internal (#100; H7 measurable preparation). Two physical flat mild certificates
with the same datum agree on a sufficiently short initial interval. -/
private theorem exists_backgroundRoughFlatMild_initial_eqOn (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Icc 0 T) B)
    {u₀ : TestDual Conn} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    {u v : ℝ → Torus2 → Conn}
    (hu : HasBackgroundRoughFlatMildJet_internal S κ T hT B u₀ u)
    (hv : HasBackgroundRoughFlatMildJet_internal S κ T hT B u₀ v) :
    ∃ d ∈ Ioc 0 T, EqOn u v (Ioc 0 d) := by
  let : NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] Conn) :=
    ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
  let γ := κ / 2
  let b := κ + 1 / 2
  let α := 1 + γ - b
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hγ' : γ ≤ 1 / 2 := by dsimp [γ]; linarith
  have hb : b < 1 := by dsimp [b]; linarith
  have hα : 0 < α := by dsimp [α]; linarith
  have hExp : 2 * γ + 1 / 2 = b := by dsimp [γ, b]; ring
  obtain ⟨N, L, hL, hN₀, hLip, hNeval⟩ :=
    exists_normalizedBackgroundForce S hγ hγ' hT (hB.1.of_le (by simp))
  obtain ⟨J₀, A, hA₀, hAJ, hJ₀⟩ :=
    exists_weighted_flatHeatFirstJetDatum hκ hT.le hT₁ hu₀
  obtain ⟨C, hC, hDuh⟩ := exists_roughFlatJetDuhamelCLM (E := Conn) γ b hγ hb
  obtain ⟨U, f, J, hU₀, hU, hJu⟩ := hu
  obtain ⟨W, g, K, hW₀, hW, hKv⟩ := hv
  obtain ⟨δ₁, hδ₁, hSmallA⟩ :=
    norm_restrict_initial_le hT.le (by norm_num : (0 : ℝ) < 1 / 2) A hA₀
  obtain ⟨δ₂, hδ₂, hSmallU⟩ := norm_restrict_initial_le hT.le zero_lt_one U hU₀
  obtain ⟨δ₃, hδ₃, hSmallW⟩ := norm_restrict_initial_le hT.le zero_lt_one W hW₀
  have hSmall : ∀ᶠ t : ℝ in 𝓝[>] 0, C * t ^ α * L < 1 / 2 := by
    have hc : Continuous (fun t : ℝ => C * t ^ α * L) :=
      ((Real.continuous_rpow_const hα.le).const_mul C).mul_const L
    have hLim : Tendsto (fun t : ℝ => C * t ^ α * L) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.zero_rpow hα.ne', mul_zero, zero_mul] using
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hLim.eventually_lt_const (by norm_num)
  let D := min T (min (δ₁ / 2) (min (δ₂ / 2) (δ₃ / 2)))
  have hD : 0 < D :=
    lt_min hT (lt_min (half_pos hδ₁) (lt_min (half_pos hδ₂) (half_pos hδ₃)))
  have hWindow : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 D := Ioc_mem_nhdsGT hD
  obtain ⟨d, hd, hCd⟩ := (hWindow.and hSmall).exists
  have hdT : d ≤ T := hd.2.trans (min_le_left ..)
  have hd₁ : d < δ₁ := (hd.2.trans ((min_le_right ..).trans (min_le_left ..))).trans_lt
    (half_lt_self hδ₁)
  have hd₂ : d < δ₂ := (hd.2.trans ((min_le_right ..).trans
    ((min_le_right ..).trans (min_le_left ..)))).trans_lt (half_lt_self hδ₂)
  have hd₃ : d < δ₃ := (hd.2.trans ((min_le_right ..).trans
    ((min_le_right ..).trans (min_le_right ..)))).trans_lt (half_lt_self hδ₃)
  let I := Icc (0 : ℝ) d
  let incl : C(I, Icc (0 : ℝ) T) :=
    ⟨fun t => ⟨t, t.2.1, t.2.2.trans hdT⟩, continuous_subtype_val.subtype_mk _⟩
  let N' : C(I × TorusJetFields Conn, C(Torus2, Conn)) :=
    N.comp ⟨fun p => (incl p.1, p.2),
      (incl.continuous.comp continuous_fst).prodMk continuous_snd⟩
  obtain ⟨Q, hQ, hQeval⟩ := hDuh hd.1.le (hdT.trans hT₁)
  have hQL := (mul_le_mul_of_nonneg_right hQ hL).trans hCd.le
  have hA : ‖A.comp incl‖ ≤ 1 / 2 := hSmallA hdT hd₁
  let : CompleteSpace (TorusJetFields Conn) :=
    CompleteSpace.prod (α := C(Torus2, Conn))
      (β := C(Torus2, (Fin 2 → ℝ) →L[ℝ] Conn))
  obtain ⟨Z, _, hUni⟩ :=
    existsUnique_slabMildPath_of_lipschitz zero_le_one hL Q (A.comp incl) N'
      (fun t => hN₀ (incl t)) (fun t => hLip (incl t))
      (by rw [mul_one]; exact (add_le_add hA hQL).trans (by norm_num))
      (hQL.trans_lt (by norm_num))
  have hFixed (P : C(Icc (0 : ℝ) T, TorusJetFields Conn))
      (F : C(Icc (0 : ℝ) T, C(Torus2, Conn))) (G : Icc (0 : ℝ) T → torusC1Submodule Conn)
      (hP₀ : P ⟨0, le_rfl, hT.le⟩ = 0)
      (hP : ∀ t : Icc (0 : ℝ) T, P t = roughJetWeight γ t (G t))
      (hPhys : ∀ (t : Ioc (0 : ℝ) T) x,
        ((t : ℝ) ^ (-b) • F ⟨t, t.2.1.le, t.2.2⟩) x =
          backgroundFlatForcing S (B t) (G ⟨t, t.2.1.le, t.2.2⟩).1.1 x)
      (hVal : ∀ (t : Ioc (0 : ℝ) T) x, (G ⟨t, t.2.1.le, t.2.2⟩).1.1 x =
        heatFlow t u₀ x + (roughFlatJetDuhamel hT.le b F t).1.1 x) :
      P.comp incl = A.comp incl + Q (N'.comp ((ContinuousMap.id _).prodMk (P.comp incl))) := by
    let G' := N.comp ((ContinuousMap.id _).prodMk P)
    let E := {s | IccExtend hT.le F s = IccExtend hT.le G' s}
    have hClosed : IsClosed E := isClosed_eq F.continuous.Icc_extend' G'.continuous.Icc_extend'
    have hOpen : Ioo 0 T ⊆ E := by
      intro s hs
      have hs' := Ioo_subset_Icc_self hs
      change IccExtend hT.le F s = IccExtend hT.le G' s
      rw [IccExtend_of_mem hT.le F hs', IccExtend_of_mem hT.le G' hs']
      apply ContinuousMap.ext
      intro x
      change F ⟨s, hs'⟩ x = N (⟨s, hs'⟩, P ⟨s, hs'⟩) x
      rw [hP, hNeval _ hs.1, hExp, ← hPhys ⟨s, hs.1, hs.2.le⟩ x,
        ContinuousMap.smul_apply, smul_smul, ← Real.rpow_add hs.1, add_neg_cancel,
        Real.rpow_zero, one_smul]
    have hSame : Icc 0 T ⊆ E := by
      simpa only [closure_Ioo hT.ne] using hClosed.closure_subset_iff.mpr hOpen
    have hForce : F.comp incl = N'.comp ((ContinuousMap.id _).prodMk (P.comp incl)) := by
      apply ContinuousMap.ext
      intro t
      have he : IccExtend hT.le F (incl t : ℝ) = IccExtend hT.le G' (incl t : ℝ) :=
        hSame (incl t).2
      rw [IccExtend_of_mem hT.le F (incl t).2, IccExtend_of_mem hT.le G' (incl t).2] at he
      exact he
    rw [← hForce]
    apply ContinuousMap.ext
    intro t
    change P (incl t) = A (incl t) + Q (F.comp incl) t
    rw [hQeval, roughFlatJetDuhamel_comp_Icc_initialWindow hT.le hd.1.le hdT F t]
    rcases t.2.1.eq_or_lt with ht | ht
    · have ht₀ : incl t = ⟨0, le_rfl, hT.le⟩ := Subtype.ext ht.symm
      rw [ht₀, hP₀, hA₀, ← ht, roughFlatJetDuhamel, intervalIntegral.integral_same]
      simp [roughJetWeight]
      rfl
    · have hJet : G (incl t) = J₀ (incl t) + roughFlatJetDuhamel hT.le b F t := by
        apply torusC1_ext_value
        intro x
        change (G (incl t)).1.1 x = (J₀ (incl t)).1.1 x +
          (roughFlatJetDuhamel hT.le b F t).1.1 x
        rw [hJ₀ (incl t) ht]
        exact hVal ⟨t, ht, t.2.2.trans hdT⟩ x
      rw [hP, hAJ, hJet]
      apply Prod.ext
      · change _ • (_ + _) = _
        exact smul_add _ _ _
      · apply ContinuousMap.ext
        intro x
        apply ContinuousLinearMap.ext
        intro y
        change ((t : ℝ) ^ (γ + 1 / 2)) •
          ((J₀ (incl t)).1.2 x y + (roughFlatJetDuhamel hT.le b F t).1.2 x y) = _
        exact smul_add _ _ _
  have hUeq := hUni (U.comp incl) ⟨hSmallU hdT hd₂, hFixed U f J hU₀ hU
    (fun t x => (hJu t x).2.1) (fun t x => (hJu t x).2.2)⟩
  have hWeq := hUni (W.comp incl) ⟨hSmallW hdT hd₃, hFixed W g K hW₀ hW
    (fun t x => (hKv t x).2.1) (fun t x => (hKv t x).2.2)⟩
  refine ⟨d, ⟨hd.1, hdT⟩, fun t ht => ?_⟩
  let s : I := ⟨t, ht.1.le, ht.2⟩
  have hEq := congrArg (fun z : C(I, TorusJetFields Conn) => z s) (hUeq.trans hWeq.symm)
  change U (incl s) = W (incl s) at hEq
  rw [hU, hW] at hEq
  funext x
  rw [(hJu ⟨t, ht.1, ht.2.trans hdT⟩ x).1, (hKv ⟨t, ht.1, ht.2.trans hdT⟩ x).1]
  have hValue := congrArg (fun z : TorusJetFields Conn => z.1 x) hEq
  change (t ^ γ) • (J (incl s)).1.1 x = (t ^ γ) • (K (incl s)).1.1 x at hValue
  exact smul_right_injective Conn (Real.rpow_pos_of_pos ht.1 _).ne' hValue

/-- Internal (#100; H7 measurable preparation). Lift a continuous pointwise
velocity on a compact time slab to a derivative in the continuous-map norm. -/
private theorem hasDerivAt_slab_map_of_eval {a b : ℝ} {P D : ℝ → C(Torus2, Conn)}
    (hP : ContinuousOn P (Icc a b)) (hD : Continuous D)
    (hd : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => P s x) (D r x) r)
    {r : ℝ} (hr : r ∈ Ioo a b) : HasDerivAt P (D r) r := by
  have hp := intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable a r)
    hD.aestronglyMeasurable.stronglyMeasurableAtFilter hD.continuousAt
  refine (hp.const_add (P a)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  apply ContinuousMap.ext
  intro x
  let ev : C(Torus2, Conn) →L[ℝ] Conn := ContinuousMap.evalCLM ℝ x
  have hc := ev.continuous.comp_continuousOn (hP.mono (Icc_subset_Icc_right ht.2.le))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hc
    (fun q hq => hd q ⟨hq.1, hq.2.trans ht.2⟩ x)
    ((ev.continuous.comp hD).intervalIntegrable a t)
  change (∫ q in a..t, ev (D q)) = P t x - P a x at hi
  rw [ev.intervalIntegral_comp_comm (hD.intervalIntegrable a t)] at hi
  change P t x = P a x + ev (∫ q in a..t, D q)
  rw [hi]
  abel

/-- Internal (#100; H7 measurable preparation). A classical background DeTurck
path satisfies the flat first-jet restart equation on each closed short window. -/
private theorem backgroundClassical_jet_restart (S : YMHSetting n 𝔤 V)
    {a b m ℓ : ℝ} (hab : a < b) (ham : a ≤ m) (hℓ : 0 ≤ ℓ) (hend : m + ℓ ≤ b)
    (hℓ₁ : ℓ ≤ 1) {B u : ℝ → Torus2 → Conn}
    (hB : IsYMFlowOn S (Icc a b) B) (hu : IsBackgroundClassicalOn_internal S (Icc a b) B u)
    (J : C(Icc a b, torusC1Submodule Conn)) (F : C(Icc a b, C(Torus2, Conn)))
    (hJ : ∀ t x, (J t).1.1 x = u t x)
    (hF : ∀ t x, F t x = backgroundFlatForcing S (B t) (u t) x) :
    let shift : C(Icc (0 : ℝ) ℓ, Icc a b) :=
      ⟨fun s => ⟨m + s, ham.trans (le_add_of_nonneg_right s.2.1),
        (add_le_add le_rfl s.2.2).trans hend⟩,
        (continuous_const.add continuous_subtype_val).subtype_mk _⟩
    ∀ s : Icc (0 : ℝ) ℓ,
      J (shift s) = flatHeatC1 (s : ℝ) (J ⟨m, ham, by linarith⟩) +
        roughFlatJetDuhamel hℓ 0 (F.comp shift) s := by
  intro shift s
  let : NormedSpace ℝ (torusC1Submodule Conn) := instNormedSpaceTorusC1
  have hm : m ∈ Icc a b := ⟨ham, by linarith⟩
  rcases s.2.1.eq_or_lt with hz | hs
  · have hz' : (s : ℝ) = 0 := hz.symm
    have he : shift s = ⟨m, hm⟩ := Subtype.ext (by change m + (s : ℝ) = m; rw [hz', add_zero])
    rw [he, hz', flatHeatC1_zero, roughFlatJetDuhamel, intervalIntegral.integral_same, add_zero]
  have hValue : Continuous (fun j : torusC1Submodule Conn => j.1.1) :=
    continuous_fst.comp continuous_subtype_val
  let U₀ : C(Icc a b, C(Torus2, Conn)) :=
    ⟨fun t => (J t).1.1, hValue.comp J.continuous⟩
  let U := IccExtend hab.le U₀
  let G := IccExtend hab.le F
  have hU : Continuous U := U₀.continuous.Icc_extend'
  have hG : Continuous G := F.continuous.Icc_extend'
  have hUval (t : ℝ) (ht : t ∈ Icc a b) : (U t : Torus2 → Conn) = u t := by
    funext x
    change IccExtend hab.le U₀ t x = u t x
    rw [IccExtend_of_mem hab.le U₀ ht]
    exact hJ ⟨t, ht⟩ x
  have hGval (t : ℝ) (ht : t ∈ Icc a b) (x : Torus2) :
      G t x = backgroundFlatForcing S (B t) (u t) x := by
    change IccExtend hab.le F t x = _
    rw [IccExtend_of_mem hab.le F ht]
    exact hF ⟨t, ht⟩ x
  have hLap : Continuous (fun p : Icc a b × Torus2 => flatLap (u p.1) p.2) := by
    have hTerm (j : Fin 2) :
        Continuous (fun p : Icc a b × Torus2 =>
          torusPartial j (torusPartial j (u p.1)) p.2) := by
      have h₁ := contDiffOn_torusPartial_lift (f := u) hab (m := 1) (hu.1.of_le (by simp)) j
      exact continuous_torusLift_slab (f := fun t => torusPartial j (torusPartial j (u t)))
        (contDiffOn_torusPartial_lift (f := fun t => torusPartial j (u t)) hab (m := 0)
          (by simpa only [zero_add] using h₁) j).continuousOn
    exact continuous_finsetSum _ (fun j _ => hTerm j)
  let Δ : C(Icc a b, C(Torus2, Conn)) :=
    (⟨_, hLap⟩ : C(Icc a b × Torus2, Conn)).curry
  let D (t : ℝ) := IccExtend hab.le Δ t + G t
  have hD : Continuous D := Δ.continuous.Icc_extend'.add hG
  have hDval (t : ℝ) (ht : t ∈ Icc a b) (x : Torus2) :
      D t x = flatLap (u t) x + G t x := by
    change (IccExtend hab.le Δ t + G t) x = _
    rw [ContinuousMap.add_apply, IccExtend_of_mem hab.le Δ ht]
    rfl
  have hsp (t : ℝ) (ht : t ∈ Icc a b) : ContDiff ℝ 2 (u t ∘ torusProj) :=
    (contDiff_torusLift_slice (f := u) hu.1 ht).of_le (by simp)
  have hd (t : ℝ) (ht : t ∈ Ioo a b) (x : Torus2) :
      HasDerivAt (fun r => U r x) (D t x) t := by
    have hti := Ioo_subset_Icc_self ht
    have hn := Icc_mem_nhds ht.1 ht.2
    have hB₂ : ContDiff ℝ 2 (B t ∘ torusProj) :=
      (contDiff_torusLift_slice hB.1 hti).of_le (by simp)
    have h := ((hu.2 t hti x).hasDerivAt hn).sub
      ((hasDerivWithinAt_YMFlow_Icc S hab hB hti x).hasDerivAt hn)
    have hForce := flatLap_add_backgroundFlatForcing_eq S (hB₂.of_le (by simp)) (hsp t hti) x
    rw [backgroundDeturckRhs_eq S hB₂ (hsp t hti), add_assoc, ← hForce,
      add_sub_cancel_left] at h
    rw [hDval t hti x, hGval t hti x]
    apply h.congr_of_eventuallyEq
    filter_upwards [hn] with r hr
    change U r x = B r x + u r x - B r x
    rw [hUval r hr, add_sub_cancel_left]
  have hms : m ≤ m + (s : ℝ) := le_add_of_nonneg_right s.2.1
  have ht : m + (s : ℝ) ≤ b := (add_le_add le_rfl s.2.2).trans hend
  have hmem (r : ℝ) (hr : r ∈ Ioo m (m + (s : ℝ))) : r ∈ Ioo a b :=
    ⟨ham.trans_lt hr.1, hr.2.trans_le ht⟩
  have hDu := flatHeatEvolution_duhamel (u := U) (v := D) (F := G) hms hU.continuousOn
    hG.continuousOn (fun r hr => hasDerivAt_slab_map_of_eval hU.continuousOn hD hd (hmem r hr))
    (fun r hr => by
      rw [hUval r (Ioo_subset_Icc_self (hmem r hr))]
      exact hsp r (Ioo_subset_Icc_self (hmem r hr))) (fun r hr x => by
      have hi := Ioo_subset_Icc_self (hmem r hr)
      rw [hDval r hi, hUval r hi]
      rfl)
  change IccExtend hab.le U₀ (shift s : ℝ) = _ at hDu
  rw [IccExtend_of_mem hab.le U₀ (shift s).2, add_sub_cancel_left] at hDu
  have hUm : U m = (J ⟨m, hm⟩).1.1 := IccExtend_of_mem hab.le U₀ hm
  rw [hUm] at hDu
  apply torusC1ValueCLM_injective (E := Conn)
  rw [map_add]
  simp only [torusC1ValueCLM_apply, flatHeatC1_value]
  rw [roughFlatJetDuhamel_value_eq_integral hℓ hℓ₁ (by norm_num : (0 : ℝ) < 1)
    (F.comp shift) ⟨hs, s.2.2⟩]
  change U₀ (shift s) = flatHeatEvolution (Real.toNNReal (s : ℝ)) (J ⟨m, hm⟩).1.1 + _
  rw [hDu]
  congr 1
  let g (r : ℝ) := flatHeatOperator (m + (s : ℝ) - r) (G r)
  change (∫ r in m..m + (s : ℝ), g r) =
    ∫ r in 0..(s : ℝ),
      flatHeatOperator ((s : ℝ) - r) (roughHeatUnweight hℓ 0 (F.comp shift) r)
  rw [← show (∫ r in 0..(s : ℝ), g (m + r)) = ∫ r in m..m + (s : ℝ), g r by
    simpa only [add_zero] using
      intervalIntegral.integral_comp_add_left (a := 0) (b := (s : ℝ)) (f := g) m]
  apply intervalIntegral.integral_congr_Ioo_of_le s.2.1
  intro r hr
  let p : Icc (0 : ℝ) ℓ := ⟨r, hr.1.le, hr.2.le.trans s.2.2⟩
  change flatHeatOperator (m + (s : ℝ) - (m + r)) (IccExtend hab.le F (m + r)) =
    flatHeatOperator ((s : ℝ) - r) (roughHeatUnweight hℓ 0 (F.comp shift) r)
  have hp : m + r ∈ Icc a b := (shift p).2
  rw [add_sub_add_left_eq_sub, IccExtend_of_mem hab.le F hp, roughHeatUnweight,
    neg_zero, Real.rpow_zero, one_smul, IccExtend_of_mem hℓ (F.comp shift) p.2]
  rfl

/-- Internal (#100; H7 measurable preparation). Positive-time uniqueness for the
background DeTurck equation. -/
theorem backgroundClassical_eqOn_positiveSlab_internal (S : YMHSetting n 𝔤 V)
    {a b : ℝ} (_ha : 0 < a) (hab : a ≤ b)
    {B u v : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Icc a b) B)
    (hu : IsBackgroundClassicalOn_internal S (Icc a b) B u)
    (hv : IsBackgroundClassicalOn_internal S (Icc a b) B v)
    (hleft : u a = v a) : EqOn u v (Icc a b) := by
  rcases hab.eq_or_lt with rfl | hab'
  · simpa only [Icc_self, eqOn_singleton] using hleft
  let J := torusC1SlabOfContDiffOn hab' (f := u) (hu.1.of_le (by simp))
  let K := torusC1SlabOfContDiffOn hab' (f := v) (hv.1.of_le (by simp))
  have hJ (t : Icc a b) (x : Torus2) : (J t).1.1 x = u t x :=
    torusC1SlabOfContDiffOn_apply hab' _ t x
  have hK (t : Icc a b) (x : Torus2) : (K t).1.1 x = v t x :=
    torusC1SlabOfContDiffOn_apply hab' _ t x
  let B' (s : ℝ) := B (a + s)
  have hB' : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B' p.1 (torusProj p.2))
      (Icc 0 (b - a) ×ˢ univ) := by
    have hShift : ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => (a + p.1, p.2)) :=
      (contDiff_const.add contDiff_fst).prodMk contDiff_snd
    refine (hB.1.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).comp hShift.contDiffOn ?_
    intro p hp
    exact ⟨⟨le_add_of_nonneg_right hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩
  let M := max ‖J‖ ‖K‖
  have hM : 0 ≤ M := (norm_nonneg J).trans (le_max_left ..)
  obtain ⟨δ, hδ, hδ₁, hRestart⟩ :=
    exists_backgroundFlatMild_restart S (sub_pos.mpr hab') hB' M hM
  obtain ⟨_, _, hFfamily⟩ := exists_backgroundFlatForcing_restartFamily S
    (sub_pos.mpr hab') hB' M
  obtain ⟨N, _, _, hNeq⟩ := hFfamily (t₁ := 0) (τ := b - a) le_rfl (by rw [zero_add])
  let time : C(Icc a b, Icc (0 : ℝ) (b - a)) :=
    ⟨fun t => ⟨(t : ℝ) - a, sub_nonneg.mpr t.2.1, sub_le_sub_right t.2.2 a⟩,
      (continuous_subtype_val.sub continuous_const).subtype_mk _⟩
  let force (P : C(Icc a b, torusC1Submodule Conn)) := N.comp (time.prodMk P)
  have hForce (P : C(Icc a b, torusC1Submodule Conn)) (t : Icc a b) (x : Torus2) :
      force P t x = backgroundFlatForcing S (B t) (P t).1.1 x := by
    change N (time t, P t) x = _
    rw [hNeq, zero_add]
    change backgroundFlatForcing S (B (a + ((t : ℝ) - a))) (P t).1.1 x = _
    rw [add_sub_cancel]
  let A := {r : ℝ | IccExtend hab J r = IccExtend hab K r}
  have hA : IsClosed A := isClosed_eq J.continuous.Icc_extend' K.continuous.Icc_extend'
  have hmem (r : ℝ) (hr : r ∈ Icc a b) : r ∈ A ↔ J ⟨r, hr⟩ = K ⟨r, hr⟩ := by
    change IccExtend hab J r = IccExtend hab K r ↔ _
    rw [IccExtend_of_mem hab J hr, IccExtend_of_mem hab K hr]
  have hOn : Icc a b ⊆ A := by
    apply (hA.inter isClosed_Icc).Icc_subset_of_forall_exists_gt
    · apply (hmem a ⟨le_rfl, hab⟩).2
      exact torusC1_ext_value fun x => by rw [hJ, hK, hleft]
    intro m hm y hy
    have hmab : m ∈ Icc a b := ⟨hm.2.1, hm.2.2.le⟩
    let ℓ := min δ (min (b - m) (y - m))
    have hℓ : 0 < ℓ := lt_min hδ (lt_min (sub_pos.mpr hm.2.2) (sub_pos.mpr hy))
    have hℓδ : ℓ ≤ δ := min_le_left ..
    have hend : m + ℓ ≤ b := by
      have h : ℓ ≤ b - m := (min_le_right ..).trans (min_le_left ..)
      linarith
    have hendy : m + ℓ ≤ y := by
      have h : ℓ ≤ y - m := (min_le_right ..).trans (min_le_right ..)
      linarith
    let shift : C(Icc (0 : ℝ) ℓ, Icc a b) :=
      ⟨fun s => ⟨m + s, hm.2.1.trans (le_add_of_nonneg_right s.2.1),
        (add_le_add le_rfl s.2.2).trans hend⟩,
        (continuous_const.add continuous_subtype_val).subtype_mk _⟩
    have hStart : J ⟨m, hmab⟩ = K ⟨m, hmab⟩ := (hmem m hmab).1 hm.1
    have hJ₀ : ‖J ⟨m, hmab⟩‖ ≤ M := (J.norm_coe_le_norm _).trans (le_max_left ..)
    obtain ⟨P, F, _, _, _, hUni⟩ := hRestart (t₁ := m - a) (sub_nonneg.mpr hm.2.1)
      hℓ.le hℓδ (by linarith) (J ⟨m, hmab⟩) hJ₀
    have hBall (p : C(Icc a b, torusC1Submodule Conn)) (hp : ‖p‖ ≤ M) :
        ‖p.comp shift‖ ≤ M + 1 :=
      (ContinuousMap.norm_le _ (by linarith)).2 fun s =>
        ((p.norm_coe_le_norm (shift s)).trans hp).trans (by linarith)
    have hPhysical (p : C(Icc a b, torusC1Submodule Conn)) (s : Icc (0 : ℝ) ℓ)
        (x : Torus2) : (force p).comp shift s x =
        backgroundFlatForcing S (B' (m - a + s)) ((p.comp shift s).1.1) x := by
      change force p (shift s) x = backgroundFlatForcing S (B (a + (m - a + (s : ℝ))))
        (p (shift s)).1.1 x
      rw [hForce, show a + (m - a + (s : ℝ)) = m + (s : ℝ) by ring]
      rfl
    have hMildU := backgroundClassical_jet_restart S hab' hm.2.1 hℓ.le hend
      (hℓδ.trans hδ₁) hB hu J (force J) hJ (fun t x => by
        rw [hForce, show ((J t).1.1 : Torus2 → Conn) = u t from funext (hJ t)])
    have hMildV := backgroundClassical_jet_restart S hab' hm.2.1 hℓ.le hend
      (hℓδ.trans hδ₁) hB hv K (force K) hK (fun t x => by
        rw [hForce, show ((K t).1.1 : Torus2 → Conn) = v t from funext (hK t)])
    have hUeq := hUni (J.comp shift) ((force J).comp shift) (hBall J (le_max_left ..))
      (hPhysical J) (fun s => hMildU s)
    have hVeq := hUni (K.comp shift) ((force K).comp shift) (hBall K (le_max_right ..))
      (hPhysical K) (fun s => (hMildV s).trans (by rw [hStart]))
    refine ⟨m + ℓ, ?_, lt_add_of_pos_right m hℓ, hendy⟩
    apply (hmem (m + ℓ) ⟨hm.2.1.trans (le_add_of_nonneg_right hℓ.le), hend⟩).2
    exact congrArg (fun p : C(Icc (0 : ℝ) ℓ, torusC1Submodule Conn) =>
      p ⟨ℓ, hℓ.le, le_rfl⟩) (hUeq.trans hVeq.symm)
  intro t ht
  have he := (hmem t ht).1 (hOn ht)
  funext x
  rw [← hJ ⟨t, ht⟩ x, ← hK ⟨t, ht⟩ x, he]

/-- Internal (#100; H7 measurable preparation). Same-equation identification
available once the first-exit flat history is exposed. -/
theorem backgroundRoughFlatMild_eqOn_internal (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Icc 0 T) B)
    {u₀ : TestDual Conn} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    {u v : ℝ → Torus2 → Conn}
    (hu : HasBackgroundRoughFlatMildJet_internal S κ T hT B u₀ u)
    (hv : HasBackgroundRoughFlatMildJet_internal S κ T hT B u₀ v) : EqOn u v (Ioc 0 T) := by
  obtain ⟨d, hd, hshort⟩ :=
    exists_backgroundRoughFlatMild_initial_eqOn S hκ hκ' hT hT₁ hB hu₀ hu hv
  have hsub : Icc d T ⊆ Ioc 0 T := fun _ hs => ⟨hd.1.trans_le hs.1, hs.2⟩
  have hClass (w : ℝ → Torus2 → Conn)
      (hw : HasBackgroundRoughFlatMildJet_internal S κ T hT B u₀ w) :
      IsBackgroundClassicalOn_internal S (Icc d T) B w := by
    obtain ⟨hSmooth, hTime⟩ := backgroundClassical_of_roughFlatMild_internal
      S hκ hκ' hT hT₁ hB hu₀ hw
    exact ⟨hSmooth.mono (prod_mono_left hsub), fun t ht x => (hTime t (hsub ht) x).mono hsub⟩
  have hBsub : Icc d T ⊆ Icc 0 T := hsub.trans Ioc_subset_Icc_self
  have hB' : IsYMFlowOn S (Icc d T) B :=
    ⟨hB.1.mono (prod_mono_left hBsub), fun t ht => hB.2 t (interior_mono hBsub ht)⟩
  have htail := backgroundClassical_eqOn_positiveSlab_internal S hd.1 hd.2
    hB' (hClass u hu) (hClass v hv)
    (hshort ⟨hd.1, le_rfl⟩)
  intro t ht
  rcases le_total t d with htd | hdt
  · exact hshort ⟨ht.1, htd⟩
  · exact htail ⟨hdt, ht.2⟩

/-- Internal (#100; H7 measurable preparation). Restrict a physical flat mild
certificate to a shorter closed time slab. -/
private theorem restrict_backgroundRoughFlatMildJet (S : YMHSetting n 𝔤 V)
    {κ d T : ℝ} (hd : 0 < d) (hT : 0 < T) (hdT : d ≤ T)
    {B u : ℝ → Torus2 → Conn} {u₀ : TestDual Conn}
    (hu : HasBackgroundRoughFlatMildJet_internal S κ T hT B u₀ u) :
    HasBackgroundRoughFlatMildJet_internal S κ d hd B u₀ u := by
  obtain ⟨U, f, J, hU₀, hU, hMild⟩ := hu
  let incl : C(Icc (0 : ℝ) d, Icc (0 : ℝ) T) :=
    ⟨fun t => ⟨t, t.2.1, t.2.2.trans hdT⟩, continuous_subtype_val.subtype_mk _⟩
  refine ⟨U.comp incl, f.comp incl, J ∘ incl, hU₀, fun t => hU (incl t), ?_⟩
  intro t x
  let qt : Icc (0 : ℝ) d := ⟨t, t.2.1.le, t.2.2⟩
  have h := hMild ⟨t, t.2.1, t.2.2.trans hdT⟩ x
  refine ⟨h.1, h.2.1, ?_⟩
  change (J (incl qt)).1.1 x =
    heatFlow t u₀ x + (roughFlatJetDuhamel hd.le (κ + 1 / 2) (f.comp incl) t).1.1 x
  rw [show roughFlatJetDuhamel hd.le (κ + 1 / 2) (f.comp incl) t =
      roughFlatJetDuhamel hT.le (κ + 1 / 2) f t from
    roughFlatJetDuhamel_comp_Icc_initialWindow hT.le hd.le hdT f qt]
  exact h.2.2

local notation "UnitSlab" => Icc (0 : ℝ) 1

/-- Internal (#100; H7 measurable preparation). The measurable flat mild
solution agrees through its terminal slice with the first-exit witness on the cap.
The same witness carries the closed-cap trace, covariant remainder, and running jet bounds. -/
theorem exists_measurable_backgroundDeturck_roughMild_identified_internal
    {P : Type*} [mP : MeasurableSpace P] (S : YMHSetting n 𝔤 V)
    {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (T₀ : P → ℝ) (hT₀ : ∀ p, 0 < T₀ p) (hT₁ : ∀ p, T₀ p ≤ 1)
    (hTm : Measurable T₀)
    {B : P → ℝ → Torus2 → Conn} (hB : ∀ p, IsYMFlowOn S (Icc 0 (T₀ p)) (B p))
    (hBm : ∀ (r : UnitSlab) x, Measurable[mP, borel Conn] fun p => B p (T₀ p * r) x)
    {u₀ : P → TestDual Conn} (hu₀ : ∀ p, u₀ p ∈ negHolderSpace (-κ))
    (hu₀m : ∀ φ, Measurable[mP, borel Conn] fun p => u₀ p φ) :
    ∃ Cstar : ℝ, 0 ≤ Cstar ∧
      ∃ (T : P → ℝ) (U : P → C(UnitSlab, TorusJetFields Conn))
        (f : P → C(UnitSlab, C(Torus2, Conn))) (W : P → ℝ → TestDual Conn)
        (u : P → ℝ → Torus2 → Conn),
        Measurable T ∧ Measurable U ∧ Measurable f ∧
        (∀ φ, Measurable[mP.prod inferInstance, borel Conn] fun z : P × ℝ => W z.1 z.2 φ) ∧
        ∀ p, ∃ hT : T p ∈ Ioc (0 : ℝ) (T₀ p),
          HasBackgroundRoughFlatMildJet_internal S κ (T p) hT.1 (B p) (u₀ p) (u p) ∧
          IsContNegHolderOn (-κ) (Icc 0 (T p)) (W p) ∧ W p 0 = u₀ p ∧
          (∀ t ∈ Ioc 0 (T p), IsRepresentedBy (W p t) (u p t)) ∧
          (∀ (r : UnitSlab) x,
            (U p r).1 x = (T p * (r : ℝ)) ^ (κ / 2) • u p (T p * (r : ℝ)) x) ∧
          ∀ {q : ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn},
            IsCovHeatKernelCurv S S.bracket (T₀ p) (B p) q →
          ∀ {v : ℝ → Torus2 → Conn},
            IsCovHeatPropagationCurv S S.bracket κ (T₀ p) (B p) (u₀ p) v →
          ∀ {C₀ Kv : ℝ}, 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ → 0 < Kv →
          (∀ t ∈ Ioc 0 (T₀ p), ∀ x, t ^ (κ / 2) * ‖v t x‖ ≤ Kv) →
          (∀ t ∈ Ioc 0 (T₀ p), ∀ x, t ^ ((1 + κ) / 2) *
            ‖covariantGradientOneForm S.bracket (B p t) (v t) x‖ ≤ Kv) →
          (∀ t ∈ Ioc 0 (T₀ p), ∀ x, t ^ (1 + κ / 2) *
            ‖covariantHessianOneForm S.bracket (B p t) (v t) x‖ ≤ Kv) →
          (Cstar + 1) * (gronwallPertLoss S C₀ (T₀ p) (B p) 2).toReal *
            (T₀ p) ^ ((1 - κ) / 2) * Kv ≤ 1 / 10000 →
            let I := Icc (0 : ℝ) (T₀ p)
            ∃ (w : ℝ → C(Torus2, Conn)) (Wcap : ℝ → TestDual Conn) (G : ℝ → C(Torus2, Conn))
              (A : C(I, C(Torus2, Conn))) (D : C(I, C(Torus2, OneFormVal Conn)))
              (H : C(I, C(Torus2, OneFormVal (OneFormVal Conn)))) (X : C(I, ℝ)),
              HasBackgroundRoughFlatMildJet_internal S κ (T₀ p) (hT₀ p) (B p) (u₀ p)
                (fun t => w t) ∧
              EqOn (u p) (fun t => w t) (Ioc 0 (T p)) ∧
              (∀ t ∈ Ioc 0 (T₀ p), ∀ x : Torus2,
                let R := 12 * (Cstar * (gronwallPertLoss S C₀ (T₀ p) (B p) 2).toReal) *
                  t ^ ((1 - κ) / 2) * Kv ^ 2
                t ^ (κ / 2) * ‖w t x - v t x‖ ≤ R ∧
                t ^ ((1 + κ) / 2) *
                  ‖covariantGradientOneForm S.bracket (B p t) (fun y => w t y - v t y) x‖ ≤ R ∧
                t ^ (κ / 2) * (t *
                  ‖covariantHessianOneForm S.bracket (B p t) (fun y => w t y - v t y) x‖) ≤ R) ∧
              ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => w z.1 (torusProj z.2))
                (Ioc 0 (T₀ p) ×ˢ univ) ∧
              (∀ t ∈ Ioc 0 (T₀ p), ∀ x, HasDerivWithinAt (fun s => B p s x + w s x)
                (backgroundDeturckRhs S (B p t) (w t) x) (Ioc 0 (T₀ p)) t) ∧
              X ⟨0, le_rfl, (hT₀ p).le⟩ = 0 ∧ (∀ t, 0 ≤ X t) ∧
              (∀ (t : I) (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
                let z : I := ⟨s, hs.1, hs.2.trans t.2.2⟩
                ‖(A z, D z, H z)‖ ≤ X t) ∧
              (∀ (t : I) {M : ℝ}, 0 ≤ M →
                (∀ (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
                  let z : I := ⟨s, hs.1, hs.2.trans t.2.2⟩
                  ‖(A z, D z, H z)‖ ≤ M) → X t ≤ M) ∧
              (∀ (s : I), 0 < (s : ℝ) → ∀ x,
                A s x = (s : ℝ) ^ (κ / 2) • w s x ∧
                (∀ i j, D s x i j = (s : ℝ) ^ ((1 + κ) / 2) •
                  covD S.bracket (B p s) j (fun y => w s y i) x) ∧
                ∀ i j k, H s x i j k = (s : ℝ) ^ (1 + κ / 2) •
                  covariantHessianOneForm S.bracket (B p s) (w s) x i j k) ∧
              IsContNegHolderOn (-κ) I Wcap ∧ Wcap 0 = u₀ p ∧
              ContinuousOn G (Ioc 0 (T₀ p)) ∧
              IntervalIntegrable (fun s => ‖G s‖) volume 0 (T₀ p) ∧
              (∀ s ∈ Ioc 0 (T₀ p), ∀ x,
                G s x = backgroundDeturckForce S (B p s) (w s) x) ∧
              (∀ t ∈ Ioc 0 (T₀ p), IsRepresentedBy (Wcap t) (w t) ∧
                ContDiff ℝ 2 (w t ∘ torusProj) ∧ ∀ x,
                  w t x - v t x = ∫ s in 0..t, ∫ y, q s y t x (G s y)) ∧
              ∀ (t : ℝ) (ht : t ∈ I), X ⟨t, ht⟩ < 2 * Kv ∧
                (Cstar * (gronwallPertLoss S C₀ (T₀ p) (B p) 2).toReal) *
                  (t ^ ((1 - κ) / 2) * X ⟨t, ht⟩ ^ 2 +
                    (t ^ ((1 - κ) / 2)) ^ 2 * X ⟨t, ht⟩ ^ 3) ≤
                  12 * (Cstar * (gronwallPertLoss S C₀ (T₀ p) (B p) 2).toReal) *
                    t ^ ((1 - κ) / 2) * Kv ^ 2 := by
  obtain ⟨Cstar, hCstar, hExit⟩ :=
    runningJet_classical_firstExit_on_prescribed_horizon_with_flatMildJet_internal S hκ hκ'
  obtain ⟨T, hTm', U, f, W, hUm, hfm, hWm, hSol⟩ :=
    exists_measurable_backgroundDeturck_roughMild_internal S hκ hκ'
      T₀ hT₀ hT₁ hTm hB hBm hu₀ hu₀m
  choose hT scale V' g J hScale hU hf hV₀ hV hMild hW hW₀ hRep using hSol
  let u (p : P) (t : ℝ) : Torus2 → Conn := (J p (projIcc 0 (T p) (hT p).1.le t)).1.1
  have hValue (p : P) (t : Icc (0 : ℝ) (T p)) : u p t = (J p t).1.1 := by
    change ((J p (projIcc 0 (T p) (hT p).1.le t)).1.1 : Torus2 → Conn) = (J p t).1.1
    rw [projIcc_of_mem (hT p).1.le t.2]
  refine ⟨Cstar, hCstar, T, U, f, W, u, hTm', hUm, hfm, hWm, fun p => ?_⟩
  have hCert : HasBackgroundRoughFlatMildJet_internal S κ (T p) (hT p).1 (B p) (u₀ p) (u p) :=
    ⟨V' p, g p, J p, hV₀ p, hV p, fun t x =>
      ⟨congrFun (hValue p ⟨t, t.2.1.le, t.2.2⟩) x, hMild p t x⟩⟩
  refine ⟨hT p, hCert, hW p, hW₀ p, ?_, ?_, ?_⟩
  · intro t ht
    exact (hValue p ⟨t, ht.1.le, ht.2⟩).symm ▸ hRep p ⟨t, ht⟩
  · intro r x
    rw [hU p, ContinuousMap.comp_apply, hV p, roughJetWeight]
    change ((scale p r : ℝ) ^ (κ / 2) • (J p (scale p r)).1.1) x = _
    rw [ContinuousMap.smul_apply, ← congrFun (hValue p (scale p r)) x, hScale p r]
  · intro q hq v hv C₀ Kv hC₀ hKv hvA hvD hvH hSmall
    obtain ⟨w, Wcap, G, A, D, H, X, hFlat, hSmooth, hTime, hX₀, hXnonneg, hXupper,
      hXleast, hJets, hTrace, hTrace₀, hGcont, hGint, hGforce, hRemainder, hDiff, hXbound⟩ :=
      hExit (hT₀ p) (hT₁ p) (hB p) hq (hu₀ p) hv hC₀ hKv hvA hvD hvH hSmall
    have hsub : Icc 0 (T p) ⊆ Icc 0 (T₀ p) := Icc_subset_Icc_right (hT p).2
    have hBp : IsYMFlowOn S (Icc 0 (T p)) (B p) :=
      ⟨(hB p).1.mono (prod_mono_left hsub), fun t ht => (hB p).2 t (interior_mono hsub ht)⟩
    have hEq := backgroundRoughFlatMild_eqOn_internal S hκ hκ' (hT p).1
      ((hT p).2.trans (hT₁ p)) hBp (hu₀ p) hCert
      (restrict_backgroundRoughFlatMildJet S (hT p).1 (hT₀ p) (hT p).2 hFlat)
    exact ⟨w, Wcap, G, A, D, H, X, hFlat, hEq, hDiff, hSmooth, hTime, hX₀, hXnonneg,
      hXupper, hXleast, hJets, hTrace, hTrace₀, hGcont, hGint, hGforce, hRemainder, hXbound⟩

end YangMillsGlobal
