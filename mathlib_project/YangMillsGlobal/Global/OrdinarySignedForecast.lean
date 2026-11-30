/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryPacketVocabulary

import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import YangMillsGlobal.Noise.PartialHistory

/-! # Signed conditional bounds for an ordinary restart forecast -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace YangMillsGlobal

/-- Internal (#100; C7 support). Transfer a nonnegative observable to its fresh-law integral. -/
private theorem condLExp_freshForecast_internal {Ω X E : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace E] {P : Measure Ω} [IsFiniteMeasure P]
    {ν : Measure E} [IsFiniteMeasure ν] {m : Set.Iic mΩ} {b : Ω → X} {N : Ω → E}
    (hb : Measurable[m.val, _] b) (hN : Measurable[mΩ, _] N)
    (hlaw : ∀ A, MeasurableSet[m.val] A → (P.restrict A).map N = P A • ν)
    {K : X × E → ℝ≥0∞} (hK : Measurable[_, _] K) :
    condLExp m.val P (fun x => K (b x, N x)) =ᵐ[P] fun x => ∫⁻ y, K (b x, y) ∂ν := by
  let g (q : X) := ∫⁻ y, K (q, y) ∂ν
  have hg : Measurable[_, _] g := hK.lintegral_prod_right' (ν := ν)
  have hb' : Measurable[mΩ, _] b := hb.mono m.property le_rfl
  have hp : Measurable[mΩ, _] (fun x => (b x, N x)) := hb'.prodMk hN
  have htrim : IsFiniteMeasure (P.trim m.property) := isFiniteMeasure_trim m.property
  refine (ae_eq_condLExp (mΩ := m.val) m.property P _ (hg.comp hb) ?_).symm
  intro A hA
  have hmap : (P.restrict A).map (fun x => (b x, N x)) = ((P.restrict A).map b).prod ν := by
    simpa only [id_eq, Measure.map_id] using
      (map_restrict_historyKernel (M := m) hN hb (fun hB => hlaw _ hB)
        (K := id) measurable_id hA)
  calc
    ∫⁻ x in A, g (b x) ∂P = ∫⁻ q, g q ∂((P.restrict A).map b) := (lintegral_map hg hb').symm
    _ = ∫⁻ z, K z ∂(((P.restrict A).map b).prod ν) := (lintegral_prod K hK.aemeasurable).symm
    _ = ∫⁻ x in A, K (b x, N x) ∂P := by rw [← hmap, lintegral_map hK hp]

/-- Internal (#100; C7 support). History-event restrictions preserve conditional integrals. -/
private theorem condLExp_historyRestrict_internal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {A : Set Ω} (hA : MeasurableSet[m] A) (K : Ω → ℝ≥0∞) :
    condLExp m P K =ᵐ[P.restrict A] condLExp m (P.restrict A) K := by
  refine ae_eq_condLExp hm _ _ (measurable_condLExp m P K) ?_
  intro B hB
  rw [Measure.restrict_restrict (hm _ hB), setLIntegral_condLExp hm P K (hB.inter hA)]

/-- Internal (#100; C7 support). Recover the signed conditional expectation under integrability. -/
private theorem condExp_signedParts_internal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} (m : MeasurableSpace Ω) {U : Ω → ℝ} (hU : Integrable U P) :
    MeasureTheory.condExp m P U =ᵐ[P] fun x =>
      (condLExp m P (fun y => ENNReal.ofReal (U y)) x).toReal -
        (condLExp m P (fun y => ENNReal.ofReal (-U y)) x).toReal := by
  let pos (x : Ω) := ENNReal.ofReal (U x)
  let neg (x : Ω) := ENNReal.ofReal (-U x)
  have hp : AEMeasurable[mΩ] pos P := ENNReal.measurable_ofReal.comp_aemeasurable hU.aemeasurable
  have hn : AEMeasurable[mΩ] neg P :=
    ENNReal.measurable_ofReal.comp_aemeasurable hU.neg.aemeasurable
  have hpfin : (∫⁻ x, pos x ∂P) < ⊤ :=
    (lintegral_mono fun x => Real.ofReal_le_enorm (U x)).trans_lt hU.2
  have hnfin : (∫⁻ x, neg x ∂P) < ⊤ :=
    (lintegral_mono fun x => Real.ofReal_le_enorm (-U x)).trans_lt hU.neg.2
  have hpint : Integrable (fun x => (pos x).toReal) P :=
    (integrable_toReal_iff hp ((ae_lt_top' hp hpfin.ne).mono fun _ h => h.ne)).2 hpfin.ne
  have hnint : Integrable (fun x => (neg x).toReal) P :=
    (integrable_toReal_iff hn ((ae_lt_top' hn hnfin.ne).mono fun _ h => h.ne)).2 hnfin.ne
  have hsplit : U = (fun x => (pos x).toReal) - fun x => (neg x).toReal := by
    funext x
    simpa only [Pi.sub_apply, pos, neg, ENNReal.toReal_ofReal'] using
      (max_zero_sub_max_neg_zero_eq_self (U x)).symm
  refine (condExp_congr_ae (Filter.EventuallyEq.of_eq hsplit)).trans ?_
  refine (condExp_sub hpint hnint m).trans ?_
  exact ((toReal_condLExp m hp hpfin.ne).sub (toReal_condLExp m hn hnfin.ne)).symm

/-- Internal (#100; C7 support). Bounded conditional absolute integrals give local integrability. -/
private theorem integrableOn_condLExp_enorm_internal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {A : Set Ω} (hA : MeasurableSet[m] A) {U : Ω → ℝ} (hU : AEMeasurable[mΩ] U P)
    {r : ℝ≥0∞} (hr : r ≠ ⊤) (hbound : ∀ x ∈ A, condLExp m P (fun y => ‖U y‖ₑ) x ≤ r) :
    Integrable U (P.restrict A) := by
  refine ⟨hU.restrict.aestronglyMeasurable, ?_⟩
  change (∫⁻ x in A, ‖U x‖ₑ ∂P) < ⊤
  rw [← setLIntegral_condLExp hm P (fun y => ‖U y‖ₑ) hA]
  have hle : ∀ᵐ x ∂P.restrict A, condLExp m P (fun y => ‖U y‖ₑ) x ≤ r :=
    (ae_restrict_mem (hm _ hA)).mono hbound
  exact (lintegral_mono_ae hle).trans_lt (@setLIntegral_const_lt_top Ω mΩ P _ A r hr)

/-- Internal (#100; C7 support). Conditional signed order under a fresh-noise law. -/
@[expose] def signedRestartForecast_internal : Prop :=
  ∀ {Ω X E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (m : Set.Iic mΩ),
    ∀ (b : Ω → X) (N : Ω → E) (G : Set Ω) (F : Ω → ℝ)
      (Y M : X × E → ℝ) (bound : X → ℝ),
      Measurable[m.val] b → Measurable[mΩ, _] N → MeasurableSet[mΩ] G → AEMeasurable F P →
      Measurable[_, borel ℝ] Y → Measurable[_, borel ℝ] M →
      (∀ A : Set Ω, MeasurableSet[m.val] A → (P.restrict A).map N = P A • ν) →
      (∀ q, ForecastRowsBound ν (fun y => Y (q, y)) (fun y => M (q, y)) (bound q)) →
      (∀ᵐ x ∂P, x ∈ G → F x = Y (b x, N x)) →
      SignedConditionalBound P m.val (G.indicator F) (bound ∘ b)

/-- Internal (#100; C7 support). Transfer the fixed-history integrals and order to the forecast. -/
private theorem signedRestartForecast_of_rows_internal
    {Ω X E : Type*} [mΩ : MeasurableSpace Ω] [mX : MeasurableSpace X] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (m : Set.Iic mΩ) (b : Ω → X) (N : Ω → E) (G : Set Ω) (F : Ω → ℝ)
    (Y M : X × E → ℝ) (bound : X → ℝ)
    (hb : Measurable[m.val, mX] b) (hN : Measurable[mΩ, _] N)
    (hG : MeasurableSet[mΩ] G) (hF : AEMeasurable[mΩ] F P)
    (hY : Measurable[_, borel ℝ] Y) (hM : Measurable[_, borel ℝ] M)
    (hlaw : ∀ A : Set Ω, MeasurableSet[m.val] A → (P.restrict A).map N = P A • ν)
    (hrows : ∀ q, Integrable (fun y => Y (q, y)) ν ∧ Integrable (fun y => M (q, y)) ν ∧
      (∀ᵐ y ∂ν, Y (q, y) ≤ M (q, y) ∧ 0 ≤ M (q, y)) ∧ (∫ y, M (q, y) ∂ν) ≤ bound q)
    (hagree : ∀ᵐ x ∂P, x ∈ G → F x = Y (b x, N x)) :
    SignedConditionalBound P m.val (G.indicator F) (bound ∘ b) := by
  classical
  let U := G.indicator F
  let V (x : Ω) := M (b x, N x)
  let du := condLExp m.val P (fun x => ‖U x‖ₑ)
  let dv := condLExp m.val P (fun x => ‖V x‖ₑ)
  let up := condLExp m.val P (fun x => ENNReal.ofReal (U x))
  let un := condLExp m.val P (fun x => ENNReal.ofReal (-U x))
  have hb' : Measurable[mΩ, mX] b := hb.mono m.property le_rfl
  have hp : Measurable[mΩ, _] (fun x => (b x, N x)) := hb'.prodMk hN
  have hU : AEMeasurable[mΩ] U P := hF.indicator hG
  have hV : Measurable[mΩ, borel ℝ] V := hM.comp hp
  have hrowOrder : ∀ᵐ x ∂P, Y (b x, N x) ≤ V x ∧ 0 ≤ V x := by
    have hmap : P.map (fun x => (b x, N x)) = (P.map b).prod ν := by
      simpa only [Measure.restrict_univ, Measure.map_id, id_eq] using
        (map_restrict_historyKernel (M := m) (P := P) hN hb (fun hB => hlaw _ hB)
          (K := id) measurable_id (A := univ) MeasurableSet.univ)
    have hs : MeasurableSet[_] {z | Y z ≤ M z ∧ 0 ≤ M z} :=
      (measurableSet_le hY hM).inter (measurableSet_le measurable_const hM)
    change ∀ᵐ x ∂P, (fun z => Y z ≤ M z ∧ 0 ≤ M z) (b x, N x)
    apply (ae_map_iff hp.aemeasurable hs).mp
    rw [hmap]
    exact (Measure.ae_prod_iff_ae_ae hs).2 (Eventually.of_forall fun q => (hrows q).2.2.1)
  have hUV : U ≤ᵐ[P] V := by
    filter_upwards [hrowOrder, hagree] with x hx heq
    by_cases h : x ∈ G
    · simpa only [U, indicator_of_mem h, heq h] using hx.1
    · simpa only [U, indicator_of_notMem h] using hx.2
  have hVnonneg : 0 ≤ᵐ[P] V := hrowOrder.mono fun _ hx => hx.2
  have hdu : ∀ᵐ x ∂P, du x < ⊤ := by
    have hle : du ≤ᵐ[P] condLExp m.val P (fun x => ‖Y (b x, N x)‖ₑ) := by
      apply condLExp_mono
      filter_upwards [hagree] with x hx
      by_cases h : x ∈ G <;> simp [U, h, hx]
    have htransfer := condLExp_freshForecast_internal hb hN hlaw (measurable_enorm.comp hY)
    filter_upwards [hle, htransfer] with x hx ht
    exact hx.trans_lt (ht.trans_lt (hrows (b x)).1.2)
  have hdv : ∀ᵐ x ∂P, dv x < ⊤ ∧ (dv x).toReal ≤ bound (b x) := by
    have htransfer := condLExp_freshForecast_internal hb hN hlaw (measurable_enorm.comp hM)
    filter_upwards [htransfer] with x ht
    obtain ⟨_, hi, hrow, hbound⟩ := hrows (b x)
    refine ⟨ht.trans_lt hi.2, ?_⟩
    change dv x = ∫⁻ y, ‖M (b x, y)‖ₑ ∂ν at ht
    rw [ht, ← ofReal_integral_norm_eq_lintegral_enorm hi,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
    exact (integral_congr_ae (hrow.mono fun _ h => Real.norm_of_nonneg h.2)).le.trans hbound
  let A (n : ℕ) : Set Ω := {x | max (du x) (dv x) ≤ (n : ℝ≥0∞)}
  have hA (n : ℕ) : MeasurableSet[m.val] (A n) := by
    let : MeasurableSpace Ω := m.val
    exact measurableSet_le
      ((measurable_condLExp m.val P _).max (measurable_condLExp m.val P _)) measurable_const
  have hlocal (n : ℕ) : ∀ᵐ x ∂P.restrict (A n), (up x).toReal - (un x).toReal ≤ (dv x).toReal := by
    let Q := P.restrict (A n)
    have hUi : Integrable U Q :=
      integrableOn_condLExp_enorm_internal m.property (hA n) hU (ENNReal.natCast_ne_top n)
        (fun x hx => (le_max_left (du x) (dv x)).trans hx)
    have hVi : Integrable V Q :=
      integrableOn_condLExp_enorm_internal m.property (hA n) hV.aemeasurable
        (ENNReal.natCast_ne_top n)
        (fun x hx => (le_max_right (du x) (dv x)).trans hx)
    have hUp := condLExp_historyRestrict_internal (P := P) m.property (hA n)
      (fun x => ENNReal.ofReal (U x))
    have hUn := condLExp_historyRestrict_internal (P := P) m.property (hA n)
      (fun x => ENNReal.ofReal (-U x))
    have hDv := condLExp_historyRestrict_internal (P := P) m.property (hA n) (fun x => ‖V x‖ₑ)
    have hVs : (fun x => (condLExp m.val Q (fun y => ‖V y‖ₑ) x).toReal) =ᵐ[Q]
        MeasureTheory.condExp m.val Q V := by
      refine (toReal_condLExp m.val (measurable_enorm.comp hV).aemeasurable hVi.2.ne).trans ?_
      apply condExp_congr_ae
      filter_upwards [ae_restrict_of_ae hVnonneg] with x hx
      simp [Real.norm_of_nonneg hx]
    have hmono : MeasureTheory.condExp m.val Q U ≤ᵐ[Q] MeasureTheory.condExp m.val Q V :=
      condExp_mono hUi hVi (ae_restrict_of_ae hUV)
    filter_upwards [hUp, hUn, hDv, condExp_signedParts_internal m.val hUi, hVs, hmono]
      with x hp' hn' hv' hsu hsv hx
    change up x = _ at hp'
    change un x = _ at hn'
    change dv x = _ at hv'
    rw [hp', hn', hv', ← hsu, hsv]
    exact hx
  have hall : ∀ᵐ x ∂P, ∀ n, x ∈ A n → (up x).toReal - (un x).toReal ≤ (dv x).toReal :=
    ae_all_iff.mpr fun n => (ae_restrict_iff' (m.property _ (hA n))).mp (hlocal n)
  have huPos : up ≤ᵐ[P] du := condLExp_mono (Eventually.of_forall fun x => Real.ofReal_le_enorm _)
  have huNeg : un ≤ᵐ[P] du := by
    apply condLExp_mono
    exact Eventually.of_forall fun x => by simpa using Real.ofReal_le_enorm (-U x)
  have hsigned : ∀ᵐ x ∂P, (up x).toReal - (un x).toReal ≤ bound (b x) := by
    filter_upwards [hdu, hdv, hall] with x hu hv hx
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (max_lt hu hv.1).ne
    exact (hx n hn.le).trans hv.2
  let : IsFiniteMeasure (P.trim m.property) := isFiniteMeasure_trim m.property
  refine ⟨⟨m.property, IsFiniteMeasure.toSigmaFinite _⟩, ?_, ?_⟩
  · filter_upwards [hdu, huPos, huNeg, hsigned] with x hu hpos hneg hx
    exact ⟨hpos.trans_lt hu, hneg.trans_lt hu, hx⟩
  · intro hi
    filter_upwards [condExp_signedParts_internal m.val hi, hsigned] with x heq hx
    exact heq.le.trans hx

/-- Internal (#100; C7 support). The fresh-law majorant bounds the indicated signed forecast. -/
theorem signedRestartForecast_internal_thm : signedRestartForecast_internal := by
  intro Ω X E _ _ _ P _ ν _ m b N G F Y M bound hb hN hG hF hY hM hlaw hrows hagree
  exact signedRestartForecast_of_rows_internal P ν m b N G F Y M bound hb hN hG hF
    hY hM hlaw (by simpa only [ForecastRowsBound] using hrows) hagree

end YangMillsGlobal
