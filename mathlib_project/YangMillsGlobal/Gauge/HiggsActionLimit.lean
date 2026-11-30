/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionHiggs
public import YangMillsGlobal.Gauge.HolderMultiplierExtension
public import YangMillsGlobal.Gauge.MatrixRepresentation

/-! # The rough Higgs gauge action as a limit of the smooth actions -/

public section

open Filter
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem tendsto_negHolderNorm_reverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} {u : TestDual E} {v : ℕ → TestDual E}
    (h : Tendsto (fun n => negHolderNorm α (u - v n)) atTop (𝓝 0)) :
    Tendsto (fun n => negHolderNorm α (v n - u)) atTop (𝓝 0) :=
  h.congr fun n => by rw [← negHolderNorm_neg α (u - v n), neg_sub]

private theorem continuous_representation_of_isSmoothGauge (S : YMHSetting n 𝔤 V)
    {g : Torus2 → S.G} (hg : IsSmoothGauge S g) :
    Continuous (fun x => S.representationOperator (g x)) :=
  S.continuous_representationOperator_comp
    (torusProj_isOpenQuotientMap.continuous_comp_iff.mp hg.continuous)

private theorem tendsto_smooth_representation_products (S : YMHSetting n 𝔤 V)
    {κ : ℝ} {g : Torus2 → S.G} {Φ v : TestDual V}
    (hg : IsHolderGauge S (1 - κ) g) (hΦ : IsDistribution Φ) (hv : IsDistribution v)
    (hMc : Continuous (fun x => S.representationOperator (g x)))
    (f q : ℕ → C(Torus2, V)) (uΦ uΞ : ℕ → TestDual V)
    (hRepF : ∀ k, IsRepresentedBy (uΦ k) (f k))
    (hRepQ : ∀ k, IsRepresentedBy (uΞ k) (q k))
    (hΦlim : Tendsto (fun k => negHolderNorm (-κ) (uΦ k - Φ)) atTop (𝓝 0))
    (hΞlim : Tendsto (fun k => negHolderNorm (-κ) (uΞ k - Φ)) atTop (𝓝 0))
    (hV : Tendsto (fun k => negHolderNorm (-κ)
      (continuousFieldDual (mulContinuousField (fun x => S.representationOperator (g x))
        hMc (f k)) - v)) atTop (𝓝 0))
    (gSeq : ℕ → Torus2 → S.G)
    (hG : ∀ k, Continuous (fun x => S.representationOperator (gSeq k x)))
    (hGlim : Tendsto
      (fun k => holderNormLtOne (1 - κ) (gaugeMatrix S g - gaugeMatrix S (gSeq k)))
      atTop (𝓝 0)) :
    Tendsto (fun k => negHolderNorm (-κ) (continuousFieldDual
      (mulContinuousField (fun x => S.representationOperator (gSeq k x)) (hG k) (q k)) - v))
      atTop (𝓝 0) := by
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hκ : 0 < κ := by linarith [hg.2.1]
  have hκβ : κ < 1 - κ := by linarith [hg.1]
  have hβ : 0 < 1 - κ := hκ.trans hκβ
  let β := (1 - κ).toNNReal
  have hβcast : (β : ℝ) = 1 - κ := Real.coe_toNNReal _ hβ.le
  have hκβ' : κ < β := by rw [hβcast]; exact hκβ
  have hβ₁ : (β : ℝ) < 1 := by rw [hβcast]; exact hg.2.1
  let M₀ : C(Torus2, V →L[ℝ] V) := ⟨fun x => S.representationOperator (g x), hMc⟩
  let M (k : ℕ) : C(Torus2, V →L[ℝ] V) := ⟨fun x => S.representationOperator (gSeq k x), hG k⟩
  have hTc : Tendsto M atTop (𝓝 M₀) :=
    S.tendsto_representationOperatorField_of_holderNormLtOne hβ hg.2.1 gSeq hMc hG hGlim
  obtain ⟨L, _, hHold⟩ := S.exists_eventually_holderWith_representationOperator hg gSeq hGlim
  have hBounds : ∀ᶠ k in atTop, (∀ x, ‖M k x‖ ≤ (1 : ℝ)) ∧ HolderWith L β (M k) :=
    hHold.mono fun k hk => ⟨fun x => S.norm_representationOperator_le (gSeq k x), hk⟩
  exact tendsto_negHolderNorm_mulContinuousField_of_approximation (E := V) (F := V)
    hκ hκβ' hβ₁ M₀ M hTc hBounds f q uΦ uΞ hΦ hv hRepF hRepQ hΦlim hΞlim hV

omit [FiniteDimensional ℝ V] in
private theorem tendsto_negative_norm_of_represented_products {α : ℝ}
    {v : TestDual V} {u : ℕ → TestDual V} (w : ℕ → C(Torus2, V))
    (hu : ∀ k, IsRepresentedBy (u k) (w k))
    (h : Tendsto (fun k => negHolderNorm α (continuousFieldDual (w k) - v)) atTop (𝓝 0)) :
    Tendsto (fun k => negHolderNorm α (v - u k)) atTop (𝓝 0) := by
  have huEq : u = fun k => continuousFieldDual (w k) :=
    funext fun k => (hu k).testDual_eq (isRepresentedBy_continuousFieldDual (w k))
  subst u
  exact h.congr fun k => by
    simpa only [neg_sub] using (negHolderNorm_neg α (continuousFieldDual (w k) - v)).symm

private theorem isGaugeActionHiggs_of_fixed_multiplier_limit (S : YMHSetting n 𝔤 V)
    {κ : ℝ} {g : Torus2 → S.G} {Φ v : TestDual V}
    (hg : IsHolderGauge S (1 - κ) g) (hΦ : Φ ∈ negHolderSpace (-κ)) (hv : IsDistribution v)
    (hM : Continuous (fun x => S.representationOperator (g x)))
    (f : ℕ → C(Torus2, V)) (uΦ : ℕ → TestDual V)
    (hRepF : ∀ k, IsRepresentedBy (uΦ k) (f k))
    (hΦlim : Tendsto (fun k => negHolderNorm (-κ) (Φ - uΦ k)) atTop (𝓝 0))
    (hV : Tendsto (fun k => negHolderNorm (-κ)
      (continuousFieldDual (mulContinuousField (fun x => S.representationOperator (g x))
        hM (f k)) - v)) atTop (𝓝 0)) :
    IsGaugeActionHiggs S κ g Φ v := by
  refine ⟨hg, hΦ, ?_⟩
  intro gSeq ΞSeq uΞ uΨ hSeq hGlim hΞlim
  have hMc (k : ℕ) : Continuous (fun x => S.representationOperator (gSeq k x)) :=
    continuous_representation_of_isSmoothGauge S (hSeq k).1
  let q (k : ℕ) : C(Torus2, V) := ⟨ΞSeq k,
    torusProj_isOpenQuotientMap.continuous_comp_iff.mp (hSeq k).2.1.continuous⟩
  let w (k : ℕ) : C(Torus2, V) :=
    mulContinuousField (fun x => S.representationOperator (gSeq k x)) (hMc k) (q k)
  have hRepQ (k : ℕ) : IsRepresentedBy (uΞ k) (q k) := (hSeq k).2.2.1
  have hRepW (k : ℕ) : IsRepresentedBy (uΨ k) (w k) := (hSeq k).2.2.2
  have hLimit : Tendsto (fun k => negHolderNorm (-κ) (continuousFieldDual (w k) - v))
      atTop (𝓝 0) :=
    tendsto_smooth_representation_products S hg hΦ.1 hv hM f q uΦ uΞ hRepF hRepQ
      (tendsto_negHolderNorm_reverse hΦlim) (tendsto_negHolderNorm_reverse hΞlim) hV
      gSeq hMc hGlim
  exact tendsto_negative_norm_of_represented_products w hRepW hLimit

private theorem isGaugeActionHiggs_unique_of_distributions (S : YMHSetting n 𝔤 V)
    {κ : ℝ} {g : Torus2 → S.G} {Φ v v' : TestDual V} (hvd : IsDistribution v)
    (hv : IsGaugeActionHiggs S κ g Φ v) (hv' : IsGaugeActionHiggs S κ g Φ v') : v' = v := by
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hκ : 0 < κ := by linarith [hv.1.2.1]
  obtain ⟨gSeq, hgSeq, hgLim⟩ := hv.1.2.2.2
  obtain ⟨_, ΦSeq, uΦ, hΦSeq, hΦlim⟩ := hv.2.1
  let f (k : ℕ) : C(Torus2, V) := ⟨ΦSeq k,
    torusProj_isOpenQuotientMap.continuous_comp_iff.mp (hΦSeq k).1.continuous⟩
  let M (k : ℕ) : C(Torus2, V →L[ℝ] V) := ⟨fun x => S.representationOperator (gSeq k x),
    continuous_representation_of_isSmoothGauge S (hgSeq k)⟩
  let W (k : ℕ) := continuousFieldDual (mulContinuousField (M k) (M k).continuous (f k))
  have hValid (k : ℕ) :
      IsSmoothGauge S (gSeq k) ∧ ContDiff ℝ (⊤ : ℕ∞) (ΦSeq k ∘ torusProj) ∧
        IsRepresentedBy (uΦ k) (ΦSeq k) ∧
        IsRepresentedBy (W k) (fun x => S.ρ (gSeq k x) (ΦSeq k x)) :=
    ⟨hgSeq k, (hΦSeq k).1, (hΦSeq k).2, isRepresentedBy_continuousFieldDual _⟩
  have hV'lim := hv'.2.2 gSeq ΦSeq uΦ W hValid hgLim hΦlim
  have hVlim := hv.2.2 gSeq ΦSeq uΦ W hValid hgLim hΦlim
  obtain ⟨j, hj⟩ := (ENNReal.tendsto_nhds_zero.mp hV'lim 1 one_pos).exists
  have hD : IsDistribution (v' - W j) := by
    by_contra h
    exact (ne_top_of_le_ne_top ENNReal.one_ne_top hj) (by simp [negHolderNorm, h])
  have hd (k : ℕ) : IsDistribution (W k) := isDistribution_continuousFieldDual _
  have hd' : IsDistribution v' := by simpa only [sub_add_cancel] using hD.add (hd j)
  exact eq_of_tendsto_negHolderNorm (neg_lt_zero.mpr hκ) hd hd' hvd
    (tendsto_negHolderNorm_reverse hV'lim) (tendsto_negHolderNorm_reverse hVlim)

/-- The little Hölder Higgs gauge action produces another little Hölder datum. -/
theorem exists_isGaugeActionHiggs_and_mem_negHolderSpace (S : YMHSetting n 𝔤 V)
    {κ : ℝ} {g : Torus2 → S.G}
    {Φ : TestDual V} (hg : IsHolderGauge S (1 - κ) g) (hΦ : Φ ∈ negHolderSpace (-κ)) :
    ∃ Ψ : TestDual V, IsGaugeActionHiggs S κ g Φ Ψ ∧ Ψ ∈ negHolderSpace (-κ) := by
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hκ : 0 < κ := by linarith [hg.2.1]
  have hκβ : κ < 1 - κ := by linarith [hg.1]
  have hβ : 0 < 1 - κ := hκ.trans hκβ
  let β := (1 - κ).toNNReal
  have hβcast : (β : ℝ) = 1 - κ := Real.coe_toNNReal _ hβ.le
  have hκβ' : κ < β := by rw [hβcast]; exact hκβ
  have hβ₁ : (β : ℝ) < 1 := by rw [hβcast]; exact hg.2.1
  obtain ⟨L, hHolder⟩ := S.exists_holderWith_representationOperator hg
  have hM : Continuous (fun x => S.representationOperator (g x)) :=
    hHolder.continuous (NNReal.coe_pos.mp (hβcast.symm ▸ hβ))
  obtain ⟨hΦd, ΦSeq, uΦ, hΦSeq, hΦlim⟩ := hΦ
  let f (k : ℕ) : C(Torus2, V) := ⟨ΦSeq k,
    torusProj_isOpenQuotientMap.continuous_comp_iff.mp (hΦSeq k).1.continuous⟩
  have hRepF (k : ℕ) : IsRepresentedBy (uΦ k) (f k) := (hΦSeq k).2
  obtain ⟨v, hv, hV⟩ := exists_negHolderSpace_mulContinuousField_limit hκ hκβ' hβ₁
    hM (B := 1) (fun x => S.norm_representationOperator_le (g x)) hHolder
    hΦd f uΦ hRepF (tendsto_negHolderNorm_reverse hΦlim)
  have hAction := isGaugeActionHiggs_of_fixed_multiplier_limit S hg
    ⟨hΦd, ΦSeq, uΦ, hΦSeq, hΦlim⟩ hv.1 hM f uΦ hRepF hΦlim hV
  exact ⟨v, hAction, hv⟩

/-- A converging gauge and a converging continuous Higgs field act jointly
continuously in the little negative Hölder topology. -/
theorem tendsto_negHolderNorm_gaugeActionHiggs_of_tendsto
    (S : YMHSetting n 𝔤 V) {ι : Type*} {l : Filter ι} {κ : ℝ}
    {g : Torus2 → S.G} {Φ Ψ : TestDual V} (hAct : IsGaugeActionHiggs S κ g Φ Ψ)
    (G : ι → Torus2 → S.G) (hGc : ∀ i, Continuous (fun x => S.representationOperator (G i x)))
    (hG : Tendsto (fun i => holderNormLtOne (1 - κ) (gaugeMatrix S g - gaugeMatrix S (G i)))
      l (𝓝 0))
    (w : ι → C(Torus2, V)) (W : ι → TestDual V) (hW : ∀ i, IsRepresentedBy (W i) (w i))
    (hWlim : Tendsto (fun i => negHolderNorm (-κ) (W i - Φ)) l (𝓝 0)) :
    Tendsto (fun i => negHolderNorm (-κ)
      (continuousFieldDual (mulContinuousField (fun x => S.representationOperator (G i x))
        (hGc i) (w i)) - Ψ)) l (𝓝 0) := by
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hg := hAct.1
  have hκ : 0 < κ := by linarith [hg.2.1]
  have hκβ : κ < 1 - κ := by linarith [hg.1]
  have hβ : 0 < 1 - κ := hκ.trans hκβ
  let β := (1 - κ).toNNReal
  have hβcast : (β : ℝ) = 1 - κ := Real.coe_toNNReal _ hβ.le
  have hκβ' : κ < β := by rw [hβcast]; exact hκβ
  have hβ₁ : (β : ℝ) < 1 := by rw [hβcast]; exact hg.2.1
  obtain ⟨L, hHold, hLate⟩ :=
    S.exists_eventually_holderWith_representationOperator_of_tendsto hg G hG
  have hMc : Continuous (fun x => S.representationOperator (g x)) :=
    hHold.continuous (NNReal.coe_pos.mp (hβcast.symm ▸ hβ))
  let M₀ : C(Torus2, V →L[ℝ] V) := ⟨_, hMc⟩
  let M (i : ι) : C(Torus2, V →L[ℝ] V) := ⟨_, hGc i⟩
  have hMt : Tendsto M l (𝓝 M₀) :=
    S.tendsto_representationOperatorField_of_holderNormLtOne_filter hβ hg.2.1 G hMc hGc hG
  have hMb : ∀ᶠ i in l, (∀ x, ‖M i x‖ ≤ (1 : ℝ)) ∧ HolderWith L β (M i) :=
    hLate.mono fun i hi => ⟨fun x => S.norm_representationOperator_le _, hi⟩
  obtain ⟨hΦd, Φseq, U, hU, hUlim⟩ := hAct.2.1
  let f (k : ℕ) : C(Torus2, V) := ⟨Φseq k,
    torusProj_isOpenQuotientMap.continuous_comp_iff.mp (hU k).1.continuous⟩
  have hF (k : ℕ) : IsRepresentedBy (U k) (f k) := (hU k).2
  have hFlim := tendsto_negHolderNorm_reverse hUlim
  obtain ⟨v, hv, hV⟩ := exists_negHolderSpace_mulContinuousField_limit hκ hκβ' hβ₁
    hMc (B := 1) (fun x => S.norm_representationOperator_le _) hHold hΦd f U hF hFlim
  have hvAct := isGaugeActionHiggs_of_fixed_multiplier_limit S hg hAct.2.1 hv.1
    hMc f U hF hUlim hV
  have heq := isGaugeActionHiggs_unique_of_distributions S hv.1 hvAct hAct
  rw [heq]
  exact tendsto_negHolderNorm_mulContinuousField_of_approximation_filter hκ hκβ' hβ₁
    M₀ M hMt hMb f w U W hΦd hv.1 hF hW hFlim hWlim hV

/-- The identity gauge acts as the identity on the little negative Hölder
space, by the fixed multiplier characterization. -/
theorem isGaugeActionHiggs_one (S : YMHSetting n 𝔤 V) {κ : ℝ} {Φ : TestDual V}
    (hg : IsHolderGauge S (1 - κ) (fun _ => 1)) (hΦ : Φ ∈ negHolderSpace (-κ)) :
    IsGaugeActionHiggs S κ (fun _ => 1) Φ Φ := by
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨hΦd, Φseq, U, hU, hUlim⟩ := hΦ
  let f (k : ℕ) : C(Torus2, V) := ⟨Φseq k,
    torusProj_isOpenQuotientMap.continuous_comp_iff.mp (hU k).1.continuous⟩
  have hF (k : ℕ) : IsRepresentedBy (U k) (f k) := (hU k).2
  have hM : Continuous (fun _ : Torus2 => S.representationOperator 1) := continuous_const
  refine isGaugeActionHiggs_of_fixed_multiplier_limit S hg ⟨hΦd, Φseq, U, hU, hUlim⟩ hΦd
    hM f U hF hUlim ?_
  refine (tendsto_negHolderNorm_reverse hUlim).congr fun k => ?_
  have heq : mulContinuousField (fun _ : Torus2 => S.representationOperator 1) hM (f k) = f k := by
    ext x
    change S.representationOperator 1 (f k x) = f k x
    simp [S.representationOperator_one]
  rw [heq, (isRepresentedBy_continuousFieldDual (f k)).testDual_eq (hF k)]

/-- The frozen little Hölder Higgs gauge action exists and is unique. -/
theorem existsUnique_isGaugeActionHiggs_of_multiplier (S : YMHSetting n 𝔤 V)
    {κ : ℝ} {g : Torus2 → S.G}
    {Φ : TestDual V} (hg : IsHolderGauge S (1 - κ) g) (hΦ : Φ ∈ negHolderSpace (-κ)) :
    ∃! Ψ : TestDual V, IsGaugeActionHiggs S κ g Φ Ψ := by
  obtain ⟨v, hAction, hv⟩ := exists_isGaugeActionHiggs_and_mem_negHolderSpace S hg hΦ
  exact ⟨v, hAction, fun _ h => isGaugeActionHiggs_unique_of_distributions S hv.1 hAction h⟩

private theorem negHolderNorm_sub_self_of_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α : ℝ} (hα : α < 0) (u : TestDual E) :
    negHolderNorm α (u - u) = 0 := by
  have h0 : IsRepresentedBy (0 : TestDual E) (0 : C(Torus2, E)) := fun φ => by simp
  have h := h0.negHolderNorm_le hα 0
  rw [sub_self]
  exact le_antisymm (by simpa only [norm_zero, ENNReal.ofReal_zero] using h) zero_le

/-- Smooth data: the frozen action of a Hölder gauge on the functional of a smooth `f` is
realized pointwise by `x ↦ ρ(g x) (f x)`. -/
theorem isGaugeActionHiggs_of_smooth_representation (S : YMHSetting n 𝔤 V)
    {κ : ℝ} {g : Torus2 → S.G} (hg : IsHolderGauge S (1 - κ) g)
    {f : Torus2 → V} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj))
    {u v : TestDual V} (hu : IsRepresentedBy u f)
    (hv : IsRepresentedBy v fun x => S.ρ (g x) (f x)) :
    IsGaugeActionHiggs S κ g u v := by
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hκ : 0 < κ := by linarith [hg.2.1]
  have hκβ : κ < 1 - κ := by linarith [hg.1]
  have hβ : 0 < 1 - κ := hκ.trans hκβ
  obtain ⟨L, hHolder⟩ := S.exists_holderWith_representationOperator hg
  have hM : Continuous (fun x => S.representationOperator (g x)) :=
    hHolder.continuous (Real.toNNReal_pos.mpr hβ)
  let fc : C(Torus2, V) :=
    ⟨f, torusProj_isOpenQuotientMap.continuous_comp_iff.mp hf.continuous⟩
  let w : C(Torus2, V) :=
    mulContinuousField (fun x => S.representationOperator (g x)) hM fc
  have huEq : u = continuousFieldDual fc :=
    hu.testDual_eq (isRepresentedBy_continuousFieldDual fc)
  have hvEq : v = continuousFieldDual w :=
    (show IsRepresentedBy v w from hv).testDual_eq (isRepresentedBy_continuousFieldDual w)
  rw [huEq, hvEq]
  have hκ' : -κ < 0 := neg_lt_zero.mpr hκ
  refine isGaugeActionHiggs_of_fixed_multiplier_limit S hg
    (IsRepresentedBy.mem_negHolderSpace hκ' fc (isRepresentedBy_continuousFieldDual fc))
    (isDistribution_continuousFieldDual w) hM (fun _ => fc)
    (fun _ => continuousFieldDual fc) (fun _ => isRepresentedBy_continuousFieldDual fc) ?_ ?_
  · exact tendsto_const_nhds.congr fun k =>
      (negHolderNorm_sub_self_of_neg hκ' (continuousFieldDual fc)).symm
  · exact tendsto_const_nhds.congr fun k =>
      (negHolderNorm_sub_self_of_neg hκ' (continuousFieldDual w)).symm

open MeasureTheory in
/-- The pointwise action of a Hölder gauge preserves the spatial `L^p` norm of
a continuous Higgs field. Both representatives are strongly measurable. -/
theorem eLpNorm_rho_apply_comp_of_isHolderGauge (S : YMHSetting n 𝔤 V)
    {β : ℝ} {g : Torus2 → S.G} (hg : IsHolderGauge S β g) (f : C(Torus2, V))
    (p : ℝ≥0∞) (μ : Measure Torus2) :
    eLpNorm (fun x => S.ρ (g x) (f x)) p μ = eLpNorm f p μ := by
  have hβ : 0 < β := (by norm_num : 0 < (1 / 2 : ℝ)).trans hg.1
  obtain ⟨L, hHolder⟩ := S.exists_holderWith_representationOperator hg
  have hM : Continuous (fun x => S.representationOperator (g x)) :=
    hHolder.continuous (Real.toNNReal_pos.mpr hβ)
  let w : C(Torus2, V) := mulContinuousField (fun x => S.representationOperator (g x)) hM f
  change eLpNorm w p μ = eLpNorm f p μ
  exact eLpNorm_congr_norm_ae w.continuous.aestronglyMeasurable f.continuous.aestronglyMeasurable
    (.of_forall fun x => (S.ρ (g x)).norm_map (f x))

end YangMillsGlobal

end
