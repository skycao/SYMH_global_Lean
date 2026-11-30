/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.SYMHEps.AdjointCoefficientRegularity
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.SYMHEps.IsSYMHEpsSol

import Mathlib.Analysis.Calculus.Deriv.Prod
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughPropagationUniqueness

/-! # The backward adjoint for the regularized SYMH difference on positive slabs -/

public section

open MeasureTheory Set
open scoped ContDiff

namespace YangMillsGlobal

section GenericAdjointSlab

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem contDiffOn_divergenceFormMildDrift [FiniteDimensional ℝ E] {a b : ℝ} {k : ℕ∞ω}
    {P Q : ℝ → Fin 2 → Torus2 → E →L[ℝ] E}
    (hP : ∀ j, ContDiffOn ℝ k (fun q : ℝ × (Fin 2 → ℝ) => P q.1 j (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hQ : ∀ j, ContDiffOn ℝ k (fun q : ℝ × (Fin 2 → ℝ) => Q q.1 j (torusProj q.2))
      (Icc a b ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ k (fun q : ℝ × (Fin 2 → ℝ) =>
      (fun j t y => P t j y + Q t j y : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) j q.1 (torusProj q.2))
      (Icc a b ×ˢ univ) :=
  (hP j).add (hQ j)

omit [FiniteDimensional ℝ E] in
theorem contDiffOn_divergenceFormMildPotential [FiniteDimensional ℝ E]
    {a b : ℝ} (hab : a < b) {k : ℕ∞ω}
    {Q : ℝ → Fin 2 → Torus2 → E →L[ℝ] E} {R : ℝ → Torus2 → E →L[ℝ] E}
    (hQ : ∀ j, ContDiffOn ℝ (k + 1) (fun q : ℝ × (Fin 2 → ℝ) => Q q.1 j (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hR : ContDiffOn ℝ k (fun q : ℝ × (Fin 2 → ℝ) => R q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ k (fun q : ℝ × (Fin 2 → ℝ) =>
      (fun t y => R t y - ∑ j, torusPartial j (Q t j) y : ℝ → Torus2 → E →L[ℝ] E)
        q.1 (torusProj q.2)) (Icc a b ×ˢ univ) :=
  hR.sub (ContDiffOn.sum fun j _ =>
    contDiffOn_torusPartial_lift (f := fun r => Q r j) hab (hQ j) j)

/-- For coefficients that are jointly smooth on a
closed slab and smooth terminal data, the backward adjoint of `divergenceFormOp P Q R` in reversed
time `s ∈ [-b, -a]` has terminal value `g`, is jointly smooth on the closed reflected slab, solves
`∂ₛ v = divergenceFormAdjointOp (P (-s)) (Q (-s)) (R (-s)) v` at interior times, and is dual to
every forward mild solution. -/
theorem exists_smooth_divergenceFormAdjoint_slab {a b : ℝ} (hab : a < b)
    {P Q : ℝ → Fin 2 → Torus2 → E →L[ℝ] E} {R : ℝ → Torus2 → E →L[ℝ] E}
    (hP : ∀ j, ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => P q.1 j (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hQ : ∀ j, ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => Q q.1 j (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hR : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => R q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (g : C(Torus2, E)) (hg : ContDiff ℝ ∞ (g ∘ torusProj)) :
    ∃ v : C(Icc (-b) (-a), C(Torus2, E)),
      v ⟨-b, le_rfl, neg_le_neg hab.le⟩ = g ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) =>
        IccExtend (neg_le_neg hab.le) (⇑v) q.1 (torusProj q.2)) (Icc (-b) (-a) ×ˢ univ) ∧
      (∀ s ∈ Ioo (-b) (-a), ∀ x : Torus2,
        HasDerivAt (fun r => IccExtend (neg_le_neg hab.le) (⇑v) r x)
          (divergenceFormAdjointOp (P (-s)) (Q (-s)) (R (-s))
            (fun y => IccExtend (neg_le_neg hab.le) (⇑v) s y) x) s) ∧
      ∀ (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E))),
        IsLiftedDivergenceHeatSlabMild hab (fun j t y => P t j y + Q t j y)
          (fun t y => R t y - ∑ j, torusPartial j (Q t j) y)
          (fun j => (contDiffOn_divergenceFormMildDrift hP hQ j).of_le (by simp))
          ((contDiffOn_divergenceFormMildPotential (k := ∞) hab
            (fun j => by simpa only [ENat.coe_top_add_one] using hQ j) hR).of_le (by simp))
          f u →
        torusInnerPairing (u ⟨b, hab.le, le_rfl⟩) g =
          torusInnerPairing f (v ⟨-a, neg_le_neg hab.le, le_rfl⟩) := by
  have hb : -b < -a := neg_lt_neg hab
  let B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E := fun j t y => P t j y + Q t j y
  let c : ℝ → Torus2 → E →L[ℝ] E := fun t y => R t y - ∑ j, torusPartial j (Q t j) y
  have hB : ∀ j, ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => B j q.1 (torusProj q.2))
      (Icc a b ×ˢ univ) := contDiffOn_divergenceFormMildDrift hP hQ
  have hc : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => c q.1 (torusProj q.2))
      (Icc a b ×ˢ univ) :=
    contDiffOn_divergenceFormMildPotential (k := ∞) hab
      (fun j => by simpa only [ENat.coe_top_add_one] using hQ j) hR
  have hBr (j : Fin 2) := contDiffOn_reversedAdjointDrift hB j
  have hCr := contDiffOn_reversedAdjointPotential (k := ∞) hab
    (fun j => by simpa only [ENat.coe_top_add_one] using hB j) hc
  obtain ⟨C, -, hAll⟩ := exists_reversedAdjointHeatSlabMild_duality hab B c
    (fun j => (hB j).of_le (by simp)) (hc.of_le (by simp))
  obtain ⟨v, hMild, hTerm, -, hDual⟩ := hAll g
  have hMild' : IsLiftedDivergenceHeatSlabMild hb (reversedAdjointDrift B)
      (reversedAdjointPotential B c) (fun j => (hBr j).of_le (by simp)) (hCr.of_le (by simp))
      g v := hMild
  have hSlice :=
    (contDiff_infty_of_liftedDivergenceHeatSlabMild hb _ _ hBr hCr g v hMild').2 hg
  refine ⟨v, hTerm, contDiffOn_infty_liftedDivergenceHeatSlabMild hb _ _ hBr hCr g v hMild' hg,
    fun s hs x => ?_, fun f u hu => hDual f u hu⟩
  have hs' : -s ∈ Icc a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hsI : s ∈ Icc (-b) (-a) := Ioo_subset_Icc_self hs
  obtain ⟨D, hD, hDval⟩ := exists_hasDerivAt_heatSlabMild hb (reversedAdjointDrift B)
    (reversedAdjointPotential B c) (fun j => (hBr j).of_le (by simp)) (hCr.of_le (by simp))
    g v hMild hs
  have hDx : HasDerivAt (fun r => IccExtend (neg_le_neg hab.le) (⇑v) r x) (D x) s :=
    (ContinuousMap.evalCLM ℝ (M := E) x).hasFDerivAt.comp_hasDerivAt s hD
  have hOp := reversedAdjointHeatOp_eq_divergenceFormAdjointOp (P := P) (Q := Q) (R := R) (s := s)
    (fun j => (contDiff_torusLift_slice (f := fun r => P r j) (hP j) hs').of_le (by simp))
    (fun j => (contDiff_torusLift_slice (f := fun r => Q r j) (hQ j) hs').of_le (by simp))
    ((hSlice ⟨s, hsI⟩).of_le (by simp)) x
  have hval : D x = divergenceFormAdjointOp (P (-s)) (Q (-s)) (R (-s))
      (fun y => IccExtend (neg_le_neg hab.le) (⇑v) s y) x := by
    rw [IccExtend_of_mem (neg_le_neg hab.le) v hsI, ← hOp]
    exact hDval x
  exact hDx.congr_deriv hval

end GenericAdjointSlab

section SymhAdjointSlab

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The smooth backward adjoint of the actual coupled SYMH-ε difference on a positive closed slab
`[a, b] ⊆ (0, T]`, with smooth terminal data, and its slab duality with the actual difference
`(A − A', Φ − Φ')`. The duality identity uses a strictly positive left endpoint. -/
theorem exists_smooth_symhDiffAdjoint_slab (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {Φ₀ : TestDual V} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {CA : 𝔤 →ₗ[ℝ] 𝔤} {CΦ : V →ₗ[ℝ] V} {ξε : ℝ → Torus2 → OneFormVal 𝔤} {ζε : ℝ → Torus2 → V}
    {A A' : ℝ → Torus2 → OneFormVal 𝔤} {Φ Φ' : ℝ → Torus2 → V}
    (hB : IsInitialClassFlow S κ T A₀ B)
    (h : IsSYMHEpsSol S κ T A₀ Φ₀ B CA CΦ ξε ζε A Φ)
    (h' : IsSYMHEpsSol S κ T A₀ Φ₀ B CA CΦ ξε ζε A' Φ')
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hbT : b ≤ T)
    (g : C(Torus2, WithLp 2 (OneFormVal 𝔤 × V))) (hg : ContDiff ℝ ∞ (g ∘ torusProj)) :
    ∃ v : C(Icc (-b) (-a), C(Torus2, WithLp 2 (OneFormVal 𝔤 × V))),
      v ⟨-b, le_rfl, neg_le_neg hab.le⟩ = g ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) =>
        IccExtend (neg_le_neg hab.le) (⇑v) q.1 (torusProj q.2)) (Icc (-b) (-a) ×ˢ univ) ∧
      (∀ s ∈ Ioo (-b) (-a), ∀ x : Torus2,
        HasDerivAt (fun r => IccExtend (neg_le_neg hab.le) (⇑v) r x)
          (divergenceFormAdjointOp (symhDiffDivCoeff S (B (-s)))
            (symhDiffDriftCoeff S (A' (-s)) (Φ' (-s)))
            (symhDiffZerothCoeff S CA CΦ (A (-s)) (A' (-s)) (B (-s)) (Φ (-s)) (Φ' (-s)))
            (fun y => IccExtend (neg_le_neg hab.le) (⇑v) s y) x) s) ∧
      (∫ x, inner ℝ (WithLp.toLp 2 (A b x - A' b x, Φ b x - Φ' b x)) (g x)) =
        ∫ x, inner ℝ (WithLp.toLp 2 (A a x - A' a x, Φ a x - Φ' a x))
          (v ⟨-a, neg_le_neg hab.le, le_rfl⟩ x) := by
  have hSub : Icc a b ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans hbT⟩) Subset.rfl
  have hA := h.2.1.mono hSub
  have hΦ := h.2.2.1.mono hSub
  have hA' := h'.2.1.mono hSub
  have hΦ' := h'.2.2.1.mono hSub
  have hBs := hB.1.2.1.1.mono hSub
  let P : ℝ → Fin 2 → Torus2 → _ := fun t => symhDiffDivCoeff (V := V) S (B t)
  let Q : ℝ → Fin 2 → Torus2 → _ := fun t => symhDiffDriftCoeff S (A' t) (Φ' t)
  let R : ℝ → Torus2 → _ := fun t => symhDiffZerothCoeff S CA CΦ (A t) (A' t) (B t) (Φ t) (Φ' t)
  have hPs (j : Fin 2) : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => P q.1 j (torusProj q.2))
      (Icc a b ×ˢ univ) := contDiffOn_symhDiffDivCoeff_lift S hBs j
  have hQs (j : Fin 2) : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => Q q.1 j (torusProj q.2))
      (Icc a b ×ˢ univ) := contDiffOn_symhDiffDriftCoeff_lift S hA' hΦ' j
  have hRs : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => R q.1 (torusProj q.2))
      (Icc a b ×ˢ univ) :=
    contDiffOn_symhDiffZerothCoeff_lift S CA CΦ (m := ∞) hab
      (by simpa only [ENat.coe_top_add_one] using hA) hA'
      (by simpa only [ENat.coe_top_add_one] using hBs)
      (by simpa only [ENat.coe_top_add_one] using hΦ) hΦ'
  obtain ⟨v, hTerm, hSmooth, hPde, hDual⟩ :=
    exists_smooth_divergenceFormAdjoint_slab hab hPs hQs hRs g hg
  refine ⟨v, hTerm, hSmooth, hPde, ?_⟩
  -- the actual difference is a classical forward solution of `divergenceFormOp P Q R`
  let w : ℝ → Torus2 → WithLp 2 (OneFormVal 𝔤 × V) :=
    fun t x => WithLp.toLp 2 (A t x - A' t x, Φ t x - Φ' t x)
  let L : OneFormVal 𝔤 × V →L[ℝ] WithLp 2 (OneFormVal 𝔤 × V) :=
    LinearMap.toContinuousLinearMap (WithLp.linearEquiv 2 ℝ (OneFormVal 𝔤 × V)).symm.toLinearMap
  have hw : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => w q.1 (torusProj q.2))
      (Icc a b ×ˢ univ) :=
    L.contDiff.comp_contDiffOn ((hA.sub hA').prodMk (hΦ.sub hΦ'))
  have hClassical : IsClassicalSolOn (torusDivergenceHeatOperator
      (fun j t y => P t j y + Q t j y) (fun t y => R t y - ∑ j, torusPartial j (Q t j) y))
      (Icc a b) w := by
    refine ⟨hw, fun t ht x => ?_⟩
    rw [interior_Icc] at ht
    have htT : t ∈ Ioo 0 T := ⟨ha.trans ht.1, ht.2.trans_le hbT⟩
    have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
    obtain ⟨hdA, hdΦ⟩ := h.2.2.2.1 t htT x
    obtain ⟨hdA', hdΦ'⟩ := h'.2.2.2.1 t htT x
    have hd := L.hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk (hdA.sub hdA') (hdΦ.sub hdΦ'))
    have hEq := symhEpsRhs_sub_eq_divergenceFormOp S CA CΦ (ξε t) (ζε t)
      ((contDiff_torusLift_slice hA ht').of_le (by simp))
      ((contDiff_torusLift_slice hA' ht').of_le (by simp))
      ((contDiff_torusLift_slice hBs ht').of_le (by simp))
      ((contDiff_torusLift_slice hΦ ht').of_le (by simp))
      ((contDiff_torusLift_slice hΦ' ht').of_le (by simp)) x
    have hConv := torusDivergenceHeatOperator_eq_divergenceFormOp (P := P) (Q := Q) (R := R)
      (t := t)
      (fun j => (contDiff_torusLift_slice (f := fun r => P r j) (hPs j) ht').of_le (by simp))
      (fun j => (contDiff_torusLift_slice (f := fun r => Q r j) (hQs j) ht').of_le (by simp))
      ((contDiff_torusLift_slice (f := w) hw ht').of_le (by simp)) x
    exact hd.congr_deriv (hEq.trans hConv.symm)
  obtain ⟨U, hU, hUMild⟩ := exists_isLiftedDivergenceHeatSlabMild_of_classical hab
    (fun j t y => P t j y + Q t j y) (fun t y => R t y - ∑ j, torusPartial j (Q t j) y)
    (contDiffOn_divergenceFormMildDrift hPs hQs)
    (contDiffOn_divergenceFormMildPotential (k := ∞) hab
      (fun j => by simpa only [ENat.coe_top_add_one] using hQs j) hRs) w hClassical
  have hpair := hDual _ U hUMild
  simpa only [torusInnerPairing, hU] using hpair

end SymhAdjointSlab

end YangMillsGlobal

end
