/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import YangMillsGlobal.SYMHEps.ZeroTimeShift
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.SYMHEps.IsSYMHEpsSol
import YangMillsGlobal.SYMHEps.CoefficientGrowth
import YangMillsGlobal.SYMHEps.PositiveSlabAdjoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import YangMillsGlobal.SYMHEps.AdjointCoefficientRegularity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Uniform adjoint energy on reversed positive slabs

The actual smooth adjoint keeps its terminal datum and duality after the
divergence shift. Its energy and dissipation bounds are uniform as the
positive forward cutoff approaches zero.
-/

public section

open MeasureTheory Set
open scoped ContDiff Interval

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Joint continuity of the reduced coefficient on a closed positive slab.
Use the actual splitting to avoid differentiating a second expression for
the reduced polynomial. -/
theorem continuousOn_symhDiffReducedZerothCoeff_lift (S : YMHSetting n 𝔤 V)
    (CA : 𝔤 →ₗ[ℝ] 𝔤) (CΦ : V →ₗ[ℝ] V) {a b : ℝ} (hab : a < b)
    {A A' B : ℝ → Torus2 → OneFormVal 𝔤} {Φ Φ' : ℝ → Torus2 → V}
    (hA : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => A q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hA' : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => A' q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hΦ : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => Φ q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hΦ' : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => Φ' q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) =>
      symhDiffReducedZerothCoeff S CA CΦ (A q.1) (A' q.1) (B q.1) (Φ q.1) (Φ' q.1)
        (torusProj q.2)) (Icc a b ×ˢ univ) := by
  let Y := WithLp 2 (OneFormVal 𝔤 × V)
  let P := ℝ × (Fin 2 → ℝ)
  let I : Set P := Icc a b ×ˢ univ
  let D (t : ℝ) (j : Fin 2) : Torus2 → Y →L[ℝ] Y :=
    symhDiffShiftCoeff S (A t) (B t) (Φ t) j
  let Zd (p : P) : Y →L[ℝ] Y :=
    symhDiffZerothCoeff S CA CΦ (A p.1) (A' p.1) (B p.1) (Φ p.1) (Φ' p.1) (torusProj p.2)
  let Zr (p : P) : Y →L[ℝ] Y :=
    symhDiffReducedZerothCoeff S CA CΦ (A p.1) (A' p.1) (B p.1) (Φ p.1) (Φ' p.1)
      (torusProj p.2)
  let d (j : Fin 2) (p : P) : Y →L[ℝ] Y := torusPartial j (D p.1 j) (torusProj p.2)
  have hD (j : Fin 2) : ContDiffOn ℝ 1 (fun p : P => D p.1 j (torusProj p.2)) I :=
    contDiffOn_symhDiffShiftCoeff_lift S (A := A) (B := B) (Φ := Φ) hA hB hΦ j
  have hd (j : Fin 2) : ContinuousOn (d j) I := by
    have hD₁ : ContDiffOn ℝ ((0 : ℕ∞ω) + 1) (fun p : P => D p.1 j (torusProj p.2)) I := by
      simpa only [zero_add] using hD j
    have h := contDiffOn_torusPartial_lift (f := fun t => D t j) hab (m := 0) hD₁ j
    exact h.continuousOn
  have hZd : ContDiffOn ℝ 0 Zd I :=
    contDiffOn_symhDiffZerothCoeff_lift S CA CΦ (m := 0) hab
      (A := A) (A' := A') (B := B) (Φ := Φ) (Φ' := Φ')
      (by simpa only [zero_add] using hA) (contDiffOn_zero.mpr hA')
      (by simpa only [zero_add] using hB) (by simpa only [zero_add] using hΦ)
      (contDiffOn_zero.mpr hΦ')
  have hSum : ContinuousOn (fun p : P => ∑ j : Fin 2, d j p) I :=
    continuousOn_finsetSum (s := Finset.univ) fun j _ => hd j
  have hEq (p : P) (hp : p ∈ I) : Zr p = Zd p - ∑ j : Fin 2, d j p := by
    have ht : p.1 ∈ Icc a b := hp.1
    have hAₜ : ContDiff ℝ 1 (A p.1 ∘ torusProj) := contDiff_torusLift_slice (f := A) hA ht
    have hBₜ : ContDiff ℝ 1 (B p.1 ∘ torusProj) := contDiff_torusLift_slice (f := B) hB ht
    have hΦₜ : ContDiff ℝ 1 (Φ p.1 ∘ torusProj) := contDiff_torusLift_slice (f := Φ) hΦ ht
    have hs : Zd p = Zr p + ∑ j : Fin 2, d j p :=
      symhDiffZerothCoeff_eq_reduced_add_torusPartial_shift S CA CΦ
        (A := A p.1) (A' := A' p.1) (B := B p.1) (Φ := Φ p.1) (Φ' := Φ' p.1)
        hAₜ hBₜ hΦₜ (torusProj p.2)
    exact eq_sub_of_add_eq hs.symm
  change ContinuousOn Zr I
  let : NormedAddCommGroup (Y →L[ℝ] Y) := inferInstanceAs
    (NormedAddCommGroup ((WithLp 2 (OneFormVal 𝔤 × V)) →L[ℝ] (WithLp 2 (OneFormVal 𝔤 × V))))
  exact (hZd.continuousOn.sub hSum).congr hEq


theorem contDiffOn_torusLift_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → Torus2 → F} {a b : ℝ} {m : ℕ∞ω}
    (hf : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2)) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => f (-q.1) (torusProj q.2))
      (Icc (-b) (-a) ×ˢ univ) := by
  let reverse (q : ℝ × (Fin 2 → ℝ)) : ℝ × (Fin 2 → ℝ) := (-q.1, q.2)
  have hReverse : ContDiff ℝ m reverse := contDiff_fst.neg.prodMk contDiff_snd
  have hMaps : MapsTo reverse (Icc (-b) (-a) ×ˢ univ) (Icc a b ×ˢ univ) := by
    intro q hq
    exact ⟨⟨by simpa [reverse] using neg_le_neg hq.1.2,
      by simpa [reverse] using neg_le_neg hq.1.1⟩, mem_univ _⟩
  exact hf.comp hReverse.contDiffOn hMaps

theorem symhDiffAdjustedCoeff_reversed_regularity (S : YMHSetting n 𝔤 V)
    (CA : 𝔤 →ₗ[ℝ] 𝔤) (CΦ : V →ₗ[ℝ] V) {a b : ℝ} (hab : a < b)
    {A A' B : ℝ → Torus2 → OneFormVal 𝔤} {Φ Φ' : ℝ → Torus2 → V}
    (hA : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => A q.1 (torusProj q.2)) (Icc a b ×ˢ univ))
    (hA' : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => A' q.1 (torusProj q.2)) (Icc a b ×ˢ univ))
    (hB : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Icc a b ×ˢ univ))
    (hΦ : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => Φ q.1 (torusProj q.2)) (Icc a b ×ˢ univ))
    (hΦ' : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => Φ' q.1 (torusProj q.2)) (Icc a b ×ˢ univ)) :
    (∀ j, ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) =>
        symhDiffDivCoeff (V := V) S (B (-q.1)) j (torusProj q.2) +
          symhDiffShiftCoeff S (A (-q.1)) (B (-q.1)) (Φ (-q.1)) j (torusProj q.2))
        (Icc (-b) (-a) ×ˢ univ)) ∧
    (∀ j, ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) =>
        symhDiffDriftCoeff S (A' (-q.1)) (Φ' (-q.1)) j (torusProj q.2) -
          symhDiffShiftCoeff S (A (-q.1)) (B (-q.1)) (Φ (-q.1)) j (torusProj q.2))
        (Icc (-b) (-a) ×ˢ univ)) ∧
    ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) =>
        symhDiffReducedZerothCoeff S CA CΦ (A (-q.1)) (A' (-q.1)) (B (-q.1)) (Φ (-q.1))
          (Φ' (-q.1)) (torusProj q.2)) (Icc (-b) (-a) ×ˢ univ) := by
  have hAr := contDiffOn_torusLift_neg hA
  have hA'r := contDiffOn_torusLift_neg hA'
  have hBr := contDiffOn_torusLift_neg hB
  have hΦr := contDiffOn_torusLift_neg hΦ
  have hΦ'r := contDiffOn_torusLift_neg hΦ'
  have hD (j : Fin 2) := contDiffOn_symhDiffShiftCoeff_lift S
    (A := fun t => A (-t)) (B := fun t => B (-t)) (Φ := fun t => Φ (-t)) hAr hBr hΦr j
  have hP (j : Fin 2) := contDiffOn_symhDiffDivCoeff_lift (V := V) S (B := fun t => B (-t)) hBr j
  have hQ (j : Fin 2) := contDiffOn_symhDiffDriftCoeff_lift S
    (A' := fun t => A' (-t)) (Φ' := fun t => Φ' (-t)) hA'r hΦ'r j
  let : NormedAddCommGroup
      (WithLp 2 (OneFormVal 𝔤 × V) →L[ℝ] WithLp 2 (OneFormVal 𝔤 × V)) :=
    ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
  refine ⟨fun j => (hP j).continuousOn.add (hD j).continuousOn,
    fun j => ((hQ j).sub (hD j)).of_le (by simp), ?_⟩
  exact continuousOn_symhDiffReducedZerothCoeff_lift S CA CΦ (neg_lt_neg hab)
    (A := fun t => A (-t)) (A' := fun t => A' (-t)) (B := fun t => B (-t))
    (Φ := fun t => Φ (-t)) (Φ' := fun t => Φ' (-t))
    (hAr.of_le (by simp)) hA'r.continuousOn (hBr.of_le (by simp)) (hΦr.of_le (by simp))
    hΦ'r.continuousOn

theorem divergenceFormAdjointOp_symhDiff_eq_shifted (S : YMHSetting n 𝔤 V)
    (CA : 𝔤 →ₗ[ℝ] 𝔤) (CΦ : V →ₗ[ℝ] V) {A A' B : Torus2 → OneFormVal 𝔤} {Φ Φ' : Torus2 → V}
    {u : Torus2 → WithLp 2 (OneFormVal 𝔤 × V)}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (hΦ : ContDiff ℝ 1 (Φ ∘ torusProj))
    (hQ : ∀ j, ContDiff ℝ 1 (symhDiffDriftCoeff S A' Φ' j ∘ torusProj))
    (hD : ∀ j, ContDiff ℝ 1 (symhDiffShiftCoeff S A B Φ j ∘ torusProj))
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (x : Torus2) :
    divergenceFormAdjointOp (symhDiffDivCoeff (V := V) S B) (symhDiffDriftCoeff S A' Φ')
        (symhDiffZerothCoeff S CA CΦ A A' B Φ Φ') u x =
      divergenceFormAdjointOp
        (fun j y => symhDiffDivCoeff (V := V) S B j y + symhDiffShiftCoeff S A B Φ j y)
        (fun j y => symhDiffDriftCoeff S A' Φ' j y - symhDiffShiftCoeff S A B Φ j y)
        (symhDiffReducedZerothCoeff S CA CΦ A A' B Φ Φ') u x := by
  have hZ : symhDiffZerothCoeff S CA CΦ A A' B Φ Φ' = fun y =>
      symhDiffReducedZerothCoeff S CA CΦ A A' B Φ Φ' y +
        ∑ j, torusPartial j (symhDiffShiftCoeff S A B Φ j) y :=
    funext (symhDiffZerothCoeff_eq_reduced_add_torusPartial_shift S CA CΦ
      (A' := A') (Φ' := Φ') hA hB hΦ)
  rw [hZ]
  exact divergenceFormAdjointOp_add_divergence hQ hD hu x

/-- The actual positive-slab adjoint has an energy and dissipation bound
uniform in the positive left endpoint. The datum remains at the original
terminal time, corresponding to the left endpoint in reversed time. -/
theorem exists_smooth_symhDiffAdjoint_slab_uniform_energy
    (S : YMHSetting n 𝔤 V) {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {Φ₀ : TestDual V}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {CA : 𝔤 →ₗ[ℝ] 𝔤} {CΦ : V →ₗ[ℝ] V}
    {ξε : ℝ → Torus2 → OneFormVal 𝔤} {ζε : ℝ → Torus2 → V}
    {A A' : ℝ → Torus2 → OneFormVal 𝔤} {Φ Φ' : ℝ → Torus2 → V}
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hB : IsInitialClassFlow S κ T A₀ B)
    (h : IsSYMHEpsSol S κ T A₀ Φ₀ B CA CΦ ξε ζε A Φ)
    (h' : IsSYMHEpsSol S κ T A₀ Φ₀ B CA CΦ ξε ζε A' Φ')
    {b : ℝ} (hbT : b ≤ T)
    (g : C(Torus2, WithLp 2 (OneFormVal 𝔤 × V))) (hg : ContDiff ℝ ∞ (g ∘ torusProj)) :
    ∃ M : ℝ, 0 < M ∧ ∀ {a : ℝ} (_ha : 0 < a) (hab : a < b),
      ∃ v : C(Icc (-b) (-a), C(Torus2, WithLp 2 (OneFormVal 𝔤 × V))),
        let w (r : ℝ) := IccExtend (neg_le_neg hab.le) (⇑v) r
        let D (r : ℝ) := symhDiffShiftCoeff S (A (-r)) (B (-r)) (Φ (-r))
        let P (r : ℝ) (j : Fin 2) (x : Torus2) :=
          symhDiffDivCoeff (V := V) S (B (-r)) j x + D r j x
        let Q (r : ℝ) (j : Fin 2) (x : Torus2) :=
          symhDiffDriftCoeff S (A' (-r)) (Φ' (-r)) j x - D r j x
        let R (r : ℝ) := symhDiffReducedZerothCoeff S CA CΦ
          (A (-r)) (A' (-r)) (B (-r)) (Φ (-r)) (Φ' (-r))
        v ⟨-b, le_rfl, neg_le_neg hab.le⟩ = g ∧
        ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => w p.1 (torusProj p.2))
          (Icc (-b) (-a) ×ˢ univ) ∧
        (∀ r ∈ Ioo (-b) (-a), ∀ x : Torus2,
          HasDerivAt (fun s => w s x) (divergenceFormAdjointOp (P r) (Q r) (R r) (w r) x) r) ∧
        ((∫ x, inner ℝ (WithLp.toLp 2 (A b x - A' b x, Φ b x - Φ' b x)) (g x)) =
          ∫ x, inner ℝ (WithLp.toLp 2 (A a x - A' a x, Φ a x - Φ' a x))
            (v ⟨-a, neg_le_neg hab.le, le_rfl⟩ x)) ∧
        ∀ t ∈ Icc (-b) (-a),
          (∫ x, ‖w t x‖ ^ 2) + (∫ r in (-b)..t, ∫ x, ∑ j, ‖torusPartial j (w r) x‖ ^ 2) ≤
            M * ∫ x, ‖g x‖ ^ 2 := by
  obtain ⟨K, hK, hWeight⟩ := exists_symhAdjustedCoeff_energyWeight_le S hκ hB h h'
  let M := Real.exp (2 * K * (b + b ^ (1 - κ) / (1 - κ)))
  refine ⟨M, Real.exp_pos _, ?_⟩
  intro a ha hab
  obtain ⟨v, hDatum, hv, hPDE, hDual⟩ := exists_smooth_symhDiffAdjoint_slab S hB h
    h' ha hab hbT g hg
  refine ⟨v, ?_⟩
  intro w D P Q R
  have hSlice : Icc a b ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans hbT⟩) Subset.rfl
  have hA := h.2.1.mono hSlice
  have hΦ := h.2.2.1.mono hSlice
  have hA' := h'.2.1.mono hSlice
  have hΦ' := h'.2.2.1.mono hSlice
  have hBs := hB.1.2.1.1.mono hSlice
  obtain ⟨hPc, hQc, hRc⟩ :=
    symhDiffAdjustedCoeff_reversed_regularity S CA CΦ hab hA hA' hBs hΦ hΦ'
  have hPDE' (r : ℝ) (hr : r ∈ Ioo (-b) (-a)) (x : Torus2) :
      HasDerivAt (fun s => w s x) (divergenceFormAdjointOp (P r) (Q r) (R r) (w r) x) r := by
    have hr' : r ∈ Icc (-b) (-a) := Ioo_subset_Icc_self hr
    have ht : -r ∈ Icc a b := ⟨by linarith [hr'.2], by linarith [hr'.1]⟩
    have hAx : ContDiff ℝ 1 (A (-r) ∘ torusProj) :=
      (contDiff_torusLift_slice (f := A) hA ht).of_le (by simp)
    have hBx : ContDiff ℝ 1 (B (-r) ∘ torusProj) :=
      (contDiff_torusLift_slice (f := B) hBs ht).of_le (by simp)
    have hΦx : ContDiff ℝ 1 (Φ (-r) ∘ torusProj) :=
      (contDiff_torusLift_slice (f := Φ) hΦ ht).of_le (by simp)
    have hQx (j : Fin 2) : ContDiff ℝ 1
        (symhDiffDriftCoeff S (A' (-r)) (Φ' (-r)) j ∘ torusProj) :=
      (contDiff_torusLift_slice (f := fun s => symhDiffDriftCoeff S (A' s) (Φ' s) j)
        (contDiffOn_symhDiffDriftCoeff_lift S (A' := A') (Φ' := Φ') hA' hΦ' j) ht).of_le (by simp)
    have hDx (j : Fin 2) : ContDiff ℝ 1
        (symhDiffShiftCoeff S (A (-r)) (B (-r)) (Φ (-r)) j ∘ torusProj) :=
      (contDiff_torusLift_slice (f := fun s => symhDiffShiftCoeff S (A s) (B s) (Φ s) j)
        (contDiffOn_symhDiffShiftCoeff_lift S (A := A) (B := B) (Φ := Φ) hA hBs hΦ j) ht).of_le
        (by simp)
    have hvx : ContDiff ℝ 1 (w r ∘ torusProj) :=
      (contDiff_torusLift_slice (f := fun s y => w s y) hv hr').of_le (by simp)
    have hOp := divergenceFormAdjointOp_symhDiff_eq_shifted S CA CΦ hAx hBx hΦx hQx hDx hvx x
    exact (hPDE r hr x).congr_deriv hOp
  refine ⟨hDatum, hv, hPDE', hDual, ?_⟩
  intro t ht
  let k (r : ℝ) := K * (1 + (-r) ^ (-κ))
  have hk : ContinuousOn k (Icc (-b) (-a)) := continuousOn_symhEnergyWeight K κ ha
  have hkB (r : ℝ) (hr : r ∈ Icc (-b) (-a)) (x : Torus2) :
      (1 / 2) * ∑ j, (‖P r j x‖ + ‖Q r j x‖) ^ 2 + ‖R r x‖ ≤ k r :=
    hWeight (-r) ⟨by linarith [hr.2], (by linarith [hr.1] : -r ≤ b).trans hbT⟩ x
  have hEnergy : (∫ x, ‖w t x‖ ^ 2) + (∫ r in (-b)..t, ∫ x, ∑ j, ‖torusPartial j (w r) x‖ ^ 2) ≤
      Real.exp (∫ r in (-b)..t, 2 * k r) * ∫ x, ‖w (-b) x‖ ^ 2 :=
    integral_norm_sq_add_dissipation_le_of_divergenceFormAdjointOp
      (P := P) (Q := Q) (R := R) (v := fun r => ⇑(w r)) (k := k)
      (neg_lt_neg hab) hPc hQc hRc (hv.of_le (by simp)) hk hkB hPDE' ht
  have hIntegral : (∫ r in (-b)..t, 2 * k r) ≤ ∫ r in (-b)..(-a), 2 * k r := by
    apply intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    · apply (ae_restrict_iff' measurableSet_Ioc).2
      exact Filter.Eventually.of_forall fun r hr => mul_nonneg zero_le_two
        (mul_nonneg hK (add_nonneg zero_le_one (Real.rpow_nonneg (by linarith [hr.2]) _)))
    · exact (continuousOn_const.mul hk).intervalIntegrable_of_Icc (neg_le_neg hab.le)
  have hExp : Real.exp (∫ r in (-b)..t, 2 * k r) ≤ M :=
    Real.exp_le_exp.mpr (hIntegral.trans (integral_symhEnergyWeight_le hK ha hab.le hκ₁))
  have hG : w (-b) = g :=
    (IccExtend_of_mem (neg_le_neg hab.le) (⇑v) ⟨le_rfl, neg_le_neg hab.le⟩).trans hDatum
  rw [hG] at hEnergy
  exact hEnergy.trans (mul_le_mul_of_nonneg_right hExp
    (integral_nonneg fun x => sq_nonneg ‖g x‖))

end YangMillsGlobal

end
