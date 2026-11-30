/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalLollipopUniformMajorant

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Stochastic.CylindricalLollipopPairingContinuity
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # The exact uniform curvature lollipop moment bound -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

private theorem aemeasurable_iSup_of_ae_continuous
    {Ω A : Type*} [MeasurableSpace Ω] [TopologicalSpace A] [SecondCountableTopology A]
    {P : Measure Ω} {F : A → Ω → ℝ≥0∞}
    (hMeas : ∀ a, AEMeasurable (F a) P)
    (hCont : ∀ᵐ ω ∂P, Continuous (fun a => F a ω)) :
    AEMeasurable (fun ω => ⨆ a, F a ω) P := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense A
  have : Countable D := hDc.to_subtype
  refine (AEMeasurable.iSup (fun d : D => hMeas d)).congr ?_
  filter_upwards [hCont] with ω hω
  apply le_antisymm
  · exact iSup_le fun d : D => le_iSup (fun a => F a ω) d
  · apply iSup_le
    have hClosed : IsClosed {a : A | F a ω ≤ ⨆ d : D, F d ω} :=
      isClosed_le hω continuous_const
    have hSub : D ⊆ {a : A | F a ω ≤ ⨆ d : D, F d ω} :=
      fun a ha => le_iSup (fun d : D => F d ω) ⟨a, ha⟩
    have hAll := closure_minimal hSub hClosed
    rw [hDd.closure_eq] at hAll
    exact fun a => hAll (mem_univ a)

private theorem aemeasurable_torusPartial_of_ae_differentiableAt
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {v : Ω → Torus2 → E} (hv : ∀ x, AEMeasurable (fun ω => v ω x) P)
    (i : Fin 2) (x : Torus2)
    (hdiff : ∀ᵐ ω ∂P, DifferentiableAt ℝ
      (fun r : ℝ => v ω (x + Pi.single i (r : AddCircle (2 * Real.pi)))) 0) :
    AEMeasurable (fun ω => torusPartial i (v ω) x) P := by
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let a (k : ℕ) : Torus2 := x + Pi.single i (r k : AddCircle (2 * Real.pi))
  have hr : Tendsto r atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => show 0 < r k by
        dsimp [r]
        positivity⟩
  refine aemeasurable_of_tendsto_metrizable_ae' (f := fun k ω =>
    (r k)⁻¹ • (v ω (a k) - v ω x))
    (fun k => aemeasurable_const.smul ((hv (a k)).sub (hv x))) ?_
  filter_upwards [hdiff] with ω hω
  have hd := hω.hasDerivAt.tendsto_slope_zero_right.comp hr
  simpa [a, torusPartial, slope, Function.comp_def] using hd

private theorem aemeasurable_covDOneForm_of_ae_smooth
    {Ω 𝔤 : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [MeasurableSpace 𝔤] [BorelSpace 𝔤] [MeasurableSpace (OneFormVal 𝔤)]
    [BorelSpace (OneFormVal 𝔤)] {P : Measure Ω}
    {v : Ω → Torus2 → OneFormVal 𝔤}
    (hMeas : ∀ x, AEMeasurable (fun ω => v ω x) P)
    (hSmooth : ∀ᵐ ω ∂P, ContDiff ℝ 1 (v ω ∘ torusProj))
    (act : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] 𝔤) (A : Torus2 → OneFormVal 𝔤) (i : Fin 2) (x : Torus2) :
    AEMeasurable (fun ω => covDOneForm act A i (v ω) x) P := by
  let proj (j : Fin 2) : OneFormVal 𝔤 →L[ℝ] 𝔤 :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hComponent (j : Fin 2) (z : Torus2) :
      AEMeasurable (fun ω => v ω z j) P :=
    (proj j).continuous.measurable.comp_aemeasurable (hMeas z)
  have hD (j : Fin 2) :
      AEMeasurable (fun ω => torusPartial i (fun z => v ω z j) x) P := by
    apply aemeasurable_torusPartial_of_ae_differentiableAt (hComponent j)
    filter_upwards [hSmooth] with ω hω
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have hline : DifferentiableAt ℝ (fun t : ℝ => ξ + t • Pi.single i (1 : ℝ)) 0 :=
      ((differentiableAt_id.smul_const (Pi.single i (1 : ℝ))).const_add ξ)
    have hcomp := (((proj j).contDiff.comp hω).differentiable (by simp)).differentiableAt.comp
      0 hline
    have htranslate (t : ℝ) : torusProj (ξ + t • Pi.single i (1 : ℝ)) =
        torusProj ξ + Pi.single i (t : AddCircle (2 * Real.pi)) := by
      ext k
      by_cases hk : k = i
      · subst k
        simp [torusProj]
      · simp [torusProj, hk]
    change DifferentiableAt ℝ (fun t : ℝ =>
      proj j (v ω (torusProj ξ + Pi.single i (t : AddCircle (2 * Real.pi))))) 0
    simpa only [Function.comp_def, htranslate] using hcomp
  unfold covDOneForm
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => 𝔤)).measurable.comp_aemeasurable
  apply AEMeasurable.of_eval
  intro j
  exact (hD j).add ((act (A x i)).toContinuousLinearMap.continuous.measurable.comp_aemeasurable
    (hComponent j x))

private theorem aemeasurable_lollipop_biSup_of_ae_continuous
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [SecondCountableTopology X]
    {P : Measure Ω} {T H : ℝ} (hT : 0 < T) (hH : 0 < H)
    {F : ℝ → ℝ → X → Ω → ℝ≥0∞}
    (hMeas : ∀ b ∈ Ioc 0 T, ∀ s ∈ Ioc 0 H, ∀ x, AEMeasurable (F b s x) P)
    (hCont : ∀ i j : ℕ, ∀ᵐ ω ∂P,
      Continuous (fun p : (Icc (cylindricalDyadicRadius T i) T ×
          Icc (cylindricalDyadicRadius H j) (2 * cylindricalDyadicRadius H j)) × X =>
        F p.1.1 p.1.2 p.2 ω)) :
    AEMeasurable (fun ω => ⨆ b ∈ Ioc 0 T, ⨆ s ∈ Ioc 0 H, ⨆ x, F b s x ω) P := by
  let A (i : ℕ) := Icc (cylindricalDyadicRadius T i) T
  let B (j : ℕ) := Icc (cylindricalDyadicRadius H j) (2 * cylindricalDyadicRadius H j)
  have ha (i : ℕ) : A i ⊆ Ioc 0 T :=
    fun _ hb => ⟨(cylindricalDyadicRadius_pos hT i).trans_le hb.1, hb.2⟩
  have hb (j : ℕ) : B j ⊆ Ioc 0 H :=
    fun _ hs => ⟨(cylindricalDyadicRadius_pos hH j).trans_le hs.1,
      hs.2.trans (two_mul_cylindricalDyadicRadius_le hH j)⟩
  have hcover {R : ℝ} (hR : 0 < R) {u : ℝ} (hu : u ∈ Ioc 0 R) :
      ∃ i, u ∈ Icc (cylindricalDyadicRadius R i) (2 * cylindricalDyadicRadius R i) := by
    have hpair : (u, u) ∈ ⋃ i, cylindricalDyadicBand R R i := by
      rw [← Ioc_prod_Icc_eq_iUnion_cylindricalDyadicBand hR R]
      exact ⟨hu, Ioc_subset_Icc_self hu⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hpair
    exact ⟨i, hi.1⟩
  have hMeasBand (i j : ℕ) :
      AEMeasurable (fun ω => ⨆ p : (A i × B j) × X, F p.1.1 p.1.2 p.2 ω) P :=
    aemeasurable_iSup_of_ae_continuous
      (fun p => hMeas p.1.1 (ha i p.1.1.2) p.1.2 (hb j p.1.2.2) p.2) (hCont i j)
  refine (AEMeasurable.iSup fun i => AEMeasurable.iSup fun j => hMeasBand i j).congr ?_
  filter_upwards with ω
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun j => iSup_le fun p : (A i × B j) × X => ?_
    exact le_iSup_of_le (p.1.1 : ℝ) (le_iSup_of_le (ha i p.1.1.2)
      (le_iSup_of_le (p.1.2 : ℝ) (le_iSup_of_le (hb j p.1.2.2)
        (le_iSup (fun x => F p.1.1 p.1.2 x ω) p.2))))
  · refine iSup_le fun b => iSup_le fun hb => iSup_le fun s => iSup_le fun hs => iSup_le fun x => ?_
    obtain ⟨i, hi⟩ := hcover hT hb
    obtain ⟨j, hj⟩ := hcover hH hs
    let p : (A i × B j) × X := ((⟨b, hi.1, hb.2⟩, ⟨s, hj⟩), x)
    exact le_iSup_of_le i (le_iSup_of_le j (le_iSup (fun p : (A i × B j) × X =>
      F p.1.1 p.1.2 p.2 ω) p))

private theorem aemeasurable_iSup_covHolderNormOf_of_ae_continuous
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} {T H κ : ℝ}
    (hT : 0 < T) (hH : 0 < H) (hκ : 0 < κ)
    {v : Ω → ℝ → ℝ → Torus2 → E}
    (D : ℝ → ℝ → Fin 2 → (Torus2 → E) → Torus2 → E)
    (hv : ∀ b ∈ Ioc 0 T, ∀ s ∈ Ioc 0 H, ∀ x, AEMeasurable (fun ω => v ω b s x) P)
    (hD : ∀ b ∈ Ioc 0 T, ∀ s ∈ Ioc 0 H, ∀ i x,
      AEMeasurable (fun ω => D b s i (v ω b s) x) P)
    (hvCont : ∀ i j : ℕ, ∀ᵐ ω ∂P,
      Continuous (fun p : (Icc (cylindricalDyadicRadius T i) T ×
          Icc (cylindricalDyadicRadius H j) (2 * cylindricalDyadicRadius H j)) × Torus2 =>
        v ω p.1.1 p.1.2 p.2))
    (hDCont : ∀ i j : ℕ, ∀ᵐ ω ∂P, ∀ k : Fin 2,
      Continuous (fun p : (Icc (cylindricalDyadicRadius T i) T ×
          Icc (cylindricalDyadicRadius H j) (2 * cylindricalDyadicRadius H j)) × Torus2 =>
        D p.1.1 p.1.2 k (v ω p.1.1 p.1.2) p.2)) :
    AEMeasurable (fun ω => ⨆ b ∈ Ioc 0 T, covHolderNormOf (D b) (-κ) H (v ω b)) P := by
  let w (a s : ℝ) := min (s ^ a) 1
  have hwPos (a s : ℝ) (hs : s ∈ Ioc 0 H) : 0 ≤ w a s :=
    le_min (Real.rpow_nonneg hs.1.le _) zero_le_one
  have hwCont (a : ℝ) (ha : 0 ≤ a) : Continuous (w a) :=
    (Real.continuous_rpow_const ha).min continuous_const
  let F₀ (b s : ℝ) (x : Torus2) (ω : Ω) :=
    ENNReal.ofReal (w (κ / 2) s * ‖v ω b s x‖)
  let F₁ (b s : ℝ) (x : Torus2 × Torus2) (ω : Ω) :=
    ENNReal.ofReal (w ((κ + 1) / 2) s *
      (‖D b s 0 (v ω b s) x.1‖ + ‖D b s 1 (v ω b s) x.2‖))
  have h₀ := aemeasurable_lollipop_biSup_of_ae_continuous hT hH (F := F₀)
    (fun b hb s hs x => (aemeasurable_const.mul (hv b hb s hs x).norm).ennreal_ofReal)
    (fun i j => (hvCont i j).mono fun ω hω => by
      exact ENNReal.continuous_ofReal.comp
        (((hwCont _ (by positivity)).comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_fst))).mul hω.norm))
  have h₁ := aemeasurable_lollipop_biSup_of_ae_continuous hT hH (F := F₁)
    (fun b hb s hs x => (aemeasurable_const.mul
      ((hD b hb s hs 0 x.1).norm.add (hD b hb s hs 1 x.2).norm)).ennreal_ofReal)
    (fun i j => (hDCont i j).mono fun ω hω => by
      let L := Icc (cylindricalDyadicRadius T i) T ×
        Icc (cylindricalDyadicRadius H j) (2 * cylindricalDyadicRadius H j)
      have hπ₁ : Continuous (fun p : L × (Torus2 × Torus2) => (p.1, p.2.1)) :=
        continuous_fst.prodMk (continuous_fst.comp continuous_snd)
      have hπ₂ : Continuous (fun p : L × (Torus2 × Torus2) => (p.1, p.2.2)) :=
        continuous_fst.prodMk (continuous_snd.comp continuous_snd)
      have hLeft := (hω 0).comp hπ₁
      have hRight := (hω 1).comp hπ₂
      exact ENNReal.continuous_ofReal.comp
        (((hwCont _ (by positivity)).comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_fst))).mul (hLeft.norm.add hRight.norm)))
  refine (h₀.sup h₁).congr ?_
  filter_upwards with ω
  unfold covHolderNormOf
  simp only [neg_neg, iSup_sup_eq]
  apply congrArg₂ (· ⊔ ·)
  · refine iSup_congr fun b => iSup_congr fun hb => iSup_congr fun s => iSup_congr fun hs => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun x => ?_
    dsimp only [F₀]
    rw [ENNReal.ofReal_mul (hwPos _ _ hs), ofReal_norm]
  · refine iSup_congr fun b => iSup_congr fun hb => iSup_congr fun s => iSup_congr fun hs => ?_
    rw [Fin.sum_univ_two, ENNReal.iSup_add, iSup_prod, ENNReal.mul_iSup]
    refine iSup_congr fun x => ?_
    rw [ENNReal.add_iSup, ENNReal.mul_iSup]
    refine iSup_congr fun y => ?_
    dsimp only [F₁]
    rw [ENNReal.ofReal_mul (hwPos _ _ hs), ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      ofReal_norm, ofReal_norm]

private theorem aemeasurable_normalized_curvatureLollipop
    {Ω 𝔤 V : Type*} {n : ℕ} [MeasurableSpace Ω]
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {P : Measure Ω} {S : YMHSetting n 𝔤 V} {T H κ : ℝ} (hT : 0 < T)
    (hH : 0 < H) (hH₁ : H ≤ 1) (hκ : 0 < κ) (hκ₁ : κ < 1 / 2)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 (T + H)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket (T + H) B q)
    {u : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hu : ∀ᵐ ω ∂P, IsContNegHolderOn (-κ) (Icc 0 T) (u ω))
    (hMeas : ∀ b ∈ Ioc 0 T, ∀ s ∈ Ioc 0 H, ∀ x : Torus2,
      AEMeasurable (fun ω => pairKernel (u ω b) (fun y => q b y (b + s) x)) P)
    (hCont : ∀ i j : ℕ, ∀ᵐ ω ∂P, ∀ k : Fin 2,
      Continuous (fun p : (Icc (cylindricalDyadicRadius T i) T ×
          Icc (cylindricalDyadicRadius H j) (2 * cylindricalDyadicRadius H j)) × Torus2 =>
        covDOneForm S.bracket (B (p.1.1 + p.1.2)) k
          (fun x => pairKernel (u ω p.1.1) (fun y => q p.1.1 y (p.1.1 + p.1.2) x)) p.2)) :
    AEMeasurable (fun ω => ENNReal.ofReal (H ^ (-(κ / 5))) *
      (⨆ b ∈ Ioc 0 T, covHolderNormCurv S S.bracket κ (-κ) H (fun s => B (b + s)) (u ω b))) P := by
  let : MeasurableSpace 𝔤 := borel 𝔤
  let : BorelSpace 𝔤 := ⟨rfl⟩
  let v (ω : Ω) (b s : ℝ) (x : Torus2) :=
    pairKernel (u ω b) (fun y => q b y (b + s) x)
  let D (b s : ℝ) (k : Fin 2) := covDOneForm S.bracket (B (b + s)) k
  have hShift (b : ℝ) (hb : b ∈ Ioc 0 T) :
      IsYMFlowOn S (Icc 0 H) (fun s => B (b + s)) :=
    (hB.comp_const_add b).mono fun s hs => ⟨add_nonneg hb.1.le hs.1, add_le_add hb.2 hs.2⟩
  have hSmooth (b : ℝ) (hb : b ∈ Ioc 0 T) (s : ℝ) (hs : s ∈ Ioc 0 H) :
      ∀ᵐ ω ∂P, ContDiff ℝ 1 (v ω b s ∘ torusProj) := by
    filter_upwards [hu] with ω hω
    obtain ⟨z, hz⟩ := (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc S
      hκ hκ₁ hH hH₁ (hShift b hb) (hω.1 b (Ioc_subset_Icc_self hb))).1
    have hEq : z s = v ω b s := funext (lollipop_propagation_eq_pairKernel
      (hShift b hb) hq hb.1 (add_le_add hb.2 le_rfl)
      hκ (hκ₁.le.trans (by norm_num)) hz hs)
    rw [← hEq]
    exact (contDiff_torusLift_slice hz.1.1 hs).of_le (by simp)
  have hVCont (i j : ℕ) : ∀ᵐ ω ∂P,
      Continuous (fun p : (Icc (cylindricalDyadicRadius T i) T ×
          Icc (cylindricalDyadicRadius H j) (2 * cylindricalDyadicRadius H j)) × Torus2 =>
        v ω p.1.1 p.1.2 p.2) := by
    filter_upwards [hu] with ω hω
    have hi := cylindricalDyadicRadius_pos hT i
    have hiT : cylindricalDyadicRadius T i ≤ T := by
      have := two_mul_cylindricalDyadicRadius_le hT i
      linarith
    exact continuousOn_pairKernel_lollipopOutgoing hκ (hκ₁.trans (by norm_num))
      hi hiT (cylindricalDyadicRadius_pos hH j) (two_mul_cylindricalDyadicRadius_le hH j) hq hω
  have hDMeas (b : ℝ) (hb : b ∈ Ioc 0 T) (s : ℝ) (hs : s ∈ Ioc 0 H) (i : Fin 2) (x : Torus2) :
      AEMeasurable (fun ω => D b s i (v ω b s) x) P :=
    aemeasurable_covDOneForm_of_ae_smooth (hMeas b hb s hs) (hSmooth b hb s hs)
      S.bracket (B (b + s)) i x
  have hNorm := aemeasurable_iSup_covHolderNormOf_of_ae_continuous hT hH hκ D hMeas hDMeas
    hVCont hCont
  have hScale : AEMeasurable (fun _ : Ω => ENNReal.ofReal (H ^ (-(κ / 5)))) P :=
    aemeasurable_const
  refine (hScale.mul hNorm).congr ?_
  filter_upwards [hu] with ω hω
  have hEq : (⨆ b ∈ Ioc 0 T, covHolderNormOf (D b) (-κ) H (v ω b)) =
      ⨆ b ∈ Ioc 0 T, covHolderNormCurv S S.bracket κ (-κ) H (fun s => B (b + s)) (u ω b) := by
    refine iSup_congr fun b => iSup_congr fun hb => ?_
    exact (covHolderNormCurv_eq_of_lollipop_pairKernel (hShift b hb) hq hb.1
      (add_le_add hb.2 le_rfl) hκ hκ₁ hH hH₁ (hω.1 b (Ioc_subset_Icc_self hb))).symm
  exact congrArg (ENNReal.ofReal (H ^ (-(κ / 5))) * ·) hEq

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- The exact normalized covariant Hölder supremum of the uncut curvature
response is almost everywhere measurable and has the uniform moment bound
of TeX lines 11577–11584. -/
theorem eventually_exists_curvatureLollipop_uniformMoment
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ δ : ℝ}, 0 < κ → κ < 1 / 2 → 0 ≤ δ → δ ≤ κ / 12 →
      ∃ C : ℝ, 0 < C ∧ ∀ {T H C_B : ℝ},
        0 < T → T ≤ 1 → 0 < H → H ≤ 1 → 1 ≤ C_B →
        ∀ (ϰ : ℝ) {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsYMFlowOn S (Icc 0 (T + H)) B →
          lossFactor S C₀ ϰ (T + H) B ≤ ENNReal.ofReal (C_B * (T + H) ^ (-δ)) →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket (T + H) B q →
        ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → χ ∈ dyadicCutoffClass →
        IsCylindricalWiener 𝓕 P W →
        let I := Icc (0 : ℝ) T
        let Q := I × Torus2
        ∃ (V : ℕ → Q × Ω → OneFormVal 𝔤) (u : Ω → ℝ → TestDual (OneFormVal 𝔤))
          (hVc : ∀ k ω, Continuous fun p => V k (p, ω)),
          (∀ k, Measurable (V k)) ∧
          (∀ k (p : Q), 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P, Tendsto
            (fun r => noisePathIntegral (W ω)
              (fun s y => rhoEps ρ ((1 / 2 : ℝ) ^ k) ((p.1 : ℝ) - s) • q s y p.1 p.2) r p.1)
            (𝓝[>] (0 : ℝ)) (𝓝 (V k (p, ω)))) ∧
          (∀ᵐ ω ∂P,
            (∀ k (p : Q), (p.1 : ℝ) = 0 → V k (p, ω) = 0) ∧
            IsContNegHolderOn (-κ) I (u ω) ∧
            TendstoNegHolderUniformlyOn (-κ) I
              (fun k t => if ht : t ∈ I then torusContinuousTestDual
                ⟨fun x => V k ((⟨t, ht⟩, x), ω),
                  (hVc k ω).comp (continuous_const.prodMk continuous_id)⟩ else 0) (u ω) atTop) ∧
          let Z : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (H ^ (-(κ / 5))) *
            (⨆ b ∈ Ioc 0 T,
              covHolderNormCurv S S.bracket κ (-κ) H (fun t => B (b + t)) (u ω b))
          AEMeasurable Z P ∧
            ∀ p : ℝ, 2 ≤ p → eLpNorm Z (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (C * C_B * Real.sqrt C_B * Real.sqrt p) := by
  filter_upwards [eventually_exists_curvatureLollipop_uniformMajorant_with_pairMeas
    (P := P) (W := W) S] with C₀ hSource
  intro κ δ hκ hκ₁ hδ hδκ
  obtain ⟨C, hC, hSource⟩ := hSource hκ hκ₁ hδ hδκ
  refine ⟨C, hC, ?_⟩
  intro T H C_B hT hT₁ hH hH₁ hCB ϰ B hB hLoss q hq ρ χ hρ hχ hW I Q
  obtain ⟨X, u, hXc, hXm, hXPath, hULimit, hPairMeas, M, hM, hDom, hMoment⟩ :=
    hSource hT hT₁ hH hH₁ hCB ϰ hB hLoss hq hρ hχ hW
  have hu := hULimit.mono fun _ h => h.2.1
  have hNorm := aemeasurable_normalized_curvatureLollipop hT hH hH₁ hκ hκ₁ hB hq hu
    hPairMeas (fun i j => hu.mono fun _ hω k => by
      have hi := cylindricalDyadicRadius_pos hT i
      have hiT : cylindricalDyadicRadius T i ≤ T := by
        linarith only [hi, two_mul_cylindricalDyadicRadius_le hT i]
      exact continuous_covDOneForm_pairKernel_lollipopOutgoing hκ hκ₁ hH hH₁ hi hiT
        (cylindricalDyadicRadius_pos hH j) (two_mul_cylindricalDyadicRadius_le hH j) hB hq hω k)
  refine ⟨X, u, hXc, hXm, hXPath, hULimit, hNorm, fun p hp => ?_⟩
  refine (eLpNorm_mono_enorm_ae hNorm.aestronglyMeasurable ?_).trans (hMoment p hp)
  exact hDom

end YangMillsGlobal

end
