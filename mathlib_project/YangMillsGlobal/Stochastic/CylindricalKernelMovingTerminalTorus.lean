/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelParametricFrom
public import YangMillsGlobal.Stochastic.CylindricalKernelCovariantRowBounds
public import YangMillsGlobal.Stochastic.CylindricalKernelInitialContinuity
public import Mathlib.Topology.Bases
import YangMillsGlobal.Stochastic.CylindricalKernelTerminalRegulator
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Continuous moving-terminal regularized noise on the torus

The box process is constant on each fibre of the map to the space-time torus on
one event of full measure. It descends to a jointly measurable process with
continuous sample paths on the slab.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

/-- Terminal time: coordinate `0` of the 3D box, affinely onto `[t₀, t₁]`. -/
@[expose] noncomputable def boxTerminalTime (t₀ t₁ : ℝ) (θ : Fin 3 → unitInterval) : ℝ :=
  t₀ + (θ 0 : ℝ) * (t₁ - t₀)

/-- Evaluation point: coordinates `1, 2` of the box, onto the closed cell `[0, 2π]²`. -/
@[expose] noncomputable def boxCellPoint (θ : Fin 3 → unitInterval) : Fin 2 → ℝ :=
  fun j => 2 * Real.pi * (θ j.succ : ℝ)

theorem boxTerminalTime_mem_Icc {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) (θ : Fin 3 → unitInterval) :
    boxTerminalTime t₀ t₁ θ ∈ Icc t₀ t₁ := by
  unfold boxTerminalTime
  constructor
  · have := mul_nonneg (θ 0).2.1 (sub_nonneg.2 h); linarith
  · have := mul_le_of_le_one_left (sub_nonneg.2 h) (θ 0).2.2; linarith

theorem boxCellPoint_mem_cell (θ : Fin 3 → unitInterval) (j : Fin 2) :
    boxCellPoint θ j ∈ Icc 0 (2 * Real.pi) := by
  unfold boxCellPoint
  exact ⟨mul_nonneg (by positivity) (θ j.succ).2.1,
    mul_le_of_le_one_right (by positivity) (θ j.succ).2.2⟩

theorem lipschitzWith_boxTerminalTime {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) :
    LipschitzWith (t₁ - t₀).toNNReal (fun θ : Fin 3 → unitInterval => boxTerminalTime t₀ t₁ θ) := by
  refine LipschitzWith.of_dist_le_mul fun θ θ' => ?_
  have hc : 0 ≤ t₁ - t₀ := sub_nonneg.2 h
  have e : boxTerminalTime t₀ t₁ θ - boxTerminalTime t₀ t₁ θ' =
      ((θ 0 : ℝ) - θ' 0) * (t₁ - t₀) := by unfold boxTerminalTime; ring
  have h0 : |(θ 0 : ℝ) - θ' 0| ≤ dist θ θ' := by
    rw [← Real.dist_eq]
    simpa only [Subtype.dist_eq] using dist_le_pi_dist θ θ' 0
  change dist (boxTerminalTime t₀ t₁ θ) (boxTerminalTime t₀ t₁ θ') ≤ _
  rw [Real.dist_eq, e, abs_mul, abs_of_nonneg hc, Real.coe_toNNReal _ hc, mul_comm]
  exact mul_le_mul_of_nonneg_left h0 hc

theorem lipschitzWith_boxCellPoint : LipschitzWith (2 * Real.pi).toNNReal boxCellPoint := by
  refine LipschitzWith.of_dist_le_mul fun θ θ' => ?_
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  rw [Real.coe_toNNReal _ hπ]
  refine (dist_pi_le_iff (by positivity)).2 fun j => ?_
  have e : boxCellPoint θ j - boxCellPoint θ' j =
      2 * Real.pi * ((θ j.succ : ℝ) - θ' j.succ) := by unfold boxCellPoint; ring
  have h : |(θ j.succ : ℝ) - θ' j.succ| ≤ dist θ θ' := by
    rw [← Real.dist_eq]
    simpa only [Subtype.dist_eq] using dist_le_pi_dist θ θ' j.succ
  rw [Real.dist_eq, e, abs_mul, abs_of_nonneg hπ]
  exact mul_le_mul_of_nonneg_left h hπ

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {W : Ω → ℝ → TestDual Y} [IsProbabilityMeasure P]

/-- A continuous version in terminal time and the spatial coordinates of a closed torus cell. -/
theorem IsCylindricalWiener.exists_continuous_unitBox_regularizedFundamentalNoise_movingTerminal
    [MeasurableSpace Y] [BorelSpace Y] (hW : IsCylindricalWiener 𝓕 P W)
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ≥0}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L (T : ℝ) K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    {a t₀ t₁ : ℝ} (ha : 0 < a) (hat : a + ε ^ 2 ≤ t₀) (ht : t₀ ≤ t₁) (ht₁ : t₁ ≤ T) :
    let J (θ : Fin 3 → unitInterval) :=
      regularizedCovariantHeatKernel K ρ ε (boxTerminalTime t₀ t₁ θ) (torusProj (boxCellPoint θ))
    ∃ V : (Fin 3 → unitInterval) × Ω → Y, Measurable V ∧
      (∀ ω, Continuous fun θ => V (θ, ω)) ∧
      ∀ θ, ∀ᵐ ω ∂P, Tendsto
        (fun r => noisePathIntegral (W ω) (J θ) r (boxTerminalTime t₀ t₁ θ))
        (𝓝[>] a) (𝓝 (V (θ, ω))) := by
  intro J
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε ^ 2 / 2 := ⟨_, rfl⟩
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hτ := boxTerminalTime_mem_Icc ht
  have hat0 : a ≤ t₀ := by linarith
  have hlow (θ : Fin 3 → unitInterval) : a + δ < boxTerminalTime t₀ t₁ θ := by
    linarith [(hτ θ).1]
  let b (θ : Fin 3 → unitInterval) : Icc a (T : ℝ) :=
    ⟨boxTerminalTime t₀ t₁ θ, by linarith [(hτ θ).1], (hτ θ).2.trans ht₁⟩
  let u (θ : Fin 3 → unitInterval) : Icc a (T : ℝ) :=
    ⟨boxTerminalTime t₀ t₁ θ - δ, by linarith [hlow θ],
      by linarith [(hτ θ).2, ht₁]⟩
  have hbL : LipschitzWith (t₁ - t₀).toNNReal b := LipschitzWith.of_dist_le_mul fun θ θ' => by
    simpa only [Subtype.dist_eq, b] using
      (lipschitzWith_boxTerminalTime ht).dist_le_mul θ θ'
  have huL : LipschitzWith (t₁ - t₀).toNNReal u := LipschitzWith.of_dist_le_mul fun θ θ' => by
    rw [Subtype.dist_eq]
    change dist (boxTerminalTime t₀ t₁ θ - δ) (boxTerminalTime t₀ t₁ θ' - δ) ≤ _
    rw [dist_sub_right]
    exact (lipschitzWith_boxTerminalTime ht).dist_le_mul θ θ'
  have hgap (θ : Fin 3 → unitInterval) : (u θ : ℝ) + δ ≤ b θ := by
    change boxTerminalTime t₀ t₁ θ - δ + δ ≤ boxTerminalTime t₀ t₁ θ
    linarith
  have hau (θ : Fin 3 → unitInterval) : a < (u θ : ℝ) := by
    change a < boxTerminalTime t₀ t₁ θ - δ
    linarith [hlow θ]
  obtain ⟨C, D, hC, hD⟩ := exists_regularizedCovariantHeatKernel_bounds hK hρ ε ha
    (by linarith : a ≤ (T : ℝ)) hδ u b boxCellPoint hgap boxCellPoint_mem_cell
    (t₁ - t₀).toNNReal (2 * Real.pi).toNNReal hbL lipschitzWith_boxCellPoint
  obtain ⟨V, hV, hcont, hlim, -⟩ :=
    hW.exists_continuous_unitBox_varyingTerminal_noisePathIntegralFrom_of_power 3 ha.le u J
      (t₁ - t₀).toNNReal C D huL (γ := 0) le_rfl (by norm_num)
      (fun θ _ r hr => by
        refine ⟨Ioo 0 (boxTerminalTime t₀ t₁ θ), isOpen_Ioo, fun s hs => ?_, ?_⟩
        · have h2 : s ≤ boxTerminalTime t₀ t₁ θ - δ := hs.2
          exact ⟨(ha.trans hr.1).trans_le hs.1, by linarith⟩
        · exact contDiffOn_regularizedCovariantHeatKernel_source hK hρ ε (b θ).2.2
            (boxCellPoint θ))
      (fun θ s hs z => by simpa only [neg_zero, Real.rpow_zero, mul_one] using hC θ s hs z)
      (fun θ θ' s hs z => by
        simpa only [neg_zero, Real.rpow_zero, mul_one] using hD θ θ' s hs z)
  refine ⟨V, hV, hcont, fun θ => ?_⟩
  filter_upwards [hlim θ (hau θ)] with ω hω
  refine hω.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (hau θ)] with r hr
  exact (noisePathIntegral_regularizedCovariantHeatKernel_eq_of_upper (W ω) K hρ hε
    (torusProj (boxCellPoint θ)) hr.2.le (by linarith [hδ] : (u θ : ℝ) ≤ b θ)
    (by change boxTerminalTime t₀ t₁ θ - (boxTerminalTime t₀ t₁ θ - δ) ≤ ε ^ 2
        linarith)).symm

/-! ### Equality for parameters on opposite faces -/

omit [IsProbabilityMeasure P] in
/-- At a fixed pair of parameters with the same kernel and the same terminal time,
the continuous version agrees almost surely. -/
theorem ae_eq_of_same_kernel_of_tendsto
    {V : (Fin 3 → unitInterval) × Ω → Y} {J : (Fin 3 → unitInterval) → ℝ → Torus2 → Y →L[ℝ] Y}
    {τ : (Fin 3 → unitInterval) → ℝ} {a : ℝ}
    (hlim : ∀ θ, ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) (J θ) r (τ θ))
      (𝓝[>] a) (𝓝 (V (θ, ω))))
    {θ θ' : Fin 3 → unitInterval} (hJ : J θ = J θ') (hτ : τ θ = τ θ') :
    (fun ω => V (θ, ω)) =ᵐ[P] fun ω => V (θ', ω) := by
  filter_upwards [hlim θ, hlim θ'] with ω h h'
  simp only [hJ, hτ] at h
  exact tendsto_nhds_unique h h'

/-- Abstract dense-set upgrade: pairwise a.s. equality of two families of continuous paths,
indexed by a countable set and a separable parameter space, gives one common a.s. event on
which they agree at every parameter. -/
theorem ae_forall_eq_of_continuous_of_forall_ae_eq
    {B Y : Type*} [TopologicalSpace B] [TopologicalSpace.SeparableSpace B]
    [TopologicalSpace Y] [T2Space Y]
    {ι : Type*} [Countable ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f g : ι → B → Ω → Y)
    (hf : ∀ i ω, Continuous fun b => f i b ω)
    (hg : ∀ i ω, Continuous fun b => g i b ω)
    (h : ∀ i b, ∀ᵐ ω ∂P, f i b ω = g i b ω) :
    ∀ᵐ ω ∂P, ∀ i b, f i b ω = g i b ω := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense B
  have : Countable D := hDc.to_subtype
  have hD : ∀ᵐ ω ∂P, ∀ (i : ι) (d : D), f i d ω = g i d ω :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun d => h i d
  filter_upwards [hD] with ω hω i b
  exact congrFun
    (Continuous.ext_on hDd (hf i ω) (hg i ω) (fun d hd => hω i ⟨d, hd⟩)) b

/-- Box parametrisation of the slab: terminal time and torus point. -/
@[expose] noncomputable def boxSlabPoint {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (θ : Fin 3 → unitInterval) : Icc t₀ t₁ × Torus2 :=
  (⟨boxTerminalTime t₀ t₁ θ, boxTerminalTime_mem_Icc ht θ⟩, torusProj (boxCellPoint θ))

theorem continuous_boxSlabPoint {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    Continuous (boxSlabPoint ht) := by
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (continuous_pi fun j => ?_)
  · change Continuous fun θ : Fin 3 → unitInterval => t₀ +(θ 0 : ℝ) * (t₁ - t₀)
    fun_prop
  · change Continuous fun θ : Fin 3 → unitInterval =>
      ((2 * Real.pi * (θ j.succ : ℝ) : ℝ) : AddCircle (2 * Real.pi))
    exact (AddCircle.continuous_mk' (2 * Real.pi)).comp
      (by fun_prop : Continuous fun θ : Fin 3 → unitInterval => 2 * Real.pi * (θ j.succ : ℝ))

theorem surjective_boxSlabPoint {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    Function.Surjective (boxSlabPoint ht) := by
  rintro ⟨t, y⟩
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨s, hs⟩ : ∃ s : unitInterval, t₀ + (s : ℝ) * (t₁ - t₀) = t := by
    rcases ht.lt_or_eq with h | h
    · have hpos : 0 < t₁ - t₀ := sub_pos.2 h
      refine ⟨⟨(t - t₀) / (t₁ - t₀), div_nonneg (sub_nonneg.2 t.2.1) hpos.le,
        (div_le_one₀ hpos).2 (by linarith [t.2.2])⟩, ?_⟩
      change t₀ + (t - t₀) / (t₁ - t₀) * (t₁ - t₀) = t
      rw [div_mul_cancel₀ _ hpos.ne']; ring
    · refine ⟨0, ?_⟩
      rw [Set.Icc.coe_zero, zero_mul, add_zero]
      linarith [t.2.1, t.2.2]
  let c : Fin 2 → unitInterval := fun j =>
    ⟨AddCircle.equivIco (2 * Real.pi) 0 (y j) / (2 * Real.pi),
      div_nonneg (AddCircle.equivIco _ _ (y j)).2.1 hπ.le,
      (div_le_one₀ hπ).2 (by
        have h := (AddCircle.equivIco (2 * Real.pi) 0 (y j)).2.2
        simpa only [zero_add] using h.le)⟩
  refine ⟨(Fin.cons s c : Fin 3 → unitInterval), Prod.ext (Subtype.ext ?_) (funext fun j => ?_)⟩
  · change t₀ + ((Fin.cons s c : Fin 3 → unitInterval) 0 : ℝ) * (t₁ - t₀) = t
    rw [Fin.cons_zero]; exact hs
  · change ((2 * Real.pi * ((Fin.cons s c : Fin 3 → unitInterval) j.succ : ℝ) : ℝ) :
      AddCircle (2 * Real.pi)) = y j
    rw [Fin.cons_succ]
    let z : ℝ := AddCircle.equivIco (2 * Real.pi) 0 (y j)
    change ((2 * Real.pi * (z / (2 * Real.pi)) : ℝ) : AddCircle (2 * Real.pi)) = y j
    have he : (2 * Real.pi) * (z / (2 * Real.pi)) = z :=
      (mul_comm _ _).trans (div_mul_cancel₀ _ hπ.ne')
    exact (congrArg (fun z : ℝ => (z : AddCircle (2 * Real.pi))) he).trans AddCircle.coe_equivIco

theorem isQuotientMap_boxSlabPoint {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    Topology.IsQuotientMap (boxSlabPoint ht) :=
  (continuous_boxSlabPoint ht).isClosedMap.isQuotientMap
    (continuous_boxSlabPoint ht) (surjective_boxSlabPoint ht)

omit [IsProbabilityMeasure P] in
/-- One a.s. event on which the box version is constant on every fibre of the slab map. -/
theorem ae_forall_eq_of_boxSlabPoint_eq {a t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {Φ : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {V : (Fin 3 → unitInterval) × Ω → Y}
    (hcont : ∀ ω, Continuous fun θ => V (θ, ω))
    (hlim : ∀ θ, ∀ᵐ ω ∂P, Tendsto
      (fun r => noisePathIntegral (W ω)
        (Φ (boxTerminalTime t₀ t₁ θ) (torusProj (boxCellPoint θ))) r (boxTerminalTime t₀ t₁ θ))
      (𝓝[>] a) (𝓝 (V (θ, ω)))) :
    ∀ᵐ ω ∂P, ∀ θ θ', boxSlabPoint ht θ = boxSlabPoint ht θ' → V (θ, ω) = V (θ', ω) := by
  let R : Set ((Fin 3 → unitInterval) × (Fin 3 → unitInterval)) :=
    {z | boxSlabPoint ht z.1 = boxSlabPoint ht z.2}
  have h := ae_forall_eq_of_continuous_of_forall_ae_eq (B := ↥R) (ι := Unit) (P := P)
    (fun _ z ω => V (z.1.1, ω)) (fun _ z ω => V (z.1.2, ω))
    (fun _ ω => (hcont ω).comp (continuous_fst.comp continuous_subtype_val))
    (fun _ ω => (hcont ω).comp (continuous_snd.comp continuous_subtype_val))
    (fun _ z => by
      have hz : boxSlabPoint ht z.1.1 = boxSlabPoint ht z.1.2 := z.2
      have hτ : boxTerminalTime t₀ t₁ z.1.1 = boxTerminalTime t₀ t₁ z.1.2 :=
        congrArg Subtype.val (congrArg Prod.fst hz)
      have hP : torusProj (boxCellPoint z.1.1) = torusProj (boxCellPoint z.1.2) :=
        congrArg Prod.snd hz
      exact ae_eq_of_same_kernel_of_tendsto
        (J := fun θ => Φ (boxTerminalTime t₀ t₁ θ) (torusProj (boxCellPoint θ)))
        (τ := fun θ => boxTerminalTime t₀ t₁ θ) hlim (by simp only [hτ, hP]) hτ)
  filter_upwards [h] with ω hω θ θ' hθ
  exact hω () ⟨(θ, θ'), hθ⟩

omit [IsProbabilityMeasure P] in
/-- Descend a continuous box-indexed noise version through the space-time quotient.
The resulting process agrees with the box version simultaneously at every parameter
on one event of full measure. -/
theorem exists_continuous_slab_noisePathIntegral_of_unitBox
    [MeasurableSpace Y] [BorelSpace Y] {a t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) {Φ : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
    {V : (Fin 3 → unitInterval) × Ω → Y} (hV : Measurable V)
    (hcont : ∀ ω, Continuous fun θ => V (θ, ω))
    (hlim : ∀ θ, ∀ᵐ ω ∂P, Tendsto
      (fun r => noisePathIntegral (W ω)
        (Φ (boxTerminalTime t₀ t₁ θ) (torusProj (boxCellPoint θ))) r (boxTerminalTime t₀ t₁ θ))
      (𝓝[>] a) (𝓝 (V (θ, ω)))) :
    ∃ U : (Icc t₀ t₁ × Torus2) × Ω → Y, Measurable U ∧
      (∀ ω, Continuous fun p => U (p, ω)) ∧
      (∀ p : Icc t₀ t₁ × Torus2, ∀ᵐ ω ∂P, Tendsto
        (fun r => noisePathIntegral (W ω) (Φ p.1 p.2) r p.1)
        (𝓝[>] a) (𝓝 (U (p, ω)))) ∧
      (∀ᵐ ω ∂P, ∀ θ, U (boxSlabPoint ht θ, ω) = V (θ, ω)) := by
  classical
  have hfib := ae_forall_eq_of_boxSlabPoint_eq (P := P) (W := W) ht
    (Φ := Φ) hcont hlim
  obtain ⟨N, hSN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hfib)
  have hgood : ∀ ω ∉ N, ∀ θ θ', boxSlabPoint ht θ = boxSlabPoint ht θ' →
      V (θ, ω) = V (θ', ω) := fun ω hω => by
    by_contra h
    exact hω (hSN h)
  let s := Function.surjInv (surjective_boxSlabPoint ht)
  have hs : ∀ p, boxSlabPoint ht (s p) = p := Function.surjInv_eq (surjective_boxSlabPoint ht)
  let U : Icc t₀ t₁ × Torus2 → Ω → Y := fun p ω => if ω ∈ N then 0 else V (s p, ω)
  have hUcont : ∀ ω, Continuous fun p => U p ω := by
    intro ω
    by_cases hω : ω ∈ N
    · simp only [U, ite_eq_left hω]; exact continuous_const
    · simp only [U, ite_eq_right hω]
      rw [(isQuotientMap_boxSlabPoint ht).continuous_iff]
      have he : ((fun p => V (s p, ω)) ∘ boxSlabPoint ht) = fun θ => V (θ, ω) :=
        funext fun θ => hgood ω hω _ _ (hs _)
      rw [he]; exact hcont ω
  have hUmeas : ∀ p, Measurable (U p) := fun p =>
    Measurable.ite hNm measurable_const (hV.comp (measurable_const.prodMk measurable_id))
  have hNae : ∀ᵐ ω ∂P, ω ∉ N := by
    rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using hN0
  refine ⟨Function.uncurry U, measurable_uncurry_of_continuous_of_measurable hUcont hUmeas,
    hUcont, fun p => ?_, ?_⟩
  · filter_upwards [hlim (s p), hNae] with ω hω hωN
    simp only [Function.uncurry_apply_pair, U, ite_eq_right hωN]
    have h1 : boxTerminalTime t₀ t₁ (s p) = p.1 :=
      congrArg Subtype.val (congrArg Prod.fst (hs p))
    have h2 : torusProj (boxCellPoint (s p)) = p.2 := congrArg Prod.snd (hs p)
    simpa only [h1, h2] using hω
  · filter_upwards [hNae] with ω hω θ
    simp only [Function.uncurry_apply_pair, U, ite_eq_right hω]
    exact hgood ω hω _ _ (hs _)

/-- Regularized fundamental noise on the slab `[t₀, t₁] × 𝕋²`, jointly measurable and
sample-continuous in `(t, x)`, with the fixed-point a.s. pathwise limit. -/
theorem IsCylindricalWiener.exists_continuous_slab_regularizedFundamentalNoise_movingTerminal
    [MeasurableSpace Y] [BorelSpace Y] (hW : IsCylindricalWiener 𝓕 P W)
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ≥0}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L (T : ℝ) K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    {a t₀ t₁ : ℝ} (ha : 0 < a) (hat : a + ε ^ 2 ≤ t₀) (ht : t₀ ≤ t₁) (ht₁ : t₁ ≤ T) :
    ∃ V : (Icc t₀ t₁ × Torus2) × Ω → Y, Measurable V ∧
      (∀ ω, Continuous fun p => V (p, ω)) ∧
      ∀ p : Icc t₀ t₁ × Torus2, ∀ᵐ ω ∂P, Tendsto
        (fun r => noisePathIntegral (W ω) (regularizedCovariantHeatKernel K ρ ε p.1 p.2) r p.1)
        (𝓝[>] a) (𝓝 (V (p, ω))) := by
  classical
  obtain ⟨V, hV, hcont, hlim⟩ :=
    hW.exists_continuous_unitBox_regularizedFundamentalNoise_movingTerminal
      hK hρ hε ha hat ht ht₁
  obtain ⟨U, hU, hUcont, hUlim, _⟩ :=
    exists_continuous_slab_noisePathIntegral_of_unitBox ht hV hcont hlim
  exact ⟨U, hU, hUcont, hUlim⟩

omit [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [IsProbabilityMeasure P] in
/-- The supremum of sample path increments transfers under the same surjective
box cover and almost-sure pointwise agreement on every fibre. -/
theorem eLpNorm_slab_incrementSup_eq_of_ae_box
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {V : (Fin 3 → unitInterval) × Ω → Y}
    {U : (Icc t₀ t₁ × Torus2) × Ω → Y}
    (hEq : ∀ᵐ ω ∂P, ∀ θ, U (boxSlabPoint ht θ, ω) = V (θ, ω))
    {θ : Fin 3 → unitInterval} {q : ℝ≥0∞} :
    eLpNorm (fun ω => ⨆ p, ‖U (p, ω) - U (boxSlabPoint ht θ, ω)‖ₑ) q P =
      eLpNorm (fun ω => ⨆ z, ‖V (z, ω) - V (θ, ω)‖ₑ) q P := by
  apply eLpNorm_congr_ae
  filter_upwards [hEq] with ω hω
  refine le_antisymm (iSup_le fun p => ?_) (iSup_le fun z => ?_)
  · obtain ⟨z, rfl⟩ := surjective_boxSlabPoint ht p
    rw [hω z, hω θ]
    exact le_iSup (fun u : Fin 3 → unitInterval => ‖V (u, ω) - V (θ, ω)‖ₑ) z
  · rw [← hω z, ← hω θ]
    exact le_iSup (fun p : Icc t₀ t₁ × Torus2 =>
      ‖U (p, ω) - U (boxSlabPoint ht θ, ω)‖ₑ) (boxSlabPoint ht z)

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤]

/-- The full initial lower-cutoff limit of the actual covariant heat kernel is
sample-continuous on a positive terminal slab and retains its supremum moments. -/
theorem IsCovHeatKernel.exists_continuous_slab_regularizedNoise_initial
    [MeasurableSpace Y] [BorelSpace Y]
    (hW : IsCylindricalWiener 𝓕 P W)
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsCovHeatKernel act T B K)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ × (Fin 2 → ℝ) => B u.1 (torusProj u.2))
      (Ioc (0 : ℝ) T ×ˢ univ))
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t₁) (ht₁ : t₁ ≤ T) :
    ∃ U : (Icc t₀ t₁ × Torus2) × Ω → Y, Measurable U ∧
      (∀ ω, Continuous fun p => U (p, ω)) ∧
      (∀ p : Icc t₀ t₁ × Torus2, ∀ᵐ ω ∂P, Tendsto
        (fun r => noisePathIntegral (W ω) (regularizedCovariantHeatKernel K ρ ε p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (U (p, ω)))) ∧
      ∀ p : Icc t₀ t₁ × Torus2, ∃ C : ℝ≥0, ∀ k : ℝ, 7 ≤ k →
        eLpNorm (fun ω => ⨆ p', ‖U (p', ω) - U (p, ω)‖ₑ) (ENNReal.ofReal k) P ≤
          ENNReal.ofReal (Real.sqrt (k + 2) * (C : ℝ)) := by
  let b (θ : Fin 3 → unitInterval) : Ioc (0 : ℝ) T :=
    ⟨boxTerminalTime t₀ t₁ θ, ht₀.trans_le (boxTerminalTime_mem_Icc ht θ).1,
      (boxTerminalTime_mem_Icc ht θ).2.trans ht₁⟩
  have hb : LipschitzWith (t₁ - t₀).toNNReal b := LipschitzWith.of_dist_le_mul fun θ θ' => by
    simpa only [Subtype.dist_eq, b] using (lipschitzWith_boxTerminalTime ht).dist_le_mul θ θ'
  obtain ⟨V, hV, hVcont, hVlim, hMom⟩ := hK.exists_continuous_unitBox_regularizedNoise_initial
    hW 3 act hskew hB hρ hε b boxCellPoint boxCellPoint_mem_cell (t₁ - t₀).toNNReal
    (2 * Real.pi).toNNReal hb lipschitzWith_boxCellPoint (p₀ := 7) (by norm_num) (by norm_num)
  obtain ⟨U, hU, hUcont, hUlim, hUeq⟩ :=
    exists_continuous_slab_noisePathIntegral_of_unitBox (W := W) ht
      (Φ := regularizedCovariantHeatKernel K ρ ε) hV hVcont hVlim
  refine ⟨U, hU, hUcont, hUlim, fun p => ?_⟩
  obtain ⟨θ, rfl⟩ := surjective_boxSlabPoint ht p
  obtain ⟨C, hC⟩ := hMom θ
  exact ⟨C, fun k hk => (eLpNorm_slab_incrementSup_eq_of_ae_box ht hUeq).trans_le (hC k hk)⟩

/-- The initial curvature-kernel convolution has continuous sample paths on
the terminal slab and the same centered supremum moment estimate as on the box. -/
theorem IsInitialClassFlow.exists_continuous_slab_regularizedCurvatureNoise_initial
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 μ w) {S : YMHSetting n 𝔤 E} {κ T : ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hI : IsInitialClassFlow S κ T A₀ B) (hκ : κ < 1)
    {K : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : IsCovHeatKernelCurv S S.bracket T B K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t₁) (ht₁ : t₁ ≤ T) :
    ∃ U : (Icc t₀ t₁ × Torus2) × Ω → OneFormVal 𝔤, Measurable U ∧
      (∀ ω, Continuous fun p => U (p, ω)) ∧
      (∀ p : Icc t₀ t₁ × Torus2, ∀ᵐ ω ∂μ, Tendsto
        (fun r => noisePathIntegral (w ω) (regularizedCovariantHeatKernel K ρ ε p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (U (p, ω)))) ∧
      ∀ p : Icc t₀ t₁ × Torus2, ∃ C : ℝ≥0, ∀ k : ℝ, 7 ≤ k →
        eLpNorm (fun ω => ⨆ p', ‖U (p', ω) - U (p, ω)‖ₑ) (ENNReal.ofReal k) μ ≤
          ENNReal.ofReal (Real.sqrt (k + 2) * (C : ℝ)) := by
  let b (θ : Fin 3 → unitInterval) : Ioc (0 : ℝ) T :=
    ⟨boxTerminalTime t₀ t₁ θ, ht₀.trans_le (boxTerminalTime_mem_Icc ht θ).1,
      (boxTerminalTime_mem_Icc ht θ).2.trans ht₁⟩
  have hb : LipschitzWith (t₁ - t₀).toNNReal b := LipschitzWith.of_dist_le_mul fun θ θ' => by
    simpa only [Subtype.dist_eq, b] using (lipschitzWith_boxTerminalTime ht).dist_le_mul θ θ'
  obtain ⟨V, hV, hVcont, hVlim, hMom⟩ :=
    hI.exists_continuous_unitBox_regularizedCurvatureNoise_initial
    hW 3 hκ hK hρ hε b boxCellPoint boxCellPoint_mem_cell (t₁ - t₀).toNNReal
    (2 * Real.pi).toNNReal hb lipschitzWith_boxCellPoint (p₀ := 7) (by norm_num) (by norm_num)
  obtain ⟨U, hU, hUcont, hUlim, hUeq⟩ :=
    exists_continuous_slab_noisePathIntegral_of_unitBox (P := μ) (W := w) ht
      (Φ := regularizedCovariantHeatKernel K ρ ε) hV hVcont hVlim
  refine ⟨U, hU, hUcont, hUlim, fun p => ?_⟩
  obtain ⟨θ, rfl⟩ := surjective_boxSlabPoint ht p
  obtain ⟨C, hC⟩ := hMom θ
  exact ⟨C, fun k hk => (eLpNorm_slab_incrementSup_eq_of_ae_box ht hUeq).trans_le (hC k hk)⟩

end YangMillsGlobal


namespace YangMillsGlobal

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {Ω : Type*} [MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
  {P : Measure Ω} {W : Ω → ℝ → TestDual Y}

/-! ### Closed terminal slab `[0, t₁]` by clamping to a positive slab

Retract `(t, x) ↦ (max t a, x)`. Sample paths stay continuous for every `ω`; the lower-cutoff
limit is claimed only for `0 < t`; supremum moments transfer by surjectivity. -/

/-- Clamp the terminal time from `[0, t₁]` up to `[a, t₁]`. -/
private noncomputable def slabClamp {a t₁ : ℝ} (hat : a ≤ t₁) (s : Icc (0 : ℝ) t₁) :
    Icc a t₁ :=
  ⟨max (s : ℝ) a, le_max_right _ _, max_le s.2.2 hat⟩

/-- The clamp on the space-time slab. -/
private noncomputable def slabRetraction {a t₁ : ℝ} (hat : a ≤ t₁)
    (p : Icc (0 : ℝ) t₁ × Torus2) : Icc a t₁ × Torus2 :=
  (slabClamp hat p.1, p.2)

private theorem continuous_slabClamp {a t₁ : ℝ} (hat : a ≤ t₁) :
    Continuous (slabClamp hat) := by
  unfold slabClamp
  exact Continuous.subtype_mk (continuous_subtype_val.max continuous_const) _

private theorem continuous_slabRetraction {a t₁ : ℝ} (hat : a ≤ t₁) :
    Continuous (slabRetraction hat) := by
  unfold slabRetraction
  exact ((continuous_slabClamp hat).comp continuous_fst).prodMk continuous_snd

private theorem surjective_slabClamp {a t₁ : ℝ} (ha : 0 < a) (hat : a ≤ t₁) :
    Function.Surjective (slabClamp hat) := by
  intro q
  refine ⟨⟨(q : ℝ), ha.le.trans q.2.1, q.2.2⟩, Subtype.ext ?_⟩
  exact max_eq_left q.2.1

private theorem surjective_slabRetraction {a t₁ : ℝ} (ha : 0 < a) (hat : a ≤ t₁) :
    Function.Surjective (slabRetraction hat) := by
  rintro ⟨q, y⟩
  obtain ⟨s, hs⟩ := surjective_slabClamp ha hat q
  refine ⟨(s, y), ?_⟩
  change (slabClamp hat s, y) = (q, y)
  rw [hs]

/-- Extend a positive-slab version by clamping the terminal time to the
initial positive slice, while preserving the supremum moments. -/
private theorem exists_continuous_slab_clamp_extension_initial
    [MeasurableSpace Y] [BorelSpace Y]
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    {ε : ℝ} (hε : 0 < ε) {a t₁ : ℝ} (ha : 0 < a) (haε : a ≤ ε ^ 2) (hat : a ≤ t₁)
    {U : (Icc a t₁ × Torus2) × Ω → Y} (hU : Measurable U)
    (hUcont : ∀ ω, Continuous fun p => U (p, ω))
    (hUlim : ∀ p : Icc a t₁ × Torus2, ∀ᵐ ω ∂P, Tendsto
      (fun r => noisePathIntegral (W ω) (regularizedCovariantHeatKernel K ρ ε p.1 p.2) r p.1)
      (𝓝[>] (0 : ℝ)) (𝓝 (U (p, ω))))
    (hMom : ∀ p : Icc a t₁ × Torus2, ∃ C : ℝ≥0, ∀ k : ℝ, 7 ≤ k →
      eLpNorm (fun ω => ⨆ p', ‖U (p', ω) - U (p, ω)‖ₑ) (ENNReal.ofReal k) P ≤
        ENNReal.ofReal (Real.sqrt (k + 2) * (C : ℝ))) :
    ∃ U' : (Icc (0 : ℝ) t₁ × Torus2) × Ω → Y, Measurable U' ∧
      (∀ ω, Continuous fun p => U' (p, ω)) ∧
      (∀ᵐ ω ∂P, ∀ p : Icc (0 : ℝ) t₁ × Torus2,
        (p.1 : ℝ) ≤ a → U' (p, ω) = 0) ∧
      (∀ p : Icc (0 : ℝ) t₁ × Torus2, 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P, Tendsto
        (fun r => noisePathIntegral (W ω) (regularizedCovariantHeatKernel K ρ ε p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (U' (p, ω)))) ∧
      (∀ p : Icc (0 : ℝ) t₁ × Torus2, ∃ C : ℝ≥0, ∀ k : ℝ, 7 ≤ k →
        eLpNorm (fun ω => ⨆ p', ‖U' (p', ω) - U' (p, ω)‖ₑ) (ENNReal.ofReal k) P ≤
          ENNReal.ofReal (Real.sqrt (k + 2) * (C : ℝ))) := by
  classical
  have hcont : ∀ ω, Continuous fun p : Icc (0 : ℝ) t₁ × Torus2 =>
      U (slabRetraction hat p, ω) := fun ω =>
    (hUcont ω).comp (continuous_slabRetraction hat)
  have hmeas : ∀ p : Icc (0 : ℝ) t₁ × Torus2, Measurable fun ω =>
      U (slabRetraction hat p, ω) := fun p =>
    hU.comp (measurable_const.prodMk measurable_id)
  let atA : Icc a t₁ := ⟨a, le_rfl, hat⟩
  have hAtA (x : Torus2) : ∀ᵐ ω ∂P, U ((atA, x), ω) = 0 := by
    filter_upwards [hUlim (atA, x)] with ω hω
    have hz : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        noisePathIntegral (W ω) (regularizedCovariantHeatKernel K ρ ε a x) r a = 0 := by
      filter_upwards [Ioo_mem_nhdsGT ha] with r hr
      exact noisePathIntegral_regularizedCovariantHeatKernel_eq_zero_of_short
        (W ω) K hρ hε x hr.2.le (by linarith [hr.1])
    exact tendsto_nhds_unique (hω.congr' hz) tendsto_const_nhds
  have hAll := ae_forall_eq_of_continuous_of_forall_ae_eq
    (B := Torus2) (ι := Unit) (P := P)
    (fun _ x ω => U ((atA, x), ω)) (fun _ _ _ => (0 : Y))
    (fun _ ω => (hUcont ω).comp (continuous_const.prodMk continuous_id))
    (fun _ _ => continuous_const) (fun _ x => hAtA x)
  have hClamp (p : Icc (0 : ℝ) t₁ × Torus2) (hp : (p.1 : ℝ) ≤ a) :
      slabRetraction hat p = (atA, p.2) :=
    Prod.ext (Subtype.ext (max_eq_right hp)) rfl
  refine ⟨Function.uncurry fun p ω => U (slabRetraction hat p, ω),
    measurable_uncurry_of_continuous_of_measurable hcont hmeas, hcont, ?_, ?_, ?_⟩
  · filter_upwards [hAll] with ω hω p hp
    change U (slabRetraction hat p, ω) = 0
    rw [hClamp p hp]
    exact hω () p.2
  · intro p hp
    by_cases hpa : a ≤ (p.1 : ℝ)
    · -- terminal time already at least `a`: the clamp fixes the terminal time
      have h1 : ((slabRetraction hat p).1 : ℝ) = p.1 := max_eq_left hpa
      filter_upwards [hUlim (slabRetraction hat p)] with ω hω
      rw [h1] at hω
      exact hω
    · -- The clamp evaluates the positive-slab process at its zero initial slice.
      have hlt : (p.1 : ℝ) < a := lt_of_not_ge hpa
      filter_upwards [hAtA p.2] with ω hω
      change Tendsto _ _ (𝓝 (U (slabRetraction hat p, ω)))
      rw [hClamp p hlt.le, hω]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hp] with r hr
      exact (noisePathIntegral_regularizedCovariantHeatKernel_eq_zero_of_short
        (W ω) K hρ hε p.2 hr.2.le (by linarith [hr.1, hlt, haε])).symm
  · intro p
    obtain ⟨C, hC⟩ := hMom (slabRetraction hat p)
    have key : ∀ ω, (⨆ p' : Icc (0 : ℝ) t₁ × Torus2,
        ‖U (slabRetraction hat p', ω) - U (slabRetraction hat p, ω)‖ₑ) =
        ⨆ q : Icc a t₁ × Torus2, ‖U (q, ω) - U (slabRetraction hat p, ω)‖ₑ :=
      fun ω => (surjective_slabRetraction ha hat).iSup_comp
        (fun q : Icc a t₁ × Torus2 => ‖U (q, ω) - U (slabRetraction hat p, ω)‖ₑ)
    refine ⟨C, fun k hk => ?_⟩
    exact (congrArg (fun f : Ω → ℝ≥0∞ => eLpNorm f (ENNReal.ofReal k) P)
      (funext key)).trans_le (hC k hk)

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤]

/-- Initial lower-cutoff noise of the actual covariant heat kernel on the closed slab
`[0, t₁] × 𝕋²`: sample-continuous for every `ω`, the lower-cutoff limit almost surely at each
positive terminal time, and the pointwise supremum moments. -/
theorem IsCovHeatKernel.exists_continuous_closedSlab_regularizedNoise_initial
    [MeasurableSpace Y] [BorelSpace Y] [IsProbabilityMeasure P]
    (hW : IsCylindricalWiener 𝓕 P W)
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsCovHeatKernel act T B K)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ × (Fin 2 → ℝ) => B u.1 (torusProj u.2))
      (Ioc (0 : ℝ) T ×ˢ univ))
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    {t₁ : ℝ} (ht₁ : 0 < t₁) (hT : t₁ ≤ T) :
    ∃ U : (Icc (0 : ℝ) t₁ × Torus2) × Ω → Y, Measurable U ∧
      (∀ ω, Continuous fun p => U (p, ω)) ∧
      (∀ᵐ ω ∂P, ∀ p : Icc (0 : ℝ) t₁ × Torus2,
        (p.1 : ℝ) ≤ min t₁ (ε ^ 2) → U (p, ω) = 0) ∧
      (∀ p : Icc (0 : ℝ) t₁ × Torus2, 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P, Tendsto
        (fun r => noisePathIntegral (W ω) (regularizedCovariantHeatKernel K ρ ε p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (U (p, ω)))) ∧
      ∀ p : Icc (0 : ℝ) t₁ × Torus2, ∃ C : ℝ≥0, ∀ k : ℝ, 7 ≤ k →
        eLpNorm (fun ω => ⨆ p', ‖U (p', ω) - U (p, ω)‖ₑ) (ENNReal.ofReal k) P ≤
          ENNReal.ofReal (Real.sqrt (k + 2) * (C : ℝ)) := by
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  obtain ⟨U, hU, hc, hl, hm⟩ :=
    hK.exists_continuous_slab_regularizedNoise_initial hW act hskew hB hρ hε
      (t₀ := min t₁ (ε ^ 2)) (t₁ := t₁) (lt_min ht₁ hε2) (min_le_left _ _) hT
  exact exists_continuous_slab_clamp_extension_initial (P := P) (W := W) hρ hε
    (lt_min ht₁ hε2) (min_le_right _ _) (min_le_left _ _) hU hc hl hm

/-- The initial curvature-kernel convolution on the closed slab `[0, t₁] × 𝕋²`, with the same
guarantees as the covariant heat-kernel version. -/
theorem IsInitialClassFlow.exists_continuous_closedSlab_regularizedCurvatureNoise_initial
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 μ w) {S : YMHSetting n 𝔤 E} {κ T : ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hI : IsInitialClassFlow S κ T A₀ B) (hκ : κ < 1)
    {K : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : IsCovHeatKernelCurv S S.bracket T B K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    {t₁ : ℝ} (ht₁ : 0 < t₁) (hT : t₁ ≤ T) :
    ∃ U : (Icc (0 : ℝ) t₁ × Torus2) × Ω → OneFormVal 𝔤, Measurable U ∧
      (∀ ω, Continuous fun p => U (p, ω)) ∧
      (∀ᵐ ω ∂μ, ∀ p : Icc (0 : ℝ) t₁ × Torus2,
        (p.1 : ℝ) ≤ min t₁ (ε ^ 2) → U (p, ω) = 0) ∧
      (∀ p : Icc (0 : ℝ) t₁ × Torus2, 0 < (p.1 : ℝ) → ∀ᵐ ω ∂μ, Tendsto
        (fun r => noisePathIntegral (w ω) (regularizedCovariantHeatKernel K ρ ε p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (U (p, ω)))) ∧
      ∀ p : Icc (0 : ℝ) t₁ × Torus2, ∃ C : ℝ≥0, ∀ k : ℝ, 7 ≤ k →
        eLpNorm (fun ω => ⨆ p', ‖U (p', ω) - U (p, ω)‖ₑ) (ENNReal.ofReal k) μ ≤
          ENNReal.ofReal (Real.sqrt (k + 2) * (C : ℝ)) := by
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  obtain ⟨U, hU, hc, hl, hm⟩ :=
    hI.exists_continuous_slab_regularizedCurvatureNoise_initial hW hκ hK hρ hε
      (t₀ := min t₁ (ε ^ 2)) (t₁ := t₁) (lt_min ht₁ hε2) (min_le_left _ _) hT
  exact exists_continuous_slab_clamp_extension_initial (P := μ) (W := w) hρ hε
    (lt_min ht₁ hε2) (min_le_right _ _) (min_le_left _ _) hU hc hl hm


end YangMillsGlobal

end
