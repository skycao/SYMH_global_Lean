module

public import YangMillsGlobal.Stochastic.CylindricalKernelParametricFrom
public import YangMillsGlobal.Stochastic.CylindricalKernelCovariantRowBounds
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
  show dist (boxTerminalTime t₀ t₁ θ) (boxTerminalTime t₀ t₁ θ') ≤ _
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
  · show Continuous fun θ : Fin 3 → unitInterval => t₀ + (θ 0 : ℝ) * (t₁ - t₀)
    fun_prop
  · show Continuous fun θ : Fin 3 → unitInterval =>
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
  have hfib := ae_forall_eq_of_boxSlabPoint_eq (P := P) (W := W) ht
    (Φ := regularizedCovariantHeatKernel K ρ ε) hcont hlim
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
    · simp only [U, if_pos hω]; exact continuous_const
    · simp only [U, if_neg hω]
      rw [(isQuotientMap_boxSlabPoint ht).continuous_iff]
      have he : ((fun p => V (s p, ω)) ∘ boxSlabPoint ht) = fun θ => V (θ, ω) :=
        funext fun θ => hgood ω hω _ _ (hs _)
      rw [he]; exact hcont ω
  have hUmeas : ∀ p, Measurable (U p) := fun p =>
    Measurable.ite hNm measurable_const (hV.comp (measurable_const.prodMk measurable_id))
  refine ⟨Function.uncurry U, measurable_uncurry_of_continuous_of_measurable hUcont hUmeas,
    hUcont, fun p => ?_⟩
  have hNae : ∀ᵐ ω ∂P, ω ∉ N := by
    rw [ae_iff]; simpa only [not_not, setOf_mem_eq] using hN0
  filter_upwards [hlim (s p), hNae] with ω hω hωN
  simp only [Function.uncurry_apply_pair, U, if_neg hωN]
  have h1 : boxTerminalTime t₀ t₁ (s p) = p.1 := congrArg Subtype.val (congrArg Prod.fst (hs p))
  have h2 : torusProj (boxCellPoint (s p)) = p.2 := congrArg Prod.snd (hs p)
  simpa only [h1, h2] using hω

end YangMillsGlobal

end
