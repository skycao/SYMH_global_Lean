module

public import YangMillsGlobal.Stochastic.CutoffEnhancementDefs
public import YangMillsGlobal.Stochastic.CutoffParaMeanDefect
public import YangMillsGlobal.Stochastic.DerivativeDuhamelClosedRows
public import YangMillsGlobal.Stochastic.HiggsDuhamelClosedRows
public import YangMillsGlobal.LocalTheory.ParacontrolledTensors
public import YangMillsGlobal.LocalTheory.SchauderInterfaces
import YangMillsGlobal.Stochastic.CutoffParaMeanDefectRate
import YangMillsGlobal.Stochastic.CutoffVarianceDefect
import YangMillsGlobal.Stochastic.CutoffLinearMultiplier
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.SchauderKernelRows
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.OneFormComponentKernel
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap

/-! # Mean and temporal norm estimates for the paracontrolled tensor -/

public section

open Filter MeasureTheory Set
open scoped ENNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y

private theorem paraTime_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T a : ℝ} {r : ℝ≥0∞} (hr : 1 ≤ r) (f g : ℝ → Torus2 → E) :
    timeRegLrENorm T a r (f - g) ≤ timeRegLrENorm T a r f + timeRegLrENorm T a r g := by
  have hn : timeRegLrENorm T a r (-g) = timeRegLrENorm T a r g := by
    simpa using timeRegLrENorm_smul T a r (-1 : ℝ) g
  simpa only [sub_eq_add_neg, hn] using timeRegLrENorm_add_le T a hr f (-g)

private theorem paraTime_eps_tendsto (b : ℝ) (hb : 0 < b) :
    Tendsto (fun m : ℕ => (((2 : ℝ) ^ m)⁻¹) ^ b) atTop (𝓝 0) := by
  have he (m : ℕ) : (((2 : ℝ) ^ m)⁻¹) ^ b = (((2 : ℝ)⁻¹) ^ b) ^ m := by
    rw [← inv_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm,
      Real.rpow_mul_natCast (by positivity)]
  simp only [he]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (Real.rpow_lt_one (by norm_num) (by norm_num) hb)

private theorem paraTime_parameters {ϰ : ℝ} (hϰ : ϰ ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < kappaOf ϰ ∧ kappaOf ϰ ≤ thetaOf ϰ ∧ thetaOf ϰ ≤ 1 / 2 ∧
      1 ≤ rOf ϰ ∧ 3 * deltaLossOf ϰ ≤ lambda1Of ϰ := by
  have h₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  refine ⟨pow_pos hϰ.1 _, pow_le_pow_of_le_one hϰ.1.le h₁ (by decide : 16 ≤ 64),
    (pow_le_of_le_one hϰ.1.le h₁ (by decide : (16 : ℕ) ≠ 0)).trans hϰ.2.le,
    one_le_rOf hϰ.1 h₁, ?_⟩
  have hp : ϰ ^ (254 : ℕ) ≤ (1 / 2 : ℝ) ^ (2 : ℕ) :=
    (pow_le_pow_of_le_one hϰ.1.le h₁ (by decide : 2 ≤ 254)).trans
      (pow_le_pow_left₀ hϰ.1.le hϰ.2.le 2)
  unfold deltaLossOf lambda1Of
  rw [show (256 : ℕ) = 254 + 2 by decide, pow_add, ← mul_assoc]
  exact mul_le_of_le_one_left (sq_nonneg _) (by linarith only [hp])

/-- Internal (#106). The subtracted Wiener mean has a uniform negative temporal norm and
converges in that norm to the measurable limit from the mixed-norm estimate. -/
theorem cutoffParaMeanDefect_timeNorm (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ C =>
      ∀ i l : Fin 2, ∃ f : ℝ → Torus2 → Y₂,
        (⨆ m, timeNorm I ϰ (-thetaOf ϰ) (paraMeanDefect I ϰ i l m)) ≤
          ENNReal.ofReal (rawScale I.T ϰ C 2) ∧
        (∀ m : ℕ, timeNorm I ϰ (-thetaOf ϰ) (paraMeanDefect I ϰ i l m - f) ≤
          ENNReal.ofReal (rawScale I.T ϰ C 2 * (((2 : ℝ) ^ m)⁻¹) ^ (kappaOf ϰ / 8))) ∧
        Tendsto (fun mm : ℕ × ℕ => timeNorm I ϰ (-thetaOf ϰ)
          (paraMeanDefect I ϰ i l mm.1 - paraMeanDefect I ϰ i l mm.2)) atTop (𝓝 0)) := by
  unfold UniformBound
  filter_upwards [cutoffParaMeanDefect_rate S hχ] with C₀ hMean
  filter_upwards [hMean, eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with ϰ hMean hϰ hϰ₁
  obtain ⟨T₀, hT₀, C, hC, hBound⟩ := hMean
  obtain ⟨hκ, hκθ, hθ₁, hr, hδ⟩ := paraTime_parameters ⟨hϰ, hϰ₁⟩
  let q := 8 / kappaOf ϰ
  let r := ENNReal.ofReal (rOf ϰ)
  let A := (volume (univ : Set Torus2)) ^ r.toReal⁻¹
  have hA : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  let D := 2 * C * (A.toReal + 1)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hq : 1 ≤ q := (le_div_iff₀ hκ).2 (by linarith)
  have haq : 1 / q ≤ -(-thetaOf ϰ) := by
    dsimp only [q]
    rw [one_div_div, neg_neg]
    linarith
  have ha := neg_neg_of_pos (hκ.trans_le hκθ)
  refine ⟨T₀, hT₀, D, hD, ?_⟩
  intro Ω _ I hI i l
  obtain ⟨f, hM, hf, hSup, hRate⟩ := hBound I hI i l
  have hT := hI.2.2.1.1
  have hT₁ : I.T ≤ 1 := hI.2.2.1.2.trans (hT₀.2.trans (by norm_num))
  have hScale : I.T ^ (-3 * deltaLossOf ϰ) ≤ I.T ^ (-lambda1Of ϰ) :=
    Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith)
  have hTransfer {g : ℝ → Torus2 → Y₂}
      (hg : AEStronglyMeasurable (Function.uncurry g)
        ((volume.restrict (Icc 0 I.T)).prod (volume : Measure Torus2)))
      {e : ℝ} (he : 0 ≤ e)
      (hN : eLpNorm (fun t => eLpNorm (g t) ⊤ volume) (ENNReal.ofReal q)
        (volume.restrict (Icc 0 I.T)) ≤
        ENNReal.ofReal (C * I.T ^ (-3 * deltaLossOf ϰ) * e)) :
      timeNorm I ϰ (-thetaOf ϰ) g ≤ ENNReal.ofReal (rawScale I.T ϰ D 2 * e) := by
    have h := timeRegLrENorm_le_cutoffVariance_mixedNorm hT₁ hq ha haq r hg
      (hN.trans_lt ENNReal.ofReal_lt_top)
    refine h.trans ((mul_le_mul' le_rfl (mul_le_mul' hN le_rfl)).trans ?_)
    change 2 * (ENNReal.ofReal (C * I.T ^ (-3 * deltaLossOf ϰ) * e) * A) ≤ _
    rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    have hA' : A.toReal ≤ A.toReal + 1 := le_add_of_nonneg_right zero_le_one
    have heq : rawScale I.T ϰ D 2 = D * I.T ^ (-lambda1Of ϰ) := by
      unfold rawScale
      congr 2
      push_cast
      ring
    rw [heq]
    calc
      2 * (C * I.T ^ (-3 * deltaLossOf ϰ) * e * A.toReal) =
          (2 * C * A.toReal) * I.T ^ (-3 * deltaLossOf ϰ) * e := by ring
      _ ≤ D * I.T ^ (-lambda1Of ϰ) * e := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hA' (by positivity)) hScale
            (by positivity) hD.le) he
  let M := paraMeanDefect I ϰ i l
  let L := timeNorm (F := Y₂) I ϰ (-thetaOf ϰ)
  let e (m : ℕ) := ENNReal.ofReal (rawScale I.T ϰ D 2 * (((2 : ℝ) ^ m)⁻¹) ^ (kappaOf ϰ / 8))
  have hRate' (m : ℕ) : L (M m - f) ≤ e m :=
    hTransfer (g := M m - f) ((hM m).sub hf) (by positivity) (hRate m)
  refine ⟨f, iSup_le fun m => ?_, hRate', ?_⟩
  · simpa only [mul_one] using hTransfer (g := M m) (hM m) zero_le_one
      (by simpa only [mul_one] using (le_iSup _ m).trans hSup)
  · have he : Tendsto e atTop (𝓝 0) := by
      have h := tendsto_const_nhds (x := rawScale I.T ϰ D 2) |>.mul
        (paraTime_eps_tendsto (kappaOf ϰ / 8) (by positivity))
      simpa only [e, Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto _).comp h
    rw [← prod_atTop_atTop_eq]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using (he.comp tendsto_fst).add (he.comp tendsto_snd))
      (fun _ => zero_le) fun mm => ?_
    rw [show M mm.1 - M mm.2 = (M mm.1 - f) - (M mm.2 - f) by abel]
    exact (paraTime_sub_le (ENNReal.one_le_ofReal.2 hr) _ _).trans
      (add_le_add (hRate' mm.1) (hRate' mm.2))

private theorem paraTime_norm_measurable_of_joint {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure Ω} [IsProbabilityMeasure P] {T a : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (ha : -1 < a) (ha₀ : a < 0) {r : ℝ≥0∞}
    (hr : 1 ≤ r) (hrt : r ≠ ⊤) {Q : ℝ → Torus2 → Ω → E}
    (hQ : Measurable (fun z : (ℝ × Torus2) × Ω => Q z.1.1 z.1.2 z.2)) :
    AEMeasurable (fun ω => timeRegLrENorm T a r (fun t x => Q t x ω)) P := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let A : Set (Torus2 × Ω) := {z | Integrable (fun t => Q t z.1 z.2) μ}
  have hA : MeasurableSet A := measurableSet_integrable (μ := μ) (hQ.comp
    ((measurable_snd.prodMk measurable_fst.fst).prodMk measurable_fst.snd)).stronglyMeasurable
  let G : Set Ω := {ω | ∀ᵐ x ∂(volume : Measure Torus2), (x, ω) ∈ A}
  have hG : MeasurableSet G := by
    change MeasurableSet {ω | ∀ᵐ x ∂(volume : Measure Torus2), (x, ω) ∈ A}
    simp only [ae_iff]
    have h := measurable_measure_prodMk_left (ν := (volume : Measure Torus2))
      (measurable_swap hA.compl)
    exact measurableSet_eq_fun h measurable_const
  let Q' (t : ℝ) (x : Torus2) (ω : Ω) := A.indicator (fun _ => Q t x ω) (x, ω)
  have hQ' : Measurable (fun z : (ℝ × Torus2) × Ω => Q' z.1.1 z.1.2 z.2) :=
    hQ.indicator (hA.preimage (measurable_fst.snd.prodMk measurable_snd))
  have hInt (x : Torus2) (ω : Ω) : IntervalIntegrable (fun t => Q' t x ω) volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
    change Integrable (fun t => Q' t x ω) μ
    by_cases h : (x, ω) ∈ A
    · simpa only [Q', indicator_of_mem h] using (show Integrable (fun t => Q t x ω) μ from h)
    · simpa only [Q', indicator_of_notMem h] using (integrable_fun_zero ℝ E μ)
  have hm := aestronglyMeasurable_timeRegLrENorm_of_joint (P := P) hT hT₁ ha ha₀ hr hrt hQ'
    (fun x => ae_of_all _ (hInt x))
  have hmeas := hm.aemeasurable
  have hTop : Measurable (fun ω : Ω => if ω ∈ G then hmeas.mk _ ω else ⊤) := by
    exact Measurable.ite hG hmeas.measurable_mk measurable_const
  refine hTop.aemeasurable.congr ?_
  filter_upwards [hmeas.ae_eq_mk] with ω hω'
  by_cases hω : ω ∈ G
  · rw [ite_eq_left hω, ← hω']
    apply timeRegLrENorm_congr_slab_ae ha₀
    have h := (Measure.quasiMeasurePreserving_snd (μ := μ)).ae hω
    filter_upwards [h] with z hz
    change A.indicator (fun _ => Q z.1 z.2 ω) (z.2, ω) = Q z.1 z.2 ω
    exact indicator_of_mem hz _
  · rw [ite_eq_right hω, timeRegLrENorm, ite_eq_left ha₀, ite_eq_right (fun h => hω h.2)]

/-- Internal (#106). The actual paracontrolled tensors have single-event jointly measurable
representatives on the positive terminal cylinder, including the diagonal subtraction. -/
theorem eventually_exists_joint_cutoffParacontrolledTensor (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → thetaOf ϰ ≤ 1 / 2 →
        I.Admissible C₀ ϰ T₀ → ∀ m : ℕ, ∀ i l : Fin 2,
          ∃ Q : ℝ → Torus2 → Ω → Y₂,
            StronglyMeasurable (fun z : (ℝ × Torus2) × Ω => Q z.1.1 z.1.2 z.2) ∧
            ∀ᵐ ω ∂I.P, ∀ t ∈ Ioc (0 : ℝ) I.T, ∀ x,
              Q t x ω = (I.D ϰ ω m).paracontrolled i l t x := by
  filter_upwards [eventually_ae_paraCutoffDuhamel_covD_eq_integral S hχ] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hϰ
  intro Ω _ I T₀ hT₀ hκ hκ₁ hθ hI m i l
  classical
  let : MeasurableSpace Y₂ := borel Y₂
  let : BorelSpace Y₂ := ⟨rfl⟩
  let D := Ioc (0 : ℝ) I.T × Torus2
  let ε := ((2 : ℝ) ^ m)⁻¹
  let R := paracontrolledResonantFinset I.T (thetaOf ϰ) (m + 1)
  let C := (if i = l then (sigmaSq I.ρ ε + cRho I.ρ ε) / 4 else 0) • noiseCovarianceTensor 𝔤 V
  obtain ⟨U, hU, hu⟩ := exists_joint_paraCutoffDuhamelRowIntegral I hχ hT₀ hκ hκ₁ hI m
  choose Z hZ hz using fun j : ℕ =>
    exists_joint_paraCutoffLinearCovD I hχ hT₀ hκ hκ₁ hI m j l
  let F (v : ParacontrolledResonantPairs I.T (thetaOf ϰ)) (w : Ω × D) :=
    U v.1.1 i w ⊗ₜ[ℝ] Z v.1.2 w
  have hF (v : ParacontrolledResonantPairs I.T (thetaOf ϰ)) : StronglyMeasurable (F v) :=
    TensorProduct.continuous_tmul.comp_stronglyMeasurable ((hU v.1.1 i).prodMk (hZ v.1.2))
  let H : Ω × D → Y₂ := (∑ v ∈ R, F v) - fun _ => C
  have hH : StronglyMeasurable H :=
    (Finset.stronglyMeasurable_sum R (fun v _ => hF v)).sub stronglyMeasurable_const
  let π : Ω × D → (ℝ × Torus2) × Ω := fun z => ((z.2.1, z.2.2), z.1)
  have hπ : MeasurableEmbedding π :=
    ((MeasurableEmbedding.subtype_coe measurableSet_Ioc).prodMap
      MeasurableEmbedding.id).prodMap MeasurableEmbedding.id |>.comp
        MeasurableEquiv.prodComm.measurableEmbedding
  let H' := Function.extend π H (fun _ => 0)
  refine ⟨fun t x ω => H' ((t, x), ω),
    (hπ.measurable_extend hH.measurable measurable_const).stronglyMeasurable, ?_⟩
  filter_upwards [hu, ae_all_iff.2 hz, hϰ I hT₀ hκ hκ₁ hI m] with ω hU hZ hω
  intro t ht x
  let z : D := (⟨t, ht⟩, x)
  change H' (π (ω, z)) = _
  rw [show H' (π (ω, z)) = H (ω, z) from hπ.injective.extend_apply ..,
    paraCutoffTensor_eq_finset I hθ]
  simp only [H, Pi.sub_apply, Finset.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  change U v.1.1 i (ω, z) ⊗ₜ[ℝ] Z v.1.2 (ω, z) = _
  rw [hZ v.1.2 z, hU v.1.1 i z, hω v.1.1 v.2.1 i t ht x]

/-- Internal (#106). Each actual paracontrolled cutoff has an a.e. measurable
negative temporal norm. -/
theorem eventually_aemeasurable_cutoffParacontrolledTensor_timeNorm
    (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ → ∀ m : ℕ, ∀ i l : Fin 2,
          AEMeasurable (fun ω => timeNorm I ϰ (-thetaOf ϰ)
            ((I.D ϰ ω m).paracontrolled i l)) I.P := by
  filter_upwards [eventually_exists_joint_cutoffParacontrolledTensor S hχ] with C₀ hC₀
  filter_upwards [hC₀, eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with ϰ hϰ hϰ₀ hϰ₁
  intro Ω _ I T₀ hT₀ hI m i l
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y₂ := borel Y₂
  let : BorelSpace Y₂ := ⟨rfl⟩
  let : SecondCountableTopology Y₂ := (Module.finBasis ℝ Y₂).equivFunL.toHomeomorph
    |>.secondCountableTopology
  obtain ⟨hκ, hκθ, hθ₁, hr, _⟩ := paraTime_parameters ⟨hϰ₀, hϰ₁⟩
  have hκ₁ : kappaOf ϰ < 1 := (hκθ.trans hθ₁).trans_lt (by norm_num)
  have hT := hI.2.2.1.1
  have hT₁ : I.T ≤ 1 := hI.2.2.1.2.trans (hT₀.trans (by norm_num))
  have ha₀ := neg_neg_of_pos (hκ.trans_le hκθ)
  obtain ⟨Q, hQ, he⟩ := hϰ I hT₀ hκ hκ₁ hθ₁ hI m i l
  refine (paraTime_norm_measurable_of_joint hT hT₁ (by linarith) ha₀
    (ENNReal.one_le_ofReal.2 hr) ENNReal.ofReal_ne_top hQ.measurable).congr ?_
  filter_upwards [he] with ω hω
  apply timeRegLrENorm_congr_slab_ae ha₀
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) I.T) measurableSet_Ioc)] with z hz
  exact hω z.1 hz z.2

/-- Internal (#106). Interpolating the interval estimate gives temporal exponent
`1 - 3 * θ / 4` and the negative power of the fastest surviving averaging scale. -/
theorem paraTensor_intervalWeight_le {θ d R : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 2)
    (hd : 0 ≤ d) (hR : 0 < R) :
    Real.sqrt d * min (Real.sqrt d) R⁻¹ ≤ d ^ (1 - 3 * θ / 4) * R ^ (-3 * θ / 2) := by
  rcases hd.eq_or_lt with h | hd
  · subst d
    rw [Real.sqrt_zero, zero_mul, Real.zero_rpow (by linarith : 1 - 3 * θ / 4 ≠ 0), zero_mul]
  let s := Real.sqrt d
  let a := 3 * θ / 2
  have hs : 0 < s := Real.sqrt_pos.2 hd
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have ha₁ : 0 ≤ 1 - a := by dsimp only [a]; linarith
  have hj : 0 < min s R⁻¹ := lt_min hs (inv_pos.2 hR)
  have hmin : min s R⁻¹ ≤ s ^ (1 - a) * (R⁻¹) ^ a := by
    calc
      _ = (min s R⁻¹) ^ ((1 - a) + a) := by rw [sub_add_cancel, Real.rpow_one]
      _ = (min s R⁻¹) ^ (1 - a) * (min s R⁻¹) ^ a := Real.rpow_add hj _ _
      _ ≤ _ := mul_le_mul
        (Real.rpow_le_rpow hj.le (min_le_left _ _) ha₁)
        (Real.rpow_le_rpow hj.le (min_le_right _ _) ha) (by positivity) (by positivity)
  change s * min s R⁻¹ ≤ _
  refine (mul_le_mul_of_nonneg_left hmin hs.le).trans_eq ?_
  rw [← mul_assoc, ← show s ^ (1 : ℝ) * s ^ (1 - a) = s * s ^ (1 - a) by rw [Real.rpow_one],
    ← Real.rpow_add hs, Real.inv_rpow hR.le,
    ← Real.rpow_neg hR.le, show s = d ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
    ← Real.rpow_mul hd.le]
  congr 2 <;> dsimp only [a] <;> ring

/-- Internal (#106). The resonant three-band weight is dominated by a product of geometric
weights in the Duhamel, input, and terminal indices. -/
theorem paraTensor_resonantWeight_le {T θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1 / 2)
    (v : ParacontrolledResonantPairs T θ) (k : ℕ) :
    (((2 : ℝ) ^ v.1.2) ^ (1 - 3 * θ / 2)) / max ((2 : ℝ) ^ v.1.1) ((2 : ℝ) ^ k) ≤
      ((2 : ℝ) ^ (-θ / 8)) ^ (v.1.1 + k + v.1.2) := by
  let j := v.1.1
  let l := v.1.2
  let H := max j k
  have hj : (1 - θ) * (l : ℝ) ≤ j := by
    have h : ((2 : ℝ) ^ l) ^ (1 - θ) < (2 : ℝ) ^ j := lt_of_not_ge v.2.2.2.1
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast] at h
    rw [mul_comm]
    exact ((Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h).le
  have hjH : (j : ℝ) ≤ H := by exact_mod_cast le_max_left j k
  have hkH : (k : ℝ) ≤ H := by exact_mod_cast le_max_right j k
  have hlH : (l : ℝ) ≤ 2 * H := by
    have h := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - θ by linarith)
      (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
    linarith
  have hres : (1 - θ) * (l : ℝ) ≤ H := hj.trans hjH
  have hnum : (l : ℝ) * (1 - 3 * θ / 2) ≤ (1 - θ / 2) * H := by
    calc
      _ ≤ (1 - θ / 2) * ((1 - θ) * l) := by
        nlinarith only [mul_nonneg (sq_nonneg θ) (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hres (by linarith)
  have hsum : (j : ℝ) + k + l ≤ 4 * H := by linarith
  have hmax : max ((2 : ℝ) ^ j) ((2 : ℝ) ^ k) = (2 : ℝ) ^ H := by
    dsimp only [H]
    rcases le_total j k with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_right₀ (by norm_num) h)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_right₀ (by norm_num) h)]
  change ((2 : ℝ) ^ l) ^ (1 - 3 * θ / 2) / max ((2 : ℝ) ^ j) ((2 : ℝ) ^ k) ≤
    ((2 : ℝ) ^ (-θ / 8)) ^ (j + k + l)
  rw [hmax, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast (2 : ℝ) H, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have hsum' := mul_le_mul_of_nonpos_left hsum (show -θ / 8 ≤ 0 by linarith)
  linarith only [hnum, hsum']

/-- Internal (#106). The weights of all resonant Duhamel triples have finite total mass. -/
theorem paraTensor_resonantWeight_tsum_lt_top {T θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1 / 2) :
    (∑' w : ParacontrolledResonantPairs T θ × ℕ,
      ENNReal.ofReal ((((2 : ℝ) ^ w.1.1.2) ^ (1 - 3 * θ / 2)) /
        max ((2 : ℝ) ^ w.1.1.1) ((2 : ℝ) ^ w.2))) < ⊤ := by
  let b := ENNReal.ofReal ((2 : ℝ) ^ (-θ / 8))
  have hb : b < 1 := ENNReal.ofReal_lt_one.2
    ((Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2
      (by linarith : -θ / 8 < 0) |>.trans_eq (Real.rpow_zero _))
  let ι := ParacontrolledResonantPairs T θ × ℕ
  let e : ι ↪ ℕ × ℕ × ℕ :=
    ⟨fun w => (w.1.1.1, w.2, w.1.1.2), fun w w' h => by
      apply Prod.ext
      · apply Subtype.ext
        exact Prod.ext (congrArg (fun z : ℕ × ℕ × ℕ => z.1) h)
          (congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) h)
      · exact congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) h⟩
  let g (w : ℕ × ℕ × ℕ) := b ^ w.1 * (b ^ w.2.1 * b ^ w.2.2)
  have hsum : (∑' w, g w) = (∑' k : ℕ, b ^ k) ^ 3 := by
    rw [tsum_prod' (f := g)]
    have hPair : (∑' k : ℕ × ℕ, b ^ k.1 * b ^ k.2) =
        (∑' k : ℕ, b ^ k) * (∑' k : ℕ, b ^ k) := by
      rw [tsum_prod' (f := fun k : ℕ × ℕ => b ^ k.1 * b ^ k.2)]
      simp_rw [ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right]
    simp_rw [g, ENNReal.tsum_mul_left, hPair]
    rw [ENNReal.tsum_mul_right, pow_succ, pow_two, mul_comm]
  have hfin : (∑' w, g w) < ⊤ := hsum ▸
    (ENNReal.pow_lt_top (tsum_geometric_lt_top.mpr hb))
  refine lt_of_le_of_lt (le_trans (tsum_le_tsum (g := fun w => g (e w)) (fun w => ?_))
    (tsum_comp_le_tsum_of_injective e.injective g)) hfin
  have h := ENNReal.ofReal_le_ofReal (paraTensor_resonantWeight_le hθ hθ₁ w.1 w.2)
  rw [ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _)] at h
  change _ ≤ b ^ w.1.1.1 * (b ^ w.2 * b ^ w.1.1.2)
  simpa only [pow_add, mul_assoc] using h

section Bands

variable {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type u} [MeasurableSpace Ω]

/-- Internal (#106). On the positive-gap triangle the actual outer row splits into the
connection and Higgs kernels used by the closed Duhamel tests. -/
theorem paraTensor_terminalRow_eq_componentKernels (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hI : I.Admissible C₀ ϰ T₀)
    {p₀ : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp₀ : IsCovHeatKernel S.bracket I.T I.B p₀) {s t : ℝ}
    (hs : 0 < s) (hst : s < t) (ht : t ≤ I.T) (j : ℕ) (i : Fin 2) (x y : Torus2) :
    schauderTerminalRow (yAct S) I.B (yKernel I.p' I.p) χ I.T ((2 : ℝ) ^ j)
        [some i] t x s y =
      yEndSum (lagLocalizedDuhamelTerminalKernel S I.B p₀ i χ ((2 : ℝ) ^ j) t x s y)
        (lagLocalizedDuhamelHiggsTerminalKernel S I.B I.p i χ ((2 : ℝ) ^ j) t x s y) := by
  let K := p₀ s y t
  let P := I.p s y t
  let N := (2 : ℝ) ^ j
  let a := I.B t
  let c := χ (N ^ 2 * (t - s))
  let D : (𝔤 →L[ℝ] 𝔤) →L[ℝ] OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 := oneFormHeatKernel
  obtain ⟨z, rfl⟩ := torusProj_surjective y
  obtain ⟨_, _, _, _, hB, _, _, hp', hp⟩ := hI
  have hB' := hB.1.2.1.1
  have hDiag : I.p' s (torusProj z) t = fun x => oneFormHeatKernel (K x) :=
    funext (eq_oneFormHeatKernel_of_isCovHeatKernel_oneFormAct S.bracket S.inner_bracket_left
      hB' hp₀ hp' hs hst ht (torusProj z))
  let L (ξ : Fin 2 → ℝ) := (s, z, t, ξ)
  have hL : ContDiff ℝ (⊤ : ℕ∞) L :=
    contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hK : ContDiff ℝ 1 (K ∘ torusProj) :=
    (hp₀.1.comp_contDiff hL (fun _ => ⟨hs, hst, ht⟩)).of_le (by simp)
  have hP : ContDiff ℝ 1 (P ∘ torusProj) :=
    (hp.1.comp_contDiff hL (fun _ => ⟨hs, hst, ht⟩)).of_le (by simp)
  have hMap : ContDiff ℝ 1 ((fun x => oneFormHeatKernel (K x)) ∘ torusProj) := by
    change ContDiff ℝ 1 (D ∘ (K ∘ torusProj))
    have hD := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := 1)
      (E := 𝔤 →L[ℝ] 𝔤) (F := OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) D
    exact hD.comp hK
  let A := kernelConnection (oneFormAct S.bracket) a i
  let A₀ := kernelConnection S.bracket a i
  have hConn : covDTerminalKernel A i (fun x => oneFormHeatKernel (K x)) x =
      oneFormDiagonalKernel (covDTerminalKernel A₀ i K x) := by
    have hD := torusPartial_clm_comp (F := OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) D hK i x
    change torusPartial i (fun x => oneFormHeatKernel (K x)) x =
      oneFormHeatKernel (torusPartial i K x) at hD
    simp only [covDTerminalKernel, hD]
    ext u d
    rfl
  change covDTerminalKernel (kernelConnection (yAct S) a i) i
    (fun x => c • yEndSum (I.p' s (torusProj z) t x) (P x)) x = _
  rw [paraCovDTerminalKernel_smul, hDiag, para_covDTerminal_yEndSum S a hMap hP, hConn]
  ext u : 1
  rfl

private theorem paraTensor_linear_eq_zero_early (I : Inputs S χ Ω)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    (ϰ : ℝ) (m k : ℕ) (ω : Ω) {t : ℝ} (ht : t ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2) (x : Torus2) :
    (I.D ϰ ω m).ansatz.linear k t x = 0 := by
  rw [cutoffLinear_eq_raw I hχ hρ]
  simp only [cutoffLinearConn, cutoffLinearHiggs,
    cutoffLinearBlock_eq_zero_of_early _ _ hρ m k ht, map_zero, add_zero]

private theorem paraTensor_band_input_integrable (I : Inputs S χ Ω)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    (ϰ : ℝ) (ω : Ω) (m k : ℕ) (hs : LiftSmooth I.T ((I.D ϰ ω m).ansatz.linear k)) :
    Integrable (Function.uncurry ((I.D ϰ ω m).ansatz.linear k)) (schauderCylinder I.T) := by
  let F := (I.D ϰ ω m).ansatz.linear k
  let δ := (((2 : ℝ) ^ m)⁻¹) ^ 2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let A := Icc δ I.T ×ˢ (univ : Set Torus2)
  have hC : ContinuousOn (Function.uncurry F) A := by
    have h := continuous_torusLift_slab (f := F) hs.continuousOn
    rw [continuousOn_iff_continuous_domRestrict]
    exact h.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk
      (fun z : A => ⟨hδ.trans_le z.2.1.1, z.2.1.2⟩)).prodMk
        (continuous_snd.comp continuous_subtype_val))
  rw [schauderCylinder, Measure.restrict_prod_eq_prod_univ]
  refine (hC.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).of_forall_sdiff_eq_zero
    (measurableSet_Ioc.prod MeasurableSet.univ) fun z hz => ?_
  have h := lt_of_not_ge fun hzδ => hz.2 ⟨⟨hzδ, hz.1.1.2⟩, mem_univ z.2⟩
  exact paraTensor_linear_eq_zero_early I hχ hρ ϰ m k ω h.le z.2

private theorem paraTensor_uniform_rows (I : Inputs S χ Ω) {C₀ ϰ D c : ℝ} {j : ℕ}
    (hD : 0 < D) (hc : 0 < c) (hΛ : lossFactor S C₀ ϰ I.T I.B ≠ ⊤)
    (hBnd : localizedRowBounds (yAct S) I.B (yKernel I.p' I.p) χ I.T ((2 : ℝ) ^ j)
      (lossFactor S C₀ ϰ I.T I.B) 0 D c) :
    ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 10 →
      ∃ M : ℝ, ∀ t ∈ Ioc (0 : ℝ) I.T, ∀ x s y, 0 < s → s < t →
        ‖schauderTerminalRow (yAct S) I.B (yKernel I.p' I.p) χ I.T ((2 : ℝ) ^ j)
          w t x s y‖ ≤ M := by
  let Λ := lossFactor S C₀ ϰ I.T I.B
  let N := (2 : ℝ) ^ j
  intro w hw
  refine ⟨D * Λ.toReal * N ^ (parabolicOrder w + 2), fun t ht x s y hs hst => ?_⟩
  have h := hBnd w hw [] (by simp) hs hst ht.2 y x
  change ‖schauderTerminalRow (yAct S) I.B (yKernel I.p' I.p) χ I.T N w t x s y‖ₑ ≤ _ at h
  simp only [List.length_nil, Nat.cast_zero, mul_zero, add_zero, neg_zero, zero_div,
    Real.rpow_zero, one_mul] at h
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hΛ, ← ENNReal.ofReal_mul hD.le,
    ← ENNReal.ofReal_mul (mul_nonneg hD.le ENNReal.toReal_nonneg)] at h
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  simp only [← mul_assoc] at hreal
  exact hreal.trans (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))

/-- Internal (#106). On a common Wiener event every single-band differentiated Duhamel
field is the Bochner integral of its actual terminal gradient row. -/
theorem eventually_ae_cutoffParaTensorBand_covD_eq_integral (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → I.Admissible C₀ ϰ T₀ →
        ∀ᵐ ω ∂I.P, ∀ m j k : ℕ, lowDyadicScale I.T ≤ (2 : ℝ) ^ j →
          let F := (I.D ϰ ω m).ansatz.linear k
          let K := yKernel I.p' I.p
          let N := (2 : ℝ) ^ j
          (∀ t ∈ Ioc (0 : ℝ) I.T, ∀ x : Torus2,
            IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ N t x z.1 z.2 (F z.1 z.2))
              (Ioo 0 t ×ˢ univ)) ∧
          IsParabolicC10On (yAct S) I.B I.T (dyadicDuhamel K χ N F) ∧
          ∀ i : Fin 2, ∀ t ∈ Ioc (0 : ℝ) I.T, ∀ x : Torus2,
            covD (yAct S) (I.B t) i (dyadicDuhamel K χ N F t) x =
              ∫ z in Ioo 0 t ×ˢ (univ : Set Torus2),
                schauderTerminalRow (yAct S) I.B K χ I.T N [some i] t x z.1 z.2 (F z.1 z.2) := by
  filter_upwards [schauderBothKernels_localizedRows S 0 (by decide)] with C₀ hC₀
  filter_upwards [hC₀.2] with ϰ hRows
  intro Ω _ I T₀ hT₀ hκ hκ₁ hI
  obtain ⟨_, _, hω⟩ := ae_cutoffLinearRealizations I hχ hT₀ hκ hκ₁ hI
  obtain ⟨_, _, ⟨hT, hTT₀⟩, hρ, hB, hLoss, _, hp', hp⟩ := hI
  obtain ⟨D, c, hD, hc, hR⟩ := hRows χ hχ
  have hΛ : lossFactor S C₀ ϰ I.T I.B ≠ ⊤ := (hLoss.trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [hω] with ω he m j k hj
  intro F K N
  have hF := paraTensor_band_input_integrable I hχ hρ ϰ ω m k (he m k).1
  obtain ⟨hSmooth, hBnd⟩ := (hR hT (hTT₀.trans hT₀) hB.1 hp hj).2 I.p' hp'
  have hBound := paraTensor_uniform_rows I hD hc hΛ hBnd
  have hDuh := schauderDuhamel_words_of_uniform_rows (yAct S) I.B K
    hT (N := N) (show 0 < (2 : ℝ) ^ j by positivity) hχ hB.1.2.1.1 hSmooth hBound F hF
  exact ⟨hDuh.1, hDuh.2.1, fun i => hDuh.2.2 [some i] (by simp [parabolicOrder])⟩

/-- Internal (#106). On a common Wiener event the differentiated Duhamel field in the
tensor splits as a finite sum over its linear input bands. -/
theorem eventually_ae_cutoffParaDuhamel_split (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → I.Admissible C₀ ϰ T₀ →
        ∀ᵐ ω ∂I.P, ∀ m j : ℕ, lowDyadicScale I.T ≤ (2 : ℝ) ^ j →
          ∀ i : Fin 2, ∀ t ∈ Ioc (0 : ℝ) I.T, ∀ x : Torus2,
            let K := yKernel I.p' I.p
            let N := (2 : ℝ) ^ j
            let J := (Finset.range (m + 2)).filter (fun k => lowDyadicScale I.T ≤ (2 : ℝ) ^ k)
            covD (yAct S) (I.B t) i
                (dyadicDuhamel K χ N (paraCutoffDuhamelInput I ϰ m ω) t) x =
              ∑ k ∈ J, covD (yAct S) (I.B t) i
                (dyadicDuhamel K χ N ((I.D ϰ ω m).ansatz.linear k) t) x := by
  filter_upwards [eventually_ae_cutoffParaTensorBand_covD_eq_integral S hχ] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hϰ
  intro Ω _ I T₀ hT₀ hκ hκ₁ hI
  filter_upwards [hϰ I hT₀ hκ hκ₁ hI] with ω hω m j hj i t ht x
  intro K N J
  let U (k : ℕ) := dyadicDuhamel K χ N ((I.D ϰ ω m).ansatz.linear k)
  have hsum : dyadicDuhamel K χ N (paraCutoffDuhamelInput I ϰ m ω) t = ∑ k ∈ J, U k t := by
    funext y
    have hIn (k : ℕ) : IntegrableOn (fun z : ℝ × Torus2 =>
        dyadicKernel K χ N t y z.1 z.2 ((I.D ϰ ω m).ansatz.linear k z.1 z.2))
        (Ioo 0 t ×ˢ univ) := (hω m j k hj).1 t ht y
    simp only [dyadicDuhamel, paraCutoffDuhamelInput, J, map_sum, Finset.sum_apply, U]
    rw [integral_finsetSum _ (fun k _ => hIn k)]
  have hWord := congrFun (spaceTimeDerivativeWord_finset_sum (B := I.B) (act := yAct S)
      J (φ := U) (fun k _ => (hω m j k hj).2.1) (w := [some i]) (by simp [parabolicOrder]) t ht) x
  rw [hsum]
  simpa only [spaceTimeDerivativeWord, Finset.sum_apply, U] using hWord

/-- Internal (#106). One centered Duhamel band, with outer scale `j`, linear input scale `k`,
and terminal gradient scale `r`. -/
@[expose] noncomputable def cutoffParaTensorBand (I : Inputs S χ Ω) (ϰ : ℝ) (i l : Fin 2)
    (m j k r : ℕ) (ω : Ω) (t : ℝ) (x : Torus2) : Y₂ :=
  let U (ξ : Ω) := covD (yAct S) (I.B t) i
    (dyadicDuhamel (yKernel I.p' I.p) χ ((2 : ℝ) ^ j) ((I.D ϰ ξ m).ansatz.linear k) t) x
  let Z (ξ : Ω) := covD (yAct S) (I.B t) l ((I.D ϰ ξ m).ansatz.linear r t) x
  U ω ⊗ₜ[ℝ] Z ω - ∫ ξ, U ξ ⊗ₜ[ℝ] Z ξ ∂I.P

private theorem paraTensor_linear_zero (I : Inputs S χ Ω) (ϰ : ℝ) (ω : Ω)
    {m j : ℕ} (hj : m + 2 ≤ j) : (I.D ϰ ω m).ansatz.linear j = 0 := by
  have h : ¬ j ≤ m + 1 := by omega
  funext t x
  simp [Inputs.D, makeEnhancedData, EnhancedAnsatz.linear, h]

/-- Internal (#106). The centered band is zero when either linear leg lies above the cap. -/
theorem cutoffParaTensorBand_eq_zero (I : Inputs S χ Ω) (ϰ : ℝ) (i l : Fin 2)
    {m j k r : ℕ} (hcap : m + 2 ≤ max k r) (ω : Ω) :
    cutoffParaTensorBand I ϰ i l m j k r ω = 0 := by
  funext t x
  rcases le_total k r with h | h
  · rw [max_eq_right h] at hcap
    simp [cutoffParaTensorBand, paraTensor_linear_zero I ϰ _ hcap, covD, torusPartial]
  · rw [max_eq_left h] at hcap
    simp [cutoffParaTensorBand, paraTensor_linear_zero I ϰ _ hcap, dyadicDuhamel,
      covD, torusPartial]

private theorem paraTensor_linear_eq_fine (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass)
    (hρ : I.ρ ∈ mollifierClass) (ϰ : ℝ) (ω : Ω) {a b j : ℕ}
    (ha : j + 3 ≤ a) (hb : j + 3 ≤ b) :
    (I.D ϰ ω a).ansatz.linear j = (I.D ϰ ω b).ansatz.linear j := by
  funext t x
  rw [cutoffLinear_eq_raw I hχ hρ, cutoffLinear_eq_raw I hχ hρ]
  simp only [cutoffLinearConn, cutoffLinearHiggs,
    cutoffLinearBlock_eq_unregulated _ _ hχ hρ ha,
    cutoffLinearBlock_eq_unregulated _ _ hχ hρ hb]

/-- Internal (#106). Once both linear legs reach their fine-cutoff values, so does the
centered band, including its expectation. -/
theorem cutoffParaTensorBand_eq_fine (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass)
    (hρ : I.ρ ∈ mollifierClass) (ϰ : ℝ) (i l : Fin 2) {a b j k r : ℕ}
    (ha : max k r + 3 ≤ a) (hb : max k r + 3 ≤ b) (ω : Ω) :
    cutoffParaTensorBand I ϰ i l a j k r ω = cutoffParaTensorBand I ϰ i l b j k r ω := by
  have h (s : ℕ) (hs : s ≤ max k r) (ξ : Ω) :
      (I.D ϰ ξ a).ansatz.linear s = (I.D ϰ ξ b).ansatz.linear s :=
    paraTensor_linear_eq_fine I hχ hρ ϰ ξ (by omega) (by omega)
  funext t x
  simp only [cutoffParaTensorBand, h k (le_max_left k r), h r (le_max_right k r)]

end Bands

/-- Internal (#106). The actual cutoff tensor with its subtracted Wiener mean removed. -/
@[expose] noncomputable def cutoffParacontrolledCentered {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}
    {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) (ϰ : ℝ) (i l : Fin 2)
    (ω : Ω) (m : ℕ) : ℝ → Torus2 → Y₂ :=
  (I.D ϰ ω m).paracontrolled i l - paraMeanDefect I ϰ i l m

/-- Internal (#106). Pointwise Wiener integrability of the individual products allows
centering to commute with the finite resonant sum. -/
theorem eventually_ae_cutoffParaCentered_eq_sum_of_integrable (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → thetaOf ϰ ≤ 1 / 2 →
        I.Admissible C₀ ϰ T₀ → ∀ (m : ℕ) (i l : Fin 2) {t : ℝ},
          t ∈ Ioc (0 : ℝ) I.T → ∀ x : Torus2,
          let R := paracontrolledResonantFinset I.T (thetaOf ϰ) (m + 1)
          let J := (Finset.range (m + 2)).filter (fun k => lowDyadicScale I.T ≤ (2 : ℝ) ^ k)
          (∀ v ∈ R, ∀ k ∈ J, Integrable (fun ω =>
            covD (yAct S) (I.B t) i (dyadicDuhamel (yKernel I.p' I.p) χ ((2 : ℝ) ^ v.1.1)
              ((I.D ϰ ω m).ansatz.linear k) t) x ⊗ₜ[ℝ]
            covD (yAct S) (I.B t) l ((I.D ϰ ω m).ansatz.linear v.1.2 t) x) I.P) →
          ∀ᵐ ω ∂I.P, cutoffParacontrolledCentered I ϰ i l ω m t x =
            ∑ v ∈ R, ∑ k ∈ J, cutoffParaTensorBand I ϰ i l m v.1.1 k v.1.2 ω t x := by
  filter_upwards [eventually_ae_cutoffParaDuhamel_split S hχ] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hϰ
  intro Ω _ I T₀ hT₀ hκ hκ₁ hθ hI m i l t ht x R J hInt
  let : IsProbabilityMeasure I.P := hI.1
  let E (v : ParacontrolledResonantPairs I.T (thetaOf ϰ)) (k : ℕ) (ω : Ω) :=
    covD (yAct S) (I.B t) i (dyadicDuhamel (yKernel I.p' I.p) χ ((2 : ℝ) ^ v.1.1)
      ((I.D ϰ ω m).ansatz.linear k) t) x ⊗ₜ[ℝ]
    covD (yAct S) (I.B t) l ((I.D ϰ ω m).ansatz.linear v.1.2 t) x
  let C := (if i = l then (sigmaSq I.ρ (((2 : ℝ) ^ m)⁻¹) + cRho I.ρ (((2 : ℝ) ^ m)⁻¹)) / 4
    else 0) • noiseCovarianceTensor 𝔤 V
  have hE : (fun ω => (I.D ϰ ω m).paracontrolled i l t x) =ᵐ[I.P]
      fun ω => (∑ v ∈ R, ∑ k ∈ J, E v k ω) - C := by
    filter_upwards [hϰ I hT₀ hκ hκ₁ hI] with ω hω
    rw [paraCutoffTensor_eq_finset I hθ]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    rw [hω m v.1.1 v.2.1 i t ht x, TensorProduct.sum_tmul]
  have hM : paraMeanDefect I ϰ i l m t x =
      (∑ v ∈ R, ∑ k ∈ J, ∫ ω, E v k ω ∂I.P) - C := by
    unfold paraMeanDefect
    rw [integral_congr_ae hE, integral_sub
      (integrable_finsetSum R fun v hv => integrable_finsetSum J (hInt v hv))
      (integrable_const C), integral_const]
    simp only [probReal_univ, one_smul]
    congr 1
    rw [integral_finsetSum R (fun v hv => integrable_finsetSum J (hInt v hv))]
    exact Finset.sum_congr rfl fun v hv => integral_finsetSum J (hInt v hv)
  filter_upwards [hE] with ω hω
  change (I.D ϰ ω m).paracontrolled i l t x - paraMeanDefect I ϰ i l m t x = _
  rw [hω, hM, sub_sub_sub_cancel_right]
  simp only [← Finset.sum_sub_distrib, cutoffParaTensorBand, E]

/-- Internal (#106). A centered supremum moment and a centered two-cutoff limit suffice
for the full tensor control. The mean contribution and cutoff measurability are unconditional. -/
theorem cutoffParacontrolled_control_of_centered (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass)
    (hCentered : UniformBound.{u, _, _} S χ (fun I ϰ C =>
      ∀ i l : Fin 2,
        Moment I.P (fun ω => ⨆ m, timeNorm I ϰ (-thetaOf ϰ)
          (cutoffParacontrolledCentered I ϰ i l ω m)) 2 (rawScale I.T ϰ C 2) ∧
        ∀ᵐ ω ∂I.P, Tendsto (fun mm : ℕ × ℕ => timeNorm I ϰ (-thetaOf ϰ)
          (cutoffParacontrolledCentered I ϰ i l ω mm.1 -
            cutoffParacontrolledCentered I ϰ i l ω mm.2)) atTop (𝓝 0))) :
    UniformBound.{u, _, _} S χ (fun I ϰ C =>
      ∀ i l : Fin 2, Control I.P (fun ω m => (I.D ϰ ω m).paracontrolled i l)
        (timeNorm I ϰ (-thetaOf ϰ)) 2 (rawScale I.T ϰ C 2)) := by
  unfold UniformBound at hCentered ⊢
  filter_upwards [hCentered, cutoffParaMeanDefect_timeNorm S hχ,
    eventually_aemeasurable_cutoffParacontrolledTensor_timeNorm S hχ] with C₀ hc hm hmeas
  filter_upwards [hc, hm, hmeas, eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with ϰ hc hm hmeas hϰ₀ hϰ₁
  obtain ⟨T₁, hT₁, C₁, hC₁, hCenter⟩ := hc
  obtain ⟨T₂, hT₂, C₂, hC₂, hMean⟩ := hm
  let T₀ := min T₁ T₂
  have hT₀ : T₀ ∈ Ioc (0 : ℝ) (1 / 128) := ⟨lt_min hT₁.1 hT₂.1, min_le_left .. |>.trans hT₁.2⟩
  refine ⟨T₀, hT₀, C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  intro Ω _ I hI i l
  let : IsProbabilityMeasure I.P := hI.1
  have hIJ {J : ℝ} (hJ : T₀ ≤ J) : I.Admissible C₀ ϰ J :=
    ⟨hI.1, hI.2.1, ⟨hI.2.2.1.1, hI.2.2.1.2.trans hJ⟩, hI.2.2.2⟩
  have hMeas (m : ℕ) := hmeas I hT₀.2 hI m i l
  obtain ⟨⟨_, hCB⟩, hCL⟩ := hCenter I (hIJ (min_le_left ..)) i l
  obtain ⟨_, hMB, _, hML⟩ := hMean I (hIJ (min_le_right ..)) i l
  obtain ⟨_, _, _, hr, _⟩ := paraTime_parameters ⟨hϰ₀, hϰ₁⟩
  have hr' := ENNReal.one_le_ofReal.2 hr
  let X (ω : Ω) (m : ℕ) := (I.D ϰ ω m).paracontrolled i l
  let Z := cutoffParacontrolledCentered I ϰ i l
  let M := paraMeanDefect I ϰ i l
  let N := timeNorm (F := Y₂) I ϰ (-thetaOf ϰ)
  let U (ω : Ω) := ⨆ m, N (X ω m)
  let V (ω : Ω) := ⨆ m, N (Z ω m)
  let b := ENNReal.ofReal (rawScale I.T ϰ C₂ 2)
  have hScale {C : ℝ} (hC : 0 ≤ C) : 0 ≤ rawScale I.T ϰ C 2 :=
    mul_nonneg hC (Real.rpow_nonneg hI.2.2.1.1.le _)
  have hX (ω : Ω) (m : ℕ) : X ω m = Z ω m + M m := (sub_add_cancel ..).symm
  have hU : AEMeasurable U I.P := AEMeasurable.iSup hMeas
  refine ⟨⟨hU, ?_⟩, hMeas, ?_⟩
  · intro p hp
    have hp₁ : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 (by linarith)
    have hUb (ω : Ω) : U ω ≤ V ω + b := by
      refine iSup_le fun m => ?_
      rw [hX]
      exact (timeRegLrENorm_add_le I.T _ hr' _ _).trans
        (add_le_add (le_iSup (fun k => N (Z ω k)) m)
          ((le_iSup (fun k => N (M k)) m).trans hMB))
    have hb : eLpNorm (fun _ : Ω => b) (ENNReal.ofReal p) I.P = b := by
      rw [eLpNorm_const b (zero_lt_one.trans_le hp₁).ne' (NeZero.ne I.P)]
      simp
    have he : (2 : ℝ) / 2 = 1 := by norm_num
    have hC := hCB p hp
    simp only [Nat.cast_ofNat, he, Real.rpow_one] at hC ⊢
    calc
      _ ≤ eLpNorm (V + fun _ => b) (ENNReal.ofReal p) I.P :=
        eLpNorm_mono_enorm hU.aestronglyMeasurable (fun ω => by
          simpa only [enorm_eq_self, Pi.add_apply] using hUb ω)
      _ ≤ eLpNorm V (ENNReal.ofReal p) I.P + b := by
        simpa only [hb] using (eLpNorm_add_le (μ := I.P) (f := V) (g := fun _ => b) hp₁)
      _ ≤ ENNReal.ofReal (rawScale I.T ϰ C₁ 2 * p) +
          ENNReal.ofReal (rawScale I.T ϰ C₂ 2 * p) := by
        refine add_le_add hC (ENNReal.ofReal_le_ofReal ?_)
        exact le_mul_of_one_le_right (hScale hC₂.le) (by linarith)
      _ = _ := by
        rw [← ENNReal.ofReal_add (mul_nonneg (hScale hC₁.le) (by linarith))
          (mul_nonneg (hScale hC₂.le) (by linarith))]
        congr 1
        unfold rawScale
        ring
  · filter_upwards [hCL] with ω hω
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hω.add hML) (fun _ => zero_le) fun mm => ?_
    change N (X ω mm.1 - X ω mm.2) ≤ N (Z ω mm.1 - Z ω mm.2) + N (M mm.1 - M mm.2)
    rw [hX ω mm.1, hX ω mm.2,
      show Z ω mm.1 + M mm.1 - (Z ω mm.2 + M mm.2) =
        (Z ω mm.1 - Z ω mm.2) + (M mm.1 - M mm.2) by abel]
    exact timeRegLrENorm_add_le I.T _ hr' _ _

end YangMillsGlobal.Proofs.CutoffEnhancement

end
