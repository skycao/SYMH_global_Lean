module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import YangMillsGlobal.Heat.RoughEvolution

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Contracting
import YangMillsGlobal.Gauge.TestFunctionIntegrability

/-! # Measurable dependence for rough scalar heat evolution

Jointly measurable coefficients give measurable weighted Volterra iterates and
a measurable contraction limit. Tested Fourier coefficients give the weighted
free term from rough data, including its continuous value at time zero.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace YangMillsGlobal

private theorem measurable_positive_kernel_extension_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (K : ℝ → E →L[ℝ] E)
    (hK : Continuous (fun p : Ioi (0 : ℝ) × E => K p.1 p.2)) :
    Measurable (fun p : ℝ × E => if _hp : 0 < p.1 then K p.1 p.2 else 0) := by
  let A : Set (ℝ × E) := {p | 0 < p.1}
  have hA : MeasurableSet A := measurableSet_lt measurable_const measurable_fst
  let K₀ (p : ℝ × E) : E := if _hp : 0 < p.1 then K p.1 p.2 else 0
  have hPos : Measurable (fun p : A => K₀ p.1) := by
    have hLag : Measurable (fun p : A => (⟨p.1.1, p.2⟩ : Ioi (0 : ℝ))) :=
      (measurable_fst.comp measurable_subtype_coe).subtype_mk (h := fun p => p.2)
    have hE : Measurable (fun p : A => p.1.2) :=
      measurable_snd.comp measurable_subtype_coe
    convert hK.measurable.comp (hLag.prodMk hE) using 1
    funext p
    exact dite_eq_left p.2
  let Aneg : Set (ℝ × E) := {p | p ∉ A}
  have hNeg : Measurable (fun p : Aneg => K₀ p.1) := by
    have hzero : (fun p : Aneg => K₀ p.1) = fun _ => (0 : E) := by
      funext p
      have hp : ¬ 0 < p.1.1 := by
        intro hp
        exact p.2 hp
      change (if hp : 0 < p.1.1 then K p.1.1 p.1.2 else 0) = 0
      exact ite_eq_right hp
    rw [hzero]
    exact measurable_const
  have hK₀ : Measurable K₀ :=
    measurable_of_restrict_of_restrict_compl hA hPos hNeg
  change Measurable (fun p : ℝ × E => K₀ p)
  exact hK₀

/-- A parameterized weakly-singular Volterra integral is measurable when the
kernel is continuous only for strictly positive lags.  The value of the
kernel at lag zero is irrelevant to the interval integral. -/
theorem measurable_roughHeatVolterraIntegral_param_internal
    {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (K : ℝ → E →L[ℝ] E)
    (hK : Continuous (fun p : Ioi (0 : ℝ) × E => K p.1 p.2))
    (f : X → ℝ → E)
    (hf : Measurable (fun p : X × ℝ => f p.1 p.2))
    (t : X → ℝ) (ht : Measurable t) (ht₀ : ∀ x, 0 ≤ t x) :
    Measurable (fun x => roughHeatVolterraIntegral K (f x) (t x)) := by
  let K₀ (r : ℝ) : E →L[ℝ] E := if hr : 0 < r then K r else 0
  have hK₀ : Measurable (fun p : ℝ × E => K₀ p.1 p.2) := by
    convert measurable_positive_kernel_extension_internal K hK using 1
    funext p
    by_cases hp : 0 < p.1 <;> simp [K₀, hp]
  let F (p : X × ℝ) := K₀ (t p.1 - p.2) (f p.1 p.2)
  have hF : Measurable F := hK₀.comp
    (((ht.comp measurable_fst).sub measurable_snd).prodMk hf)
  let A : Set (X × ℝ) := {p | p.2 ∈ Ioc (0 : ℝ) (t p.1)}
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (ht.comp measurable_fst))
  have hm : Measurable (fun x => ∫ s, A.indicator F (x, s)) := by
    exact (hF.indicator hA).stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable
  have hAux (x : X) :
      ∫ s, A.indicator F (x, s) =
        roughHeatVolterraIntegral K₀ (f x) (t x) := by
    change ∫ s, A.indicator F (x, s) = ∫ s in 0..t x, K₀ (t x - s) (f x s)
    rw [intervalIntegral.integral_of_le (ht₀ x), ← integral_indicator measurableSet_Ioc]
    rfl
  have hAgree (x : X) :
      roughHeatVolterraIntegral K₀ (f x) (t x) =
        roughHeatVolterraIntegral K (f x) (t x) := by
    change (∫ s in 0..t x, K₀ (t x - s) (f x s)) =
      (∫ s in 0..t x, K (t x - s) (f x s))
    exact intervalIntegral.integral_congr_Ioo_of_le (ht₀ x) fun s hs => by
      simp only [K₀, dite_eq_left (sub_pos.mpr hs.2)]
  have hEq :
      (fun x => ∫ s, A.indicator F (x, s)) =
        (fun x => roughHeatVolterraIntegral K (f x) (t x)) :=
    funext fun x => (hAux x).trans (hAgree x)
  exact hEq ▸ hm

private noncomputable def roughHeatForcingCutoff_internal {X E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T γ : ℝ} (hT : 0 ≤ T) (P : X → ℝ → E → E)
    (U : X → C(Icc (0 : ℝ) T, E)) (x : X) (s : ℝ) : E :=
  if s ∈ Ioc (0 : ℝ) T then
    P x s (roughHeatUnweight hT γ (U x) s)
  else 0

/-- Forcing at one Picard stage is jointly measurable from a measurable
path-valued iterate and a coefficient action measured on positive times. -/
private theorem measurable_roughHeatForcingCutoff_internal
    {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {T γ : ℝ} (hT : 0 ≤ T) (P : X → ℝ → E → E)
    (hP : Measurable (fun q : X × Ioc (0 : ℝ) T × E => P q.1 (q.2.1 : ℝ) q.2.2))
    (U : X → C(Icc (0 : ℝ) T, E)) (hU : Measurable U) :
    Measurable (fun p : X × ℝ =>
      roughHeatForcingCutoff_internal (γ := γ) hT P U p.1 p.2) := by
  let D : Set (X × ℝ) := {p | p.2 ∈ Ioc (0 : ℝ) T}
  have hD : MeasurableSet D :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hsD : Measurable (fun p : D => (⟨p.1.2, p.2⟩ : Ioc (0 : ℝ) T)) :=
    (measurable_snd.comp measurable_subtype_coe).subtype_mk (h := fun p => p.2)
  have hpowOn : ContinuousOn (fun s : ℝ => s ^ (-γ)) (Ioc 0 T) :=
    continuousOn_id.rpow_const (fun _ hs => Or.inl hs.1.ne')
  have hpowCont : Continuous (fun s : Ioc (0 : ℝ) T => (s : ℝ) ^ (-γ)) :=
    continuousOn_iff_continuous_domRestrict.mp hpowOn
  have hpow : Measurable (fun p : D => (p.1.2 : ℝ) ^ (-γ)) := by
    exact hpowCont.measurable.comp hsD
  have hx : Measurable (fun p : D => p.1.1) :=
    measurable_fst.comp measurable_subtype_coe
  have hproj : Measurable (fun p : D => projIcc 0 T hT (p.1.2)) :=
    continuous_projIcc.measurable.comp (measurable_snd.comp measurable_subtype_coe)
  have hpathEval : Measurable (fun p : D => U p.1.1 (projIcc 0 T hT p.1.2)) :=
    continuous_eval.measurable.comp ((hU.comp hx).prodMk hproj)
  have hUnweighted : Measurable
      (fun p : D => roughHeatUnweight hT γ (U p.1.1) p.1.2) := by
    have heq : (fun p : D => roughHeatUnweight hT γ (U p.1.1) p.1.2) =
        fun p => (p.1.2 : ℝ) ^ (-γ) • U p.1.1 (projIcc 0 T hT p.1.2) := by
      funext p
      rfl
    rw [heq]
    exact hpow.smul hpathEval
  have hPos : Measurable
      (fun p : D => roughHeatForcingCutoff_internal (γ := γ) hT P U p.1.1 p.1.2) := by
    convert hP.comp (hx.prodMk (hsD.prodMk hUnweighted)) using 1
    funext p
    have hp : p.1.2 ∈ Ioc (0 : ℝ) T := p.2
    simp only [roughHeatForcingCutoff_internal, ite_eq_left hp, Function.comp_apply]
  let Dneg : Set (X × ℝ) := {p | p ∉ D}
  have hNeg : Measurable
      (fun p : Dneg => roughHeatForcingCutoff_internal (γ := γ) hT P U p.1.1 p.1.2) := by
    have hzero :
        (fun p : Dneg => roughHeatForcingCutoff_internal (γ := γ) hT P U p.1.1 p.1.2) =
          fun _ => (0 : E) := by
      funext p
      simp only [roughHeatForcingCutoff_internal]
      exact ite_eq_right (show ¬ p.1.2 ∈ Ioc (0 : ℝ) T from p.2)
    rw [hzero]
    exact measurable_const
  exact measurable_of_restrict_of_restrict_compl hD hPos hNeg

/-- The cutoff condition holds throughout the open integration interval for
every evaluation time `r ∈ Icc 0 T`. -/
private theorem roughHeatVolterraIntegral_forcingCutoff_eq_internal
    {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T γ : ℝ} (hT : 0 ≤ T) (K : ℝ → E →L[ℝ] E)
    (P : X → ℝ → E → E) (U : X → C(Icc (0 : ℝ) T, E)) (x : X)
    (r : Icc (0 : ℝ) T) :
    roughHeatVolterraIntegral K
        (roughHeatForcingCutoff_internal (γ := γ) hT P U x) (r : ℝ) =
      roughHeatVolterraIntegral K
        (fun s => P x s (roughHeatUnweight hT γ (U x) s)) (r : ℝ) := by
  change (∫ s in 0..(r : ℝ), K ((r : ℝ) - s)
      (roughHeatForcingCutoff_internal (γ := γ) hT P U x s)) =
    (∫ s in 0..(r : ℝ), K ((r : ℝ) - s)
      (P x s (roughHeatUnweight hT γ (U x) s)))
  exact intervalIntegral.integral_congr_Ioo_of_le r.2.1 fun s hs => by
    have hsT : s ∈ Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans r.2.2⟩
    simp [roughHeatForcingCutoff_internal, hsT]

/-- Measurable dependence of the short weighted rough heat solution on the
coefficients and the weighted free term. Each sample uses the existing
weighted Volterra operator, and the common contraction bound controls
convergence in the continuous path space. -/
theorem exists_measurable_roughHeatWeightedMild_internal
    {X E ι : Type*} [MeasurableSpace X] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {T γ : ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ)
    (K : ι → ℝ → E →L[ℝ] E) (P : ι → X → ℝ → E →L[ℝ] E)
    (a b C M : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hab : ∀ i, a i + (b i + γ) < 1)
    (hC : ∀ i, 0 ≤ C i) (hM : ∀ i, 0 ≤ M i)
    (hK : ∀ i, Continuous (fun p : Ioi (0 : ℝ) × E => K i p.1 p.2))
    (hP : ∀ i x, ContinuousOn (P i x) (Ioc 0 T))
    (hPm : ∀ i, Measurable (fun q : X × Ioc (0 : ℝ) T × E =>
      P i q.1 (q.2.1 : ℝ) q.2.2))
    (hNormK : ∀ i r, 0 < r → ‖K i r‖ ≤ C i * r ^ (-a i))
    (hNormP : ∀ i x s, s ∈ Ioc 0 T → ‖P i x s‖ ≤ M i * s ^ (-b i))
    (hShort : (∑ i, C i * M i * roughVolterraConstant (a i) (b i + γ) * T ^ (1 - a i - b i))
      ≤ 1 / 2)
    (F : X → C(Icc (0 : ℝ) T, E)) (hF : Measurable F) :
    ∃ u : X → C(Icc (0 : ℝ) T, E), Measurable u ∧
      ∀ x t, u x t = F x t + ∑ i, (t : ℝ) ^ γ • roughHeatVolterraIntegral (K i)
        (fun s => P i x s (roughHeatUnweight hT γ (u x) s)) t := by
  classical
  choose A hA hAEval using fun x i => exists_roughHeatWeightedVolterraCLM hT hγ
    (ha i) (hb i) (hab i) (hC i) (hM i) (K i) (P i x) (hK i) (hP i x)
    (hNormK i) (hNormP i x)
  let L (x : X) := ∑ i, A x i
  have hL (x : X) : ‖L x‖ ≤ 1 / 2 :=
    (norm_sum_le Finset.univ (A x)).trans ((Finset.sum_le_sum fun i _ => hA x i).trans hShort)
  let step (x : X) (u : C(Icc (0 : ℝ) T, E)) := F x + L x u
  have hStepEval (x : X) (u : C(Icc (0 : ℝ) T, E)) (t : Icc (0 : ℝ) T) :
      step x u t = F x t + ∑ i, (t : ℝ) ^ γ •
        roughHeatVolterraIntegral (K i)
          (fun s => P i x s (roughHeatUnweight hT γ u s)) t := by
    simp only [step, L, ContinuousMap.add_apply, sum_apply, ContinuousMap.sum_apply, hAEval]
  have hStepMeas (U : X → C(Icc (0 : ℝ) T, E)) (hU : Measurable U) :
      Measurable (fun x => step x (U x)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    simp_rw [hStepEval]
    refine ((ContinuousMap.measurable_eval t).comp hF).add
      (Finset.measurable_sum _ fun i _ => ?_)
    apply Measurable.const_smul
    let coeff (x : X) (r : ℝ) (z : E) := P i x r z
    have hForce := measurable_roughHeatForcingCutoff_internal
      (γ := γ) hT coeff (hPm i) U hU
    have hCut := measurable_roughHeatVolterraIntegral_param_internal (K i) (hK i)
      (roughHeatForcingCutoff_internal (γ := γ) hT coeff U) hForce
      (fun _ => (t : ℝ)) measurable_const (fun _ => t.2.1)
    have he : (fun x => roughHeatVolterraIntegral (K i)
        (roughHeatForcingCutoff_internal (γ := γ) hT coeff U x) t) =
        (fun x => roughHeatVolterraIntegral (K i)
          (fun s => P i x s (roughHeatUnweight hT γ (U x) s)) t) :=
      funext fun x => roughHeatVolterraIntegral_forcingCutoff_eq_internal
        (γ := γ) hT (K i) coeff U x t
    exact he ▸ hCut
  have hContract (x : X) : ContractingWith (1 / 2 : ℝ≥0) (step x) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hDiff : step x u - step x v = L x (u - v) := by
      dsimp only [step]
      rw [map_sub]
      abel
    rw [hDiff]
    exact ((L x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hL x) (norm_nonneg _))
  let u (x : X) := (hContract x).fixedPoint (step x)
  have hIter : ∀ m : ℕ, Measurable (fun x => (step x)^[m] (F x)) := by
    intro m
    induction m with
    | zero => simpa only [Function.iterate_zero, id_eq] using hF
    | succ m hm =>
        simpa only [Function.iterate_succ_apply'] using
          hStepMeas (fun x => (step x)^[m] (F x)) hm
  have hMeas : Measurable u := by
    apply measurable_of_tendsto_metrizable hIter
    rw [tendsto_pi_nhds]
    exact fun x => (hContract x).tendsto_iterate_fixedPoint (F x)
  refine ⟨u, hMeas, fun x t => ?_⟩
  rw [← hStepEval]
  exact congrArg (fun v : C(Icc (0 : ℝ) T, E) => v t)
    (hContract x).fixedPoint_isFixedPt.symm

private theorem measurable_heatFlow_joint_of_tested_internal
    {X E : Type*} [mX : MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E]
    (u : X → TestDual E)
    (hcos : ∀ k, Measurable[mX, borel E] (fun x => u x (trigCos k)))
    (hsin : ∀ k, Measurable[mX, borel E] (fun x => u x (trigSin k))) :
    Measurable[_, borel E]
      (fun p : X × ℝ × Torus2 => heatFlow p.2.1 (u p.1) p.2.2) := by
  borelize E
  unfold heatFlow
  apply Measurable.const_smul
  apply Measurable.tsum
  intro k
  have ht : Measurable (fun p : X × ℝ × Torus2 =>
      Real.exp (-p.2.1 * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2))) := by
    exact Real.continuous_exp.measurable.comp
      (measurable_snd.fst.neg.mul_const ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2))
  have hc : Measurable (fun p : X × ℝ × Torus2 =>
      Real.Angle.cos (freqAngle k p.2.2)) := by
    exact (continuous_testFunction (trigCos k)).measurable.comp measurable_snd.snd
  have hs : Measurable (fun p : X × ℝ × Torus2 =>
      Real.Angle.sin (freqAngle k p.2.2)) := by
    exact (continuous_testFunction (trigSin k)).measurable.comp measurable_snd.snd
  have huC : Measurable (fun p : X × ℝ × Torus2 => u p.1 (trigCos k)) :=
    (hcos k).comp measurable_fst
  have huS : Measurable (fun p : X × ℝ × Torus2 => u p.1 (trigSin k)) :=
    (hsin k).comp measurable_fst
  exact ht.smul (hc.smul huC |>.add (hs.smul huS))

/-- The weighted free heat path of tested rough data is measurable after
normalizing each positive sample horizon to the common unit slab. The seed is
the tested distribution `u x` at time zero. -/
theorem exists_measurable_weightedRoughHeatSeed_internal
    {X E : Type*} [mX : MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E]
    {κ : ℝ} (hκ : 0 < κ)
    (T : X → ℝ) (hTm : Measurable T)
    (hT : ∀ x, T x ∈ Ioc (0 : ℝ) 1)
    (u : X → TestDual E)
    (hu : ∀ x, u x ∈ negHolderSpace (-κ))
    (hcos : ∀ k, Measurable[mX, borel E] (fun x => u x (trigCos k)))
    (hsin : ∀ k, Measurable[mX, borel E] (fun x => u x (trigSin k))) :
    ∃ F : X → C(Icc (0 : ℝ) 1, C(Torus2, E)),
      Measurable[mX, borel C(Icc (0 : ℝ) 1, C(Torus2, E))] F ∧
      (∀ x, F x ⟨0, le_rfl, by norm_num⟩ = 0) ∧
      ∀ x (r : Icc (0 : ℝ) 1) (y : Torus2),
        F x r y = (T x * (r : ℝ)) ^ (κ / 2) •
          heatFlow (T x * (r : ℝ)) (u x) y := by
  classical
  borelize E
  let F0 : X → C(Icc (0 : ℝ) 1, C(Torus2, E)) := fun x =>
    Classical.choose (exists_weighted_flatHeatDatum hκ (T := 1)
      (by norm_num) le_rfl (hu x))
  have hF0 (x : X) : F0 x ⟨0, le_rfl, by norm_num⟩ = 0 ∧
      ∀ t : Icc (0 : ℝ) 1, ∀ y : Torus2,
        F0 x t y = (t : ℝ) ^ (κ / 2) • heatFlow t (u x) y := by
    exact Classical.choose_spec (exists_weighted_flatHeatDatum hκ (T := 1)
      (by norm_num) le_rfl (hu x))
  let time (x : X) (r : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
    ⟨T x * (r : ℝ), mul_nonneg (hT x).1.le r.2.1,
      (mul_le_of_le_one_right (hT x).1.le r.2.2).trans (hT x).2⟩
  let scale (x : X) : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) :=
    ⟨fun r => time x r,
      (continuous_const.mul continuous_subtype_val).subtype_mk _⟩
  let F (x : X) : C(Icc (0 : ℝ) 1, C(Torus2, E)) :=
    (F0 x).comp (scale x)
  have hEval (x : X) (r : Icc (0 : ℝ) 1) (y : Torus2) :
      F x r y = (T x * (r : ℝ)) ^ (κ / 2) • heatFlow (T x * (r : ℝ)) (u x) y := by
    exact hF0 x |>.2 (time x r) y
  have hPathEval (r : Icc (0 : ℝ) 1) :
      Measurable[mX, borel C(Torus2, E)] (fun x => F x r) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro y
    rw [show (fun x => F x r y) =
      fun x => (T x * (r : ℝ)) ^ (κ / 2) •
        heatFlow (T x * (r : ℝ)) (u x) y by
      funext x
      exact hEval x r y]
    have ht : Measurable (fun x => T x * (r : ℝ)) := hTm.mul_const _
    have hpow : Measurable (fun x => (T x * (r : ℝ)) ^ (κ / 2)) :=
      (Real.continuous_rpow_const (by positivity : 0 ≤ κ / 2)).measurable.comp ht
    have hHeat := measurable_heatFlow_joint_of_tested_internal u hcos hsin
    have hArgs : Measurable (fun x : X => (x, T x * (r : ℝ), y)) :=
      measurable_id.prodMk (ht.prodMk measurable_const)
    exact hpow.smul (hHeat.comp hArgs)
  refine ⟨F, ContinuousMap.measurable_iff_eval.mpr hPathEval, ?_, fun x r y => hEval x r y⟩
  intro x
  apply ContinuousMap.ext
  intro y
  change F0 x (time x ⟨0, le_rfl, by norm_num⟩) y = 0
  have hTimeZero : time x ⟨0, le_rfl, by norm_num⟩ = ⟨0, le_rfl, by norm_num⟩ := by
    apply Subtype.ext
    simp [time]
  rw [hTimeZero]
  exact congrArg (fun f : C(Torus2, E) => f y) (hF0 x).1

end YangMillsGlobal

end
