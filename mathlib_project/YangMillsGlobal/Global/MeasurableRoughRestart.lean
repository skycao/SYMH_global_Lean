/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundNormalizedForce
public import YangMillsGlobal.YMFlow.RoughBackgroundJetRecurrence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

import YangMillsGlobal.Global.MeasurableRoughIdentification
import YangMillsGlobal.Global.MeasurableRoughSlab
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.YMFlow.RoughBackgroundRegularity
import YangMillsGlobal.YMFlow.Gauge.ChartUniqueness
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Measurable unweighted first-jet restart -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

local notation "Value" => C(Torus2, E)
local notation "Jet" => torusC1Submodule E
local notation "Slab" t => Icc (0 : ℝ) t

/-- Internal (#100; H7 rough restart). Use the norm of the genuine first-jet graph. -/
noncomputable local instance measurableRestartJetSpace : NormedSpace ℝ Jet :=
  instNormedSpaceTorusC1

/-- Internal (#100; H7 rough restart). Use the uniform norm on the forcing fields. -/
noncomputable local instance measurableRestartValueSpace : NormedSpace ℝ Value := inferInstance

/-- Internal (#100; H7 rough restart). Use the uniform norm on the forcing paths. -/
noncomputable local instance measurableRestartInputSpace (t : ℝ) :
    NormedSpace ℝ C(Slab t, Value) := inferInstance

/-- Internal (#100; H7 rough restart). Use the uniform norm on the first-jet paths. -/
noncomputable local instance measurableRestartOutputSpace (t : ℝ) :
    NormedSpace ℝ C(Slab t, Jet) := inferInstance

/-- Internal (#100; H7 rough restart). The smoothing operator, including its zero
extension, is jointly measurable in the lag and continuous input. -/
private theorem measurable_flatHeatSmoothing_apply [SecondCountableTopology E] :
    Measurable (fun p : ℝ × Value => flatHeatSmoothing E p.1 p.2) := by
  borelize E
  have : SecondCountableTopology Value := inferInstance
  have h (f : Value) : Measurable (fun t : ℝ => flatHeatSmoothing E t f) := by
    have hp : Measurable (fun t : Ioi (0 : ℝ) => flatHeatSmoothing E t f) :=
      ((continuousOn_flatHeatSmoothing E).clm_apply continuousOn_const).domRestrict.measurable
    apply measurable_of_restrict_of_restrict_compl measurableSet_Ioi hp
    have hzero : (fun t : ↥((Ioi (0 : ℝ))ᶜ) => flatHeatSmoothing E t f) = fun _ => 0 := by
      funext t
      rw [flatHeatSmoothing_nonpos E (le_of_not_gt t.2), zero_apply]
    change Measurable (fun t : ↥((Ioi (0 : ℝ))ᶜ) => flatHeatSmoothing E t f)
    rw [hzero]
    exact measurable_const
  exact (measurable_uncurry_of_continuous_of_measurable
    (u := fun f t => flatHeatSmoothing E t f)
    (fun t => (flatHeatSmoothing E t).continuous) h).comp measurable_swap

/-- Internal (#100; H7 rough restart). The physical Duhamel integral of normalized
forcings is measurable jointly in the input and the evaluation time. -/
theorem measurable_roughRestartDuhamel_internal [SecondCountableTopology E]
    {X : Type*} [mX : MeasurableSpace X] (τ t : X → ℝ) (hτ : Measurable τ)
    (ht : Measurable t) (ht₀ : ∀ x, 0 ≤ t x) (f : X → C(Slab 1, Value))
    (hf : Measurable[mX, borel C(Slab 1, Value)] f) :
    Measurable[mX, borel Jet] (fun x =>
      ∫ s in 0..t x, flatHeatSmoothing E (t x - s)
        (f x (projIcc 0 1 zero_le_one (s / τ x)))) := by
  borelize E
  have : SecondCountableTopology Value := inferInstance
  have : SecondCountableTopology ((Fin 2 → ℝ) →L[ℝ] E) := inferInstance
  have : SecondCountableTopology Jet := inferInstance
  let F (p : X × ℝ) :=
    flatHeatSmoothing E (t p.1 - p.2) (f p.1 (projIcc 0 1 zero_le_one (p.2 / τ p.1)))
  have hProj : Measurable (projIcc (0 : ℝ) 1 zero_le_one) :=
    continuous_projIcc.measurable
  have hEval : Measurable (fun p : X × ℝ =>
      f p.1 (projIcc 0 1 zero_le_one (p.2 / τ p.1))) :=
    continuous_eval.measurable.comp ((hf.comp measurable_fst).prodMk
      (hProj.comp (measurable_snd.div (hτ.comp measurable_fst))))
  have hF : Measurable F := measurable_flatHeatSmoothing_apply.comp
    (((ht.comp measurable_fst).sub measurable_snd).prodMk hEval)
  let A : Set (X × ℝ) := {p | p.2 ∈ Ioc 0 (t p.1)}
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (ht.comp measurable_fst))
  have hm := (hF.indicator hA).stronglyMeasurable.integral_prod_right' (ν := volume)
  have heq (x : X) :
      (∫ s, A.indicator F (x, s)) = ∫ s in 0..t x, F (x, s) := by
    rw [intervalIntegral.integral_of_le (ht₀ x), ← integral_indicator measurableSet_Ioc]
    rfl
  rw [← BorelSpace.measurable_eq (α := Jet)]
  exact (funext heq) ▸ hm.measurable

/-- Internal (#100; H7 rough restart). Continuous precomposition has operator norm at
most one for the supremum norms. -/
private theorem exists_restartPrecomp {K L F : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace L] [CompactSpace L] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : C(K, L)) :
    ∃ P : C(L, F) →L[ℝ] C(K, F), ‖P‖ ≤ 1 ∧ ∀ f t, P f t = f (φ t) := by
  let A : C(L, F) →ₗ[ℝ] C(K, F) :=
    { toFun := fun f => f.comp φ
      map_add' := fun _ _ => ContinuousMap.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousMap.ext fun _ => rfl }
  have hA (f : C(L, F)) : ‖A f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun t => f.norm_coe_le_norm (φ t)
  exact ⟨A.mkContinuous 1 hA, A.mkContinuous_norm_le zero_le_one hA, fun _ _ => rfl⟩

/-- Internal (#100; H7 rough restart). Precompose the physical Duhamel operator
on both sides by the appropriate changes of time. -/
private theorem exists_normalizedRestartDuhamel {d : ℝ} (hd : 0 < d)
    (D : C(Slab d, Value) →L[ℝ] C(Slab d, Jet))
    (hD : ∀ f r, D f r = roughFlatJetDuhamel hd.le 0 f r) :
    ∃ Q : C(Slab 1, Value) →L[ℝ] C(Slab 1, Jet), ‖Q‖ ≤ ‖D‖ ∧
      ∀ f (r : Slab 1), Q f r =
        ∫ s in 0..d * r, flatHeatSmoothing E (d * r - s)
          (f (projIcc 0 1 zero_le_one (s / d))) := by
  let ι : C(Slab d, Slab 1) :=
    ⟨fun s => projIcc 0 1 zero_le_one ((s : ℝ) / d),
      continuous_projIcc.comp (continuous_subtype_val.div_const d)⟩
  let σ : C(Slab 1, Slab d) :=
    ⟨fun r => ⟨d * (r : ℝ), mul_nonneg hd.le r.2.1, mul_le_of_le_one_right hd.le r.2.2⟩,
      (continuous_const.mul continuous_subtype_val).subtype_mk _⟩
  obtain ⟨P, hP, hPEval⟩ := exists_restartPrecomp (F := Value) ι
  obtain ⟨R, hR, hREval⟩ := exists_restartPrecomp (F := Jet) σ
  refine ⟨R.comp (D.comp P), ?_, ?_⟩
  · have hDP : ‖D.comp P‖ ≤ ‖D‖ := by
      calc
        _ ≤ ‖D‖ * ‖P‖ := D.opNorm_comp_le P
        _ ≤ ‖D‖ * 1 := mul_le_mul_of_nonneg_left hP (norm_nonneg D)
        _ = _ := mul_one _
    calc
      _ ≤ ‖R‖ * ‖D.comp P‖ := R.opNorm_comp_le _
      _ ≤ 1 * ‖D‖ := mul_le_mul hR hDP (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · intro f r
    change R (D (P f)) r = _
    rw [hREval, hD]
    simp only [roughFlatJetDuhamel, neg_zero, Real.rpow_zero, one_smul]
    change (∫ s in 0..d * r, flatHeatSmoothing E (d * r - s) (IccExtend hd.le (P f) s)) = _
    have hNonneg : 0 ≤ d * (r : ℝ) := (σ r).2.1
    simp only [intervalIntegral.integral_of_le hNonneg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have hs' : s ∈ Slab d := ⟨hs.1.le, hs.2.trans (σ r).2.2⟩
    change flatHeatSmoothing E (d * r - s) (IccExtend hd.le (P f) s) =
      flatHeatSmoothing E (d * r - s) (f (projIcc 0 1 zero_le_one (s / d)))
    rw [IccExtend_of_mem hd.le _ hs', hPEval]
    rfl

/-- Internal (#100; H7 rough restart). Normalize the actual unweighted Duhamel operators
without increasing their norm. The physical integration variable retains the moving upper
endpoint and avoids a change of integration measure. -/
theorem exists_measurable_roughRestartDuhamelCLM_internal [SecondCountableTopology E] :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {X : Type*} [mX : MeasurableSpace X] (τ : X → ℝ)
        (_hτm : Measurable τ) (_hτ : ∀ x, 0 < τ x) (_hτ₁ : ∀ x, τ x ≤ 1),
        ∃ Q : X → C(Slab 1, Value) →L[ℝ] C(Slab 1, Jet),
          (∀ f, Measurable[mX, borel C(Slab 1, Jet)] (fun x => Q x f)) ∧
          (∀ x, ‖Q x‖ ≤ C * (τ x) ^ (1 / 2 : ℝ)) ∧
          ∀ x f (r : Slab 1), Q x f r =
            ∫ s in 0..τ x * r, flatHeatSmoothing E (τ x * r - s)
              (f (projIcc 0 1 zero_le_one (s / τ x))) := by
  obtain ⟨C, hC, hRaw⟩ := exists_flatJetDuhamelC1CLM (E := E)
  refine ⟨C, hC, ?_⟩
  intro X _ τ hτm hτ hτ₁
  have hPoint {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) :
      ∃ Q : C(Slab 1, Value) →L[ℝ] C(Slab 1, Jet), ‖Q‖ ≤ C * d ^ (1 / 2 : ℝ) ∧
        ∀ f (r : Slab 1), Q f r =
          ∫ s in 0..d * r, flatHeatSmoothing E (d * r - s)
            (f (projIcc 0 1 zero_le_one (s / d))) := by
    obtain ⟨D, hD, hDEval⟩ := hRaw hd.le hd₁
    obtain ⟨Q, hQ, hEval⟩ := exists_normalizedRestartDuhamel hd D hDEval
    exact ⟨Q, hQ.trans hD, hEval⟩
  choose Q hQ hEval using fun x => hPoint (hτ x) (hτ₁ x)
  refine ⟨Q, fun f => ?_, hQ, hEval⟩
  borelize E
  have : SecondCountableTopology ((Fin 2 → ℝ) →L[ℝ] E) := inferInstance
  have : SecondCountableTopology Jet := inferInstance
  apply ContinuousMap.measurable_iff_eval.mpr
  intro r
  simp only [hEval]
  rw [BorelSpace.measurable_eq (α := Jet)]
  exact measurable_roughRestartDuhamel_internal τ (fun x => τ x * (r : ℝ))
    hτm (hτm.mul_const _) (fun x => mul_nonneg (hτ x).le r.2.1) (fun _ => f) measurable_const

/-- Internal (#100; H7 rough restart). Heat evolution contracts differences in
the first-jet norm at every fixed lag. -/
private theorem lipschitz_flatHeatC1 (t : ℝ) : LipschitzWith 1 (flatHeatC1 (E := E) t) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have heq : flatHeatC1 t u - flatHeatC1 t v = flatHeatC1 t (u - v) := by
    apply Subtype.ext
    apply Prod.ext
    · change (flatHeatC1 t u).1.1 - (flatHeatC1 t v).1.1 = (flatHeatC1 t (u - v)).1.1
      simp only [flatHeatC1_value]
      exact (map_sub _ u.1.1 v.1.1).symm
    · change (flatHeatC1 t u).1.2 - (flatHeatC1 t v).1.2 = (flatHeatC1 t (u - v)).1.2
      simp only [flatHeatC1_derivative]
      exact (map_sub _ u.1.2 v.1.2).symm
  rw [heq]
  exact norm_flatHeatC1_le t (u - v)

/-- Internal (#100; H7 rough restart). The free heat path from a measurable endpoint
jet is measurable after normalization, with the same norm bound as the original jet. -/
theorem exists_measurable_roughRestartSeed_internal [SecondCountableTopology E]
    {X : Type*} [mX : MeasurableSpace X] (τ : X → ℝ)
    (hτm : Measurable τ) (hτ : ∀ x, 0 ≤ τ x) (J : X → Jet)
    (hJ : Measurable[mX, borel Jet] J) :
    ∃ a : X → C(Slab 1, Jet), Measurable[mX, borel C(Slab 1, Jet)] a ∧
      (∀ x, ‖a x‖ ≤ ‖J x‖) ∧ ∀ x (r : Slab 1), a x r = flatHeatC1 (τ x * r) (J x) := by
  borelize E
  have : SecondCountableTopology ((Fin 2 → ℝ) →L[ℝ] E) := inferInstance
  have : SecondCountableTopology Jet := inferInstance
  have hJM : Measurable J := by rwa [BorelSpace.measurable_eq (α := Jet)]
  have hScale (x : X) : MapsTo (fun r : ℝ => τ x * r) (Slab 1) (Ici 0) :=
    fun _ hr => mul_nonneg (hτ x) hr.1
  let a (x : X) : C(Slab 1, Jet) :=
    ⟨fun r => flatHeatC1 (τ x * r) (J x),
      ((continuousOn_flatHeatC1 (J x)).comp
        (continuous_const.mul continuous_id).continuousOn (hScale x)).domRestrict⟩
  have hm : Measurable (fun p : Ici (0 : ℝ) × Jet => flatHeatC1 p.1 p.2) :=
    (measurable_uncurry_of_continuous_of_measurable
      (u := fun j (s : Ici (0 : ℝ)) => flatHeatC1 s j)
      (fun s => (lipschitz_flatHeatC1 (E := E) s).continuous)
      (fun j => (continuousOn_flatHeatC1 j).domRestrict.measurable)).comp measurable_swap
  refine ⟨a, ContinuousMap.measurable_iff_eval.mpr fun r => ?_, fun x => ?_, fun _ _ => rfl⟩
  · exact hm.comp (((hτm.mul_const (r : ℝ)).subtype_mk
      (h := fun x => mul_nonneg (hτ x) r.2.1)).prodMk hJM)
  · exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun r => norm_flatHeatC1_le _ _

/-- Internal (#100; H7 rough restart). A measurable clipped positive slab with a
measurable endpoint jet and a measurable normalized forcing family has a unique mild path
in the contraction ball. The contraction test uses the physical slab length. -/
theorem exists_measurable_roughRestartPicard_internal [SecondCountableTopology E] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : Type*} [mX : MeasurableSpace X]
      (τ R L : X → ℝ) (_hτm : Measurable τ) (_hτ : ∀ x, 0 < τ x) (_hτ₁ : ∀ x, τ x ≤ 1)
      (_hR : ∀ x, 0 ≤ R x) (_hL : ∀ x, 0 ≤ L x)
      (J : X → Jet) (_hJ : Measurable[mX, borel Jet] J)
      (N : X → C((Slab 1) × Jet, Value))
      (_hNm : ∀ z, Measurable[mX, borel Value] (fun x => N x z))
      (_hN₀ : ∀ x r, N x (r, 0) = 0)
      (_hLip : ∀ x r u v, ‖u‖ ≤ R x → ‖v‖ ≤ R x →
        ‖N x (r, u) - N x (r, v)‖ ≤ L x * ‖u - v‖)
      (_hBall : ∀ x, ‖J x‖ + (C * (τ x) ^ (1 / 2 : ℝ) * L x) * R x ≤ R x)
      (_hSmall : ∀ x, C * (τ x) ^ (1 / 2 : ℝ) * L x < 1),
      ∃ u : X → C(Slab 1, Jet), Measurable[mX, borel C(Slab 1, Jet)] u ∧
        ∀ x, ‖u x‖ ≤ R x ∧
          (∀ r : Slab 1, u x r = flatHeatC1 (τ x * r) (J x) +
            ∫ s in 0..τ x * r, flatHeatSmoothing E (τ x * r - s)
              (N x (projIcc 0 1 zero_le_one (s / τ x),
                u x (projIcc 0 1 zero_le_one (s / τ x))))) ∧
          (∀ v : C(Slab 1, Jet), ‖v‖ ≤ R x →
            (∀ r : Slab 1, v r = flatHeatC1 (τ x * r) (J x) +
              ∫ s in 0..τ x * r, flatHeatSmoothing E (τ x * r - s)
                (N x (projIcc 0 1 zero_le_one (s / τ x),
                  v (projIcc 0 1 zero_le_one (s / τ x))))) →
            v = u x) := by
  obtain ⟨C, hC, hQ⟩ := exists_measurable_roughRestartDuhamelCLM_internal (E := E)
  refine ⟨C, hC, ?_⟩
  intro X _ τ R L hτm hτ hτ₁ hR hL J hJ N hNm hN₀ hLip hBall hSmall
  obtain ⟨Q, hQm, hNorm, hEval⟩ := hQ τ hτm hτ hτ₁
  obtain ⟨a, ham, ha, haEval⟩ :=
    exists_measurable_roughRestartSeed_internal τ hτm (fun x => (hτ x).le) J hJ
  borelize E
  have : SecondCountableTopology ((Fin 2 → ℝ) →L[ℝ] E) := inferInstance
  have : SecondCountableTopology Jet := inferInstance
  have hBound (x : X) := mul_le_mul_of_nonneg_right (hNorm x) (hL x)
  have hContract (x : X) : ‖Q x‖ * L x < 1 := (hBound x).trans_lt (hSmall x)
  have hMap (x : X) : ‖a x‖ + (‖Q x‖ * L x) * R x ≤ R x :=
    (add_le_add (ha x) (mul_le_mul_of_nonneg_right (hBound x) (hR x))).trans (hBall x)
  obtain ⟨u, hum, hu⟩ :=
    measurable_slabMildPath_of_lipschitz_internal R L hR hL Q a N
      hQm ham hNm hN₀ hLip hMap hContract
  refine ⟨u, hum, fun x => ⟨(hu x).1, ?_, ?_⟩⟩
  · intro r
    have he := congrArg (fun v : C(Slab 1, Jet) => v r) (hu x).2.1
    simpa only [ContinuousMap.add_apply, haEval, hEval, ContinuousMap.comp_apply,
      ContinuousMap.prod_eval, ContinuousMap.id_apply] using he
  · intro v hv he
    apply (hu x).2.2 v hv
    apply ContinuousMap.ext
    intro r
    simp only [ContinuousMap.add_apply, haEval, hEval, ContinuousMap.comp_apply,
      ContinuousMap.prod_eval, ContinuousMap.id_apply]
    exact he r

end YangMillsGlobal

section BackgroundForce

open scoped ContDiff

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "ConnJet" => torusC1Submodule Conn
local notation "ConnValue" => C(Torus2, Conn)
local notation "UnitSlab" => Icc (0 : ℝ) 1

/-- Internal (#100; H7 rough restart). The actual unweighted DeTurck forcing is
measurable on every moving positive restart window. -/
theorem exists_measurable_backgroundRestartForce_internal {X : Type*} [mX : MeasurableSpace X]
    (S : YMHSetting n 𝔤 V) (T a τ : X → ℝ)
    (hT : ∀ x, 0 < T x) (ha : ∀ x, 0 < a x) (hτ : ∀ x, 0 ≤ τ x)
    (hend : ∀ x, a x + τ x ≤ T x)
    (hTm : Measurable T) (ham : Measurable a) (hτm : Measurable τ)
    (B : X → ℝ → Torus2 → Conn) (hB : ∀ x, IsYMFlowOn S (Icc 0 (T x)) (B x))
    (hBm : ∀ (r : UnitSlab) y, Measurable[mX, borel Conn] (fun x => B x (T x * r) y))
    (R : X → ℝ) :
    ∃ N : X → C(UnitSlab × ConnJet, ConnValue), ∃ L : X → ℝ,
      (∀ x, 0 < L x) ∧ (∀ p, Measurable[mX, borel ConnValue] fun x => N x p) ∧
      (∀ x r, N x (r, 0) = 0) ∧
      (∀ x r u v, ‖u‖ ≤ R x → ‖v‖ ≤ R x → ‖N x (r, u) - N x (r, v)‖ ≤ L x * ‖u - v‖) ∧
      ∀ x (r : UnitSlab) (J : ConnJet) y,
        N x (r, J) y = backgroundFlatForcing S (B x (a x + τ x * r)) J.1.1 y := by
  borelize Conn
  have : SecondCountableTopology ((Fin 2 → ℝ) →L[ℝ] Conn) := inferInstance
  have : SecondCountableTopology (TorusJetFields Conn) := inferInstance
  obtain ⟨Nw, _, _, _, hNwm, _, _, hNw⟩ :=
    exists_measurable_normalizedBackgroundForce_internal S (γ := 0)
      le_rfl (by norm_num) T hT hTm B hB hBm
  have hNwJoint : Measurable
      (fun p : X × (UnitSlab × TorusJetFields Conn) => Nw p.1 p.2) :=
    (measurable_uncurry_of_continuous_of_measurable
      (u := fun z x => Nw x z) (fun x => (Nw x).continuous) hNwm).comp measurable_swap
  have hRaw (x : X) := exists_backgroundFlatForcing_restartFamily S (hT x)
    ((hB x).1.of_le (by simp)) (R x)
  choose L hL hFam using hRaw
  choose Nb hNb₀ hNbLip hNb using fun x => hFam x (ha x).le (hend x)
  let scale (x : X) : C(UnitSlab, Icc (0 : ℝ) (τ x)) :=
    ⟨fun r => ⟨τ x * (r : ℝ), mul_nonneg (hτ x) r.2.1, mul_le_of_le_one_right (hτ x) r.2.2⟩,
      (continuous_const.mul continuous_subtype_val).subtype_mk _⟩
  let N (x : X) : C(UnitSlab × ConnJet, ConnValue) :=
    (Nb x).comp ⟨fun p => (scale x p.1, p.2),
      ((scale x).continuous.comp continuous_fst).prodMk continuous_snd⟩
  have hN (x : X) (r : UnitSlab) (J : ConnJet) (y : Torus2) :
      N x (r, J) y = backgroundFlatForcing S (B x (a x + τ x * r)) J.1.1 y :=
    hNb x (scale x r) J y
  refine ⟨N, L, hL, ?_, fun x r => hNb₀ x (scale x r),
    fun x r u v => hNbLip x (scale x r) u v, hN⟩
  rintro ⟨r, J⟩
  let t (x : X) := a x + τ x * (r : ℝ)
  have htm : Measurable t := ham.add (hτm.mul_const _)
  have ht (x : X) : t x ∈ Ioc 0 (T x) := ⟨
    (ha x).trans_le (le_add_of_nonneg_right (mul_nonneg (hτ x) r.2.1)),
    (add_le_add_right (mul_le_of_le_one_right (hτ x) r.2.2) _).trans (hend x)⟩
  let ρ (x : X) : UnitSlab := ⟨t x / T x, (div_pos (ht x).1 (hT x)).le,
    (div_le_one (hT x)).2 (ht x).2⟩
  have hρ : Measurable ρ := (htm.div hTm).subtype_mk
  have hτρ (x : X) : T x * (ρ x : ℝ) = t x := by
    change T x * (t x / T x) = t x
    rw [mul_comm, div_mul_cancel₀ _ (hT x).ne']
  have hHalf : Measurable (fun x => t x ^ (1 / 2 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).measurable.comp htm
  have hWeight : Measurable (fun x => roughJetWeight 0 (t x) J) := by
    simp only [roughJetWeight, Real.rpow_zero, one_smul, zero_add]
    exact measurable_const.prodMk (hHalf.smul measurable_const)
  have hForm (x : X) : N x (r, J) =
      ((t x) ^ (1 / 2 : ℝ))⁻¹ • Nw x (ρ x, roughJetWeight 0 (t x) J) := by
    apply ContinuousMap.ext
    intro y
    have hEval : Nw x (ρ x, roughJetWeight 0 (t x) J) y =
        t x ^ (1 / 2 : ℝ) • backgroundFlatForcing S (B x (t x)) J.1.1 y := by
      simpa only [hτρ, mul_zero, zero_add] using
        hNw x (ρ x) (div_pos (ht x).1 (hT x)) J y
    rw [← hN x r J y] at hEval
    rw [ContinuousMap.smul_apply, hEval, inv_smul_smul₀ (Real.rpow_pos_of_pos (ht x).1 _).ne']
  simp only [hForm]
  exact hHalf.inv.smul (hNwJoint.comp (measurable_id.prodMk (hρ.prodMk hWeight)))

end YangMillsGlobal

end BackgroundForce

namespace YangMillsGlobal

section LipschitzSelection

/-- Internal (#100; H7 rough restart). A countable dense subset of the fixed
contraction ball tests the entire Lipschitz inequality. -/
theorem exists_measurable_restartLipschitzBound_internal {X Y Z : Type*}
    [mX : MeasurableSpace X]
    [NormedAddCommGroup Y] [SecondCountableTopology Y]
    [NormedAddCommGroup Z] [SecondCountableTopology Z] [mZ : MeasurableSpace Z] [BorelSpace Z]
    (R : ℝ) (N : X → C(Icc (0 : ℝ) 1 × Y, Z))
    (hNm : ∀ z, Measurable[mX, mZ] (fun x => N x z))
    (hBound : ∀ x, ∃ L : ℝ, ∀ (r : Icc (0 : ℝ) 1) u v, ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖N x (r, u) - N x (r, v)‖ ≤ L * ‖u - v‖) :
    ∃ L : X → ℕ, Measurable L ∧
      ∀ x (r : Icc (0 : ℝ) 1) u v, ‖u‖ ≤ R → ‖v‖ ≤ R →
        ‖N x (r, u) - N x (r, v)‖ ≤ (L x : ℝ) * ‖u - v‖ := by
  let D := Icc (0 : ℝ) 1 × Y × Y
  let A : Set D := {z | ‖z.2.1‖ ≤ R ∧ ‖z.2.2‖ ≤ R}
  obtain ⟨Q, hQc, hQA, hQd⟩ := TopologicalSpace.exists_countable_dense_subset A
  let l (x : X) (z : D) := ‖N x (z.1, z.2.1) - N x (z.1, z.2.2)‖
  let d (z : D) := ‖z.2.1 - z.2.2‖
  let test (x : X) (k : ℕ) := ∀ z ∈ Q, l x z ≤ (k : ℝ) * d z
  have hTest : ∀ k, MeasurableSet {x | test x k} := by
    intro k
    change MeasurableSet {x | ∀ z ∈ Q, l x z ≤ (k : ℝ) * d z}
    simp only [Set.ofPred_forall]
    apply MeasurableSet.biInter hQc
    intro z _
    exact measurableSet_le ((hNm (z.1, z.2.1)).sub (hNm (z.1, z.2.2))).norm measurable_const
  have hEx (x : X) : ∃ k, test x k := by
    obtain ⟨L, hL⟩ := hBound x
    obtain ⟨k, hk⟩ := exists_nat_ge L
    refine ⟨k, ?_⟩
    intro z hz
    have hzA := hQA hz
    exact (hL z.1 z.2.1 z.2.2 hzA.1 hzA.2).trans
      (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  obtain ⟨L, hLm, hL⟩ := measurable_firstPassingIndex_internal test hEx hTest
  refine ⟨L, hLm, fun x r u v hu hv => ?_⟩
  have hc : IsClosed {z | l x z ≤ (L x : ℝ) * d z} := by
    have h₁ : Continuous (fun z : D => N x (z.1, z.2.1)) :=
      (N x).continuous.comp (continuous_fst.prodMk continuous_snd.fst)
    have h₂ : Continuous (fun z : D => N x (z.1, z.2.2)) :=
      (N x).continuous.comp (continuous_fst.prodMk continuous_snd.snd)
    exact isClosed_le (h₁.sub h₂).norm
      ((continuous_snd.fst.sub continuous_snd.snd).norm.const_mul _)
  have hAll : A ⊆ {z | l x z ≤ (L x : ℝ) * d z} :=
    hQd.trans (hc.closure_subset_iff.mpr (hL x).1)
  exact hAll (show (r, u, v) ∈ A from ⟨hu, hv⟩)

end LipschitzSelection

section CappedIteration

/-- Internal (#100; H7 rough restart). A countable measurable iteration reaches an
exact cap when it preserves an identified reference trajectory and has a positive
pointwise lower stride on that trajectory. The stride bound is used only in the proof. -/
theorem exists_measurable_cappedRestart_terminal_internal {X Y : Type*}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (T d : X → ℝ) (hTm : Measurable T) (hdm : Measurable d) (hd : ∀ x, d x ≤ T x)
    (J₀ : X → Y) (hJ₀ : Measurable[mX, mY] J₀)
    (step : X × ℝ × Y → ℝ × Y) (hStep : Measurable step) :
    ∃ V : X → Y, Measurable[mX, mY] V ∧ ∀ x (J : ℝ → Y), J₀ x = J (d x) →
      step (x, T x, J (T x)) = (T x, J (T x)) →
      (∃ ε > 0, ∀ t ∈ Ico (d x) (T x),
        let t' := (step (x, t, J t)).1
        min (T x) (t + ε) ≤ t' ∧ t' ≤ T x ∧ (step (x, t, J t)).2 = J t') →
      V x = J (T x) := by
  classical
  let path (x : X) (k : ℕ) := (fun p : ℝ × Y => step (x, p))^[k] (d x, J₀ x)
  have hSucc (x : X) (k : ℕ) : path x (k + 1) = step (x, path x k) :=
    Function.iterate_succ_apply' _ _ _
  have hm (k : ℕ) : Measurable (fun x => path x k) := by
    induction k with
    | zero => exact hdm.prodMk hJ₀
    | succ k hk =>
      simp only [hSucc]
      exact hStep.comp (measurable_id.prodMk hk)
  let A : Set X := {x | ∃ k, (path x k).1 = T x}
  have hTest (k : ℕ) : MeasurableSet {x | (path x k).1 = T x} :=
    measurableSet_eq_fun (hm k).fst hTm
  have hA : MeasurableSet A := by
    change MeasurableSet {x | ∃ k : ℕ, (path x k).1 = T x}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion hTest
  obtain ⟨k, hkm, hk⟩ := measurable_firstPassingIndex_internal
    (fun (x : A) k => (path x.1 k).1 = T x.1) (fun x => x.2)
    (fun k => measurable_subtype_coe (hTest k))
  have hEval : Measurable (fun p : X × ℕ => (path p.1 p.2).2) :=
    measurable_from_prod_countable_left (fun j => (hm j).snd)
  have hSel : Measurable (fun x : A => (path x.1 (k x)).2) :=
    hEval.comp (measurable_subtype_coe.prodMk hkm)
  let V (x : X) := if hx : x ∈ A then (path x (k ⟨x, hx⟩)).2 else J₀ x
  refine ⟨V, hSel.dite (hJ₀.comp measurable_subtype_coe) hA, ?_⟩
  intro x J hStart hCap hProgress
  have hall :
      (∀ k, (path x k).2 = J (path x k).1) ∧ x ∈ A := by
    obtain ⟨ε, hε, hδ⟩ := hProgress
    have hinv (k : ℕ) : (path x k).2 = J (path x k).1 ∧
        min (T x) (d x + k * ε) ≤ (path x k).1 ∧ (path x k).1 ≤ T x := by
      induction k with
      | zero =>
        simpa only [path, Function.iterate_zero_apply, Nat.cast_zero, zero_mul, add_zero,
          min_eq_right (hd x)] using
          And.intro hStart (And.intro (le_refl (d x)) (hd x))
      | succ k hk =>
        let t := (path x k).1
        have hData : path x k = (t, J t) := Prod.ext rfl hk.1
        have he : path x (k + 1) = step (x, t, J t) := by
          rw [hSucc, hData]
        rcases hk.2.2.eq_or_lt with ht | ht
        · change t = T x at ht
          rw [he, ht, hCap]
          exact ⟨rfl, min_le_left _ _, le_rfl⟩
        · have hPrev : d x + (k : ℝ) * ε ≤ t := by
            have hm := hk.2.1
            exact (min_le_iff.mp hm).resolve_left ht.not_ge
          have hdt : d x ≤ t := (le_add_of_nonneg_right (by positivity)).trans hPrev
          obtain ⟨hNext, hEnd, heq⟩ := hδ t ⟨hdt, ht⟩
          rw [he]
          refine ⟨heq, ?_, hEnd⟩
          refine (min_le_min_left _ ?_).trans hNext
          push_cast
          linarith
    refine ⟨fun k => (hinv k).1, ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_gt ((T x - d x) / ε)
    have hlarge : T x ≤ d x + (k : ℝ) * ε := by
      have h := (div_lt_iff₀ hε).mp hk
      linarith
    have hlow := (hinv k).2.1
    rw [min_eq_left hlarge] at hlow
    exact ⟨k, le_antisymm (hinv k).2.2 hlow⟩
  rw [show V x = (path x (k ⟨x, hall.2⟩)).2 from dite_eq_left hall.2,
    hall.1, (hk ⟨x, hall.2⟩).1]

end CappedIteration

/-- Internal (#100; H7 rough restart). The stride determined by a fixed radius
and the measured forcing bound satisfies the two unweighted contraction tests. -/
theorem exists_measurable_roughRestartStride_internal {X : Type*} [MeasurableSpace X]
    (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) (L : X → ℝ)
    (hLm : Measurable L) (hL : ∀ x, 0 ≤ L x) :
    ∃ δ : X → ℝ, Measurable δ ∧ (∀ x, δ x ∈ Ioc 0 1) ∧
      ∀ x (τ : ℝ), 0 ≤ τ → τ ≤ δ x →
        M + (C * τ ^ (1 / 2 : ℝ) * L x) * (M + 1) ≤ M + 1 ∧
        C * τ ^ (1 / 2 : ℝ) * L x < 1 := by
  let K (x : X) := C * L x * (M + 1)
  have hK (x : X) : 0 ≤ K x := mul_nonneg (mul_nonneg hC (hL x)) (by linarith)
  let ε (x : X) := 1 / (2 * (K x + 1))
  have hDen (x : X) : 0 < 2 * (K x + 1) := by linarith [hK x]
  have hε (x : X) : 0 < ε x := one_div_pos.mpr (hDen x)
  have hε₁ (x : X) : ε x ≤ 1 := (div_le_iff₀ (hDen x)).2 (by linarith [hK x])
  let δ (x : X) := (ε x) ^ 2
  have hKm : Measurable K := (hLm.const_mul C).mul_const (M + 1)
  have hεm : Measurable ε := measurable_const.div ((hKm.add_const 1).const_mul 2)
  refine ⟨δ, hεm.pow_const 2, fun x => ⟨sq_pos_of_pos (hε x), ?_⟩, ?_⟩
  · exact pow_le_one₀ (hε x).le (hε₁ x)
  · intro x τ hτ hτδ
    have hp : τ ^ (1 / 2 : ℝ) ≤ ε x := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt hτδ).trans_eq (Real.sqrt_sq (hε x).le)
    have hHalf : (C * τ ^ (1 / 2 : ℝ) * L x) * (M + 1) ≤ 1 / 2 := by
      calc
        _ ≤ (C * ε x * L x) * (M + 1) := by gcongr; exact hL x
        _ = K x / (2 * (K x + 1)) := by simp only [K, ε, div_eq_mul_inv, one_mul]; ring
        _ ≤ _ := (div_le_iff₀ (hDen x)).2 (by linarith)
    have hNonneg : 0 ≤ C * τ ^ (1 / 2 : ℝ) * L x :=
      mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hτ _)) (hL x)
    refine ⟨by linarith, ?_⟩
    exact ((le_mul_of_one_le_right hNonneg (by linarith)).trans hHalf).trans_lt (by norm_num)

end YangMillsGlobal

section ActualRestart

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "ConnJet" => torusC1Submodule Conn
local notation "ConnValue" => C(Torus2, Conn)
local notation "UnitSlab" => Icc (0 : ℝ) 1

/-- Internal (#100; H7 rough restart). Use the real normed-space structure of the
connection first-jet graph in the unweighted integral. -/
noncomputable local instance actualRestartJetSpace : NormedSpace ℝ ConnJet :=
  instNormedSpaceTorusC1

/-- Internal (#100; H7 rough restart). The physical unweighted mild equation
on a restarted interval, parametrized by the unit interval. -/
@[expose] def IsBackgroundRestartPath_internal (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → Conn) (a τ : ℝ) (J : ConnJet) (u : C(UnitSlab, ConnJet)) : Prop :=
  ∃ f : C(UnitSlab, ConnValue),
    (∀ (r : UnitSlab) y, f r y = backgroundFlatForcing S (B (a + τ * r)) (u r).1.1 y) ∧
    ∀ r : UnitSlab,
      u r = flatHeatC1 (τ * (r : ℝ)) J +
        intervalIntegral (fun s : ℝ => flatHeatSmoothing Conn (τ * (r : ℝ) - s)
          (f (projIcc 0 1 zero_le_one (s / τ)))) 0 (τ * (r : ℝ)) (volume : Measure ℝ)

/-- Internal (#100; H7 rough restart). Rescale a normalized forcing on a whole positive
cap to its moving subwindow. The sampled coefficients agree at both endpoints. -/
private theorem exists_backgroundRestart_restrictForce
    {X P : Type*} [mX : MeasurableSpace X] [mP : MeasurableSpace P]
    (T d : X → ℝ) (hTm : Measurable T) (hdm : Measurable d)
    (N : X → C(UnitSlab × ConnJet, ConnValue))
    (hNm : ∀ z, Measurable[mX, borel ConnValue] (fun x => N x z))
    (ι : P → X) (hι : Measurable ι) (a τ : P → ℝ) (ha : Measurable a) (hτm : Measurable τ)
    (hStart : ∀ p, d (ι p) ≤ a p) (hτ : ∀ p, 0 < τ p) (hEnd : ∀ p, a p + τ p ≤ T (ι p)) :
    ∃ ρ : P → C(UnitSlab, UnitSlab),
      (∀ z : UnitSlab × ConnJet, Measurable[mP, borel ConnValue]
        (fun p => N (ι p) (ρ p z.1, z.2))) ∧
      ∀ p (r : UnitSlab), d (ι p) + (T (ι p) - d (ι p)) * (ρ p r : ℝ) = a p + τ p * r := by
  borelize Conn
  have : SecondCountableTopology ((Fin 2 → ℝ) →L[ℝ] Conn) := inferInstance
  have : SecondCountableTopology ConnJet := inferInstance
  let e (p : P) := T (ι p) - d (ι p)
  let s (p : P) (r : ℝ) := (a p + τ p * r - d (ι p)) / e p
  have he (p : P) : 0 < e p := by
    dsimp [e]
    linarith [hτ p, hStart p, hEnd p]
  let ρ (p : P) : C(UnitSlab, UnitSlab) :=
    ⟨fun r => projIcc 0 1 zero_le_one (s p r),
      continuous_projIcc.comp (((continuous_const.add (continuous_const.mul
        continuous_subtype_val)).sub continuous_const).div_const _)⟩
  have hm (r : UnitSlab) : Measurable (fun p => ρ p r) := by
    have hp : Measurable (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc.measurable
    exact hp.comp (((ha.add (hτm.mul_const _)).sub (hdm.comp hι)).div ((hTm.sub hdm).comp hι))
  have hNj : Measurable (fun z : X × (UnitSlab × ConnJet) => N z.1 z.2) :=
    (measurable_uncurry_of_continuous_of_measurable
      (u := fun z x => N x z) (fun x => (N x).continuous) hNm).comp measurable_swap
  refine ⟨ρ, fun z => hNj.comp (hι.prodMk ((hm z.1).prodMk measurable_const)), ?_⟩
  intro p r
  have hlo : 0 ≤ a p + τ p * (r : ℝ) - d (ι p) :=
    sub_nonneg.mpr ((hStart p).trans (le_add_of_nonneg_right (mul_nonneg (hτ p).le r.2.1)))
  have hhi : a p + τ p * (r : ℝ) - d (ι p) ≤ e p :=
    sub_le_sub_right
      ((add_le_add_right (mul_le_of_le_one_right (hτ p).le r.2.2) _).trans (hEnd p)) _
  have hs : s p r ∈ UnitSlab :=
    ⟨div_nonneg hlo (he p).le, (div_le_one (he p)).mpr hhi⟩
  change d (ι p) + e p * (projIcc 0 1 zero_le_one (s p r) : ℝ) = _
  rw [projIcc_of_mem zero_le_one hs]
  change d (ι p) + e p * ((a p + τ p * (r : ℝ) - d (ι p)) / e p) = _
  rw [mul_comm (e p), div_mul_cancel₀ _ (he p).ne']
  ring

/-- Internal (#100; H7 rough restart). A measurable stride, independent of the
restart endpoint, works on every measurable subwindow and for each jet in the initial ball. -/
theorem exists_measurable_backgroundRestartFamily_internal {X : Type*} [mX : MeasurableSpace X]
    (S : YMHSetting n 𝔤 V) (T d : X → ℝ)
    (hT : ∀ x, 0 < T x) (hd : ∀ x, d x ∈ Ioc 0 (T x)) (hTm : Measurable T) (hdm : Measurable d)
    (B : X → ℝ → Torus2 → Conn) (hB : ∀ x, IsYMFlowOn S (Icc 0 (T x)) (B x))
    (hBm : ∀ (r : UnitSlab) y, Measurable[mX, borel Conn] (fun x => B x (T x * r) y))
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ δ : X → ℝ, Measurable δ ∧ (∀ x, δ x ∈ Ioc 0 1) ∧
      ∀ {P : Type*} [mP : MeasurableSpace P] (ι : P → X) (_hι : Measurable ι)
        (a τ : P → ℝ) (_ha : Measurable a) (_hτm : Measurable τ)
        (_hStart : ∀ p, d (ι p) ≤ a p) (_hτ : ∀ p, 0 < τ p) (_hEnd : ∀ p, a p + τ p ≤ T (ι p))
        (_hδ : ∀ p, τ p ≤ δ (ι p)) (J : P → ConnJet)
        (_hJ : Measurable[mP, borel ConnJet] J) (_hJM : ∀ p, ‖J p‖ ≤ M),
        ∃ u : P → C(UnitSlab, ConnJet), Measurable[mP, borel C(UnitSlab, ConnJet)] u ∧
          ∀ p, ‖u p‖ ≤ M + 1 ∧
            IsBackgroundRestartPath_internal S (B (ι p)) (a p) (τ p) (J p) (u p) ∧
            ∀ v : C(UnitSlab, ConnJet), ‖v‖ ≤ M + 1 →
              IsBackgroundRestartPath_internal S (B (ι p)) (a p) (τ p) (J p) v → v = u p := by
  borelize Conn
  have : SecondCountableTopology ((Fin 2 → ℝ) →L[ℝ] Conn) := inferInstance
  have : SecondCountableTopology ConnJet := inferInstance
  have hR : 0 ≤ M + 1 := by positivity
  obtain ⟨N, L₀, _, hNm, hN₀, hLip, hForce⟩ :=
    exists_measurable_backgroundRestartForce_internal S T d (fun x => T x - d x)
      hT (fun x => (hd x).1) (fun x => sub_nonneg.mpr (hd x).2)
      (fun x => by linarith) hTm hdm (hTm.sub hdm) B hB hBm (fun _ => M + 1)
  obtain ⟨L, hLm, hL⟩ := exists_measurable_restartLipschitzBound_internal (M + 1) N hNm
    (fun x => ⟨L₀ x, hLip x⟩)
  let ℓ (x : X) : ℝ := L x
  have hℓm : Measurable ℓ := (measurable_of_countable (fun j : ℕ => (j : ℝ))).comp hLm
  have hℓ (x : X) : 0 ≤ ℓ x := Nat.cast_nonneg _
  obtain ⟨C, hC, hPicard⟩ := exists_measurable_roughRestartPicard_internal (E := Conn)
  obtain ⟨δ, hδm, hδ, hTest⟩ := exists_measurable_roughRestartStride_internal C M hC hM ℓ hℓm hℓ
  refine ⟨δ, hδm, hδ, ?_⟩
  intro P _ ι hι a τ ha hτm hStart hτ hEnd hLength J hJ hJM
  obtain ⟨ρ, hρm, hρ⟩ :=
    exists_backgroundRestart_restrictForce T d hTm hdm N hNm ι hι a τ ha hτm hStart hτ hEnd
  let N' (p : P) : C(UnitSlab × ConnJet, ConnValue) :=
    (N (ι p)).comp ⟨fun z => (ρ p z.1, z.2),
      ((ρ p).continuous.comp continuous_fst).prodMk continuous_snd⟩
  have hF (p : P) (r : UnitSlab) (v : ConnJet) (y : Torus2) :
      N' p (r, v) y = backgroundFlatForcing S (B (ι p) (a p + τ p * r)) v.1.1 y := by
    change N (ι p) (ρ p r, v) y = _
    rw [hForce, hρ]
  have hSmall (p : P) := hTest (ι p) (τ p) (hτ p).le (hLength p)
  obtain ⟨u, hum, hu⟩ := hPicard τ (fun _ => M + 1) (ℓ ∘ ι) hτm hτ
    (fun p => (hLength p).trans (hδ (ι p)).2) (fun _ => hR) (fun p => hℓ (ι p)) J hJ N'
    hρm (fun p r => hN₀ (ι p) (ρ p r))
    (fun p r v w => hL (ι p) (ρ p r) v w)
    (fun p => (add_le_add (hJM p) le_rfl).trans (hSmall p).1) (fun p => (hSmall p).2)
  refine ⟨u, hum, fun p => ⟨(hu p).1, ?_, ?_⟩⟩
  · exact ⟨(N' p).comp ((ContinuousMap.id _).prodMk (u p)),
      fun r y => hF p r (u p r) y, (hu p).2.1⟩
  · rintro v hv ⟨f, hf, he⟩
    have heq : f = (N' p).comp ((ContinuousMap.id _).prodMk v) :=
      ContinuousMap.ext fun r => ContinuousMap.ext fun y => (hf r y).trans (hF p r (v r) y).symm
    rw [heq] at he
    exact (hu p).2.2 v hv he

/-- Internal (#100; H7 rough restart). The positive window of a physical flat
history is a reference for the normalized unweighted restart, including its right endpoint. -/
theorem exists_backgroundRestartPath_of_flatHistory_internal (S : YMHSetting n 𝔤 V)
    {κ T a τ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    (ha : 0 < a) (hτ : 0 < τ) (hEnd : a + τ ≤ T)
    (B : ℝ → Torus2 → Conn) {u₀ : TestDual Conn} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (U : C(Icc (0 : ℝ) T, TorusJetFields Conn)) (f : C(Icc (0 : ℝ) T, ConnValue))
    (J : Icc (0 : ℝ) T → ConnJet)
    (hU : ∀ t : Icc (0 : ℝ) T, U t = roughJetWeight (κ / 2) t (J t))
    (hF : ∀ (t : Ioc (0 : ℝ) T) y,
      ((t : ℝ) ^ (-(κ + 1 / 2)) • f ⟨t, t.2.1.le, t.2.2⟩) y =
        backgroundFlatForcing S (B t) (J ⟨t, t.2.1.le, t.2.2⟩).1.1 y)
    (hMild : ∀ (t : Ioc (0 : ℝ) T) y, (J ⟨t, t.2.1.le, t.2.2⟩).1.1 y =
      heatFlow t u₀ y + (roughFlatJetDuhamel hT.le (κ + 1 / 2) f t).1.1 y) :
    ∃ v : C(UnitSlab, ConnJet),
      IsBackgroundRestartPath_internal S B a τ
        (J ⟨a, ha.le, (le_add_of_nonneg_right hτ.le).trans hEnd⟩) v ∧
      ∀ r : UnitSlab, v r = J ⟨a + τ * r, add_nonneg ha.le (mul_nonneg hτ.le r.2.1),
        (add_le_add_right (mul_le_of_le_one_right hτ.le r.2.2) a).trans hEnd⟩ := by
  have hb : κ + 1 / 2 < 1 := by linarith
  obtain ⟨v, g, hv, hg, hvEq⟩ :=
    exists_roughMildFirstJet_positive_restart_shift hκ hT.le hT₁ hb hu₀ f U J hU hMild ha hτ.le hEnd
  let σ : C(UnitSlab, Icc (0 : ℝ) τ) :=
    ⟨fun r => ⟨τ * (r : ℝ), mul_nonneg hτ.le r.2.1, mul_le_of_le_one_right hτ.le r.2.2⟩,
      (continuous_const.mul continuous_subtype_val).subtype_mk _⟩
  refine ⟨v.comp σ, ⟨g.comp σ, ?_, ?_⟩, fun r => hv (σ r)⟩
  · intro r y
    let q : Ioc (0 : ℝ) T := ⟨a + (σ r : ℝ), add_pos_of_pos_of_nonneg ha (σ r).2.1,
      (add_le_add_right (σ r).2.2 a).trans hEnd⟩
    change g (σ r) y = backgroundFlatForcing S (B q) (v (σ r)).1.1 y
    rw [hg, hv, roughHeatUnweight, IccExtend_of_mem hT.le f (Ioc_subset_Icc_self q.2)]
    exact hF q y
  · intro r
    have he := hvEq (σ r)
    simp only [roughFlatJetDuhamel, neg_zero, Real.rpow_zero, one_smul] at he
    change v (σ r) = flatHeatC1 (τ * r) _ + _
    rw [he]
    congr 1
    refine intervalIntegral.integral_congr_Ioo_of_le (μ := (volume : Measure ℝ))
      (σ r).2.1 fun s hs => ?_
    have hsτ : s ∈ Icc (0 : ℝ) τ := ⟨hs.1.le, hs.2.le.trans (σ r).2.2⟩
    have hsu : s / τ ∈ UnitSlab := ⟨div_nonneg hsτ.1 hτ.le, (div_le_one hτ).2 hsτ.2⟩
    have hσ : σ (projIcc 0 1 zero_le_one (s / τ)) = ⟨s, hsτ⟩ := by
      rw [projIcc_of_mem zero_le_one hsu]
      apply Subtype.ext
      change τ * (s / τ) = s
      rw [mul_comm, div_mul_cancel₀ _ hτ.ne']
    change flatHeatSmoothing Conn (τ * r - s) (IccExtend hτ.le g s) =
      flatHeatSmoothing Conn (τ * r - s) (g (σ (projIcc 0 1 zero_le_one (s / τ))))
    rw [hσ, IccExtend_of_mem hτ.le g hsτ]

/-- Internal (#100; H7 rough restart). The endpoint of the actual positive restart gives
a measurable state update. It clips its advance to the exact cap and fixes a capped state. -/
theorem exists_measurable_backgroundRestartStep_internal {X : Type*} [mX : MeasurableSpace X]
    (S : YMHSetting n 𝔤 V) (T d : X → ℝ)
    (hT : ∀ x, 0 < T x) (hd : ∀ x, d x ∈ Ioc 0 (T x)) (hTm : Measurable T) (hdm : Measurable d)
    (B : X → ℝ → Torus2 → Conn) (hB : ∀ x, IsYMFlowOn S (Icc 0 (T x)) (B x))
    (hBm : ∀ (r : UnitSlab) y, Measurable[mX, borel Conn] (fun x => B x (T x * r) y))
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ δ : X → ℝ, Measurable δ ∧ (∀ x, δ x ∈ Ioc 0 1) ∧
      ∃ step : X × ℝ × ConnJet → ℝ × ConnJet, Measurable step ∧
        (∀ x J, step (x, T x, J) = (T x, J)) ∧
        ∀ x a J, a ∈ Ico (d x) (T x) → ‖J‖ ≤ M →
          let τ := min (δ x) (T x - a)
          ∃ u : C(UnitSlab, ConnJet), ‖u‖ ≤ M + 1 ∧
            step (x, a, J) = (a + τ, u ⟨1, zero_le_one, le_rfl⟩) ∧
            IsBackgroundRestartPath_internal S (B x) a τ J u ∧
            ∀ v : C(UnitSlab, ConnJet), ‖v‖ ≤ M + 1 →
              IsBackgroundRestartPath_internal S (B x) a τ J v → v = u := by
  classical
  borelize Conn
  obtain ⟨δ, hδm, hδ, hRestart⟩ :=
    exists_measurable_backgroundRestartFamily_internal S T d hT hd hTm hdm B hB hBm M hM
  let D : Set (X × ℝ × ConnJet) := {p | p.2.1 ∈ Ico (d p.1) (T p.1) ∧ ‖p.2.2‖ ≤ M}
  have hD : MeasurableSet D :=
    ((measurableSet_le (hdm.comp measurable_fst) measurable_snd.fst).inter
      (measurableSet_lt measurable_snd.fst (hTm.comp measurable_fst))).inter
      (measurableSet_le measurable_snd.snd.norm measurable_const)
  let x (p : D) := p.1.1
  let a (p : D) := p.1.2.1
  let J (p : D) : ConnJet := p.1.2.2
  have hxm : Measurable x := measurable_fst.comp measurable_subtype_coe
  have ham : Measurable a := measurable_snd.fst.comp measurable_subtype_coe
  have hJm : Measurable J := measurable_snd.snd.comp measurable_subtype_coe
  let τ (p : D) := min (δ (x p)) (T (x p) - a p)
  have hτm : Measurable τ := (hδm.comp hxm).min ((hTm.comp hxm).sub ham)
  have hτ (p : D) : 0 < τ p := lt_min (hδ (x p)).1 (sub_pos.mpr p.2.1.2)
  have hEnd (p : D) : a p + τ p ≤ T (x p) := by
    have he : τ p ≤ T (x p) - a p := min_le_right _ _
    linarith
  obtain ⟨u, hum, hu⟩ :=
    hRestart x hxm a τ ham hτm (fun p => p.2.1.1) hτ hEnd (fun _ => min_le_left _ _) J
      (by rw [← BorelSpace.measurable_eq (α := ConnJet)]; exact hJm) (fun p => p.2.2)
  let next (p : D) := (a p + τ p, u p ⟨1, zero_le_one, le_rfl⟩)
  let step (p : X × ℝ × ConnJet) := if hp : p ∈ D then next ⟨p, hp⟩ else p.2
  have hNext : Measurable next :=
    (ham.add hτm).prodMk
      ((ContinuousMap.measurable_eval (Y := ConnJet)
        (⟨1, zero_le_one, le_rfl⟩ : UnitSlab)).comp hum)
  refine ⟨δ, hδm, hδ, step, hNext.dite (measurable_snd.comp measurable_subtype_coe) hD, ?_, ?_⟩
  · intro x J
    have hnot : (x, T x, J) ∉ D := fun hp => lt_irrefl _ hp.1.2
    exact dite_eq_right hnot
  · intro x a J ha hJ
    have hp : (x, a, J) ∈ D := ⟨ha, hJ⟩
    let p : D := ⟨(x, a, J), hp⟩
    exact ⟨u p, (hu p).1, dite_eq_left hp, (hu p).2⟩

/-- Internal (#100; H7 rough restart). The first jet of the reference flat history
at the exact cap is measurable from its measurable positive initial state.
The compact reference bound is used only to prove eventual agreement as the
integer radius increases. Each approximation chooses a stride from measured data. -/
theorem measurable_backgroundRestart_terminalJet_internal {X : Type*} [mX : MeasurableSpace X]
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (T d : X → ℝ) (hT : ∀ x, T x ∈ Ioc 0 1) (hd : ∀ x, d x ∈ Ioc 0 (T x))
    (hTm : Measurable T) (hdm : Measurable d)
    (B : X → ℝ → Torus2 → Conn) (hB : ∀ x, IsYMFlowOn S (Icc 0 (T x)) (B x))
    (hBm : ∀ (r : UnitSlab) y, Measurable[mX, borel Conn] (fun x => B x (T x * r) y))
    (u₀ : X → TestDual Conn) (hu₀ : ∀ x, u₀ x ∈ negHolderSpace (-κ))
    (U : (x : X) → C(Icc (0 : ℝ) (T x), TorusJetFields Conn))
    (f : (x : X) → C(Icc (0 : ℝ) (T x), ConnValue))
    (J : (x : X) → Icc (0 : ℝ) (T x) → ConnJet)
    (hU : ∀ x t, U x t = roughJetWeight (κ / 2) t (J x t))
    (hF : ∀ x (t : Ioc (0 : ℝ) (T x)) y,
      ((t : ℝ) ^ (-(κ + 1 / 2)) • f x ⟨t, t.2.1.le, t.2.2⟩) y =
        backgroundFlatForcing S (B x t) (J x ⟨t, t.2.1.le, t.2.2⟩).1.1 y)
    (hMild : ∀ x (t : Ioc (0 : ℝ) (T x)) y, (J x ⟨t, t.2.1.le, t.2.2⟩).1.1 y =
      heatFlow t (u₀ x) y + (roughFlatJetDuhamel (hT x).1.le (κ + 1 / 2) (f x) t).1.1 y)
    (hJm : Measurable[mX, borel ConnJet] (fun x => J x ⟨d x, (hd x).1.le, (hd x).2⟩)) :
    Measurable[mX, borel ConnJet] (fun x => J x ⟨T x, (hT x).1.le, le_rfl⟩) := by
  borelize Conn
  have : SecondCountableTopology ((Fin 2 → ℝ) →L[ℝ] Conn) := inferInstance
  have : SecondCountableTopology ConnJet := inferInstance
  let H (x : X) (t : ℝ) := J x (projIcc 0 (T x) (hT x).1.le t)
  have hH (x : X) {t : ℝ} (ht : t ∈ Icc 0 (T x)) : H x t = J x ⟨t, ht⟩ := by
    simp only [H, projIcc_of_mem (hT x).1.le ht]
  have hJ₀ : Measurable (fun x => H x (d x)) := by
    simp only [hH _ (Ioc_subset_Icc_self (hd _))]
    rwa [BorelSpace.measurable_eq (α := ConnJet)]
  have hRefBound (x : X) : ∃ M : ℝ, ∀ t ∈ Icc (d x) (T x), ‖H x t‖ ≤ M := by
    have hs : Icc (d x) (T x) ⊆ Ioc 0 (T x) := fun _ ht => ⟨(hd x).1.trans_le ht.1, ht.2⟩
    let j (t : Icc (d x) (T x)) : Ioc 0 (T x) := ⟨t, hs t.2⟩
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    have hCont := (continuous_roughMildFirstJet (U x) (J x) (hU x)).comp hj
    have hc : ContinuousOn (H x) (Icc (d x) (T x)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hCont.congr fun t => (hH x (Ioc_subset_Icc_self (hs t.2))).symm
    exact isCompact_Icc.exists_bound_of_continuousOn hc
  choose δ hδm hδ step hStep hCap hRestart using fun (k : ℕ) =>
    exists_measurable_backgroundRestartStep_internal S T d (fun x => (hT x).1)
      hd hTm hdm B hB hBm k (Nat.cast_nonneg _)
  choose V hVm hV using fun k =>
    exists_measurable_cappedRestart_terminal_internal T d hTm hdm (fun x => (hd x).2)
      (fun x => H x (d x)) hJ₀ (step k) (hStep k)
  have hEq (x : X) : ∀ᶠ k : ℕ in atTop, V k x = H x (T x) := by
    obtain ⟨M, hM⟩ := hRefBound x
    obtain ⟨k₀, hk₀⟩ := exists_nat_ge M
    filter_upwards [eventually_ge_atTop k₀] with k hk
    have hMk : M ≤ (k : ℝ) := hk₀.trans (Nat.cast_le.mpr hk)
    apply hV k x (H x) rfl (hCap k x _)
    refine ⟨δ k x, (hδ k x).1, ?_⟩
    intro a ha
    let τ := min (δ k x) (T x - a)
    have hτ : 0 < τ := lt_min (hδ k x).1 (sub_pos.mpr ha.2)
    have ha₀ : 0 < a := (hd x).1.trans_le ha.1
    have hEnd : a + τ ≤ T x := by
      have h := min_le_right (δ k x) (T x - a)
      change τ ≤ T x - a at h
      linarith
    have haI : a ∈ Icc 0 (T x) := ⟨ha₀.le, ha.2.le⟩
    have hJbound : ‖H x a‖ ≤ (k : ℝ) := (hM a ⟨ha.1, ha.2.le⟩).trans hMk
    obtain ⟨u, _, hStepEq, _, hUni⟩ := hRestart k x a (H x a) ha hJbound
    obtain ⟨v, hv, hvEval⟩ := exists_backgroundRestartPath_of_flatHistory_internal S hκ hκ'
      (hT x).1 (hT x).2 ha₀ hτ hEnd (B x) (hu₀ x) (U x) (f x) (J x) (hU x) (hF x) (hMild x)
    have hEval (r : UnitSlab) : v r = H x (a + τ * r) :=
      (hvEval r).trans (hH x _).symm
    have hvBound : ‖v‖ ≤ (k : ℝ) + 1 := (ContinuousMap.norm_le _ (by positivity)).2 fun r => by
      rw [hEval]
      have ht : a + τ * (r : ℝ) ∈ Icc (d x) (T x) :=
        ⟨ha.1.trans (le_add_of_nonneg_right (mul_nonneg hτ.le r.2.1)),
          (add_le_add_right (mul_le_of_le_one_right hτ.le r.2.2) a).trans hEnd⟩
      exact (hM _ ht).trans (hMk.trans (le_add_of_nonneg_right zero_le_one))
    have heq : v = u := hUni v hvBound (by simpa only [hH x haI] using hv)
    rw [hStepEq]
    refine ⟨?_, hEnd, ?_⟩
    · change min (T x) (a + δ k x) ≤ a + τ
      rcases le_total (δ k x) (T x - a) with h | h
      · exact (min_le_right _ _).trans_eq (by simp only [τ, min_eq_left h])
      · exact (min_le_left _ _).trans_eq (by simp only [τ, min_eq_right h, add_sub_cancel])
    · change u ⟨1, zero_le_one, le_rfl⟩ = H x (a + τ)
      rw [← heq]
      simpa only [mul_one] using hEval ⟨1, zero_le_one, le_rfl⟩
  have hm : Measurable (fun x => H x (T x)) :=
    measurable_of_tendsto_metrizable hVm (tendsto_pi_nhds.mpr fun x =>
      tendsto_const_nhds.congr' ((hEq x).mono fun _ h => h.symm))
  rw [← BorelSpace.measurable_eq (α := ConnJet)]
  have hTerm : (fun x => H x (T x)) = fun x => J x ⟨T x, (hT x).1.le, le_rfl⟩ :=
    funext fun x => hH x ⟨(hT x).1.le, le_rfl⟩
  rwa [← hTerm]

/-- Internal (#100; H7 rough restart). Restrict a flat certificate to a smaller cap
with unchanged physical time and forcing on its initial window. -/
private theorem backgroundFlatHistory_restrict (S : YMHSetting n 𝔤 V) {κ T d : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hdT : d ≤ T)
    {B u : ℝ → Torus2 → Conn} {u₀ : TestDual Conn}
    (h : HasBackgroundRoughFlatMildJet_internal S κ T hT B u₀ u) :
    HasBackgroundRoughFlatMildJet_internal S κ d hd B u₀ u := by
  obtain ⟨U, f, J, hZero, hWeight, hMild⟩ := h
  let c : C(Icc (0 : ℝ) d, Icc (0 : ℝ) T) :=
    ⟨fun t => ⟨t, t.2.1, t.2.2.trans hdT⟩, continuous_subtype_val.subtype_mk _⟩
  refine ⟨U.comp c, f.comp c, J ∘ c, hZero, fun t => hWeight (c t), ?_⟩
  intro t y
  let r : Ioc (0 : ℝ) T := ⟨t, t.2.1, t.2.2.trans hdT⟩
  refine ⟨(hMild r y).1, (hMild r y).2.1, ?_⟩
  have he := roughFlatJetDuhamel_comp_Icc_initialWindow (b := κ + 1 / 2) hT.le hd.le hdT f
    (⟨t, t.2.1.le, t.2.2⟩ : Icc (0 : ℝ) d)
  change (J (c ⟨t, t.2.1.le, t.2.2⟩)).1.1 y =
    heatFlow t u₀ y + (roughFlatJetDuhamel hd.le (κ + 1 / 2) (f.comp c) t).1.1 y
  rw [show roughFlatJetDuhamel hd.le (κ + 1 / 2) (f.comp c) t =
    roughFlatJetDuhamel hT.le (κ + 1 / 2) f t from he]
  exact (hMild r y).2.2

/-- Internal (#100; H7 rough restart). The first jet behind a measured weighted
path is measurable when it is evaluated at positive moving times. -/
private theorem measurable_of_roughJetWeight {X : Type*} [mX : MeasurableSpace X]
    (γ : ℝ) (hγ : 0 ≤ γ) (t : X → ℝ) (ht : ∀ x, 0 < t x) (htm : Measurable t)
    (J : X → ConnJet) (hJ : Measurable[mX, borel (TorusJetFields Conn)]
      (fun x => roughJetWeight γ (t x) (J x))) :
    Measurable[mX, borel ConnJet] J := by
  borelize Conn
  let F (x : X) := roughJetWeight γ (t x) (J x)
  have hf : Measurable F := by
    rw [BorelSpace.measurable_eq (α := TorusJetFields Conn)]
    exact hJ
  have hp (α : ℝ) (hα : 0 ≤ α) : Measurable fun x => ((t x) ^ α)⁻¹ :=
    ((Real.continuous_rpow_const hα).measurable.comp htm).inv
  have hm : Measurable (fun x => ((t x ^ γ)⁻¹ • (F x).1,
      (t x ^ (γ + 1 / 2))⁻¹ • (F x).2)) :=
    ((hp γ hγ).smul hf.fst).prodMk ((hp (γ + 1 / 2) (by positivity)).smul hf.snd)
  have heq : (fun x => ((t x ^ γ)⁻¹ • (F x).1,
      (t x ^ (γ + 1 / 2))⁻¹ • (F x).2)) = fun x => (J x).1 := by
    funext x
    dsimp only [F, roughJetWeight]
    rw [inv_smul_smul₀ (Real.rpow_pos_of_pos (ht x) _).ne',
      inv_smul_smul₀ (Real.rpow_pos_of_pos (ht x) _).ne']
  rw [← BorelSpace.measurable_eq (α := ConnJet)]
  rw [heq] at hm
  exact hm.subtype_mk

/-- Internal (#100; H7 rough restart). Keep the same certified perturbation throughout
the measurable initial slab and the exact-cap restart, on the whole positive cylinder. -/
theorem measurable_backgroundFlatHistory_pos_internal {X : Type*} [mX : MeasurableSpace X]
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (T : X → ℝ) (hT : ∀ x, T x ∈ Ioc 0 1) (hTm : Measurable T)
    (B : X → ℝ → Torus2 → Conn) (hB : ∀ x, IsYMFlowOn S (Icc 0 (T x)) (B x))
    (hBm : Measurable[mX.prod inferInstance, borel Conn]
      (fun q : X × ℝ × Torus2 => B q.1 q.2.1 q.2.2))
    (u₀ : X → TestDual Conn) (hu₀ : ∀ x, u₀ x ∈ negHolderSpace (-κ))
    (hu₀m : ∀ φ, Measurable[mX, borel Conn] (fun x => u₀ x φ))
    (u : X → ℝ → Torus2 → Conn)
    (hu : ∀ x, HasBackgroundRoughFlatMildJet_internal S κ (T x) (hT x).1 (B x) (u₀ x) (u x)) :
    Measurable[_, borel Conn] (fun p : {q : X × ℝ × Torus2 | q.2.1 ∈ Ioc 0 (T q.1)} =>
      u p.1.1 p.1.2.1 p.1.2.2) := by
  borelize Conn
  have hBm' (r : UnitSlab) (y : Torus2) : Measurable (fun x => B x (T x * r) y) :=
    hBm.comp (measurable_id.prodMk ((hTm.mul_const (r : ℝ)).prodMk measurable_const))
  obtain ⟨d, hdm, V, _, _, hVm, _, _, hShort⟩ :=
    exists_measurable_backgroundDeturck_roughMild_internal S hκ hκ'
      T (fun x => (hT x).1) (fun x => (hT x).2) hTm hB hBm' hu₀ hu₀m
  choose hd σ Vs fs Js hσ hVs _ hZero hWeight hMild _ _ _ using hShort
  let v (x : X) (t : ℝ) : Torus2 → Conn := (Js x (projIcc 0 (d x) (hd x).1.le t)).1.1
  have hEq (x : X) : EqOn (v x) (u x) (Ioc 0 (d x)) := by
    have hc : HasBackgroundRoughFlatMildJet_internal S κ (d x) (hd x).1 (B x) (u₀ x) (v x) := by
      refine ⟨Vs x, fs x, Js x, hZero x, hWeight x, fun t y => ?_⟩
      refine ⟨?_, hMild x t y⟩
      have ht := Ioc_subset_Icc_self t.2
      simp only [v, projIcc_of_mem (hd x).1.le ht]
    exact backgroundRoughFlatMild_eqOn_internal S hκ hκ' (hd x).1 ((hd x).2.trans (hT x).2)
      (S.isYMFlowOn_mono_chart (hB x) (Icc_subset_Icc_right (hd x).2)) (hu₀ x) hc
      (backgroundFlatHistory_restrict S (hT x).1 (hd x).1 (hd x).2 (hu x))
  choose H F J _ hHJ hJ using hu
  let P := {q : X × ℝ × Torus2 | q.2.1 ∈ Ioc 0 (T q.1)}
  let D : Set P := {p | p.1.2.1 ≤ d p.1.1}
  have hpm : Measurable (Subtype.val : P → X × ℝ × Torus2) := measurable_subtype_coe
  have hD : MeasurableSet D := measurableSet_le hpm.snd.fst (hdm.comp hpm.fst)
  let w (p : P) := u p.1.1 p.1.2.1 p.1.2.2
  change Measurable w
  apply measurable_of_restrict_of_restrict_compl hD
  · let x (p : D) := p.1.1.1
    let t (p : D) := p.1.1.2.1
    let y (p : D) := p.1.1.2.2
    have hm : Measurable (Subtype.val : D → P) := measurable_subtype_coe
    have hxm : Measurable x := hpm.fst.comp hm
    have htm : Measurable t := hpm.snd.fst.comp hm
    have hym : Measurable y := hpm.snd.snd.comp hm
    let r (p : D) : UnitSlab := ⟨t p / d (x p), div_nonneg p.1.2.1.le (hd (x p)).1.le,
      (div_le_one (hd (x p)).1).2 p.2⟩
    have hmR : Measurable r := (htm.div (hdm.comp hxm)).subtype_mk
    have hTpos (p : D) : t p ∈ Ioc 0 (d (x p)) := ⟨p.1.2.1, p.2⟩
    have hr (p : D) : σ (x p) (r p) = ⟨t p, p.1.2.1.le, p.2⟩ := by
      apply Subtype.ext
      rw [hσ]
      change d (x p) * (t p / d (x p)) = t p
      rw [mul_comm, div_mul_cancel₀ _ (hd (x p)).1.ne']
    have hVal (p : D) : w p.1 = ((t p) ^ (κ / 2))⁻¹ • (V (x p) (r p)).1 (y p) := by
      change u (x p) (t p) (y p) = _
      rw [← hEq (x p) (hTpos p), hVs, ContinuousMap.comp_apply, hr, hWeight, roughJetWeight]
      rw [ContinuousMap.smul_apply, inv_smul_smul₀ (Real.rpow_pos_of_pos p.1.2.1 _).ne']
      simp only [v, projIcc_of_mem (hd (x p)).1.le (Ioc_subset_Icc_self (hTpos p))]
    have hValM : Measurable (fun p : D => (V (x p) (r p)).1 (y p)) := by
      have hj : Measurable (fun p : D => V (x p) (r p)) :=
        continuous_eval.measurable.comp ((hVm.comp hxm).prodMk hmR)
      exact continuous_eval.measurable.comp (hj.fst.prodMk hym)
    have hp : Measurable (fun p : D => ((t p) ^ (κ / 2))⁻¹) :=
      ((Real.continuous_rpow_const (show 0 ≤ κ / 2 by positivity)).measurable.comp htm).inv
    change Measurable (fun p : D => w p.1)
    rw [funext hVal]
    exact hp.smul hValM
  · let Q := ↥(Dᶜ)
    let x (p : Q) := p.1.1.1
    let t (p : Q) := p.1.1.2.1
    let y (p : Q) := p.1.1.2.2
    have hm : Measurable (Subtype.val : Q → P) := measurable_subtype_coe
    have hxm : Measurable x := hpm.fst.comp hm
    have htm : Measurable t := hpm.snd.fst.comp hm
    have hym : Measurable y := hpm.snd.snd.comp hm
    have ht (p : Q) : t p ∈ Ioc 0 1 := ⟨p.1.2.1, p.1.2.2.trans (hT (x p)).2⟩
    have hi (p : Q) : Icc 0 (t p) ⊆ Icc 0 (T (x p)) := Icc_subset_Icc_right p.1.2.2
    have hdt (p : Q) : d (x p) ∈ Ioc 0 (t p) := ⟨(hd (x p)).1, (lt_of_not_ge p.2).le⟩
    let c (p : Q) : C(Icc (0 : ℝ) (t p), Icc (0 : ℝ) (T (x p))) :=
      ⟨fun r => ⟨r, hi p r.2⟩, continuous_subtype_val.subtype_mk _⟩
    let Jd (χ : X) := J χ ⟨d χ, (hd χ).1.le, (hd χ).2⟩
    have hJm : Measurable[_, borel ConnJet] (fun p : Q => Jd (x p)) := by
      have hSame (χ : X) : Jd χ = Js χ ⟨d χ, (hd χ).1.le, le_rfl⟩ := by
        apply torusC1_ext_value
        intro z
        have hw := hEq χ ⟨(hd χ).1, le_rfl⟩
        have ht₀ : d χ ∈ Icc 0 (d χ) := ⟨(hd χ).1.le, le_rfl⟩
        have h := congrFun hw z
        rw [show v χ (d χ) = (Js χ ⟨d χ, ht₀⟩).1.1 from by
          simp only [v, projIcc_of_mem (hd χ).1.le ht₀]] at h
        exact ((hJ χ ⟨d χ, hd χ⟩ z).1).symm.trans h.symm
      have hw (χ : X) : roughJetWeight (κ / 2) (d χ) (Jd χ) =
          V χ ⟨1, zero_le_one, le_rfl⟩ := by
        have hs : σ χ ⟨1, zero_le_one, le_rfl⟩ = ⟨d χ, (hd χ).1.le, le_rfl⟩ := by
          apply Subtype.ext
          simp only [hσ, mul_one]
        rw [hSame, hVs, ContinuousMap.comp_apply, hs, hWeight]
      have hM : Measurable[_, borel ConnJet] Jd := by
        apply measurable_of_roughJetWeight (κ / 2) (by positivity) d (fun χ => (hd χ).1) hdm
        simp only [hw]
        rw [← BorelSpace.measurable_eq (α := TorusJetFields Conn)]
        exact (ContinuousMap.measurable_eval (⟨1, zero_le_one, le_rfl⟩ : UnitSlab)).comp hVm
      exact hM.comp hxm
    have hR := measurable_backgroundRestart_terminalJet_internal S hκ hκ'
      t (d ∘ x) ht hdt htm (hdm.comp hxm) (B ∘ x)
      (fun p => S.isYMFlowOn_mono_chart (hB (x p)) (hi p))
      (fun r z => hBm.comp (hxm.prodMk ((htm.mul_const (r : ℝ)).prodMk measurable_const)))
      (u₀ ∘ x) (fun p => hu₀ (x p))
      (fun p => (H (x p)).comp (c p)) (fun p => (F (x p)).comp (c p))
      (fun p => J (x p) ∘ c p) (fun p r => hHJ (x p) (c p r))
      (fun p r z => (hJ (x p) ⟨r, r.2.1, r.2.2.trans p.1.2.2⟩ z).2.1) ?_ hJm
    · have hVal (p : Q) : w p.1 = (J (x p) ⟨t p, p.1.2.1.le, p.1.2.2⟩).1.1 (y p) :=
        (hJ (x p) ⟨t p, p.1.2⟩ (y p)).1
      have hV : Measurable (fun p : Q => (J (x p) ⟨t p, p.1.2.1.le, p.1.2.2⟩).1.1) :=
        measurable_fst.comp (measurable_subtype_coe.comp
          (by rw [BorelSpace.measurable_eq (α := ConnJet)]; exact hR))
      change Measurable (fun p : Q => w p.1)
      rw [funext hVal]
      exact continuous_eval.measurable.comp (hV.prodMk hym)
    · intro p r z
      have he := roughFlatJetDuhamel_comp_Icc_initialWindow (hT (x p)).1.le
        (ht p).1.le p.1.2.2 (b := κ + 1 / 2) (F (x p))
        (⟨r, r.2.1.le, r.2.2⟩ : Icc (0 : ℝ) (t p))
      change (J (x p) ⟨r, r.2.1.le, r.2.2.trans p.1.2.2⟩).1.1 z =
        heatFlow r (u₀ (x p)) z +
          (roughFlatJetDuhamel (ht p).1.le (κ + 1 / 2) ((F (x p)).comp (c p)) r).1.1 z
      rw [show roughFlatJetDuhamel (ht p).1.le (κ + 1 / 2) ((F (x p)).comp (c p)) r =
        roughFlatJetDuhamel (hT (x p)).1.le (κ + 1 / 2) (F (x p)) r from he]
      exact (hJ (x p) ⟨r, r.2.1, r.2.2.trans p.1.2.2⟩ z).2.2

end YangMillsGlobal

end ActualRestart

end
