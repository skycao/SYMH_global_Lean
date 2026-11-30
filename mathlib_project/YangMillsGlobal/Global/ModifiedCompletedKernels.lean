/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedContracts

import Mathlib.Analysis.InnerProductSpace.Calculus
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.Global.OrdinaryRestartResponse
import YangMillsGlobal.Global.MeasurableKernels
import YangMillsGlobal.Global.RoughRestartMoments
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagation
import YangMillsGlobal.Heat.CurvaturePotentialWordLeibniz
import YangMillsGlobal.Heat.CurvaturePropagationKernelPairing
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughStartScalarRestart
import YangMillsGlobal.Heat.ScalarClosedSourceKernel
import YangMillsGlobal.InvNorm.GaugeInvNormMeasurability
import YangMillsGlobal.Stochastic.CylindricalKernelDyadicSmoothing
import YangMillsGlobal.Stochastic.CylindricalLollipopCovariantNorm
import YangMillsGlobal.Stochastic.CylindricalLollipopPairingContinuity
import YangMillsGlobal.Stochastic.ClosedSourceCurvatureBounds
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.GlobalSmooth
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import YangMillsGlobal.YMFlow.RoughBackgroundRestartIdentification
import YangMillsGlobal.YMFlow.RoughBackgroundScalarHeatBounds
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Measurable outgoing norms for the completed modified step -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal (#98; TeX L14713–14722). Take the terminal tests of the ordinary
measurable regulated responses on a prescribed incoming window. The tests agree
with the two distributional limits wherever the cutoff identification holds. -/
theorem exists_measurable_completedEndpointTests_internal (S : YMHSetting n 𝔤 V)
    {X : Type*} [MeasurableSpace X] (cap : X → ℝ≥0) (B : X → ℝ → Torus2 → Conn)
    (A₀ : X → TestDual Conn) (q : X → Kernel Conn) (p : X → Kernel V) (ϰ : ℝ) (χ ρ : ℝ → ℝ)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass) (hcap : Measurable cap)
    (hqm : Measurable[_, borel _] (fun z : X × (ℝ × Torus2 × ℝ × Torus2) =>
      q z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2))
    (hpm : Measurable[_, borel _] (fun z : X × (ℝ × Torus2 × ℝ × Torus2) =>
      p z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2))
    (hPrep : ∀ b, 0 < cap b ∧ (cap b : ℝ) ≤ 1 / 128 ∧
      IsInitialClassFlow S (kappaOf ϰ) (cap b) (A₀ b) (B b) ∧
      IsCovHeatKernelCurv S S.bracket (cap b) (B b) (q b) ∧
      IsCovHeatKernel (higgsAct S) (cap b) (B b) (p b)) :
    ∃ (A : X × TestedWienerPath Noise → TestedWienerPath Conn)
      (H : X × TestedWienerPath Noise → TestedWienerPath V)
      (C : Set (X × TestedWienerPath Noise)),
      Measurable A ∧ Measurable H ∧ MeasurableSet C ∧ WienerFull C ∧
      ∀ (b : X) (w : ℝ → TestDual Noise),
        let x := (b, testedWienerPath (fun _ : Unit => w) ())
        x ∈ C → RegularNoisePath w →
        (∀ wA U ZH, (∀ s, noiseConn (w s) = noiseConn (wA s)) →
          IsLinearLimit ϰ (cap b) χ ρ (q b) (p b) wA U ZH →
          ∀ φ e, A x (0, φ, e) = inner ℝ (U (cap b) φ) e) ∧
        (∀ wH UA Z, (∀ s, noiseHiggs (w s) = noiseHiggs (wH s)) →
          IsLinearLimit ϰ (cap b) χ ρ (q b) (p b) wH UA Z →
          ∀ φ e, H x (0, φ, e) = inner ℝ (Z (cap b) φ) e) := by
  obtain ⟨F, G, C, hC, hFG, _, hFull, hRepresented⟩ :=
    measurable_closed_restartResponse_internal_thm S cap B A₀ q p ϰ χ ρ
      hκ hκ₁ hχ hρ hcap hqm hpm hPrep
  borelize Conn V
  let A (x : X × TestedWienerPath Noise) (i : ℝ≥0 × testFunctions × Conn) :=
    limUnder atTop (fun m => inner ℝ (F m (cap x.1) x i.2.1) i.2.2)
  let H (x : X × TestedWienerPath Noise) (i : ℝ≥0 × testFunctions × V) :=
    limUnder atTop (fun m => inner ℝ (G m (cap x.1) x i.2.1) i.2.2)
  have hc : Measurable (fun x : X × TestedWienerPath Noise => (cap x.1, x)) :=
    (hcap.comp measurable_fst).prodMk measurable_id
  have hA : Measurable A := Measurable.of_eval fun i => StronglyMeasurable.measurable
    (StronglyMeasurable.limUnder (fun m =>
      ((continuous_id.inner (𝕜 := ℝ) continuous_const).measurable.comp
        ((hFG m i.2.1).1.comp hc)).stronglyMeasurable))
  have hH : Measurable H := Measurable.of_eval fun i => StronglyMeasurable.measurable
    (StronglyMeasurable.limUnder (fun m =>
      ((continuous_id.inner (𝕜 := ℝ) continuous_const).measurable.comp
        ((hFG m i.2.1).2.comp hc)).stronglyMeasurable))
  refine ⟨A, H, C, hA, hH, hC, ?_, ?_⟩
  · intro Ω mΩ P hP 𝓕 W hW b
    exact hFull hW b
  intro b w x hx hw
  have hEndpoint : (cap b : ℝ) ∈ Ioc 0 (cap b : ℝ) :=
    ⟨NNReal.coe_pos.mpr (hPrep b).1, le_rfl⟩
  constructor
  · intro wA U ZH hπA hLinA φ e
    obtain ⟨F', _, hRepA, hU, _⟩ := hLinA.2.2.2.2
    have hF (m : ℕ) : F m (cap b) x = F' m (cap b) := by
      apply (hRepresented (fun _ : Unit => w) () b hx hw.1 hw.2 m
        (cap b) (hPrep b).1 le_rfl).1.testDual_eq
      have he :
          (fun y => (cutoffLinearSum (cap b) χ ρ (q b) (p b) w m (cap b) y).fst) =
          (fun y => (cutoffLinearSum (cap b) χ ρ (q b) (p b) wA m (cap b) y).fst) := by
        funext y
        change (WithLp.fstₗ 2 ℝ Conn V) _ = (WithLp.fstₗ 2 ℝ Conn V) _
        simp only [cutoffLinearSum, linSum, map_sum, map_add]
        apply Finset.sum_congr rfl
        intro j _
        change cutoffLinearConn (q b) χ ρ w m j (cap b) y + 0 =
          cutoffLinearConn (q b) χ ρ wA m j (cap b) y + 0
        rw [cutoffLinearConn, cutoffLinearConn, funext hπA]
      rw [he]
      exact (hRepA m).2.2.2.2 _ hEndpoint |>.1
    have ht := ((continuous_id.inner (𝕜 := ℝ) (continuous_const (y := e))).tendsto _).comp
      (tendsto_apply_of_negHolderUniformLimit hκ (hκ₁.le.trans (by norm_num))
        (Ioc_subset_Icc_self hEndpoint) hU φ)
    have hl : Tendsto (fun m => inner ℝ (F m (cap b) x φ) e) atTop
        (𝓝 (inner ℝ (U (cap b) φ) e)) :=
      ht.congr fun m => by simp only [Function.comp_apply, id_eq, hF]
    exact hl.limUnder_eq
  · intro wH UA Z hπH hLinH φ e
    obtain ⟨_, G', hRepH, _, hZ⟩ := hLinH.2.2.2.2
    have hG (m : ℕ) : G m (cap b) x = G' m (cap b) := by
      apply (hRepresented (fun _ : Unit => w) () b hx hw.1 hw.2 m
        (cap b) (hPrep b).1 le_rfl).2.testDual_eq
      have he :
          (fun y => (cutoffLinearSum (cap b) χ ρ (q b) (p b) w m (cap b) y).snd) =
          (fun y => (cutoffLinearSum (cap b) χ ρ (q b) (p b) wH m (cap b) y).snd) := by
        funext y
        change (WithLp.sndₗ 2 ℝ Conn V) _ = (WithLp.sndₗ 2 ℝ Conn V) _
        simp only [cutoffLinearSum, linSum, map_sum, map_add]
        apply Finset.sum_congr rfl
        intro j _
        change 0 + cutoffLinearHiggs (p b) χ ρ w m j (cap b) y =
          0 + cutoffLinearHiggs (p b) χ ρ wH m j (cap b) y
        rw [cutoffLinearHiggs, cutoffLinearHiggs, funext hπH]
      rw [he]
      exact (hRepH m).2.2.2.2 _ hEndpoint |>.2
    have ht := ((continuous_id.inner (𝕜 := ℝ) (continuous_const (y := e))).tendsto _).comp
      (tendsto_apply_of_negHolderUniformLimit hκ (hκ₁.le.trans (by norm_num))
        (Ioc_subset_Icc_self hEndpoint) hZ φ)
    have hl : Tendsto (fun m => inner ℝ (G m (cap b) x φ) e) atTop
        (𝓝 (inner ℝ (Z (cap b) φ) e)) :=
      ht.congr fun m => by simp only [Function.comp_apply, id_eq, hG]
    exact hl.limUnder_eq

private theorem measurable_continuousSup_extension {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] (F : Y → X → ℝ≥0∞)
    (hF : ∀ y, Measurable (F y)) :
    ∃ M : X → ℝ≥0∞, Measurable M ∧
      ∀ x, Continuous (fun y => F y x) → M x = ⨆ y, F y x := by
  obtain ⟨D, hD, hDense⟩ := TopologicalSpace.exists_countable_dense Y
  let : Countable D := hD.to_subtype
  refine ⟨fun x => ⨆ y : D, F y x, Measurable.iSup (fun y : D => hF y), fun x hx => ?_⟩
  refine le_antisymm (iSup_le fun y : D => le_iSup (fun y => F y x) y) (iSup_le fun y => ?_)
  have hClosed : IsClosed {y : Y | F y x ≤ ⨆ d : D, F d x} := isClosed_le hx continuous_const
  have hSub : D ⊆ {y : Y | F y x ≤ ⨆ d : D, F d x} :=
    fun y hy => le_iSup (fun d : D => F d x) ⟨y, hy⟩
  have hAll := closure_minimal hSub hClosed
  rw [hDense.closure_eq] at hAll
  exact hAll (mem_univ y)

private theorem measurable_covariantDerivative_extension {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : X → Conn) (f : X → Torus2 → E)
    (hA : Measurable[_, borel Conn] A) (hf : ∀ y, Measurable[_, borel E] (fun x => f x y))
    (j : Fin 2) (y : Torus2) :
    ∃ D : X → E, Measurable[_, borel E] D ∧
      ∀ x, Differentiable ℝ (f x ∘ torusProj) →
        D x = covD act (fun _ => A x) j (f x) y := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  borelize 𝔤 Conn E
  obtain ⟨z, rfl⟩ := torusProj_surjective y
  let e : Fin 2 → ℝ := Pi.single j 1
  let h (m : ℕ) : ℝ := ((m : ℝ) + 1)⁻¹
  let g (m : ℕ) (x : X) := (h m)⁻¹ • (f x (torusProj (z + h m • e)) - f x (torusProj z))
  have hg (m : ℕ) : Measurable (g m) := ((hf _).sub (hf _)).const_smul _
  let d (x : X) := limUnder atTop fun m => g m x
  have hdm : Measurable d := (StronglyMeasurable.limUnder
    (l := atTop) fun m => (hg m).stronglyMeasurable).measurable
  let b (x : X) := act (A x j) (f x (torusProj z))
  have hbm : Measurable b := by
    have hAj : Measurable (fun x => A x j) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.measurable.comp hA
    exact (act.toContinuousBilinearMap.continuous₂).measurable.comp (hAj.prodMk (hf _))
  refine ⟨d + b, hdm.add hbm, fun x hx => ?_⟩
  have hline : HasDerivAt (fun t : ℝ => z + t • e) e 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
  have hder : HasDerivAt (fun t : ℝ => f x (torusProj (z + t • e)))
      (fderiv ℝ (f x ∘ torusProj) z e) 0 := by
    have hsp : HasFDerivAt (f x ∘ torusProj) (fderiv ℝ (f x ∘ torusProj) z)
        (z + (0 : ℝ) • e) := by
      simpa only [zero_smul, add_zero] using (hx z).hasFDerivAt
    exact hsp.comp_hasDerivAt 0 hline
  have hLim : Tendsto h atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m => ?_⟩
    · simpa only [h, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · exact (show 0 < h m by dsimp only [h]; positivity).ne'
  have hTendsto : Tendsto (fun m => g m x) atTop (𝓝 (fderiv ℝ (f x ∘ torusProj) z e)) := by
    simpa only [g, Function.comp_def, slope_def_field, sub_zero, zero_smul, add_zero, zero_add]
      using hder.tendsto_slope_zero.comp hLim
  change d x + b x = _
  rw [show d x = _ from hTendsto.limUnder_eq, covD, torusPartial_torusProj (hx z)]

/-- Internal (#98; TeX L14713–14722). Measurable outgoing fields on a variable
positive horizon give a measurable version of the full covariant Hölder norm.
The identifications hold on each sample where the selected field has a smooth
positive-time representative. -/
theorem exists_measurable_completedCovHolderNormOf_internal
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (α : ℝ)
    (H : X → ℝ) (hH : Measurable H) (B : X → ℝ → Torus2 → Conn)
    (v : X → ℝ → Torus2 → E)
    (hB : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2))
    (hv : Measurable[_, borel E] (fun p : X × ℝ × Torus2 => v p.1 p.2.1 p.2.2)) :
    ∃ N : X → ℝ≥0∞, Measurable N ∧
      ∀ x, 0 < H x → ∀ f : ℝ → Torus2 → E, EqOn (v x) f (Ioc 0 (H x)) →
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
          (Ioc 0 (H x) ×ˢ univ) →
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B x z.1 (torusProj z.2))
          (Ioc 0 (H x) ×ˢ univ) →
        N x = covHolderNormOf (fun s i => covD act (B x s) i) α (H x) f := by
  classical
  borelize E Conn
  let R (k : ℕ) := cylindricalDyadicRadius 1 k
  let I (k : ℕ) := Icc (R k) (2 * R k)
  let V (t : ℝ) (y : Torus2) (x : X) := v x (H x * t) y
  let B₀ (t : ℝ) (y : Torus2) (x : X) := B x (H x * t) y
  have hVm (t : ℝ) (y : Torus2) : Measurable (V t y) :=
    hv.comp (measurable_id.prodMk ((hH.mul_const t).prodMk measurable_const))
  have hBm (t : ℝ) (y : Torus2) : Measurable (B₀ t y) :=
    hB.comp (measurable_id.prodMk ((hH.mul_const t).prodMk measurable_const))
  choose D hD hDeq using fun t j y => measurable_covariantDerivative_extension act (B₀ t y)
    (fun x z => V t z x) (hBm t y) (hVm t) j y
  let wt (a t : ℝ) (x : X) := ENNReal.ofReal (min ((H x * t) ^ a) 1)
  have hwt (a t : ℝ) : Measurable (wt a t) :=
    ((hH.mul_const t).pow_const a).min measurable_const |>.ennreal_ofReal
  let F (k : ℕ) (z : I k × Torus2) (x : X) := wt (-α / 2) z.1 x * ‖V z.1 z.2 x‖ₑ
  let G (k : ℕ) (z : I k × (Torus2 × Torus2)) (x : X) :=
    wt ((-α + 1) / 2) z.1 x * (‖D z.1 0 z.2.1 x‖ₑ + ‖D z.1 1 z.2.2 x‖ₑ)
  choose M hM hMeq using fun k => measurable_continuousSup_extension (F k)
    (fun z => (hwt _ _).mul (hVm _ _).enorm)
  choose L hL hLeq using fun k => measurable_continuousSup_extension (G k)
    (fun z => (hwt _ _).mul ((hD _ _ _).enorm.add (hD _ _ _).enorm))
  refine ⟨fun x => max (⨆ k, M k x) (⨆ k, L k x),
    (Measurable.iSup hM).max (Measurable.iSup hL), ?_⟩
  intro x hx f he hf hBs
  have hR (k : ℕ) : 0 < R k := cylindricalDyadicRadius_pos zero_lt_one k
  have hUpper (k : ℕ) : 2 * R k ≤ 1 := two_mul_cylindricalDyadicRadius_le zero_lt_one k
  have hMap (k : ℕ) (t : I k) : H x * t ∈ Icc (H x * R k) (H x * (2 * R k)) :=
    ⟨mul_le_mul_of_nonneg_left t.2.1 hx.le, mul_le_mul_of_nonneg_left t.2.2 hx.le⟩
  have hSub (k : ℕ) : Icc (H x * R k) (H x * (2 * R k)) ⊆ Ioc 0 (H x) := by
    intro t ht
    exact ⟨(mul_pos hx (hR k)).trans_le ht.1,
      ht.2.trans (mul_le_of_le_one_right hx.le (hUpper k))⟩
  have hLift (k : ℕ) : Continuous (fun z : I k × Torus2 => f (H x * z.1) z.2) := by
    let u (t : I k) : Icc (H x * R k) (H x * (2 * R k)) := ⟨H x * t, hMap k t⟩
    have hu : Continuous u := (continuous_const.mul continuous_subtype_val).subtype_mk _
    exact (continuous_torusLift_slab ((hf.mono (prod_mono_left (hSub k))).continuousOn)).comp
      (hu.prodMap continuous_id)
  let d (i : Fin 2) (t : ℝ) := covD act (B x t) i (f t)
  have hLiftD (k : ℕ) (i : Fin 2) :
      Continuous (fun z : I k × Torus2 => d i (H x * z.1) z.2) := by
    let u (t : I k) : Icc (H x * R k) (H x * (2 * R k)) := ⟨H x * t, hMap k t⟩
    have hu : Continuous u := (continuous_const.mul continuous_subtype_val).subtype_mk _
    have hlt : H x * R k < H x * (2 * R k) :=
      mul_lt_mul_of_pos_left (lt_two_mul_self (hR k)) hx
    have hq := Proofs.contDiffOn_covD_torusLift act hlt (m := 0)
      ((hBs.mono (prod_mono_left (hSub k))).of_le (show (0 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp))
      ((hf.mono (prod_mono_left (hSub k))).of_le (show (0 : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) by simp)) i
    exact (continuous_torusLift_slab (f := d i) hq.continuousOn).comp (hu.prodMap continuous_id)
  have hVal (k : ℕ) (t : I k) (y : Torus2) : V t y x = f (H x * t) y :=
    congrFun (he (hSub k (hMap k t))) y
  have hGrad (k : ℕ) (t : I k) (j : Fin 2) (y : Torus2) : D t j y x = d j (H x * t) y := by
    have he' : (fun z => V t z x) = f (H x * t) := funext (hVal k t)
    have hd : Differentiable ℝ (f (H x * t) ∘ torusProj) :=
      (contDiff_torusLift_slice hf (hSub k (hMap k t))).differentiable (by simp)
    rw [hDeq t j y x (he'.symm ▸ hd), he']
    rfl
  have hW (a : ℝ) (k : ℕ) : Continuous (fun t : I k => min ((H x * t.1) ^ a) 1) :=
    ((continuous_const.mul continuous_subtype_val).rpow_const
      (fun t => Or.inl (mul_pos hx ((hR k).trans_le t.2.1)).ne')).min continuous_const
  have hW₀ (a : ℝ) (k : ℕ) (t : I k) : 0 ≤ min ((H x * t.1) ^ a) 1 :=
    le_min (Real.rpow_nonneg (mul_pos hx ((hR k).trans_le t.2.1)).le _) zero_le_one
  have hFM (k : ℕ) : M k x = ⨆ z : I k × Torus2,
      wt (-α / 2) z.1 x * ‖f (H x * z.1) z.2‖ₑ := by
    have he' : (fun z => F k z x) = fun z : I k × Torus2 =>
        wt (-α / 2) z.1 x * ‖f (H x * z.1) z.2‖ₑ := by
      funext z
      dsimp only [F]
      rw [hVal k z.1 z.2]
    have hc : Continuous (fun z : I k × Torus2 =>
        wt (-α / 2) z.1 x * ‖f (H x * z.1) z.2‖ₑ) := by
      simp only [wt, ← ofReal_norm, ← ENNReal.ofReal_mul (hW₀ _ k _)]
      exact ENNReal.continuous_ofReal.comp (((hW _ k).comp continuous_fst).mul (hLift k).norm)
    exact (hMeq k x (he'.symm ▸ hc)).trans (congrArg iSup he')
  have hGL (k : ℕ) : L k x = ⨆ z : I k × (Torus2 × Torus2),
      wt ((-α + 1) / 2) z.1 x * (‖d 0 (H x * z.1) z.2.1‖ₑ + ‖d 1 (H x * z.1) z.2.2‖ₑ) := by
    have he' : (fun z => G k z x) = fun z : I k × (Torus2 × Torus2) =>
        wt ((-α + 1) / 2) z.1 x * (‖d 0 (H x * z.1) z.2.1‖ₑ + ‖d 1 (H x * z.1) z.2.2‖ₑ) := by
      funext z
      dsimp only [G]
      rw [hGrad k z.1 0 z.2.1, hGrad k z.1 1 z.2.2]
    have hm₀ : Continuous (fun z : I k × (Torus2 × Torus2) => d 0 (H x * z.1) z.2.1) :=
      (hLiftD k 0).comp (continuous_fst.prodMk continuous_snd.fst)
    have hm₁ : Continuous (fun z : I k × (Torus2 × Torus2) => d 1 (H x * z.1) z.2.2) :=
      (hLiftD k 1).comp (continuous_fst.prodMk continuous_snd.snd)
    have hc : Continuous (fun z : I k × (Torus2 × Torus2) =>
        wt ((-α + 1) / 2) z.1 x * (‖d 0 (H x * z.1) z.2.1‖ₑ + ‖d 1 (H x * z.1) z.2.2‖ₑ)) := by
      simp only [wt, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
        ← ENNReal.ofReal_mul (hW₀ _ k _)]
      exact ENNReal.continuous_ofReal.comp
        (((hW _ k).comp continuous_fst).mul (hm₀.norm.add hm₁.norm))
    exact (hLeq k x (he'.symm ▸ hc)).trans (congrArg iSup he')
  have hCover (s : ℝ) (hs : s ∈ Ioc 0 (H x)) : ∃ k, s / H x ∈ I k := by
    have h : (s / H x, 0) ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 0 :=
      ⟨⟨div_pos hs.1 hx, (div_le_one hx).mpr hs.2⟩, ⟨le_rfl, le_rfl⟩⟩
    rw [Ioc_prod_Icc_eq_iUnion_cylindricalDyadicBand zero_lt_one 0] at h
    obtain ⟨k, hk⟩ := mem_iUnion.mp h
    exact ⟨k, hk.1⟩
  have hSup {Y : Type} (F : ℝ → Y → ℝ≥0∞) :
      (⨆ k, ⨆ z : I k × Y, F (H x * z.1) z.2) = ⨆ s ∈ Ioc 0 (H x), ⨆ y, F s y := by
    refine le_antisymm (iSup_le fun k => iSup_le fun z =>
      le_iSup₂_of_le _ (hSub k (hMap k z.1)) (le_iSup _ z.2)) ?_
    refine iSup₂_le fun s hs => iSup_le fun y => ?_
    obtain ⟨k, hk⟩ := hCover s hs
    let z : I k × Y := (⟨s / H x, hk⟩, y)
    have hz : H x * z.1 = s := by dsimp only [z]; field_simp [hx.ne']
    rw [← hz]
    exact le_iSup_of_le k (le_iSup (fun z : I k × Y => F (H x * z.1) z.2) z)
  unfold covHolderNormOf
  simp_rw [hFM, hGL]
  change max
    (⨆ k, ⨆ z : I k × Torus2, ENNReal.ofReal (min ((H x * z.1) ^ (-α / 2)) 1) *
      ‖f (H x * z.1) z.2‖ₑ)
    (⨆ k, ⨆ z : I k × (Torus2 × Torus2),
      ENNReal.ofReal (min ((H x * z.1) ^ ((-α + 1) / 2)) 1) *
        (‖d 0 (H x * z.1) z.2.1‖ₑ + ‖d 1 (H x * z.1) z.2.2‖ₑ)) = _
  apply congrArg₂ max
  · refine (hSup (fun s (y : Torus2) => ENNReal.ofReal (min (s ^ (-α / 2)) 1) * ‖f s y‖ₑ)).trans ?_
    exact iSup_congr fun s => iSup_congr fun _ => (ENNReal.mul_iSup _ _).symm
  · refine (hSup (fun s (y : Torus2 × Torus2) =>
      ENNReal.ofReal (min (s ^ ((-α + 1) / 2)) 1) *
        (‖d 0 s y.1‖ₑ + ‖d 1 s y.2‖ₑ))).trans ?_
    refine iSup_congr fun s => iSup_congr fun _ => ?_
    rw [← ENNReal.mul_iSup, Fin.sum_univ_two, iSup_prod, ENNReal.iSup_add]
    simp only [ENNReal.add_iSup, d]

/-- Internal (#98; TeX L14713–14722). A measurable positive-source kernel and
measurable fixed distribution tests give joint measurability of the closed-source
pairing on the outgoing lag interval. -/
theorem exists_measurable_completedPairKernel_internal {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (H : X → ℝ) (hH : Measurable H) (K : X → Kernel E) (obs : X → TestedWienerPath E)
    (hK : Measurable[_, borel (E →L[ℝ] E)]
      (fun z : X × ℝ × Torus2 × ℝ × Torus2 => K z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2))
    (hObs : Measurable obs)
    (hSrc : ∀ x t, t ∈ Ioc 0 (H x) → ∀ y, ∃ J : Torus2 → E →L[ℝ] E,
      ContDiff ℝ (⊤ : ℕ∞) (J ∘ torusProj) ∧
      ∀ z, Tendsto (fun r => K x r z t y) (𝓝[>] 0) (𝓝 (J z))) :
    ∃ Y : X → ℝ → Torus2 → E,
      Measurable[_, borel E] (fun p : X × ℝ × Torus2 => Y p.1 p.2.1 p.2.2) ∧
      ∀ x t, t ∈ Ioc 0 (H x) → ∀ U : TestDual E, IsDistribution U →
        (∀ φ e, obs x (0, φ, e) = inner ℝ (U φ) e) → ∀ y (J : Torus2 → E →L[ℝ] E),
        (∀ z, Tendsto (fun r => K x r z t y) (𝓝[>] 0) (𝓝 (J z))) →
        Y x t y = pairKernel U J := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  borelize E (E →L[ℝ] E)
  let P := X × ℝ × Torus2
  let valid : Set P := {p | p.2.1 ∈ Ioc 0 (H p.1)}
  have hValid : MeasurableSet valid := (measurableSet_lt measurable_const measurable_snd.fst).inter
    (measurableSet_le measurable_snd.fst (hH.comp measurable_fst))
  let r (m : ℕ) (t : ℝ) := t / ((m : ℝ) + 1)
  have hr (t : ℝ) (ht : 0 < t) : Tendsto (fun m => r m t) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m => ?_⟩
    · simpa only [r, div_eq_mul_inv, one_div, one_mul, mul_zero] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t)
    · exact show 0 < r m t by dsimp only [r]; positivity
  let J₀ (p : P) (z : Torus2) := if p ∈ valid then
    limUnder atTop (fun m => K p.1 (r m p.2.1) z p.2.1 p.2.2) else 0
  have hJ₀ : Measurable (fun q : P × Torus2 => J₀ q.1 q.2) := by
    refine Measurable.ite (hValid.preimage measurable_fst) ?_ measurable_const
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.limUnder (l := atTop)
    intro m
    exact (hK.comp (measurable_fst.fst.prodMk ((measurable_fst.snd.fst.div_const _).prodMk
      (measurable_snd.prodMk (measurable_fst.snd.fst.prodMk
        measurable_fst.snd.snd))))).stronglyMeasurable
  have hId (p : P) (hv : p ∈ valid) (J : Torus2 → E →L[ℝ] E)
      (hJ : ∀ z, Tendsto (fun a => K p.1 a z p.2.1 p.2.2) (𝓝[>] 0) (𝓝 (J z))) :
      J₀ p = J := funext fun z => by
    dsimp only [J₀]
    rw [ite_eq_left hv]
    exact ((hJ z).comp (hr _ (show 0 < p.2.1 from hv.1))).limUnder_eq
  have hJs (p : P) : ContDiff ℝ (⊤ : ℕ∞) (J₀ p ∘ torusProj) := by
    by_cases hp : p ∈ valid
    · obtain ⟨J, hJ, hlim⟩ := hSrc p.1 p.2.1 hp p.2.2
      rwa [hId p hp J hlim]
    · have he : J₀ p = 0 := funext fun _ => ite_eq_right hp
      rw [he]
      exact contDiff_const
  have hEntry (a b : Fin (Module.finrank ℝ E)) : Measurable
      (fun q : P × Torus2 => (pairKernelEntry J₀ a b q.1 : Torus2 → ℝ) q.2) := by
    let e := stdOrthonormalBasis ℝ E
    have hEntryEq (p : P) : (pairKernelEntry J₀ a b p : Torus2 → ℝ) =
        fun y => inner ℝ (e b) (J₀ p y (e a)) := by
      have hS : (fun y => inner ℝ (e b) (J₀ p y (e a))) ∈ testFunctions :=
        contDiff_const.inner ℝ ((hJs p).clm_apply contDiff_const)
      simp only [pairKernelEntry, dite_eq_left hS, e]
    simp_rw [hEntryEq]
    exact (continuous_const.inner (continuous_id.clm_apply continuous_const)).measurable.comp hJ₀
  have hF := (measurable_fourierPairKernel (K := J₀)
    (fun a b k => measurable_testCosCoeff_of_measurable (hEntry a b) k)
    (fun a b k => measurable_testSinCoeff_of_measurable (hEntry a b) k) 0).comp
    (measurable_id.prodMk (hObs.comp measurable_fst))
  refine ⟨fun x t y => fourierPairKernel J₀ 0 ((x, t, y), obs x), hF, ?_⟩
  intro x t ht U hDist hTests y J hJ
  have he : J₀ (x, t, y) = J := hId _ ht _ hJ
  change fourierPairKernel J₀ 0 ((x, t, y), obs x) = pairKernel U J
  rw [fourierPairKernel_eq hDist hTests, he]

private theorem completed_source_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r t : ℝ} (hr : 0 < r) {K : Kernel E} {x : Torus2} {J : ℝ → Torus2 → E →L[ℝ] E}
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => J z.1 (torusProj z.2))
      (Icc 0 r ×ˢ univ)) (heq : ∀ b ∈ Ioc 0 r, ∀ y, J b y = K b y t x) (y : Torus2) :
    Tendsto (fun b => K b y t x) (𝓝[>] 0) (𝓝 (J 0 y)) := by
  have hc : ContinuousOn (fun b => J b y) (Icc 0 r) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    exact hJ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun b hb => ⟨hb, mem_univ _⟩)
  have hn : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 r] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hr]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  refine ((hc 0 ⟨le_rfl, hr.le⟩).mono_left hn).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hr] with b hb
  exact heq b hb y

/-- Internal (#98; L14713–14722). Identify the scalar propagation by the
closed-source kernel pairing with the negative initial trace. -/
theorem completed_scalar_pair_internal (S : YMHSetting n 𝔤 V)
    {κ T τ r : ℝ} (hκ : 0 < κ) (hκ' : κ < 1) (hr : 0 < r) (hrτ : r < τ) (hτ : τ ≤ T)
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : Kernel V} (hp : IsCovHeatKernel (higgsAct S) T B p)
    {u : TestDual V} {v : ℝ → Torus2 → V}
    (hv : IsCovHeatPropagation (higgsAct S) κ T B u v) (x : Torus2)
    {J : ℝ → Torus2 → V →L[ℝ] V}
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => J z.1 (torusProj z.2))
      (Icc 0 r ×ˢ univ)) (hEq : ∀ a ∈ Ioc 0 r, ∀ y, J a y = p a y τ x) :
    v τ x = pairKernel u (J 0) := by
  obtain ⟨W, hW, hW₀, hRep⟩ := hv.2.1
  let e (a : ℝ) := (r / 2) * (1 - a)
  have hec : Continuous e := continuous_const.mul (continuous_const.sub continuous_id)
  have he : MapsTo e (Icc 0 1) (Icc 0 T) := by
    intro a ha
    refine ⟨mul_nonneg (half_pos hr).le (sub_nonneg.mpr ha.2), ?_⟩
    exact (mul_le_of_le_one_right (half_pos hr).le (by linarith [ha.1])).trans
      ((half_lt_self hr).le.trans (hrτ.le.trans hτ))
  have hW' : IsContNegHolderOn (-κ) (Icc 0 1) (W ∘ e) :=
    ⟨fun a ha => hW.1 _ (he ha), fun a ha =>
      (hW.2 _ (he ha)).comp (hec.continuousWithinAt.tendsto_nhdsWithin he)⟩
  let J' : Kernel V := fun _ y b _ => J ((r / 2) * (2 - b)) y
  have hJ' : Proofs.IsPositiveGapSmooth J' (1 + 1) := by
    let L (z : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)) := ((r / 2) * (2 - z.2.2.1), z.2.1)
    have hL : ContDiff ℝ (⊤ : ℕ∞) L := by fun_prop
    refine hJ.comp hL.contDiffOn ?_
    intro z hz
    change (r / 2 * (2 - z.2.2.1), z.2.1) ∈ Icc 0 r ×ˢ univ
    refine ⟨⟨mul_nonneg (half_pos hr).le (by linarith [hz.2.2]), ?_⟩, mem_univ _⟩
    have hb : 0 ≤ z.2.2.1 := (hz.1.trans hz.2.1).le
    nlinarith [mul_nonneg hr.le hb]
  let F (a : ℝ) := pairKernel (W (e a)) (J (e a))
  have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  have hBox := continuous_pairKernel_lollipopOutgoing_of_smooth (T := 1) (H := 1)
    hκ hκ' hhalf (by norm_num) hhalf (by norm_num) hJ' hW'
  have hc : ContinuousOn F (Icc (1 / 2) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f (a : Icc (1 / 2 : ℝ) 1) :
        (Icc (1 / 2 : ℝ) 1 × Icc (1 / 2 : ℝ) (2 * (1 / 2))) × Torus2 :=
      ((a, ⟨1, by norm_num, by norm_num⟩), x)
    have hf : Continuous f := (continuous_id.prodMk continuous_const).prodMk continuous_const
    refine (hBox.comp hf).congr ?_
    intro a
    change pairKernel (W (e a)) (J ((r / 2) * (2 - ((a : ℝ) + 1)))) = F a
    rw [show (2 : ℝ) - ((a : ℝ) + 1) = 1 - a by ring]
  have hI : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc (1 / 2) 1] 1 := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  have hlim : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (pairKernel u (J 0))) := by
    have h := (hc 1 (by norm_num : (1 : ℝ) ∈ Icc (1 / 2) 1)).mono_left hI
    simpa only [F, e, sub_self, mul_zero, hW₀] using h
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with a ha
  have hae : e a ∈ Ioc 0 r :=
    ⟨mul_pos (half_pos hr) (sub_pos.mpr ha.2),
      ((mul_le_of_le_one_right (half_pos hr).le (by linarith [ha.1]))).trans (half_lt_self hr).le⟩
  have hat : e a ∈ Ioc 0 T := Ioc_subset_Ioc_right (hrτ.le.trans hτ) hae
  have hvc : Continuous (v (e a)) :=
    continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hv.1.1 hat).continuous
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) (J (e a) ∘ torusProj) :=
    contDiff_torusLift_slice hJ (Ioc_subset_Icc_self hae)
  change v τ x = pairKernel (W (e a)) (J (e a))
  rw [pairKernel_eq_integral_of_isRepresentedBy (hRep _ hat) hvc hSmooth]
  simpa only [hEq (e a) hae] using
    (integral_isCovHeatKernel_apply_isCovHeatPropagation_eq S hB hv hp hae.1
      (hae.2.trans_lt hrτ) hτ x).symm

private theorem completed_propagation_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L L' : ℝ → (Torus2 → E) → Torus2 → E} {κ T : ℝ} {u : TestDual E}
    {v : ℝ → Torus2 → E} (he : EqOn L L' (Ioc 0 T)) (hv : IsPropagationFrom L κ T u v) :
    IsPropagationFrom L' κ T u v :=
  ⟨⟨hv.1.1, fun t ht y => he (interior_subset ht) ▸ hv.1.2 t ht y⟩, hv.2⟩

private theorem completed_normOf_congr {E : Type*} [NormedAddCommGroup E]
    {D D' : ℝ → Fin 2 → (Torus2 → E) → Torus2 → E} {α H : ℝ}
    {v w : ℝ → Torus2 → E} (hv : EqOn v w (Ioc 0 H))
    (hD : ∀ t ∈ Ioc 0 H, ∀ i, D t i (v t) = D' t i (w t)) :
    covHolderNormOf D α H v = covHolderNormOf D' α H w := by
  unfold covHolderNormOf
  apply congrArg₂ max
  · exact iSup_congr fun t => iSup_congr fun ht => by rw [hv ht]
  · exact iSup_congr fun t => iSup_congr fun ht => by simp_rw [hD t ht]

/-- Internal (#98; L14713–14722). Scalar propagation from a negative Hölder
trace along the smooth outgoing flow exists and is unique on the horizon. -/
theorem completed_smooth_scalar_propagation_internal (S : YMHSetting n 𝔤 V)
    {κ H : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2) (hH : H ∈ Ioc 0 1)
    {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Icc 0 H) B) {Z : TestDual V}
    (hZ : Z ∈ negHolderSpace (-κ)) :
    (∃ v, IsCovHeatPropagation (higgsAct S) κ H B Z v) ∧
    ∀ v w, IsCovHeatPropagation (higgsAct S) κ H B Z v →
      IsCovHeatPropagation (higgsAct S) κ H B Z w → EqOn v w (Ioc 0 H) := by
  let A : C(Torus2, Conn) := ⟨B 0, continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hB.1 ⟨le_rfl, hH.1.le⟩).continuous⟩
  have hI := Proofs.restart_isInitialClassFlow_of_smooth_slab S hκ hH hB
    (isRepresentedBy_torusContinuousTestDual A)
  obtain ⟨_, _, W, hW, _, hRep⟩ := hI.1
  exact existsUnique_isCovHeatPropagation S hκ hκ₁ hH.1 (hB.mono Ioc_subset_Icc_self)
    ⟨W, hW, hRep⟩ hI.2.1 hI.2.2 hZ

/-- Internal (#98; TeX L14713–14722). The outgoing smooth flow and fixed-test
observations of the connection and Higgs traces determine joint measurable
versions of their full global covariant Hölder norms. -/
theorem exists_measurable_completedOutgoingNorms_of_tests_internal (S : YMHSetting n 𝔤 V)
    {X : Type*} [MeasurableSpace X] {κ ε δ r γ₀ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2)
    (A : X → Torus2 → Conn) (B : X → ℝ → Torus2 → Conn)
    (hB : ∀ x, IsSmoothYMFlowFrom S (A x) (B x))
    (hBm : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2))
    (u : X → TestedWienerPath Conn) (z : X → TestedWienerPath V)
    (hu : Measurable u) (hz : Measurable z) :
    let H (x : X) := (min (timeScale1 S ε δ r γ₀ (A x) 0) (timeScale2 S ε (A x))).toReal
    Measurable H → (∀ x, H x ∈ Ioc 0 1) →
    ∃ NA NH : X → ℝ≥0∞, Measurable NA ∧ Measurable NH ∧
      (∀ x (U : TestDual Conn), U ∈ negHolderSpace (-κ) →
        (∀ φ e, u x (0, φ, e) = inner ℝ (U φ) e) →
        NA x = globalCovHolderNormCurv S S.bracket κ (-κ) ε δ r γ₀ (A x) U) ∧
      (∀ x (Z : TestDual V), Z ∈ negHolderSpace (-κ) →
        (∀ φ e, z x (0, φ, e) = inner ℝ (Z φ) e) →
        NH x = globalCovHolderNorm S (higgsAct S) κ (-κ) ε δ r γ₀ (A x) Z) := by
  intro H hH hRange
  have hClosed (x : X) : IsYMFlowOn S (Icc 0 (H x)) (B x) :=
    (hB x).1.mono Icc_subset_Ici_self
  have hPos (x : X) : IsYMFlowOn S (Ioc 0 (H x)) (B x) :=
    (hClosed x).mono Ioc_subset_Icc_self
  obtain ⟨Q, _, P, hK, hQm, hPm⟩ := measurable_preparationKernels_internal S H B hH
    (fun x => ⟨(hRange x).1, hPos x⟩) hBm
  have hSrcQ (x : X) (t : ℝ) (ht : t ∈ Ioc 0 (H x)) (y : Torus2) :
      ∃ J : ℝ → Torus2 → Conn →L[ℝ] Conn,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => J p.1 (torusProj p.2))
          (Icc 0 (t / 2) ×ˢ univ) ∧
        ∀ b ∈ Ioc 0 (t / 2), ∀ z, J b z = Q x b z t y := by
    obtain ⟨J, hJ, he, _, _⟩ := exists_curvatureKernel_closed_source_slice_bracket S
      (half_pos ht.1) (half_lt_self ht.1) ht.2 (hClosed x) (hK x).1 y
    exact ⟨J, hJ, he⟩
  have hSrcP (x : X) (t : ℝ) (ht : t ∈ Ioc 0 (H x)) (y : Torus2) :
      ∃ J : ℝ → Torus2 → V →L[ℝ] V,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => J p.1 (torusProj p.2))
          (Icc 0 (t / 2) ×ˢ univ) ∧
        ∀ b ∈ Ioc 0 (t / 2), ∀ z, J b z = P x b z t y := by
    obtain ⟨J, hJ, he, _⟩ := exists_covHeatKernel_closed_source_joint (higgsAct S)
      S.inner_rhoStar_left (half_pos ht.1) (half_lt_self ht.1) ht.2
      ((hClosed x).1.mono (prod_mono_left (Icc_subset_Icc_right ht.2))) (hK x).2.2
    obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    refine ⟨fun b z => J b z (torusProj ξ), ?_, fun b hb z => he b hb z _⟩
    exact hJ.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      (fun _ hz => ⟨hz.1, mem_univ _⟩)
  obtain ⟨F, hFm, hF⟩ := exists_measurable_completedPairKernel_internal H hH Q u
    (hQm Q (Or.inl rfl)) hu (by
      intro x t ht y
      obtain ⟨J, hJ, he⟩ := hSrcQ x t ht y
      exact ⟨J 0, contDiff_torusLift_slice hJ ⟨le_rfl, (half_pos ht.1).le⟩,
        completed_source_tendsto (half_pos ht.1) hJ he⟩)
  obtain ⟨G, hGm, hG⟩ := exists_measurable_completedPairKernel_internal H hH P z hPm hz (by
      intro x t ht y
      obtain ⟨J, hJ, he⟩ := hSrcP x t ht y
      exact ⟨J 0, contDiff_torusLift_slice hJ ⟨le_rfl, (half_pos ht.1).le⟩,
        completed_source_tendsto (half_pos ht.1) hJ he⟩)
  obtain ⟨NA, hNA, hNAeq⟩ := exists_measurable_completedCovHolderNormOf_internal
    (oneFormAct S.bracket) (-κ) H hH B F hBm hFm
  obtain ⟨NH, hNH, hNHeq⟩ := exists_measurable_completedCovHolderNormOf_internal
    (higgsAct S) (-κ) H hH B G hBm hGm
  refine ⟨NA, NH, hNA, hNH, ?_, ?_⟩
  · intro x U hu hTests
    obtain ⟨⟨f, hf⟩, hUnique⟩ := existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc S
      hκ hκ₁ (hRange x).1 (hRange x).2 (hClosed x) hu
    have hF' : EqOn (F x) f (Ioc 0 (H x)) := by
      intro t ht
      funext y
      obtain ⟨J, hJ, he⟩ := hSrcQ x t ht y
      have hlim := completed_source_tendsto (half_pos ht.1) hJ he
      exact (hF x t ht U hu.1 hTests y (J 0) hlim).trans
        (IsCovHeatPropagationCurv.apply_eq_pairKernel_sourceSlice (hClosed x) (hK x).1
          hκ (by linarith) hf ht.1 ht.2 hlim).symm
    have hd (t : ℝ) (ht : t ∈ Ioc 0 (H x)) (j : Fin 2) :
        covD (oneFormAct S.bracket) (B x t) j (f t) = covDOneForm S.bracket (B x t) j (f t) := by
      funext y
      exact PiLp.ext fun k => Proofs.covariantDerivativeWord_oneFormAct_apply S.bracket
        (contDiff_torusLift_slice (hPos x).1 ht) (contDiff_torusLift_slice hf.1.1 ht) [j] y k
    have hNorm := (hNAeq x (hRange x).1 f hF' hf.1.1 (hPos x).1).trans
      (completed_normOf_congr (v := f) (w := f) (fun _ _ => rfl) hd)
    rw [hNorm]
    change covHolderNormOf _ (-κ) (H x) f = ⨅ B' : ℝ → Torus2 → Conn,
      ⨅ _ : IsSmoothYMFlowFrom S (A x) B', covHolderNormCurv S S.bracket κ (-κ) (H x) B' U
    refine le_antisymm ?_ (iInf_le_of_le (B x) (iInf_le_of_le (hB x)
      (iInf_le_of_le f (iInf_le_of_le hf le_rfl))))
    refine le_iInf fun B' => le_iInf fun hB' => le_iInf fun w => le_iInf fun hw => ?_
    have he (t : ℝ) (ht : t ∈ Ioc 0 (H x)) : B' t = B x t :=
      isSmoothYMFlowFrom_unique_on_Ici S B' (B x) hB' (hB x) t ht.1.le
    have hw' : IsCovHeatPropagationCurv S S.bracket κ (H x) (B x) U w :=
      completed_propagation_congr (fun t ht => by simp only [he t ht]) hw
    have hEq : EqOn f w (Ioc 0 (H x)) := fun t ht => hUnique f w hf hw' t ht
    exact (completed_normOf_congr hEq (fun t ht j => by rw [hEq ht, he t ht])).le
  · intro x Z hz hTests
    obtain ⟨⟨f, hf⟩, hUnique⟩ := completed_smooth_scalar_propagation_internal S hκ hκ₁ (hRange x)
      (hClosed x) hz
    have hG' : EqOn (G x) f (Ioc 0 (H x)) := by
      intro t ht
      funext y
      obtain ⟨J, hJ, he⟩ := hSrcP x t ht y
      have hlim := completed_source_tendsto (half_pos ht.1) hJ he
      exact (hG x t ht Z hz.1 hTests y (J 0) hlim).trans
        (completed_scalar_pair_internal S hκ (by linarith) (half_pos ht.1) (half_lt_self ht.1)
          ht.2 (hPos x) (hK x).2.2 hf y hJ he).symm
    rw [hNHeq x (hRange x).1 f hG' hf.1.1 (hPos x).1]
    change covHolderNormOf _ (-κ) (H x) f = ⨅ B' : ℝ → Torus2 → Conn,
      ⨅ _ : IsSmoothYMFlowFrom S (A x) B', covHolderNorm (higgsAct S) κ (-κ) (H x) B' Z
    refine le_antisymm ?_ (iInf_le_of_le (B x) (iInf_le_of_le (hB x)
      (iInf_le_of_le f (iInf_le_of_le hf le_rfl))))
    refine le_iInf fun B' => le_iInf fun hB' => le_iInf fun w => le_iInf fun hw => ?_
    have he (t : ℝ) (ht : t ∈ Ioc 0 (H x)) : B' t = B x t :=
      isSmoothYMFlowFrom_unique_on_Ici S B' (B x) hB' (hB x) t ht.1.le
    have hw' : IsCovHeatPropagation (higgsAct S) κ (H x) (B x) Z w :=
      completed_propagation_congr (fun t ht => by simp only [he t ht]) hw
    have hEq := hUnique f w hf hw'
    exact (completed_normOf_congr hEq (fun t ht j => by rw [hEq ht, he t ht])).le

/-- Internal (#98; TeX L10852–10892, L14713–14722). The H6 dyadic aggregation and
outgoing derivative bound apply on the smooth completed horizon. A bound on the
weighted value bands with a positive horizon power gives a cap-independent bound
for the full outgoing norms. -/
theorem eventually_completedOutgoingMoments_of_weighted_bands_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ : ℝ}, 0 < κ → κ < 1 / 2 → ∃ K > (0 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {H : ℝ} {B : ℝ → Torus2 → Conn} {q : Kernel Conn} {k : Kernel V},
      H ∈ Ioc 0 1 → IsYMFlowOn S (Icc 0 H) B →
      IsCovHeatKernelCurv S S.bracket H B q → IsCovHeatKernel (higgsAct S) H B k →
      gronwallPertLoss S C₀ H B 2 ≤ ENNReal.ofReal (H ^ (-(κ / 16))) →
      ∀ (U : Ω → TestDual Conn) (Z : Ω → TestDual V)
        (f : Ω → ℝ → Torus2 → Conn) (g : Ω → ℝ → Torus2 → V)
        (N₁ N₂ : Ω → ℝ≥0∞),
      AEMeasurable N₁ μ → AEMeasurable N₂ μ →
      (∀ᵐ x ∂μ, IsCovHeatPropagationCurv S S.bracket κ H B (U x) (f x) ∧
        IsCovHeatPropagation (higgsAct S) κ H B (Z x) (g x) ∧
        N₁ x ≤ covHolderNormCurv S S.bracket κ (-κ) H B (U x) ∧
        N₂ x ≤ covHolderNorm (higgsAct S) κ (-κ) H B (Z x)) →
      ∀ A > (0 : ℝ),
      let R := cylindricalDyadicRadius H
      let F (t : ℝ) (y : Torus2) (x : Ω) := max (ENNReal.ofReal (t ^ (κ / 2) * ‖f x t y‖))
        (ENNReal.ofReal (t ^ (κ / 2) * ‖g x t y‖))
      let band (j : ℕ) (x : Ω) := ⨆ y : Icc (R j) (2 * R j) × Torus2, F y.1 y.2 x
      (∀ j, AEMeasurable (band j) μ) →
      (∀ j p, 2 ≤ p → eLpNorm (band j) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (A * Real.sqrt p * H ^ (κ / 4)) * ENNReal.ofReal (R j) ^ (κ / 100)) →
      ∀ p, 2 ≤ p → eLpNorm (fun x => max (N₁ x) (N₂ x)) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (K * A * Real.sqrt p) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_exists_covHolderNormCurv_le_of_lollipop_value_bound S] with C₀ hC₀ hD
  obtain ⟨D, hD, hConn⟩ := hD
  intro κ hκ hκ₁
  obtain ⟨E, hE, hHiggs⟩ := Proofs.exists_covHolderNormOf_le_of_scalarHeat_weighted_value S
    (show κ ≤ 1 by linarith)
  let C := 1 + 2 * (D * (2 : ℝ) ^ (κ / 2)) + E
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let α := κ / 100
  have hα : 0 < α := by dsimp only [α]; positivity
  let G := (2 : ℝ≥0∞) ^ (-α) * (1 - (2 : ℝ≥0∞) ^ (-α))⁻¹
  refine ⟨C * (G.toReal + 1), by dsimp only [C]; positivity, ?_⟩
  intro Ω mΩ μ _ H B q k hH hB hq hk hLoss U Z f g N₁ N₂ hN₁ hN₂ hFields A hA R F band hm hb p hp
  have hH₀ := hH.1
  let M := gronwallPertLoss S C₀ H B 2
  have hM : M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLoss
  have hM₁ : 1 ≤ M := (one_le_gronwallFactor hC₀ _ _ _).trans
    (gronwallFactor_le_gronwallPertLoss S C₀ H B 2)
  have hMroot : 1 ≤ Real.sqrt M.toReal := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hM hM₁)
  have hMpow : Real.sqrt M.toReal ≤ H ^ (-(κ / 32)) := by
    have hLe := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLoss
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hH.1.le _)] at hLe
    refine (Real.sqrt_le_sqrt hLe).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hH.1.le]
    congr 1
    ring
  let N := curvNorm S B (fun t => curvature S (B t)) 0 H 0
  have hNpow : (1 + N) ^ 2 ≤ M := by
    refine (pow_le_pow_left' (add_le_add le_rfl
      (curvNorm_mono_k S B _ 0 H (Nat.zero_le 2))) 2).trans ?_
    exact le_mul_of_one_le_left zero_le (one_le_gronwallFactor hC₀ _ _ _)
  have hNfin : N ≠ ⊤ := by
    intro he
    apply hM
    apply top_le_iff.1
    simpa [he] using hNpow
  have hNroot : 1 + N.toReal ≤ Real.sqrt M.toReal := by
    apply Real.le_sqrt_of_sq_le
    simpa only [ENNReal.toReal_pow, ENNReal.toReal_add ENNReal.one_ne_top hNfin,
      ENNReal.toReal_one] using ENNReal.toReal_mono hM hNpow
  have hBox (i j : ℕ) : (fun x : Ω =>
      ⨆ z : (Icc (R i) H × Icc (R j) (2 * R j)) × Torus2, F z.1.2 z.2 x) = band j := by
    have hi : H ∈ Icc (R i) H := ⟨by
      have hr := two_mul_cylindricalDyadicRadius_le hH.1 i
      have hp := cylindricalDyadicRadius_pos hH.1 i
      change R i ≤ H
      linarith only [hr, hp], le_rfl⟩
    funext x
    apply le_antisymm
    · exact iSup_le fun z => le_iSup (fun w : Icc (R j) (2 * R j) × Torus2 => F w.1 w.2 x)
        (z.1.2, z.2)
    · exact iSup_le fun z => le_iSup
        (fun w : (Icc (R i) H × Icc (R j) (2 * R j)) × Torus2 => F w.1.2 w.2 x)
        ((⟨H, hi⟩, z.1), z.2)
  obtain ⟨Y, hYm, hYdom, hYmom⟩ := rough_restart_eLpNorm_of_weighted_boxes_internal (P := μ)
    (β := κ / 4) (F := fun _ => F) hH.1 hα hA
    (fun i j => by simpa only [← hBox i j] using hm j)
    (fun i j p hp => by simpa only [← hBox i j] using hb j p hp)
  have hYfinite : ∀ᵐ x ∂μ, Y x < ⊤ := by
    have hY₂ : eLpNorm Y (2 : ℝ≥0∞) μ < ⊤ := by
      simpa using (hYmom 2 le_rfl).trans_lt ENNReal.ofReal_lt_top
    have hInt : (∫⁻ x, Y x ^ (2 : ℝ) ∂μ) ≠ ⊤ :=
      by simpa only [enorm_eq_self, ENNReal.toReal_ofNat] using
        (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by simp) hY₂).ne
    filter_upwards [ae_lt_top (hYm.pow_const 2) hInt] with x hx
    exact lt_top_iff_ne_top.mpr fun he => by simp [he] at hx
  have hDom : (fun x => max (N₁ x) (N₂ x)) ≤ᵐ[μ]
      fun x => ENNReal.ofReal (C * Real.sqrt M.toReal) * Y x := by
    filter_upwards [hFields, hYfinite, hYdom] with x hx hy hval
    obtain ⟨hf, hg, hN₁x, hN₂x⟩ := hx
    let a := (Y x).toReal
    have hLift : ENNReal.ofReal a = Y x := ENNReal.ofReal_toReal hy.ne
    have hfVal (t : ℝ) (ht : t ∈ Ioc 0 H) (y : Torus2) : t ^ (κ / 2) * ‖f x t y‖ ≤ a :=
      (ENNReal.ofReal_le_iff_le_toReal hy.ne).mp
        ((le_max_left _ _).trans (hval H ⟨hH.1, le_rfl⟩ t ht y))
    have hgVal (t : ℝ) (ht : t ∈ Ioc 0 H) (y : Torus2) : t ^ (κ / 2) * ‖g x t y‖ ≤ a :=
      (ENNReal.ofReal_le_iff_le_toReal hy.ne).mp
        ((le_max_right _ _).trans (hval H ⟨hH.1, le_rfl⟩ t ht y))
    have hCpos : 0 ≤ 2 * (D * (2 : ℝ) ^ (κ / 2)) := by positivity
    have hC₁ : 1 ≤ C := by dsimp only [C]; linarith
    have hCD : 2 * (D * (2 : ℝ) ^ (κ / 2)) ≤ C := by dsimp only [C]; linarith
    have hCE : E ≤ C := by dsimp only [C]; linarith
    rw [← hLift, ← ENNReal.ofReal_mul (by positivity : 0 ≤ C * Real.sqrt M.toReal)]
    apply max_le
    · have hf' : IsCovHeatPropagationCurv S S.bracket κ H (fun t => B (0 + t)) (U x) (f x) :=
        by simpa only [zero_add] using hf
      have hQ := hConn (hB.mono Ioc_subset_Icc_self) hq hM (b := 0) (A := a)
        le_rfl (by simp only [zero_add, le_rfl]) hH.2 ENNReal.toReal_nonneg hf' hfVal
      simp only [zero_add] at hQ
      refine hN₁x.trans (hQ.trans (max_le ?_ ?_))
      · exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left ENNReal.toReal_nonneg
          (one_le_mul_of_one_le_of_one_le hC₁ hMroot))
      · apply ENNReal.ofReal_le_ofReal
        calc
          _ = (2 * (D * (2 : ℝ) ^ (κ / 2))) * Real.sqrt M.toReal * a := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCD (Real.sqrt_nonneg _)) ENNReal.toReal_nonneg
    · have hHg := hHiggs (hB.mono Ioc_subset_Icc_self) hk hH.2 hNfin
        (show 0 ≤ a from ENNReal.toReal_nonneg) hg.1 hgVal
      have hHnorm : covHolderNorm (higgsAct S) κ (-κ) H B (Z x) ≤ _ :=
        iInf_le_of_le (g x) (iInf_le_of_le hg hHg)
      refine hN₂x.trans (hHnorm.trans ?_)
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul hCE hNroot (by positivity) (zero_le_one.trans hC₁)) ENNReal.toReal_nonneg)
  calc
    _ ≤ eLpNorm (fun x => ENNReal.ofReal (C * Real.sqrt M.toReal) * Y x) (ENNReal.ofReal p) μ :=
      eLpNorm_mono_enorm_ae (hN₁.max hN₂).aestronglyMeasurable (hDom.mono fun _ h => by
        simpa only [enorm_eq_self] using h)
    _ ≤ ENNReal.ofReal (C * Real.sqrt M.toReal) *
        ENNReal.ofReal ((A * (G.toReal + 1)) * Real.sqrt p * H ^ (κ / 4 + α)) := by
      rw [eLpNorm_const_mul_ennreal hYm.aestronglyMeasurable]
      exact mul_le_mul_right (hYmom p hp) _
    _ ≤ ENNReal.ofReal (C * H ^ (-(κ / 32))) *
        ENNReal.ofReal ((A * (G.toReal + 1)) * Real.sqrt p * H ^ (κ / 4 + α)) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hMpow hC)) le_rfl
    _ = ENNReal.ofReal (C * (G.toReal + 1) * A * Real.sqrt p * H ^ (κ / 4 + α - κ / 32)) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hC (Real.rpow_nonneg hH₀.le _))]
      congr 1
      have he : H ^ (κ / 4 + α - κ / 32) = H ^ (-(κ / 32)) * H ^ (κ / 4 + α) := by
        rw [← Real.rpow_add hH₀]
        congr 1
        ring
      rw [he]
      ring
    _ ≤ ENNReal.ofReal (C * (G.toReal + 1) * A * Real.sqrt p) := ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hH.1.le hH.2 (by linarith)))

end YangMillsGlobal.Modified
