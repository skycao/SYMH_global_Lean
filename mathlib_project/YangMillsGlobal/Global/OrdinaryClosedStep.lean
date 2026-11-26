module

public import YangMillsGlobal.Frozen.Initial.InitialClass
public import YangMillsGlobal.Frozen.Main.IsSYMHLimitOn
public import YangMillsGlobal.Global.OrdinaryPreparation
public import YangMillsGlobal.Stochastic.CutoffEnhancementDefs

import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import YangMillsGlobal.Deterministic.SystemEstimates
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Deterministic.WeightedBackground
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagation
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Gauge.TraceTransfer
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Heat.CovHeatPropagationLinear
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.LinearEvolution
import YangMillsGlobal.LocalTheory.LocalAssemblyNegHolder
import YangMillsGlobal.LocalTheory.LocalAssemblyRemainders
import YangMillsGlobal.LocalTheory.LocalCutoffAnsatzSupport
import YangMillsGlobal.LocalTheory.LocalCutoffRecovery
import YangMillsGlobal.LocalTheory.LocalFixedPoint
import YangMillsGlobal.LocalTheory.LocalLimitTransfer
import YangMillsGlobal.LocalTheory.LocalMainAllPairs
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-! # Closing an ordinary step on a certified path -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

open Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- Internal (#100; H8). The solution, linear limit and restart state of a closed step. -/
structure StepPath (S : YMHSetting n 𝔤 V) where
  A : ℝ → TestDual Conn
  H : ℝ → TestDual V
  U : ℝ → TestDual Conn
  Z : ℝ → TestDual V
  state : ℝ → Split 𝔤 V

/-- Internal (#100; H8). The closed-cylinder limit and its positive-time restart split. -/
@[expose] def IsClosedStep (S : YMHSetting n 𝔤 V) (ϰ T : ℝ) (χ ρ : ℝ → ℝ) (d : Prepared S)
    (w : ℝ → TestDual Noise) (u : StepPath S) : Prop :=
  InitialClass S (kappaOf ϰ) T d.A₀ d.H₀ ∧
  u.A 0 = d.A₀ ∧ u.H 0 = d.H₀ ∧
  IsContNegHolderOn (-kappaOf ϰ) (Icc 0 T) u.A ∧
  IsContNegHolderOn (-kappaOf ϰ) (Icc 0 T) u.H ∧
  IsSYMHLimitOn S (kappaOf ϰ) ρ T d.A₀ d.H₀ w u.A u.H ∧
  IsLinearLimit ϰ T χ ρ d.q d.p w u.U u.Z ∧
  ∀ t ∈ Ioc 0 T,
    (u.state t).Aplus = d.B t + d.C t ∧ (u.state t).Hplus = d.H t ∧
    IsRepresentedBy (u.A t - (u.state t).Aminus) (u.state t).Aplus ∧
    IsRepresentedBy (u.H t - (u.state t).Hminus) (u.state t).Hplus

/-- Internal (#100; H8). Cutoff linear facts evaluated on a single noise path. -/
@[expose] def PathwiseLinearFacts (S : YMHSetting n 𝔤 V) (ϰ T : ℝ) (χ ρ : ℝ → ℝ)
    (d : Prepared S) (w : ℝ → TestDual Noise) : Prop :=
  let I : Proofs.CutoffEnhancement.Inputs S χ Unit :=
    { P := Measure.dirac ()
      filtration := ⊥
      W := fun _ => w
      T := T
      A₀ := d.A₀
      B := d.B
      q := d.q
      p' := d.p'
      p := d.p
      ρ := ρ }
  I.LinearFacts ϰ ()

/-- Internal (#100; H8). Close an ordinary step at any positive certified horizon. -/
@[expose] def exists_closedOrdinaryStep_of_certificate_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∀ χ ∈ dyadicCutoffClass, ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128),
    ∀ {cap τ : ℝ≥0} {ρ : ℝ → ℝ} {z : Split 𝔤 V} {d : Prepared S}
      {Bext : ℝ → Torus2 → Conn} {w : ℝ → TestDual Noise},
      0 < τ → τ ≤ cap → (cap : ℝ) ≤ T₀ → ρ ∈ mollifierClass → IsPrepared S ϰ cap z d →
      InitialClass S (kappaOf ϰ) τ d.A₀ d.H₀ →
      lossFactor S C₀ ϰ τ d.B ≤ ENNReal.ofReal ((τ : ℝ) ^ (-deltaLossOf ϰ)) →
      let h := fun y => S.ρ (d.g 0 y) (z.Hplus y)
      IsHiggsDataSplit (rOf ϰ) d.H₀ h d.Hrough →
      max (eLpNorm h (ENNReal.ofReal (rOf ϰ)) volume)
        (covHolderNorm (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) τ d.B d.Hrough) ≤
          ENNReal.ofReal ((τ : ℝ) ^ (-γ₀⁻¹)) →
      PathwiseLinearFacts S ϰ τ χ ρ d w →
      certifiedAt S ϰ cap τ χ ρ d Bext w →
      ∃ u : StepPath S, IsClosedStep S ϰ τ χ ρ d w u

/-- Internal (#100; H8). Transfer a represented trace across a uniformly vanishing difference. -/
private theorem closedStep_trace_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {κ T : ℝ} {f g : ℝ → Torus2 → E}
    {v : ℝ → TestDual E} {v₀ : TestDual E} (hκ : 0 < κ) (hT : 0 < T)
    (hf : ContinuousOn (Function.uncurry f) (Ioc 0 T ×ˢ univ))
    (hg : ContinuousOn (Function.uncurry g) (Ioc 0 T ×ˢ univ))
    (hv : IsContNegHolderOn (-κ) (Icc 0 T) v) (hv₀ : v 0 = v₀)
    (hrep : ∀ t ∈ Ioc 0 T, IsRepresentedBy (v t) (g t))
    (hzero : HasUniformZeroInitialTrace T (f - g)) :
    ∃ u : ℝ → TestDual E, IsContNegHolderOn (-κ) (Icc 0 T) u ∧
      u 0 = v₀ ∧ ∀ t ∈ Ioc 0 T, IsRepresentedBy (u t) (f t) := by
  classical
  let lift (a : ℝ → Torus2 → E)
      (ha : ContinuousOn (Function.uncurry a) (Ioc 0 T ×ˢ univ)) :
      C(Ioc (0 : ℝ) T × Torus2, E) :=
    ⟨fun p => a p.1 p.2,
      ha.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        (fun p => ⟨p.1.2, mem_univ _⟩)⟩
  let F (t : ℝ) : C(Torus2, E) := if ht : t ∈ Ioc 0 T then (lift f hf).curry ⟨t, ht⟩ else 0
  let G (t : ℝ) : C(Torus2, E) := if ht : t ∈ Ioc 0 T then (lift g hg).curry ⟨t, ht⟩ else 0
  have hF t (ht : t ∈ Ioc 0 T) : ⇑(F t) = f t := by
    simp only [F, dite_eq_left ht]
    rfl
  have hG t (ht : t ∈ Ioc 0 T) : ⇑(G t) = g t := by
    simp only [G, dite_eq_left ht]
    rfl
  have hFc : ContinuousOn F (Ioc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (lift f hf).curry.continuous.congr fun t => ?_
    simp only [domRestrict_apply, F, dite_eq_left t.2]
  have hEnorm : Tendsto (fun t => ‖F t - G t‖ₑ) (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    apply hzero.congr'
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [ContinuousMap.enorm_eq_iSup_enorm]
    congr 1
    funext x
    rw [ContinuousMap.sub_apply, show F t x = f t x from congrFun (hF t ht) x,
      show G t x = g t x from congrFun (hG t ht) x, Pi.sub_apply]
    rfl
  have hNorm : Tendsto (fun t => ‖F t - G t‖) (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, toReal_enorm, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hEnorm
  obtain ⟨u, hu, hu₀, huRep⟩ := RoughDeTurckResearch.exists_isContNegHolderOn_of_tendsto_norm_sub
    (neg_lt_zero.mpr hκ) hT.le hv (fun t ht => (hG t ht).symm ▸ hrep t ht) hFc hNorm
  exact ⟨u, hu, hu₀.trans hv₀, fun t ht => hF t ht ▸ huRep t ht⟩

/-- Internal (#100; H8). The closed cutoff slab inherits its first spatial jet from the lift. -/
private theorem closedStep_linearJet_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T a : ℝ} {L : ℝ → Torus2 → E} (hT : 0 < T) (ha : 0 < a)
    (hL : CutoffEnhancement.LiftSmooth T L) :
    ContinuousOn (fun p : ℝ × Torus2 => (L p.1 p.2, fun j => torusPartial j (L p.1) p.2))
      (Icc a T ×ˢ univ) := by
  let b := min a T / 2
  have hb : 0 < b := half_pos (lt_min ha hT)
  have hbT : b < T := (half_lt_self (lt_min ha hT)).trans_le (min_le_right _ _)
  have hba : b ≤ a := (half_lt_self (lt_min ha hT)).le.trans (min_le_left _ _)
  have hLift : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => L p.1 (torusProj p.2))
      (Icc b T ×ˢ univ) := hL.mono fun _ hp => ⟨⟨hb.trans_le hp.1.1, hp.1.2⟩, hp.2⟩
  apply ContinuousOn.mono _ (prod_mono (Icc_subset_Icc_left hba) Subset.rfl)
  apply continuousOn_torus_slab_of_lift
  refine hLift.continuousOn.prodMk (continuousOn_pi.2 fun j => ?_)
  exact (contDiffOn_torusPartial_lift (f := L) hbT (m := 0)
    (hLift.of_le (by simp)) j).continuousOn

/-- Internal (#100; H8). Extract the classical linear equations and jet on the accepted path. -/
private theorem closedStep_linearEquations_internal (S : YMHSetting n 𝔤 V)
    {ϰ T : ℝ} {χ ρ : ℝ → ℝ} {d : Prepared S} {w : ℝ → TestDual Noise}
    (hT : 0 < T) (hFacts : PathwiseLinearFacts S ϰ T χ ρ d w) (m : ℕ) :
    let ε := ((2 : ℝ) ^ m)⁻¹
    let L := cutoffLinearSum T χ ρ d.q d.p w m
    ∃ (ξ : ℝ → Torus2 → Conn) (ζ : ℝ → Torus2 → V),
      IsNoiseApprox ρ ε T d.q (fun t => noiseConn (w t)) ξ ∧
      IsNoiseApprox ρ ε T d.p (fun t => noiseHiggs (w t)) ζ ∧
      IsClassicalSolOn (fun t l x => covLapCurv S S.bracket (d.B t) l x + ξ t x)
        (Ioc 0 T) (fun t x => (L t x).fst) ∧
      IsClassicalSolOn (fun t l x => covLap (higgsAct S) (d.B t) l x + ζ t x)
        (Ioc 0 T) (fun t x => (L t x).snd) ∧
      (∃ δ > 0, ∀ t ∈ Ioc 0 T, t < δ → L t = 0) ∧
      ContinuousOn (fun p : ℝ × Torus2 => (L p.1 p.2, fun j => torusPartial j (L p.1) p.2))
        (Icc (ε ^ 2) T ×ˢ univ) := by
  intro ε L
  obtain ⟨ξ, ζ, hξ, hζ, _, _, _, _, _, _, hLA, hLH, hSmooth, hEarly, _⟩ := hFacts m
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hL : CutoffEnhancement.LiftSmooth T L := by
    rw [show L = linSum T (m + 1) (dataAt S ϰ T χ ρ d w m).ansatz.linear from
      (localAssembly_cappedLinear_eq S d.B ϰ T χ ρ d.q d.p' d.p w m).symm]
    unfold linSum CutoffEnhancement.LiftSmooth
    exact ContDiffOn.sum fun j _ => (hSmooth j).1
  refine ⟨ξ, ζ, hξ, hζ, hLA, hLH, ⟨ε ^ 2, sq_pos_of_pos hε, ?_⟩,
    closedStep_linearJet_internal hT (sq_pos_of_pos hε) hL⟩
  exact fun t ht hlt => hEarly t ⟨ht.1.le, hlt.le⟩

/-- Internal (#100; H8). The sum of three represented continuous fields represents their sum. -/
private theorem closedStep_represented_sum_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : TestDual E} {f g : C(Torus2, E)} (r : C(Torus2, E))
    (hf : IsRepresentedBy a f) (hg : IsRepresentedBy b g) :
    IsRepresentedBy (a + b + torusContinuousTestDual r) (fun x => f x + g x + r x) := by
  rw [hf.testDual_eq (isRepresentedBy_torusContinuousTestDual f),
    hg.testDual_eq (isRepresentedBy_torusContinuousTestDual g), ← map_add, ← map_add]
  exact isRepresentedBy_torusContinuousTestDual (f + g + r)

/-- Internal (#100; H8). Add the represented deterministic, linear and remainder fields. -/
private theorem closedStep_fieldLimit_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {κ T : ℝ}
    {d l : ℝ → TestDual E} {lε : ℕ → ℝ → TestDual E} {f : ℝ → Torus2 → E}
    {g F : ℕ → ℝ → Torus2 → E}
    {Rε : ℕ → C(Icc (0 : ℝ) T × Torus2, E)} {R : C(Icc (0 : ℝ) T × Torus2, E)}
    (hκ : 0 < κ) (hT : 0 < T) (hd : IsContNegHolderOn (-κ) (Icc 0 T) d)
    (hl : IsContNegHolderOn (-κ) (Icc 0 T) l) (hl₀ : l 0 = 0)
    (hlε : ∀ m, IsContNegHolderOn (-κ) (Icc 0 T) (lε m) ∧ lε m 0 = 0)
    (hLinear : TendstoNegHolderUniformlyOn (-κ) (Icc 0 T) lε l atTop)
    (hZero : ∀ x (ht : (0 : ℝ) ∈ Icc 0 T),
      (∀ m, Rε m (⟨0, ht⟩, x) = 0) ∧ R (⟨0, ht⟩, x) = 0)
    (hR : Tendsto Rε atTop (𝓝 R))
    (hf : ∀ t ∈ Ioc 0 T, Continuous (f t) ∧ IsRepresentedBy (d t) (f t))
    (hg : ∀ m t, t ∈ Ioc 0 T → Continuous (g m t) ∧ IsRepresentedBy (lε m t) (g m t))
    (hF : ∀ m t (ht : t ∈ Ioc 0 T) x,
      F m t x = f t x + g m t x + Rε m (⟨t, Ioc_subset_Icc_self ht⟩, x)) :
    ∃ (a : ℕ → ℝ → TestDual E) (A : ℝ → TestDual E),
      IsContNegHolderOn (-κ) (Icc 0 T) A ∧ A 0 = d 0 ∧
      (∀ m t, t ∈ Ioc 0 T → IsRepresentedBy (a m t) (F m t)) ∧
      TendstoNegHolderUniformlyOn (-κ) (Icc 0 T) a A atTop := by
  obtain ⟨a, A, _, hA, hA₀, ha, hLim⟩ :=
    localAssembly_negHolder d l lε Rε R hκ hT hd hl hl₀ hlε hLinear hZero hR
  refine ⟨a, A, hA, hA₀, ?_, hLim⟩
  intro m t ht
  rw [ha m t (Ioc_subset_Icc_self ht), funext (hF m t ht)]
  exact closedStep_represented_sum_internal (f := ⟨_, (hf t ht).1⟩) (g := ⟨_, (hg m t ht).1⟩)
    ((Rε m).curry ⟨t, Ioc_subset_Icc_self ht⟩) (hf t ht).2 (hg m t ht).2


/-- Internal (#100; H8). Restrict the uniform limit to the positive slab. -/
private theorem closedStep_tendsto_positive_internal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {κ T : ℝ}
    {f : ℕ → ℝ → TestDual E} {g : ℝ → TestDual E}
    (hf : TendstoNegHolderUniformlyOn (-κ) (Icc 0 T) f g atTop) :
    TendstoNegHolderUniformlyOn (-κ) (Ioc 0 T) f g atTop := by
  unfold TendstoNegHolderUniformlyOn at hf ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf (fun _ => zero_le)
    (fun _ => iSup₂_le fun t ht => le_iSup₂_of_le t (Ioc_subset_Icc_self ht) le_rfl)

/-- Internal (#100; H8). Transfer the canonical cutoff family on the positive slab. -/
private theorem closedStep_canonicalLimit_internal (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {ρ : ℝ → ℝ} {A₀ : TestDual Conn} {H₀ : TestDual V}
    {B : ℝ → Torus2 → Conn} {w : ℝ → TestDual Noise}
    {q : ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn}
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    {a : ℕ → ℝ → TestDual Conn} {b : ℕ → ℝ → TestDual V}
    {A : ℝ → TestDual Conn} {H : ℝ → TestDual V}
    {ξ Aε : ℕ → ℝ → Torus2 → Conn} {ζ Hε : ℕ → ℝ → Torus2 → V}
    (hκ : 0 < κ) (hκHalf : κ < 1 / 2) (hρ : ρ ∈ mollifierClass)
    (hB : IsInitialClassFlow S κ T A₀ B)
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hp : IsCovHeatKernel (higgsAct S) T B p)
    (hξ : ∀ m, IsNoiseApprox ρ ((2 : ℝ) ^ m)⁻¹ T q (fun t => noiseConn (w t)) (ξ m))
    (hζ : ∀ m, IsNoiseApprox ρ ((2 : ℝ) ^ m)⁻¹ T p (fun t => noiseHiggs (w t)) (ζ m))
    (hSolCut : ∀ m, let ε := ((2 : ℝ) ^ m)⁻¹
      IsSYMHEpsSol S κ T A₀ H₀ B (renormA S ρ ε) (renormPhi S ρ ε) (ξ m) (ζ m) (Aε m) (Hε m))
    (hRep : ∀ m t, t ∈ Ioc 0 T →
      IsRepresentedBy (a m t) (Aε m t) ∧ IsRepresentedBy (b m t) (Hε m t))
    (haLim : TendstoNegHolderUniformlyOn (-κ) (Icc 0 T) a A atTop)
    (hbLim : TendstoNegHolderUniformlyOn (-κ) (Icc 0 T) b H atTop) :
    IsSYMHLimitOn S κ ρ T A₀ H₀ w A H := by
  refine isSYMHLimitOn_of_canonicalFamily S ξ Aε ζ Hε a b hκ hκHalf hρ hB hq hp
    ?_ ?_ hRep (closedStep_tendsto_positive_internal haLim)
    (closedStep_tendsto_positive_internal hbLim)
  · intro m
    simpa only [zpow_neg, zpow_natCast] using And.intro (hξ m) (hζ m)
  · intro m
    simpa only [zpow_neg, zpow_natCast] using hSolCut m

/-- Internal (#100; H8). Use the represented deterministic fields as the smooth restart state. -/
private theorem closedStep_of_traces_internal (S : YMHSetting n 𝔤 V)
    {ϰ T : ℝ} {χ ρ : ℝ → ℝ} {d : Prepared S} {w : ℝ → TestDual Noise}
    {A aBase U : ℝ → TestDual Conn} {Hlim hBasePath Z : ℝ → TestDual V}
    (hInitial : InitialClass S (kappaOf ϰ) T d.A₀ d.H₀)
    (hA₀ : A 0 = d.A₀) (hH₀ : Hlim 0 = d.H₀)
    (hA : IsContNegHolderOn (-kappaOf ϰ) (Icc 0 T) A)
    (hH : IsContNegHolderOn (-kappaOf ϰ) (Icc 0 T) Hlim)
    (hLimit : IsSYMHLimitOn S (kappaOf ϰ) ρ T d.A₀ d.H₀ w A Hlim)
    (hLinear : IsLinearLimit ϰ T χ ρ d.q d.p w U Z)
    (hABaseRep : ∀ t ∈ Ioc 0 T, IsRepresentedBy (aBase t) (d.B t + d.C t))
    (hHBaseRep : ∀ t ∈ Ioc 0 T, IsRepresentedBy (hBasePath t) (d.H t)) :
    ∃ u : StepPath S, IsClosedStep S ϰ T χ ρ d w u := by
  let state (t : ℝ) : Split 𝔤 V :=
    ⟨d.B t + d.C t, d.H t, A t - aBase t, Hlim t - hBasePath t⟩
  refine ⟨⟨A, Hlim, U, Z, state⟩, hInitial, hA₀, hH₀,
    hA, hH, hLimit, hLinear, ?_⟩
  intro t ht
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change IsRepresentedBy (A t - (A t - aBase t)) (d.B t + d.C t)
    rw [sub_sub_cancel]
    exact hABaseRep t ht
  · change IsRepresentedBy (Hlim t - (Hlim t - hBasePath t)) (d.H t)
    rw [sub_sub_cancel]
    exact hHBaseRep t ht



/-- Internal (#100; H8). Assemble the recovered cutoff solutions into their closed limit. -/
private theorem closedStep_of_cutoffFamily_internal (S : YMHSetting n 𝔤 V)
    {ϰ T : ℝ} {χ ρ : ℝ → ℝ} {d : Prepared S} {w : ℝ → TestDual Noise}
    {U aBase : ℝ → TestDual Conn} {Z hBasePath : ℝ → TestDual V}
    {RA : ℕ → C(Icc (0 : ℝ) T × Torus2, Conn)} {RALim : C(Icc (0 : ℝ) T × Torus2, Conn)}
    {RH : ℕ → C(Icc (0 : ℝ) T × Torus2, V)} {RHLim : C(Icc (0 : ℝ) T × Torus2, V)}
    {ξ Aε : ℕ → ℝ → Torus2 → Conn} {ζ Hε : ℕ → ℝ → Torus2 → V}
    (hκ : 0 < kappaOf ϰ) (hκHalf : kappaOf ϰ < 1 / 2) (hT : 0 < T)
    (hρ : ρ ∈ mollifierClass) (hInitial : InitialClass S (kappaOf ϰ) T d.A₀ d.H₀)
    (hB : IsInitialClassFlow S (kappaOf ϰ) T d.A₀ d.B)
    (hq : IsCovHeatKernelCurv S S.bracket T d.B d.q)
    (hp : IsCovHeatKernel (higgsAct S) T d.B d.p)
    (hSol : IsDeterministicSystemSol S T d.B d.C d.H d.H₀)
    (hABase : IsContNegHolderOn (-kappaOf ϰ) (Icc 0 T) aBase) (hABase₀ : aBase 0 = d.A₀)
    (hABaseRep : ∀ t ∈ Ioc 0 T, IsRepresentedBy (aBase t) (d.B t + d.C t))
    (hHBase : IsContNegHolderOn (-kappaOf ϰ) (Icc 0 T) hBasePath) (hHBase₀ : hBasePath 0 = d.H₀)
    (hHBaseRep : ∀ t ∈ Ioc 0 T, IsRepresentedBy (hBasePath t) (d.H t))
    (hLinear : IsLinearLimit ϰ T χ ρ d.q d.p w U Z)
    (hRZero : ∀ x (ht : (0 : ℝ) ∈ Icc 0 T),
      (∀ m, RA m (⟨0, ht⟩, x) = 0 ∧ RH m (⟨0, ht⟩, x) = 0) ∧
      RALim (⟨0, ht⟩, x) = 0 ∧ RHLim (⟨0, ht⟩, x) = 0)
    (hRA : Tendsto RA atTop (𝓝 RALim)) (hRH : Tendsto RH atTop (𝓝 RHLim))
    (hξ : ∀ m, IsNoiseApprox ρ ((2 : ℝ) ^ m)⁻¹ T d.q (fun t => noiseConn (w t)) (ξ m))
    (hζ : ∀ m, IsNoiseApprox ρ ((2 : ℝ) ^ m)⁻¹ T d.p (fun t => noiseHiggs (w t)) (ζ m))
    (hLA : ∀ m,
      IsClassicalSolOn (fun t l x => covLapCurv S S.bracket (d.B t) l x + ξ m t x)
        (Ioc 0 T) (fun t x => (cutoffLinearSum T χ ρ d.q d.p w m t x).fst))
    (hLH : ∀ m, IsClassicalSolOn (fun t l x => covLap (higgsAct S) (d.B t) l x + ζ m t x)
      (Ioc 0 T) (fun t x => (cutoffLinearSum T χ ρ d.q d.p w m t x).snd))
    (hSolCut : ∀ m, let ε := ((2 : ℝ) ^ m)⁻¹
      IsSYMHEpsSol S (kappaOf ϰ) T d.A₀ d.H₀ d.B (renormA S ρ ε) (renormPhi S ρ ε)
        (ξ m) (ζ m) (Aε m) (Hε m))
    (hDecomp : ∀ m t (ht : t ∈ Ioc 0 T) x,
      let L := cutoffLinearSum T χ ρ d.q d.p w m
      let p := (⟨t, Ioc_subset_Icc_self ht⟩, x)
      Aε m t x = d.B t x + d.C t x + (L t x).fst + RA m p ∧
      Hε m t x = d.H t x + (L t x).snd + RH m p) :
    ∃ u : StepPath S, IsClosedStep S ϰ T χ ρ d w u := by
  have hFlow := hB.1.2.1
  have hLinearData := hLinear
  obtain ⟨hULim, hU₀, hZLim, hZ₀, aLin, hLin, hLinRep, hALin, hHLin⟩ := hLinearData
  let L := cutoffLinearSum T χ ρ d.q d.p w
  obtain ⟨a, A, hA, hA₀, haRep, haLim⟩ :=
    closedStep_fieldLimit_internal (f := d.B + d.C) (g := fun m t x => (L m t x).fst)
      hκ hT hABase hULim hU₀ (fun m => ⟨(hLinRep m).2.2.1, (hLinRep m).1⟩) hALin
      (fun x ht => ⟨fun m => ((hRZero x ht).1 m).1, (hRZero x ht).2.1⟩) hRA
      (fun t ht => ⟨(continuous_of_continuous_comp_torusProj
        (contDiff_torusLift_slice hFlow.1 ht).continuous).add
        (continuous_of_continuous_comp_torusProj
          (contDiff_torusLift_slice hSol.2.1.1 ht).continuous), hABaseRep t ht⟩)
      (fun m t ht => ⟨continuous_of_continuous_comp_torusProj
        (contDiff_torusLift_slice (f := fun s x => (L m s x).fst) (hLA m).1 ht).continuous,
        ((hLinRep m).2.2.2.2 t ht).1⟩)
      (fun m t ht x => (hDecomp m t ht x).1)
  obtain ⟨b, Hlim, hH, hH₀, hbRep, hbLim⟩ :=
    closedStep_fieldLimit_internal (f := d.H) (g := fun m t x => (L m t x).snd)
      hκ hT hHBase hZLim hZ₀ (fun m => ⟨(hLinRep m).2.2.2.1, (hLinRep m).2.1⟩) hHLin
      (fun x ht => ⟨fun m => ((hRZero x ht).1 m).2, (hRZero x ht).2.2⟩) hRH
      (fun t ht => ⟨continuous_of_continuous_comp_torusProj
        (contDiff_torusLift_slice hSol.2.2.1.1 ht).continuous, hHBaseRep t ht⟩)
      (fun m t ht => ⟨continuous_of_continuous_comp_torusProj
        (contDiff_torusLift_slice (f := fun s x => (L m s x).snd) (hLH m).1 ht).continuous,
        ((hLinRep m).2.2.2.2 t ht).2⟩)
      (fun m t ht x => (hDecomp m t ht x).2)
  have hLimit : IsSYMHLimitOn S (kappaOf ϰ) ρ T d.A₀ d.H₀ w A Hlim :=
    closedStep_canonicalLimit_internal S hκ hκHalf hρ hB hq hp hξ hζ hSolCut
      (fun m t ht => ⟨haRep m t ht, hbRep m t ht⟩) haLim hbLim
  exact closedStep_of_traces_internal S hInitial (hA₀.trans hABase₀) (hH₀.trans hHBase₀)
    hA hH hLimit hLinear hABaseRep hHBaseRep

/-- Internal (#100; H8). Recover the closed solution on the accepted path at its given horizon. -/
theorem exists_closedOrdinaryStep_of_certificate_internal_thm (S : YMHSetting n 𝔤 V) :
    exists_closedOrdinaryStep_of_certificate_internal S := by
  classical
  unfold exists_closedOrdinaryStep_of_certificate_internal
  filter_upwards [localPropMain S, localFixedPoint_deterministic_witness S,
    isSYMHEpsSol_of_guardedCutoff_with_closedRemainder S, eventually_ge_atTop (0 : ℝ)]
    with C₀ hMain hDet hRecovery hC₀
  filter_upwards [hMain, hDet] with γ₀ hMain hDet
  filter_upwards [hMain, hDet, hRecovery, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 64)]
    with ϰ hMain hDet hRecovery hϰ
  intro χ hχ
  obtain ⟨Tm, hTm, K, _, hMain⟩ := hMain χ hχ
  obtain ⟨Td, hTd, _Kd, _, hDet⟩ := hDet χ hχ
  refine ⟨min Tm Td, ⟨lt_min hTm.1 hTd.1, (min_le_left _ _).trans hTm.2⟩, ?_⟩
  intro cap τ ρ _z d _Bext w hτ hPrefix hCap hρ hPrep hInitial hLoss _h hSplit hData hFacts hCert
  let T : ℝ := τ
  let κ := kappaOf ϰ
  have hT : 0 < T := NNReal.coe_pos.mpr hτ
  have hTC : T ≤ (cap : ℝ) := NNReal.coe_le_coe.mpr hPrefix
  have hTm' := hTC.trans (hCap.trans (min_le_left Tm Td))
  have hTd' := hTC.trans (hCap.trans (min_le_right Tm Td))
  have hShort := hTm'.trans hTm.2
  have hT₁ := hShort.trans (by norm_num : (1 : ℝ) / 128 ≤ 1)
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hκle : κ ≤ ϰ :=
    pow_le_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num)) (by decide)
  have hκ₂ : 2 * κ < 1 / 2 := by linarith [hϰ.2]
  have hκHalf : κ < 1 / 2 := by linarith
  obtain ⟨_, _, _, _, _, _, _, _, hFlowCap, _, _, _, hSolCap, hNCCap, hNHCap, hqCap, hp'Cap,
    hpCap⟩ := hPrep
  have hB := hFlowCap.mono_horizon hT hTC
  have hFlow := hB.1.2.1
  have hSol := isDeterministicSystemSol_mono_horizon hSolCap hT hTC
  have hNC := (deterministicContinuityNorm_mono_horizon _ _ _ _ hTC).trans_lt hNCCap
  have hNH := (deterministicContinuityNorm_mono_horizon _ _ _ _ hTC).trans_lt hNHCap
  have hq := IsCovHeatKernelCurv.mono_horizon S S.bracket hTC hqCap
  have hp' : IsCovHeatKernel (oneFormAct S.bracket) T d.B d.p' :=
    IsFundamentalSolOn.mono_horizon hTC hp'Cap
  have hp : IsCovHeatKernel (higgsAct S) T d.B d.p :=
    IsFundamentalSolOn.mono_horizon hTC hpCap
  have hBg := isDeterministicBackground_roughDataWeight_of_lossFactor_lt_top S hC₀ hκ hB.1
    (hLoss.trans_lt ENNReal.ofReal_lt_top)
  -- Use the initial-class propagation of the total Higgs datum to recover the strong trace.
  obtain ⟨base, hBase, hBase₀, hBaseRep⟩ := hB.1.2.2
  obtain ⟨v, hvκ⟩ := (existsUnique_isCovHeatPropagation S hκ hκHalf hT hFlow
    ⟨base, hBase, hBaseRep⟩ hB.2.1 hB.2.2 hInitial.2.1).1
  have hv : IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T d.B d.H₀ v :=
    isCovHeatPropagation_mono_class hκ (by change κ ≤ 2 * κ; linarith) hvκ
  have hVZero : IsCovHeatPropagation (higgsAct S) (2 * κ) T d.B (d.H₀ - d.H₀) 0 := by
    rw [sub_self]
    exact isCovHeatPropagation_zero (higgsAct S) (by positivity) d.B
  have hVNorm := (deterministicContinuityNorm_mono_weight (higgsAct S) d.B hT₁
    (show κ ≤ 2 * κ by linarith) d.H).trans_lt hNH
  have hVTrace := deterministicHiggs_affineRemainder_hasUniformZeroInitialTrace S
    (show 0 < 2 * κ by positivity) hκ₂ hT hT₁ hBg hSol hv hVZero hNC hVNorm
  have hVClose : HasUniformZeroInitialTrace T (d.H - v) := by
    change HasUniformZeroInitialTrace T (d.H - v - 0) at hVTrace
    simpa only [sub_zero] using hVTrace
  have hContB := continuousOn_torus_slab_of_lift (f := Function.uncurry d.B) hFlow.1.continuousOn
  have hContC := continuousOn_torus_slab_of_lift (f := Function.uncurry d.C)
    hSol.2.1.1.continuousOn
  have hContH := continuousOn_torus_slab_of_lift (f := Function.uncurry d.H)
    hSol.2.2.1.1.continuousOn
  have hContV := continuousOn_torus_slab_of_lift (f := Function.uncurry v) hv.1.1.continuousOn
  have hBClose : HasUniformZeroInitialTrace T (d.B + d.C - d.B) := by
    simpa only [add_sub_cancel_left] using hSol.2.2.2.1
  obtain ⟨aBase, hABase, hABase₀, hABaseRep⟩ := closedStep_trace_internal
    (f := d.B + d.C) hκ hT (hContB.add hContC) hContB hBase hBase₀ hBaseRep hBClose
  obtain ⟨vBase, hVBase, hVBase₀, hVBaseRep⟩ := hvκ.2.1
  obtain ⟨hBasePath, hHBase, hHBase₀, hHBaseRep⟩ := closedStep_trace_internal
    (v := vBase) hκ hT hContH hContV hVBase hVBase₀ hVBaseRep hVClose
  obtain ⟨⟨hSize, hCauchy, _⟩, U, Z, hLinear, _⟩ := hCert
  -- The guarded fixed points use the prepared deterministic pair and the given Higgs split.
  obtain ⟨_, _, hFixed⟩ :=
    hMain w hρ hT hTm' hB.1 hLoss hq hp' hp hSplit hData hSize hCauchy
  obtain ⟨Cw, Hw, hSolw, hNCw, hNHw, _, hDet⟩ :=
    hDet hT hTd' hB.1 hLoss hq hp hSplit hData
  have hPair := deterministicSystemSol_eqOn_of_lossBound S hC₀ hκ hκ₂ hT hT₁ hB.1 hLoss
    hSol hSolw hNC hNCw hNH hNHw
  have hDetFinite : detBlockSize S d.B T ϰ (deterministicConnBlocks S d.B d.q χ d.C d.H)
      (deterministicHiggsBlocks S d.B d.p χ d.C d.H v) < ⊤ := by
    rw [detBlockSize_congr_Ioc S d.q d.p χ v hPair]
    exact (hDet v hv).trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      (ENNReal.add_lt_top.mpr ⟨((le_max_left _ _).trans hData).trans_lt ENNReal.ofReal_lt_top,
        ((le_max_right _ _).trans hData).trans_lt ENNReal.ofReal_lt_top⟩))
  obtain ⟨f, fLim, hFixed, hx, hh, hy, hz, hRem, qc, qh, qm, hqc, hqh, hqm, _, hRemLim⟩ :=
    hFixed d.C d.H hSol hNC hNH v hv
  let D := dataAt S ϰ T χ ρ d w
  have hQuad (m : ℕ) :
      VanishesEarly T (1 / 16) (D m).ansatz.quadraticConn ∧
      VanishesEarly T (1 / 16) (D m).ansatz.quadraticHiggsCurrent ∧
      VanishesEarly T (1 / 16) (D m).ansatz.quadraticMixed :=
    (cutoffEnhancedAnsatz_vanishesEarly S d.B T hχ ρ d.q d.p w m).2.2
  have hBoundFinite {a : ℝ≥0∞}
      (ha : a ≤ ENNReal.ofReal K * ENNReal.ofReal (T ^ (-(1 / γ₀) - lambda2Of ϰ))) : a < ⊤ :=
    ha.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  obtain ⟨RA, RH, RALim, RHLim, hRZero, hRSum, hRA, hRH⟩ :=
    localAssembly_exists_closedRemainders S D f fLim qc qh qm hT hShort hϰ
      (fun m => (hFixed m).1) hQuad (fun m => hBoundFinite (hRem m).2) (hBoundFinite hRemLim)
      hqc hqh hqm hx hh hy hz
  choose ξ ζ hξ hζ hLA hLH hEarly hJet using closedStep_linearEquations_internal S hT hFacts
  have hRecover (m : ℕ) :=
    have hSizeFinite : enhancedDataSize S d.B ϰ T (D m) < ⊤ :=
      ((le_iSup (fun k => enhancedDataSize S d.B ϰ T (D k)) m).trans hSize).trans_lt
        ENNReal.ofReal_lt_top
    hRecovery (m := m) (ρ := ρ) (χ := χ) (ξ := ξ m) (ζ := ζ m) (p' := d.p')
      w (f m) (RA m) (RH m)
      hT hShort hχ hρ hB hBg hLoss hq hp' hp hSol hNC hNH
      ⟨hBasePath, hHBase, hHBase₀, hHBaseRep⟩ hv hSizeFinite hDetFinite ENNReal.ofReal_lt_top
      (hFixed m).1 (hFixed m).2.1 (hFixed m).2.2 (hLA m) (hLH m) (hEarly m) (hJet m)
      (fun x ht => (hRZero x ht).1 m) (fun p hpos => by
        have hlf (a : Conn) : (yInl a : Noise).fst = a := rfl
        have hrf (b : V) : (yInr b : Noise).fst = 0 := rfl
        have hls (a : Conn) : (yInl a : Noise).snd = 0 := rfl
        have hrs (b : V) : (yInr b : Noise).snd = b := rfl
        simpa only [D, dataAt, localRemY, WithLp.add_fst, WithLp.add_snd, hlf, hrf, hls, hrs,
          add_zero, zero_add, Pi.add_apply] using hRSum p hpos m)
  choose Aε Hε hSolCut hDecomp using hRecover
  exact closedStep_of_cutoffFamily_internal S hκ hκHalf hT hρ hInitial hB hq hp hSol
    hABase hABase₀ hABaseRep hHBase hHBase₀ hHBaseRep hLinear hRZero hRA hRH
    hξ hζ hLA hLH hSolCut hDecomp

end YangMillsGlobal

end
