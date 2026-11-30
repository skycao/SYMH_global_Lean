/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.InvNorm.GaugeInvNormOf
public import YangMillsGlobal.Frozen.InvNorm.GaugeInvNorm
public import YangMillsGlobal.Frozen.InvNorm.GaugeInvNormWellDefined
public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Initial.CovariantHeatJetOrderTwoNormCurv
public import YangMillsGlobal.Heat.RoughPropagation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagation
import YangMillsGlobal.Gauge.HiggsActionLimit
import YangMillsGlobal.Global.AdmissibleInitialClassFlow
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.CurvatureMidpointRestart
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.RoughStartCurvatureSup
import YangMillsGlobal.InvNorm.GaugeInvNormWitnessExistence
import YangMillsGlobal.InvNorm.HolderGaugeOperations
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.RoughBackgroundAdmissibleCurvatureNorm
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.RoughBackgroundInitialClass
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import YangMillsGlobal.YMFlow.RoughBackgroundScalarHeatBounds
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.RoughComparison
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Tactic.FinCases

/-!
# Measurability of the gauge-invariant norm quantity (internal, #104)

The formula for the gauge-invariant norm (L1931) reduces to fixed countable dense sets
when its spatial and temporal profiles are continuous. Each component of the covariant
curvature derivative keeps its own spatial supremum.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ## Reduction to countable suprema -/

/-- Supremum of a lower semicontinuous function over a dense set. -/
theorem iSup_eq_iSup_subtype_of_lowerSemicontinuous_of_dense {X α : Type*}
    [TopologicalSpace X] [CompleteLinearOrder α] {f : X → α} (hf : LowerSemicontinuous f)
    {D : Set X} (hD : Dense D) :
    ⨆ x, f x = ⨆ x : D, f x := by
  refine le_antisymm (iSup_le fun x => not_lt.mp fun hlt => ?_) (iSup_le fun x => le_iSup f x)
  obtain ⟨z, hzD, hz⟩ :=
    ((mem_closure_iff_frequently.mp (hD x)).and_eventually (hf x _ hlt)).exists
  exact (hz.trans_le (le_iSup (fun y : D => f y) ⟨z, hzD⟩)).false

private theorem continuous_ofReal_mul_ofReal {X : Type*} [TopologicalSpace X] {p q : X → ℝ}
    (hp : Continuous p) (hq : Continuous q) (hp0 : ∀ x, 0 ≤ p x) :
    Continuous fun x => ENNReal.ofReal (p x) * ENNReal.ofReal (q x) := by
  have hEq : (fun x => ENNReal.ofReal (p x) * ENNReal.ofReal (q x)) =
      fun x => ENNReal.ofReal (p x * q x) :=
    funext fun x => (ENNReal.ofReal_mul (hp0 x)).symm
  rw [hEq]
  exact ENNReal.continuous_ofReal.comp (hp.mul hq)

private theorem continuous_ofReal_mul_ofReal_mul_ofReal {X : Type*} [TopologicalSpace X]
    {p q r : X → ℝ} (hp : Continuous p) (hq : Continuous q) (hr : Continuous r)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x) :
    Continuous fun x => ENNReal.ofReal (p x) * (ENNReal.ofReal (q x) * ENNReal.ofReal (r x)) := by
  have hEq : (fun x => ENNReal.ofReal (p x) * (ENNReal.ofReal (q x) * ENNReal.ofReal (r x))) =
      fun x => ENNReal.ofReal (p x * (q x * r x)) := by
    funext x
    rw [ENNReal.ofReal_mul (hp0 x), ENNReal.ofReal_mul (hq0 x)]
  rw [hEq]
  exact ENNReal.continuous_ofReal.comp (hp.mul (hq.mul hr))

theorem continuous_twoFormNorm {E : Type*} [NormedAddCommGroup E] :
    Continuous fun Q : Fin 2 → Fin 2 → E => twoFormNorm Q := by
  change Continuous fun Q : Fin 2 → Fin 2 → E =>
    Real.sqrt ((1 / 2) * ∑ i : Fin 2, ∑ j : Fin 2, ‖Q i j‖ ^ 2)
  exact Real.continuous_sqrt.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp (continuous_apply i)).norm.pow 2))

/-- The formula of `gaugeInvNormOf` for scalar profiles `f` (curvature), `g i` (the two
components of ∇_B F_B) and `h` (Higgs). -/
noncomputable def invNormProfile (κ : ℝ) (f : ℝ → Torus2 → ℝ)
    (g : Fin 2 → ℝ → Torus2 → ℝ) (h : ℝ → Torus2 → ℝ) : ℝ≥0∞ :=
  ⨆ s ∈ Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ (κ / 2)) *
    (ENNReal.ofReal (s ^ ((1 : ℝ) / 2)) * (⨆ x : Torus2, ENNReal.ofReal (f s x)) +
      ENNReal.ofReal s * ∑ i : Fin 2, (⨆ x : Torus2, ENNReal.ofReal (g i s x)) +
      ⨆ x : Torus2, ENNReal.ofReal (h s x))

/-- The same formula with every supremum over countable sets `Ds ⊆ (0,1]`, `Dx ⊆ 𝕋²`; each of the
two `g i` keeps its own spatial supremum. -/
noncomputable def invNormProfileOn (Ds : Set (Ioc (0 : ℝ) 1)) (Dx : Set Torus2)
    (κ : ℝ) (f : ℝ → Torus2 → ℝ) (g : Fin 2 → ℝ → Torus2 → ℝ) (h : ℝ → Torus2 → ℝ) : ℝ≥0∞ :=
  ⨆ s : Ds, ENNReal.ofReal (s.1.1 ^ (κ / 2)) *
    (ENNReal.ofReal (s.1.1 ^ ((1 : ℝ) / 2)) * (⨆ x : Dx, ENNReal.ofReal (f s.1.1 x.1)) +
      ENNReal.ofReal s.1.1 * ∑ i : Fin 2, (⨆ x : Dx, ENNReal.ofReal (g i s.1.1 x.1)) +
      ⨆ x : Dx, ENNReal.ofReal (h s.1.1 x.1))

/-- The exact frozen quantity is the profile of its three fields. -/
theorem gaugeInvNormOf_eq_invNormProfile (S : YMHSetting n 𝔤 V) (κ : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (Ψ : ℝ → Torus2 → V) :
    gaugeInvNormOf S κ B Ψ = invNormProfile κ
      (fun s x => twoFormNorm (curvature S (B s) x))
      (fun i s x => twoFormNorm (covDTwoForm S.bracket (B s) i (curvature S (B s)) x))
      (fun s x => ‖Ψ s x‖) := by
  simp only [gaugeInvNormOf, invNormProfile, ofReal_norm]

/-- Uniform countable dense sets: one pair `(Ds, Dx)` works for every `κ` and every triple of
profiles continuous on `(0,1] × 𝕋²`. -/
theorem exists_countable_dense_invNormProfile_eq :
    ∃ (Ds : Set (Ioc (0 : ℝ) 1)) (Dx : Set Torus2), Ds.Countable ∧ Dx.Countable ∧
      ∀ (κ : ℝ) (f : ℝ → Torus2 → ℝ) (g : Fin 2 → ℝ → Torus2 → ℝ) (h : ℝ → Torus2 → ℝ),
        Continuous (fun q : Ioc (0 : ℝ) 1 × Torus2 => f q.1 q.2) →
        (∀ i, Continuous (fun q : Ioc (0 : ℝ) 1 × Torus2 => g i q.1 q.2)) →
        Continuous (fun q : Ioc (0 : ℝ) 1 × Torus2 => h q.1 q.2) →
        invNormProfile κ f g h = invNormProfileOn Ds Dx κ f g h := by
  obtain ⟨Ds, hDsc, hDsd⟩ := TopologicalSpace.exists_countable_dense (Ioc (0 : ℝ) 1)
  obtain ⟨Dx, hDxc, hDxd⟩ := TopologicalSpace.exists_countable_dense Torus2
  refine ⟨Ds, Dx, hDsc, hDxc, fun κ f g h hf hg hh => ?_⟩
  have hslice {u : ℝ → Torus2 → ℝ}
      (hu : Continuous (fun q : Ioc (0 : ℝ) 1 × Torus2 => u q.1 q.2)) (x : Torus2) :
      Continuous fun s : Ioc (0 : ℝ) 1 => u s x := by
    have hc : Continuous fun s : Ioc (0 : ℝ) 1 => ((s, x) : Ioc (0 : ℝ) 1 × Torus2) :=
      continuous_id.prodMk continuous_const
    exact hu.comp hc
  have hx {u : ℝ → Torus2 → ℝ}
      (hu : Continuous (fun q : Ioc (0 : ℝ) 1 × Torus2 => u q.1 q.2)) (s : Ioc (0 : ℝ) 1) :
      ⨆ x, ENNReal.ofReal (u s x) = ⨆ x : Dx, ENNReal.ofReal (u s x.1) := by
    have hc : Continuous fun x : Torus2 => ((s, x) : Ioc (0 : ℝ) 1 × Torus2) :=
      continuous_const.prodMk continuous_id
    exact iSup_eq_iSup_subtype_of_lowerSemicontinuous_of_dense
      (ENNReal.continuous_ofReal.comp (hu.comp hc)).lowerSemicontinuous hDxd
  let G : Ioc (0 : ℝ) 1 → ℝ≥0∞ := fun s => ENNReal.ofReal ((s : ℝ) ^ (κ / 2)) *
    (ENNReal.ofReal ((s : ℝ) ^ ((1 : ℝ) / 2)) * (⨆ x, ENNReal.ofReal (f s x)) +
      ENNReal.ofReal (s : ℝ) * ∑ i : Fin 2, (⨆ x, ENNReal.ofReal (g i s x)) +
      ⨆ x, ENNReal.ofReal (h s x))
  have hG : LowerSemicontinuous G := by
    have ha : Continuous fun s : Ioc (0 : ℝ) 1 => (s : ℝ) ^ (κ / 2) :=
      continuous_subtype_val.rpow_const fun s => Or.inl s.2.1.ne'
    have hb : Continuous fun s : Ioc (0 : ℝ) 1 => (s : ℝ) ^ ((1 : ℝ) / 2) :=
      continuous_subtype_val.rpow_const fun s => Or.inl s.2.1.ne'
    have ha0 (s : Ioc (0 : ℝ) 1) : 0 ≤ (s : ℝ) ^ (κ / 2) := Real.rpow_nonneg s.2.1.le _
    have hb0 (s : Ioc (0 : ℝ) 1) : 0 ≤ (s : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg s.2.1.le _
    have hc0 (s : Ioc (0 : ℝ) 1) : 0 ≤ (s : ℝ) := s.2.1.le
    have hEq : G = fun s : Ioc (0 : ℝ) 1 =>
        (⨆ x, ENNReal.ofReal ((s : ℝ) ^ (κ / 2)) *
            (ENNReal.ofReal ((s : ℝ) ^ ((1 : ℝ) / 2)) * ENNReal.ofReal (f s x))) +
          ∑ i : Fin 2, (⨆ x, ENNReal.ofReal ((s : ℝ) ^ (κ / 2)) *
            (ENNReal.ofReal (s : ℝ) * ENNReal.ofReal (g i s x))) +
          ⨆ x, ENNReal.ofReal ((s : ℝ) ^ (κ / 2)) * ENNReal.ofReal (h s x) := by
      funext s
      simp only [G, mul_add, Finset.mul_sum, ENNReal.mul_iSup]
    rw [hEq]
    refine LowerSemicontinuous.add (LowerSemicontinuous.add ?_ ?_) ?_
    · exact lowerSemicontinuous_iSup fun x =>
        (continuous_ofReal_mul_ofReal_mul_ofReal ha hb (hslice hf x) ha0 hb0).lowerSemicontinuous
    · exact lowerSemicontinuous_sum fun i _ => lowerSemicontinuous_iSup fun x =>
        (continuous_ofReal_mul_ofReal_mul_ofReal ha continuous_subtype_val (hslice (hg i) x)
          ha0 hc0).lowerSemicontinuous
    · exact lowerSemicontinuous_iSup fun x =>
        (continuous_ofReal_mul_ofReal ha (hslice hh x) ha0).lowerSemicontinuous
  have hProfile : invNormProfile κ f g h = ⨆ s, G s := by
    unfold invNormProfile
    apply le_antisymm
    · exact iSup₂_le fun s hs => le_iSup_of_le (⟨s, hs⟩ : Ioc (0 : ℝ) 1) le_rfl
    · exact iSup_le fun s => le_iSup₂_of_le (s : ℝ) s.2 le_rfl
  rw [hProfile, iSup_eq_iSup_subtype_of_lowerSemicontinuous_of_dense hG hDsd]
  unfold invNormProfileOn
  refine iSup_congr fun s => ?_
  dsimp only [G]
  rw [hx hf s.1, hx hh s.1, Finset.sum_congr rfl fun i _ => hx (hg i) s.1]

/-! ## Measurability and witnesses -/

private theorem measurable_invNormProfileOn_Ioc {Ω : Type*} [MeasurableSpace Ω]
    {Ds : Set (Ioc (0 : ℝ) 1)} {Dx : Set Torus2} (hDs : Ds.Countable) (hDx : Dx.Countable)
    (κ : ℝ) {f : Ω → ℝ → Torus2 → ℝ} {g : Ω → Fin 2 → ℝ → Torus2 → ℝ}
    {h : Ω → ℝ → Torus2 → ℝ}
    (hf : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x, Measurable fun ω => f ω s x)
    (hg : ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x, Measurable fun ω => g ω i s x)
    (hh : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x, Measurable fun ω => h ω s x) :
    Measurable fun ω => invNormProfileOn Ds Dx κ (f ω) (g ω) (h ω) := by
  have : Countable Ds := hDs.to_subtype
  have : Countable Dx := hDx.to_subtype
  unfold invNormProfileOn
  refine Measurable.iSup fun s => ?_
  refine Measurable.const_mul (Measurable.add (Measurable.add ?_ ?_) ?_) _
  · exact (Measurable.iSup fun x : Dx => (hf s.1.1 s.1.2 x.1).ennreal_ofReal).const_mul _
  · exact (Finset.measurable_sum Finset.univ fun i _ =>
      Measurable.iSup fun x : Dx => (hg i s.1.1 s.1.2 x.1).ennreal_ofReal).const_mul _
  · exact Measurable.iSup fun x : Dx => (hh s.1.1 s.1.2 x.1).ennreal_ofReal

theorem measurable_invNormProfileOn {Ω : Type*} [MeasurableSpace Ω]
    {Ds : Set (Ioc (0 : ℝ) 1)} {Dx : Set Torus2} (hDs : Ds.Countable) (hDx : Dx.Countable)
    (κ : ℝ) {f : Ω → ℝ → Torus2 → ℝ} {g : Ω → Fin 2 → ℝ → Torus2 → ℝ}
    {h : Ω → ℝ → Torus2 → ℝ}
    (hf : ∀ s x, Measurable fun ω => f ω s x) (hg : ∀ i s x, Measurable fun ω => g ω i s x)
    (hh : ∀ s x, Measurable fun ω => h ω s x) :
    Measurable fun ω => invNormProfileOn Ds Dx κ (f ω) (g ω) (h ω) :=
  measurable_invNormProfileOn_Ioc hDs hDx κ (fun s _ => hf s) (fun i s _ => hg i s)
    (fun s _ => hh s)

private theorem measurable_invNormProfile_of_continuous_Ioc {Ω : Type*} [MeasurableSpace Ω]
    (κ : ℝ)
    {f : Ω → ℝ → Torus2 → ℝ} {g : Ω → Fin 2 → ℝ → Torus2 → ℝ} {h : Ω → ℝ → Torus2 → ℝ}
    (hfc : ∀ ω, Continuous (fun q : Ioc (0 : ℝ) 1 × Torus2 => f ω q.1 q.2))
    (hgc : ∀ ω i, Continuous (fun q : Ioc (0 : ℝ) 1 × Torus2 => g ω i q.1 q.2))
    (hhc : ∀ ω, Continuous (fun q : Ioc (0 : ℝ) 1 × Torus2 => h ω q.1 q.2))
    (hfm : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x, Measurable fun ω => f ω s x)
    (hgm : ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x, Measurable fun ω => g ω i s x)
    (hhm : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x, Measurable fun ω => h ω s x) :
    Measurable fun ω => invNormProfile κ (f ω) (g ω) (h ω) := by
  obtain ⟨Ds, Dx, hDs, hDx, hEq⟩ := exists_countable_dense_invNormProfile_eq
  have hfun : (fun ω => invNormProfile κ (f ω) (g ω) (h ω)) =
      fun ω => invNormProfileOn Ds Dx κ (f ω) (g ω) (h ω) :=
    funext fun ω => hEq κ (f ω) (g ω) (h ω) (hfc ω) (hgc ω) (hhc ω)
  rw [hfun]
  exact measurable_invNormProfileOn_Ioc hDs hDx κ hfm hgm hhm

theorem measurable_invNormProfile_of_continuous {Ω : Type*} [MeasurableSpace Ω] (κ : ℝ)
    {f : Ω → ℝ → Torus2 → ℝ} {g : Ω → Fin 2 → ℝ → Torus2 → ℝ} {h : Ω → ℝ → Torus2 → ℝ}
    (hfc : ∀ ω, Continuous (fun q : Ioc (0 : ℝ) 1 × Torus2 => f ω q.1 q.2))
    (hgc : ∀ ω i, Continuous (fun q : Ioc (0 : ℝ) 1 × Torus2 => g ω i q.1 q.2))
    (hhc : ∀ ω, Continuous (fun q : Ioc (0 : ℝ) 1 × Torus2 => h ω q.1 q.2))
    (hfm : ∀ s x, Measurable fun ω => f ω s x) (hgm : ∀ i s x, Measurable fun ω => g ω i s x)
    (hhm : ∀ s x, Measurable fun ω => h ω s x) :
    Measurable fun ω => invNormProfile κ (f ω) (g ω) (h ω) :=
  measurable_invNormProfile_of_continuous_Ioc κ hfc hgc hhc (fun s _ => hfm s)
    (fun i s _ => hgm i s) (fun s _ => hhm s)

private theorem measurable_twoFormNorm_of_components {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {Q : Ω → Fin 2 → Fin 2 → E}
    (hQ : ∀ j k, Measurable fun ω => Q ω j k) : Measurable fun ω => twoFormNorm (Q ω) := by
  change Measurable fun ω => Real.sqrt ((1 / 2) * ∑ j : Fin 2, ∑ k : Fin 2, ‖Q ω j k‖ ^ 2)
  exact Real.continuous_sqrt.measurable.comp (measurable_const.mul
    (Finset.measurable_sum Finset.univ fun j _ =>
      Finset.measurable_sum Finset.univ fun k _ => (hQ j k).norm.pow_const 2))

/-- Conditional random helper: per-sample joint continuity on `(0,1] × 𝕋²` of `F_B`, the two
components of `∇_B F_B` and `Ψ`, plus pointwise measurability in the sample, make
`gaugeInvNormOf` measurable. -/
private theorem measurable_gaugeInvNormOf_of_continuous_Ioc {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝔤] [BorelSpace 𝔤] [MeasurableSpace V] [BorelSpace V]
    (S : YMHSetting n 𝔤 V) (κ : ℝ)
    {B : Ω → ℝ → Torus2 → OneFormVal 𝔤} {Ψ : Ω → ℝ → Torus2 → V}
    (hFc : ∀ ω, Continuous (fun q : Ioc (0 : ℝ) 1 × Torus2 => curvature S (B ω q.1) q.2))
    (hDc : ∀ ω i, Continuous (fun q : Ioc (0 : ℝ) 1 × Torus2 =>
      covDTwoForm S.bracket (B ω q.1) i (curvature S (B ω q.1)) q.2))
    (hΨc : ∀ ω, Continuous (fun q : Ioc (0 : ℝ) 1 × Torus2 => Ψ ω q.1 q.2))
    (hFm : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x j k, Measurable fun ω => curvature S (B ω s) x j k)
    (hDm : ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x j k, Measurable fun ω =>
      covDTwoForm S.bracket (B ω s) i (curvature S (B ω s)) x j k)
    (hΨm : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x, Measurable fun ω => Ψ ω s x) :
    Measurable fun ω => gaugeInvNormOf S κ (B ω) (Ψ ω) := by
  have hEq : (fun ω => gaugeInvNormOf S κ (B ω) (Ψ ω)) = fun ω => invNormProfile κ
      (fun s x => twoFormNorm (curvature S (B ω s) x))
      (fun i s x => twoFormNorm (covDTwoForm S.bracket (B ω s) i (curvature S (B ω s)) x))
      (fun s x => ‖Ψ ω s x‖) :=
    funext fun ω => gaugeInvNormOf_eq_invNormProfile S κ (B ω) (Ψ ω)
  rw [hEq]
  exact measurable_invNormProfile_of_continuous_Ioc κ
    (f := fun ω s x => twoFormNorm (curvature S (B ω s) x))
    (g := fun ω i s x => twoFormNorm (covDTwoForm S.bracket (B ω s) i (curvature S (B ω s)) x))
    (h := fun ω s x => ‖Ψ ω s x‖)
    (fun ω => continuous_twoFormNorm.comp (hFc ω))
    (fun ω i => continuous_twoFormNorm.comp (hDc ω i))
    (fun ω => (hΨc ω).norm)
    (fun s hs x => measurable_twoFormNorm_of_components (hFm s hs x))
    (fun i s hs x => measurable_twoFormNorm_of_components (hDm i s hs x))
    (fun s hs x => (hΨm s hs x).norm)

theorem measurable_gaugeInvNormOf_of_continuous {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝔤] [BorelSpace 𝔤] [MeasurableSpace V] [BorelSpace V]
    (S : YMHSetting n 𝔤 V) (κ : ℝ)
    {B : Ω → ℝ → Torus2 → OneFormVal 𝔤} {Ψ : Ω → ℝ → Torus2 → V}
    (hFc : ∀ ω, Continuous (fun q : Ioc (0 : ℝ) 1 × Torus2 => curvature S (B ω q.1) q.2))
    (hDc : ∀ ω i, Continuous (fun q : Ioc (0 : ℝ) 1 × Torus2 =>
      covDTwoForm S.bracket (B ω q.1) i (curvature S (B ω q.1)) q.2))
    (hΨc : ∀ ω, Continuous (fun q : Ioc (0 : ℝ) 1 × Torus2 => Ψ ω q.1 q.2))
    (hFm : ∀ s x j k, Measurable fun ω => curvature S (B ω s) x j k)
    (hDm : ∀ i s x j k, Measurable fun ω =>
      covDTwoForm S.bracket (B ω s) i (curvature S (B ω s)) x j k)
    (hΨm : ∀ s x, Measurable fun ω => Ψ ω s x) :
    Measurable fun ω => gaugeInvNormOf S κ (B ω) (Ψ ω) :=
  measurable_gaugeInvNormOf_of_continuous_Ioc S κ hFc hDc hΨc (fun s _ => hFm s)
    (fun i s _ => hDm i s) (fun s _ => hΨm s)

/-- Same, with continuity given on periodic lifts (`continuous_torusLift_slab`). -/
theorem measurable_gaugeInvNormOf_of_continuousOn_torusLift {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝔤] [BorelSpace 𝔤] [MeasurableSpace V] [BorelSpace V]
    (S : YMHSetting n 𝔤 V) (κ : ℝ)
    {B : Ω → ℝ → Torus2 → OneFormVal 𝔤} {Ψ : Ω → ℝ → Torus2 → V}
    (hFc : ∀ ω, ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) =>
      curvature S (B ω q.1) (torusProj q.2)) (Ioc 0 1 ×ˢ univ))
    (hDc : ∀ ω i, ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) =>
      covDTwoForm S.bracket (B ω q.1) i (curvature S (B ω q.1)) (torusProj q.2))
        (Ioc 0 1 ×ˢ univ))
    (hΨc : ∀ ω, ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => Ψ ω q.1 (torusProj q.2))
      (Ioc 0 1 ×ˢ univ))
    (hFm : ∀ s x j k, Measurable fun ω => curvature S (B ω s) x j k)
    (hDm : ∀ i s x j k, Measurable fun ω =>
      covDTwoForm S.bracket (B ω s) i (curvature S (B ω s)) x j k)
    (hΨm : ∀ s x, Measurable fun ω => Ψ ω s x) :
    Measurable fun ω => gaugeInvNormOf S κ (B ω) (Ψ ω) :=
  measurable_gaugeInvNormOf_of_continuous S κ
    (fun ω => continuous_torusLift_slab (f := fun s x => curvature S (B ω s) x) (hFc ω))
    (fun ω i => continuous_torusLift_slab
      (f := fun s x => covDTwoForm S.bracket (B ω s) i (curvature S (B ω s)) x) (hDc ω i))
    (fun ω => continuous_torusLift_slab (f := Ψ ω) (hΨc ω)) hFm hDm hΨm

/-! ## Measurable curvature derivatives of sample fields -/

/-- A derivative at zero is the limit of measurable slopes over the increments `1/(m+1)`. -/
theorem measurable_deriv_zero_of_differentiableAt {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {u : Ω → ℝ → E}
    (hu : ∀ t, Measurable fun ω => u ω t) (hd : ∀ ω, DifferentiableAt ℝ (u ω) 0) :
    Measurable fun ω => deriv (u ω) 0 := by
  let δ (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun m => mem_compl_singleton_iff.mpr
        (show 0 < δ m by dsimp [δ]; positivity).ne'⟩
  refine measurable_of_tendsto_metrizable
    (f := fun m ω => (δ m)⁻¹ • (u ω (δ m) - u ω 0))
    (fun m => ((hu (δ m)).sub (hu 0)).const_smul _) (tendsto_pi_nhds.2 fun ω => ?_)
  simpa only [zero_add, slope_def_field, sub_zero, Function.comp_def] using
    (hd ω).hasDerivAt.tendsto_slope_zero.comp hδ

/-- A torus coordinate derivative at a fixed point is measurable in the sample. -/
theorem measurable_torusPartial {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : Ω → Torus2 → E} (hf : ∀ y, Measurable fun ω => f ω y)
    (hd : ∀ ω, Differentiable ℝ (f ω ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    Measurable fun ω => torusPartial j (f ω) x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let w : Fin 2 → ℝ := Pi.single j 1
  let u (ω : Ω) (t : ℝ) := f ω (torusProj (y + t • w))
  have hu (ω : Ω) : HasDerivAt (u ω) (fderiv ℝ (f ω ∘ torusProj) y w) 0 := by
    have hline : HasDerivAt (fun t : ℝ => y + t • w) w 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
    have hspace : HasFDerivAt (f ω ∘ torusProj)
        (fderiv ℝ (f ω ∘ torusProj) y) (y + (0 : ℝ) • w) := by
      simpa only [zero_smul, add_zero] using (hd ω y).hasFDerivAt
    exact hspace.comp_hasDerivAt 0 hline
  have hEq : (fun ω => torusPartial j (f ω) (torusProj y)) = fun ω => deriv (u ω) 0 := by
    funext ω
    rw [torusPartial_torusProj (hd ω y) j, (hu ω).deriv]
  rw [hEq]
  exact measurable_deriv_zero_of_differentiableAt (fun t => hf _)
    (fun ω => (hu ω).differentiableAt)

private theorem measurable_bracket_apply {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝔤] [BorelSpace 𝔤] (S : YMHSetting n 𝔤 V) {a b : Ω → 𝔤}
    (ha : Measurable a) (hb : Measurable b) : Measurable fun ω => S.bracket (a ω) (b ω) := by
  have hc : Continuous fun p : 𝔤 × 𝔤 => S.bracket p.1 p.2 :=
    (S.bracket.toContinuousBilinearMap.continuous.comp continuous_fst).clm_apply continuous_snd
  exact hc.measurable.comp (ha.prodMk hb)

/-- The curvature components at a fixed point are measurable in the sample. -/
theorem measurable_curvature_apply {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝔤] [BorelSpace 𝔤] (S : YMHSetting n 𝔤 V)
    {A : Ω → Torus2 → OneFormVal 𝔤} (hAm : ∀ x k, Measurable fun ω => A ω x k)
    (hAd : ∀ ω, Differentiable ℝ (A ω ∘ torusProj)) (x : Torus2) (j k : Fin 2) :
    Measurable fun ω => curvature S (A ω) x j k := by
  have hcomp (ω : Ω) (l : Fin 2) : Differentiable ℝ ((fun y => A ω y l) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) l).differentiable.comp (hAd ω)
  change Measurable fun ω => torusPartial j (fun y => A ω y k) x -
    torusPartial k (fun y => A ω y j) x + S.bracket (A ω x j) (A ω x k)
  exact ((measurable_torusPartial (f := fun ω y => A ω y k) (fun y => hAm y k)
      (fun ω => hcomp ω k) j x).sub
    (measurable_torusPartial (f := fun ω y => A ω y j) (fun y => hAm y j)
      (fun ω => hcomp ω j) k x)).add
    (measurable_bracket_apply S (hAm x j) (hAm x k))

/-- The components of `∇_A F_A` are measurable for samplewise C² spatial lifts. -/
theorem measurable_covDTwoForm_curvature_apply {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝔤] [BorelSpace 𝔤] (S : YMHSetting n 𝔤 V)
    {A : Ω → Torus2 → OneFormVal 𝔤} (hAm : ∀ x k, Measurable fun ω => A ω x k)
    (hAd : ∀ ω, ContDiff ℝ 2 (A ω ∘ torusProj)) (i : Fin 2) (x : Torus2) (j k : Fin 2) :
    Measurable fun ω => covDTwoForm S.bracket (A ω) i (curvature S (A ω)) x j k := by
  have hF (y : Torus2) : Measurable fun ω => curvature S (A ω) y j k :=
    measurable_curvature_apply S hAm (fun ω => (hAd ω).differentiable (by simp)) y j k
  have hFd (ω : Ω) : Differentiable ℝ ((fun y => curvature S (A ω) y j k) ∘ torusProj) := by
    have h := contDiff_curvature S (A := A ω) (m := 1)
      (by simpa only [one_add_one_eq_two] using hAd ω) j k
    exact h.differentiable (by simp)
  change Measurable fun ω => torusPartial i (fun y => curvature S (A ω) y j k) x +
    S.bracket (A ω x i) (curvature S (A ω) x j k)
  exact (measurable_torusPartial (f := fun ω y => curvature S (A ω) y j k) hF hFd i x).add
    (measurable_bracket_apply S (hAm x i) (hF x))

/-- Pointwise sample measurability and smooth representative lifts on the positive slab
give measurability of the gauge-invariant norm evaluated on those representatives. -/
theorem measurable_gaugeInvNormOf_of_contDiffOn_torusLift {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝔤] [BorelSpace 𝔤] [MeasurableSpace V] [BorelSpace V]
    (S : YMHSetting n 𝔤 V) (κ : ℝ)
    {B : Ω → ℝ → Torus2 → OneFormVal 𝔤} {Ψ : Ω → ℝ → Torus2 → V}
    (hB : ∀ ω, ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => B ω p.1 (torusProj p.2))
      (Ioc 0 1 ×ˢ univ))
    (hΨ : ∀ ω, ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => Ψ ω p.1 (torusProj p.2))
      (Ioc 0 1 ×ˢ univ))
    (hBm : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x j, Measurable fun ω => B ω s x j)
    (hΨm : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x, Measurable fun ω => Ψ ω s x) :
    Measurable fun ω => gaugeInvNormOf S κ (B ω) (Ψ ω) := by
  let J := Ioc (0 : ℝ) 1 ×ˢ (univ : Set (Fin 2 → ℝ))
  have hb (ω : Ω) (j : Fin 2) :
      ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => B ω p.1 (torusProj p.2) j) J :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn (hB ω)
  have hD (ω : Ω) (j k : Fin 2) : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) =>
      torusPartial j (fun x => B ω p.1 x k) (torusProj p.2)) J :=
    contDiffOn_torusPartial_Ioc (f := fun s x => B ω s x k) (m := 1)
      (by simpa only [one_add_one_eq_two] using hb ω k) j
  have hF (ω : Ω) (j k : Fin 2) : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) =>
      curvature S (B ω p.1) (torusProj p.2) j k) J := by
    have hBj := (hb ω j).of_le (m := 1) (by decide)
    have hBk := (hb ω k).of_le (m := 1) (by decide)
    exact ((hD ω j k).sub (hD ω k j)).add
      ((S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn hBj).clm_apply hBk)
  have hDF (ω : Ω) (i j k : Fin 2) : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      covDTwoForm S.bracket (B ω p.1) i (curvature S (B ω p.1)) (torusProj p.2) j k) J := by
    have hpartial := (contDiffOn_torusPartial_Ioc
      (f := fun s x => curvature S (B ω s) x j k) (m := 0)
      (by simpa only [zero_add] using hF ω j k) i).continuousOn
    exact hpartial.add ((S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn
      (hb ω i).continuousOn).clm_apply (hF ω j k).continuousOn)
  have hSlice (ω : Ω) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
      ContDiff ℝ 2 (B ω s ∘ torusProj) := contDiff_torus_slice (hB ω) hs
  refine measurable_gaugeInvNormOf_of_continuous_Ioc S κ ?_ ?_
    (fun ω => continuous_torusLift_slab (f := Ψ ω) (hΨ ω)) ?_ ?_ hΨm
  · intro ω
    exact continuous_torusLift_slab (f := fun s x => curvature S (B ω s) x)
      (continuousOn_pi.mpr fun j => continuousOn_pi.mpr fun k => (hF ω j k).continuousOn)
  · intro ω i
    exact continuous_torusLift_slab
      (f := fun s x => covDTwoForm S.bracket (B ω s) i (curvature S (B ω s)) x)
      (continuousOn_pi.mpr fun j => continuousOn_pi.mpr fun k => hDF ω i j k)
  · exact fun s hs => measurable_curvature_apply S (hBm s hs)
      (fun ω => (hSlice ω hs).differentiable (by simp))
  · exact fun i s hs => measurable_covDTwoForm_curvature_apply S (hBm s hs)
      (fun ω => hSlice ω hs) i

private theorem curvNorm_zero_le_of_weighted_curvature (S : YMHSetting n 𝔤 V)
    {κ A : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hA : 0 ≤ A)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hF : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x,
      s ^ ((1 + κ) / 2) * ‖curvature S (B s) x 0 1‖ ≤ A) :
    curvNorm S B (fun r => curvature S (B r)) 0 1 0 ≤ ENNReal.ofReal (6 * A) := by
  have hFlat : curvature S (0 : Torus2 → OneFormVal 𝔤) = 0 := by
    funext x i j
    simp [curvature, torusPartial]
  have hFlatNorm : curvNorm S 0 0 0 1 0 = 0 := by
    have hW (c t : ℝ) : weightedTwoFormSup S 0 0 [] c 0 t = 0 := by
      simp [weightedTwoFormSup, twoFormDerivativeWord, covariantDerivativeWord, twoFormNorm]
    simp [curvNorm, show covariantDerivativeWords 0 = [[]] from rfl, hW]
  have h := curvNorm_curvature_zero_le_add_of_pointwise_le
    (B := (0 : ℝ → Torus2 → OneFormVal 𝔤)) (B' := B) (a := 1) (K := A)
    S hκ hκ' zero_lt_one zero_le_one hA (isYMFlowOn_zero S (Icc 0 1)) (by
      intro s hs x
      simp only [Pi.zero_apply, hFlat, norm_zero, zero_add, one_mul]
      rw [Real.rpow_neg hs.1.le, ← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hs.1 _)).2 (by
        rw [mul_comm]
        exact hF s hs x))
  simpa only [Pi.zero_apply, hFlat, ← Pi.zero_def, hFlatNorm, zero_add, mul_one,
    Real.one_rpow] using h

/-- The weighted curvature value and Higgs profile control the frozen norm
quantity on the unit slab. The curvature derivative is estimated by restarting
the actual curvature equation at half the evaluation time (TeX L15383–15395). -/
theorem exists_gaugeInvNormOf_le_of_weighted_curvature_and_higgs (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ A H : ℝ} (_hκ : 0 < κ) (_hκ' : κ < 1 / 2) (_hA : 0 ≤ A)
      {B : ℝ → Torus2 → OneFormVal 𝔤} {Ψ : ℝ → Torus2 → V},
      IsYMFlowOn S (Ioc 0 1) B →
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ x, s ^ ((1 + κ) / 2) * ‖curvature S (B s) x 0 1‖ ≤ A) →
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ x, s ^ (κ / 2) * ‖Ψ s x‖ ≤ H) →
      let D := ENNReal.ofReal C * (1 + ENNReal.ofReal (6 * A)) * ENNReal.ofReal (2 * A)
      gaugeInvNormOf S κ B Ψ ≤ ENNReal.ofReal A + (D + D) + ENNReal.ofReal H := by
  obtain ⟨C, hC, hMidpoint⟩ := exists_ofReal_sqrt_pow_mul_twoFormNorm_curvature_midpoint_le S 1
  refine ⟨C, hC, ?_⟩
  intro κ A H hκ hκ' hA B Ψ hFlow hF hΨ D
  have hCurv := curvNorm_zero_le_of_weighted_curvature S hκ hκ' hA hF
  let w := (1 + κ) / 2
  have hTwo : (2 : ℝ) ^ w ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
        (by norm_num) (by change (1 + κ) / 2 ≤ 1; linarith)
      _ = 2 := Real.rpow_one _
  unfold gaugeInvNormOf
  refine iSup₂_le fun s hs => ?_
  have hhalf : s / 2 ∈ Ioc (0 : ℝ) 1 := ⟨half_pos hs.1, (half_lt_self hs.1).le.trans hs.2⟩
  have hScale : s ^ w = (2 : ℝ) ^ w * (s / 2) ^ w := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hhalf.1.le]
    congr 1
    ring
  have hMidSup : ENNReal.ofReal (s ^ w) *
      ENNReal.ofReal (⨆ y : Torus2, ‖curvature S (B (s / 2)) y 0 1‖) ≤
        ENNReal.ofReal (2 * A) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_iSup_of_nonneg (Real.rpow_nonneg hs.1.le _)]
    refine ciSup_le fun y => ?_
    rw [hScale, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hF _ hhalf y) (Real.rpow_nonneg (by norm_num) _)).trans
      (mul_le_mul_of_nonneg_right hTwo hA)
  have hWeight (a : ℝ) : ENNReal.ofReal (s ^ (κ / 2)) * ENNReal.ofReal (s ^ a) =
      ENNReal.ofReal (s ^ (κ / 2 + a)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), Real.rpow_add hs.1]
  have hWeightF : ENNReal.ofReal (s ^ (κ / 2)) * ENNReal.ofReal (s ^ (1 / 2 : ℝ)) =
      ENNReal.ofReal (s ^ w) := by
    rw [hWeight, show κ / 2 + 1 / 2 = w by dsimp only [w]; ring]
  have hWeightD : ENNReal.ofReal (s ^ (κ / 2)) * ENNReal.ofReal s =
      ENNReal.ofReal (s ^ ((2 + κ) / 2)) := by
    calc
      _ = ENNReal.ofReal (s ^ (κ / 2)) * ENNReal.ofReal (s ^ (1 : ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [hWeight, show κ / 2 + 1 = (2 + κ) / 2 by ring]
  have hScaleD : s ^ w * Real.sqrt s = s ^ ((2 + κ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs.1,
      show w + 1 / 2 = (2 + κ) / 2 by dsimp only [w]; ring]
  have hGrad (i : Fin 2) : ENNReal.ofReal (s ^ ((2 + κ) / 2)) *
      (⨆ x : Torus2, ENNReal.ofReal
        (twoFormNorm (covDTwoForm S.bracket (B s) i (curvature S (B s)) x))) ≤ D := by
    rw [ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    let d := twoFormNorm (covDTwoForm S.bracket (B s) i (curvature S (B s)) x)
    let X := curvNorm S B (fun r => curvature S (B r)) 0 1 0
    let f := ENNReal.ofReal (⨆ y : Torus2, ‖curvature S (B (s / 2)) y 0 1‖)
    have hWord :
        twoFormDerivativeWord S B (fun r => curvature S (B r)) [i] s x =
          covDTwoForm S.bracket (B s) i (curvature S (B s)) x := rfl
    have hMid : ENNReal.ofReal (Real.sqrt s * d) ≤ ENNReal.ofReal C * (1 + X) * f := by
      simpa only [pow_one, Nat.sub_self, hWord] using
        hMidpoint (T := 1) le_rfl hFlow s hs [i] rfl x
    calc
      _ = ENNReal.ofReal (s ^ ((2 + κ) / 2) * d) :=
        (ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _)).symm
      _ = ENNReal.ofReal (s ^ w) * ENNReal.ofReal (Real.sqrt s * d) := by
        rw [← hScaleD, mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _)]
      _ ≤ ENNReal.ofReal (s ^ w) * (ENNReal.ofReal C * (1 + X) * f) :=
        mul_le_mul' le_rfl hMid
      _ = ENNReal.ofReal C * (1 + X) * (ENNReal.ofReal (s ^ w) * f) := by ac_rfl
      _ ≤ D := mul_le_mul' (mul_le_mul' le_rfl (add_le_add le_rfl hCurv)) hMidSup
  rw [mul_add, mul_add, ← mul_assoc, hWeightF, ← mul_assoc, hWeightD, Fin.sum_univ_two, mul_add]
  refine add_le_add (add_le_add ?_ (add_le_add (hGrad 0) (hGrad 1))) ?_
  · rw [ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), twoFormNorm_curvature_eq_norm]
    exact ENNReal.ofReal_le_ofReal (hF s hs x)
  · rw [ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _)]
    exact ENNReal.ofReal_le_ofReal (hΨ s hs x)

/-- The unit-slab weighted profiles of an admissible gauge witness bound the
frozen gauge-invariant norm, with no separate derivative profile bound. -/
theorem exists_gaugeInvNorm_le_of_weighted_curvature_and_higgs_witness
    (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ A H : ℝ} (_hκ : 0 < κ) (_hκ' : κ < 1 / 2) (_hA : 0 ≤ A)
      {A₀ A' : TestDual (OneFormVal 𝔤)} {Φ₀ Φ' : TestDual V} {g : Torus2 → S.G}
      {B : ℝ → Torus2 → OneFormVal 𝔤} {Ψ : ℝ → Torus2 → V},
      IsGaugeInvNormWitness S κ A₀ Φ₀ g A' Φ' B Ψ →
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ x, s ^ ((1 + κ) / 2) * ‖curvature S (B s) x 0 1‖ ≤ A) →
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ x, s ^ (κ / 2) * ‖Ψ s x‖ ≤ H) →
      let D := ENNReal.ofReal C * (1 + ENNReal.ofReal (6 * A)) * ENNReal.ofReal (2 * A)
      gaugeInvNorm S κ A₀ Φ₀ ≤ ENNReal.ofReal A + (D + D) + ENNReal.ofReal H := by
  obtain ⟨C, hC, hBound⟩ := exists_gaugeInvNormOf_le_of_weighted_curvature_and_higgs S
  refine ⟨C, hC, ?_⟩
  intro κ A H hκ hκ' hA A₀ A' Φ₀ Φ' g B Ψ hw hF hΨ D
  have hle : gaugeInvNorm S κ A₀ Φ₀ ≤ gaugeInvNormOf S κ B Ψ := by
    unfold gaugeInvNorm
    exact iInf_le_of_le g (iInf_le_of_le A' (iInf_le_of_le Φ'
      (iInf_le_of_le B (iInf_le_of_le Ψ (iInf_le _ hw)))))
  exact hle.trans (hBound hκ hκ' hA hw.2.2.2.1.1.2.1 hF hΨ)

/-- A witness evaluates the frozen gauge-invariant norm. -/
theorem gaugeInvNorm_eq_gaugeInvNormOf_of_witness
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    {A₀ : TestDual (OneFormVal 𝔤)} {Φ₀ : TestDual V} (hA₀ : A₀ ∈ negHolderSpace (-κ))
    (hΦ₀ : Φ₀ ∈ negHolderSpace (-κ)) {g : Torus2 → S.G}
    {A : TestDual (OneFormVal 𝔤)} {Φ : TestDual V}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {Ψ : ℝ → Torus2 → V}
    (hw : IsGaugeInvNormWitness S κ A₀ Φ₀ g A Φ B Ψ) :
    gaugeInvNorm S κ A₀ Φ₀ = gaugeInvNormOf S κ B Ψ := by
  unfold gaugeInvNorm
  apply le_antisymm
  · exact iInf_le_of_le g (iInf_le_of_le A (iInf_le_of_le Φ
      (iInf_le_of_le B (iInf_le_of_le Ψ (iInf_le _ hw)))))
  · refine le_iInf fun g' => le_iInf fun A' => le_iInf fun Φ' =>
      le_iInf fun B' => le_iInf fun Ψ' => le_iInf fun hw' => ?_
    exact ((gaugeInvNorm_wellDefined S hκ hκ' hA₀ hΦ₀).2
      g A Φ B Ψ g' A' Φ' B' Ψ' hw hw').le

/-- The time-one weighted bounds on curvature, its divergence and the scalar
propagation make the gauge norm quantity finite. -/
theorem gaugeInvNormOf_lt_top_of_initialClassFlow
    (S : YMHSetting n 𝔤 V) {κ : ℝ}
    {A : TestDual (OneFormVal 𝔤)} {Φ : TestDual V}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {Ψ : ℝ → Torus2 → V}
    (hB : IsInitialClassFlow S κ 1 A B)
    (hΨ : IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ 1 B Φ Ψ) :
    gaugeInvNormOf S κ B Ψ < ⊤ := by
  obtain ⟨CF, hF⟩ := hB.2.1
  obtain ⟨CD, hD⟩ := hB.2.2
  obtain ⟨CΨ, hValue⟩ := hΨ.2.2
  have hGrad (s : ℝ) (hs : s ∈ Ioc 0 1) (i : Fin 2) (x : Torus2) :
      s ^ ((2 + κ) / 2) * twoFormNorm (covDTwoForm S.bracket (B s) i (curvature S (B s)) x)
        ≤ CD := by
    rw [twoFormNorm_covDTwoForm_curvature_eq_norm]
    refine (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hs.1.le _)).trans (hD s hs x)
    fin_cases i
    · have h := PiLp.norm_apply_le (covDivCurvature S (B s) x) 1
      rwa [covDivCurvature_apply_one, norm_neg] at h
    · have h := PiLp.norm_apply_le (covDivCurvature S (B s) x) 0
      rwa [covDivCurvature_apply_zero] at h
  refine lt_of_le_of_lt ?_ (show ENNReal.ofReal CF + (ENNReal.ofReal CD + ENNReal.ofReal CD) +
    ENNReal.ofReal CΨ < ⊤ by simp)
  unfold gaugeInvNormOf
  refine iSup₂_le fun s hs => ?_
  have hWeight (a : ℝ) : ENNReal.ofReal (s ^ (κ / 2)) * ENNReal.ofReal (s ^ a) =
      ENNReal.ofReal (s ^ (κ / 2 + a)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), Real.rpow_add hs.1]
  have hWeightF : ENNReal.ofReal (s ^ (κ / 2)) * ENNReal.ofReal (s ^ (1 / 2 : ℝ)) =
      ENNReal.ofReal (s ^ ((1 + κ) / 2)) := by
    rw [hWeight, show κ / 2 + 1 / 2 = (1 + κ) / 2 by ring]
  have hWeightD : ENNReal.ofReal (s ^ (κ / 2)) * ENNReal.ofReal s =
      ENNReal.ofReal (s ^ ((2 + κ) / 2)) := by
    calc
      _ = ENNReal.ofReal (s ^ (κ / 2)) * ENNReal.ofReal (s ^ (1 : ℝ)) := by
        rw [Real.rpow_one]
      _ = _ := by rw [hWeight, show κ / 2 + 1 = (2 + κ) / 2 by ring]
  have hGradSup (i : Fin 2) :
      ENNReal.ofReal (s ^ ((2 + κ) / 2)) *
        (⨆ x : Torus2, ENNReal.ofReal
          (twoFormNorm (covDTwoForm S.bracket (B s) i (curvature S (B s)) x))) ≤
        ENNReal.ofReal CD := by
    rw [ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _)]
    exact ENNReal.ofReal_le_ofReal (hGrad s hs i x)
  rw [mul_add, mul_add, ← mul_assoc, hWeightF, ← mul_assoc, hWeightD, Fin.sum_univ_two, mul_add]
  refine add_le_add (add_le_add ?_ (add_le_add (hGradSup 0) (hGradSup 1))) ?_
  · rw [ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _)]
    exact ENNReal.ofReal_le_ofReal (hF s hs x)
  · rw [ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _)]
    exact ENNReal.ofReal_le_ofReal (hValue s hs x)

/-- Little negative Hölder data have finite frozen gauge-invariant norm. -/
theorem gaugeInvNorm_lt_top (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    {A₀ : TestDual (OneFormVal 𝔤)} {Φ₀ : TestDual V}
    (hA₀ : A₀ ∈ negHolderSpace (-κ)) (hΦ₀ : Φ₀ ∈ negHolderSpace (-κ)) :
    gaugeInvNorm S κ A₀ Φ₀ < ⊤ := by
  obtain ⟨_, _, _, _, _, hw⟩ := (gaugeInvNorm_wellDefined S hκ hκ' hA₀ hΦ₀).1
  rw [gaugeInvNorm_eq_gaugeInvNormOf_of_witness S hκ hκ' hA₀ hΦ₀ hw]
  exact gaugeInvNormOf_lt_top_of_initialClassFlow S hw.2.2.2.1 hw.2.2.2.2

/-- A measurable norm representative carried by an almost-sure family of
witnesses yields measurability of the frozen gauge-invariant norm. -/
theorem aemeasurable_gaugeInvNorm_of_witness
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    {A₀ : Ω → TestDual (OneFormVal 𝔤)} {Φ₀ : Ω → TestDual V}
    {B : Ω → ℝ → Torus2 → OneFormVal 𝔤} {Ψ : Ω → ℝ → Torus2 → V}
    (hM : AEMeasurable (fun ω => gaugeInvNormOf S κ (B ω) (Ψ ω)) P)
    (hW : ∀ᵐ ω ∂P, A₀ ω ∈ negHolderSpace (-κ) ∧ Φ₀ ω ∈ negHolderSpace (-κ) ∧
      ∃ g A Φ, IsGaugeInvNormWitness S κ (A₀ ω) (Φ₀ ω) g A Φ (B ω) (Ψ ω)) :
    AEMeasurable (fun ω => gaugeInvNorm S κ (A₀ ω) (Φ₀ ω)) P := by
  apply hM.congr
  filter_upwards [hW] with ω hw
  obtain ⟨hA, hΦ, g, A, Φ, h⟩ := hw
  exact (gaugeInvNorm_eq_gaugeInvNormOf_of_witness S hκ hκ' hA hΦ h).symm

/-- Internal (#104, TeX L15418–15430 and L15472–15478). At a positive shift the
background is smooth on the closed slab and its curvature supremum decreases.
The shifted order-two perturbation factor is controlled by the unshifted
Gronwall factor and order-zero curvature norm. -/
theorem exists_gronwallPertLoss_shift_le_of_isYMFlowOn
    (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {C₀ a T : ℝ}, 0 ≤ C₀ → 0 < a → 0 < T → T ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 (a + T)) B →
      let B' := fun t => B (a + t)
      let F := fun t => curvature S (B t)
      IsYMFlowOn S (Icc 0 T) B' ∧
        (∀ r ∈ Ioc 0 T,
          (⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (curvature S (B' r) x))) ≤
            ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (F r x))) ∧
        gronwallPertLoss S C₀ T B' 2 ≤ ENNReal.ofReal C *
          (gronwallFactor C₀ F 0 T * (1 + curvNorm S B F 0 T 0) ^ (100 : ℕ)) := by
  obtain ⟨D, hD, hHigher⟩ := exists_curvNorm_curvature_le_factorial S 2
  refine ⟨(1 + 2 * D) ^ 2, by positivity, ?_⟩
  intro C₀ a T hC₀ ha hT hT₁ B hB B' F
  have hFlow : IsYMFlowOn S (Icc 0 T) B' := by
    refine ⟨hB.1.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun q hq => ⟨⟨add_pos_of_pos_of_nonneg ha hq.1.1, add_le_add_right hq.1.2 a⟩, hq.2⟩),
      fun r hr x => ?_⟩
    rw [interior_Icc] at hr
    have hAr : a + r ∈ interior (Ioc (0 : ℝ) (a + T)) := by
      rw [interior_Ioc]
      exact ⟨add_pos ha hr.1, add_lt_add_right hr.2 a⟩
    simpa only [B', Function.comp_def, one_smul] using
      (hB.2 (a + r) hAr x).scomp r ((hasDerivAt_id r).const_add a)
  let F' := fun t => curvature S (B' t)
  have hAntitone := Proofs.antitoneOn_iSup_twoFormNorm_curvature_of_isYMFlowOn S hB
  have hSup (r : ℝ) (hr : r ∈ Ioc 0 T) :
      (⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (F' r x))) ≤
        ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (F r x)) :=
    hAntitone ⟨hr.1, hr.2.trans (le_add_of_nonneg_left ha.le)⟩
      ⟨add_pos ha hr.1, add_le_add_right hr.2 a⟩ (le_add_of_nonneg_left ha.le)
  refine ⟨hFlow, hSup, ?_⟩
  have hGr : gronwallFactor C₀ F' 0 T ≤ gronwallFactor C₀ F 0 T := by
    unfold gronwallFactor
    apply ennrealExpMul_mono_right hC₀
    rw [twoFormL1LinfNorm_eq_Ioc, twoFormL1LinfNorm_eq_Ioc]
    exact setLIntegral_mono' measurableSet_Ioc hSup
  have hW (r : ℝ) (hr : r ∈ Ioc 0 T) (b : ℝ) :
      weightedTwoFormSup S B' F' [] b 0 r ≤ weightedTwoFormSup S B F [] b 0 r := by
    simp only [weightedTwoFormSup]
    exact mul_le_mul' le_rfl (hSup r hr)
  have hZero : curvNorm S B' F' 0 T 0 ≤ curvNorm S B F 0 T 0 := by
    rw [curvNorm_eq_Ioc, curvNorm_eq_Ioc]
    simp only [zero_add, Finset.sum_range_one, covariantDerivativeWords, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    refine add_le_add (ENNReal.rpow_le_rpow (setLIntegral_mono' measurableSet_Ioc ?_) (by norm_num))
      (setLIntegral_mono' measurableSet_Ioc fun r hr => hW r hr _)
    exact fun r hr => ENNReal.rpow_le_rpow (hW r hr _) (by norm_num)
  let Z := curvNorm S B F 0 T 0
  have hOpen : IsYMFlowOn S (Ioc 0 T) B' :=
    ⟨hFlow.1.mono (prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun r hr => hFlow.2 r (interior_mono Ioc_subset_Icc_self hr)⟩
  have hH : curvNorm S B' F' 0 T 2 ≤ ENNReal.ofReal D * (Z + Z ^ (6 : ℕ)) := by
    have h := hHigher hT hT₁ hOpen
    exact h.trans (mul_le_mul' le_rfl (add_le_add hZero (pow_le_pow_left' hZero 6)))
  have hQ : 1 ≤ 1 + Z := le_self_add
  have hZ : Z ≤ 1 + Z := le_add_of_nonneg_left zero_le
  have hSix : Z + Z ^ (6 : ℕ) ≤ 2 * (1 + Z) ^ (6 : ℕ) := by
    rw [two_mul]
    exact add_le_add
      (hZ.trans (by
        simpa only [pow_one] using (pow_le_pow_right₀ hQ (show (1 : ℕ) ≤ 6 by decide))))
      (pow_le_pow_left' hZ 6)
  have hC : 1 + curvNorm S B' F' 0 T 2 ≤
      ENNReal.ofReal (1 + 2 * D) * (1 + Z) ^ (6 : ℕ) := by
    calc
      _ ≤ 1 + ENNReal.ofReal D * (2 * (1 + Z) ^ (6 : ℕ)) :=
        add_le_add le_rfl (hH.trans (mul_le_mul' le_rfl hSix))
      _ ≤ (1 + 2 * ENNReal.ofReal D) * (1 + Z) ^ (6 : ℕ) := by
        rw [add_mul, one_mul]
        refine add_le_add (one_le_pow₀ hQ) ?_
        exact le_of_eq (by ac_rfl)
      _ = _ := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity),
          ENNReal.ofReal_one, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  unfold gronwallPertLoss
  calc
    _ ≤ gronwallFactor C₀ F 0 T *
        (ENNReal.ofReal (1 + 2 * D) * (1 + Z) ^ (6 : ℕ)) ^ (2 : ℕ) :=
      mul_le_mul' hGr (pow_le_pow_left' hC 2)
    _ = ENNReal.ofReal ((1 + 2 * D) ^ (2 : ℕ)) *
        (gronwallFactor C₀ F 0 T * (1 + Z) ^ (12 : ℕ)) := by
      rw [mul_pow, ← pow_mul, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 1 + 2 * D)]
      ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_right₀ hQ (by decide)))

/-- Internal (#104, TeX L15456–15466). A perturbation of the shifted background
produces the short connection witness in its initial gauge. The input heat-jet
bound and unshifted Gronwall cap suffice for smallness on the shifted slab. -/
theorem exists_initialClassFlow_after_shift_of_perturbation_bound
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧
      ∀ {C₀ a T M K : ℝ}, 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
        0 < a → 0 < T → T ≤ 1 → 1 ≤ K →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 (a + T)) B →
      ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
      let B' := fun r => B (a + r)
      let F := fun r => curvature S (B r)
      covariantHeatJetOrderTwoNormCurv S κ (-κ) T B' u₀ ≤ ENNReal.ofReal K →
      gronwallFactor C₀ F 0 T * (1 + curvNorm S B F 0 T 0) ^ (100 : ℕ) ≤ ENNReal.ofReal M →
      C * M * T ^ ((1 - κ) / 2) * K ≤ c₀ →
      ∃ (g : Torus2 → S.G) (B₀ : C(Torus2, OneFormVal 𝔤))
        (A : TestDual (OneFormVal 𝔤)) (B_g : ℝ → Torus2 → OneFormVal 𝔤),
        ⇑B₀ = B a ∧ IsHolderGauge S (1 - κ) g ∧
        IsGaugeActionConn S κ g (torusContinuousTestDual B₀ + u₀) A ∧
        IsInitialClassFlow S κ T A B_g ∧
        ∀ {C_F : ℝ},
          (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
            t ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B t) x) ≤ C_F) →
          ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
            t ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B_g t) x) ≤
              C_F + (2 + ‖S.bracket.toContinuousBilinearMap‖) * (2 * K) := by
  obtain ⟨C, hC, hShift⟩ := exists_gronwallPertLoss_shift_le_of_isYMFlowOn S
  obtain ⟨c₀, hc₀, hc₁, hSolve⟩ := S.exists_isInitialClassFlow_on_admissible_horizon hκ hκ'
  refine ⟨C, c₀, hC, hc₀, hc₁, ?_⟩
  intro C₀ a T M K hC₀ ha hT hT₁ hK B hB u₀ hu₀ B' F hJet hGr hSmall
  have hC₀' : 0 ≤ C₀ := (by positivity : 0 ≤ 108 * ‖S.bracket.toContinuousBilinearMap‖).trans hC₀
  obtain ⟨hB', hSup, hPert⟩ := hShift hC₀' ha hT hT₁ hB
  have hM : 0 ≤ M := by
    have hLe : 1 ≤ ENNReal.ofReal M := calc
      _ ≤ gronwallFactor C₀ F 0 T * (1 + curvNorm S B F 0 T 0) ^ (100 : ℕ) := by
        simpa only [one_mul] using mul_le_mul'
          (one_le_gronwallFactor hC₀' F 0 T)
          (one_le_pow₀ (show (1 : ℝ≥0∞) ≤ 1 + curvNorm S B F 0 T 0 from le_self_add)
            (n := 100))
      _ ≤ _ := hGr
    exact (ENNReal.ofReal_pos.mp (zero_lt_one.trans_le hLe)).le
  have hReal : (gronwallPertLoss S C₀ T B' 2).toReal ≤ C * M := by
    have hBound : gronwallPertLoss S C₀ T B' 2 ≤ ENNReal.ofReal (C * M) :=
      hPert.trans ((mul_le_mul' le_rfl hGr).trans_eq (ENNReal.ofReal_mul hC.le).symm)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC.le hM))
  have hSmall' : (gronwallPertLoss S C₀ T B' 2).toReal * T ^ ((1 - κ) / 2) * K ≤ c₀ :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hReal (Real.rpow_nonneg hT.le _)) (zero_le_one.trans hK)).trans
        hSmall
  obtain ⟨g, u, B₀, A, hB₀, _, hg, hgA, hInit, hCurv⟩ :=
    hSolve hT hT₁ hB' hu₀ hC₀ hK hJet hSmall'
  let B_g (r : ℝ) := S.matrixGaugeActionConn (g r) (B' r + ⇑(u r))
  refine ⟨g 0, B₀, A, B_g, ?_, hg 0 ⟨le_rfl, hT.le⟩, hgA, hInit, ?_⟩
  · simpa only [B', add_zero] using hB₀
  intro C_F hF t ht x
  let w := (1 + κ) / 2
  have hWeight : 0 ≤ t ^ w := Real.rpow_nonneg ht.1.le _
  have hC_F : 0 ≤ C_F := (mul_nonneg hWeight (Real.sqrt_nonneg _)).trans (hF t ht x)
  have hShifted : t ^ w * ‖curvature S (B' t) x 0 1‖ ≤ C_F := by
    apply (ENNReal.ofReal_le_ofReal_iff hC_F).mp
    rw [ENNReal.ofReal_mul hWeight, ← twoFormNorm_curvature_eq_norm]
    refine (mul_le_mul' le_rfl ((le_iSup (fun z : Torus2 =>
      ENNReal.ofReal (twoFormNorm (curvature S (B' t) z))) x).trans (hSup t ht))).trans ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun z => ?_
    rw [← ENNReal.ofReal_mul hWeight]
    exact ENNReal.ofReal_le_ofReal (hF t ht z)
  rw [twoFormNorm_curvature_eq_norm]
  calc
    _ ≤ t ^ w * (‖curvature S (B' t) x 0 1‖ +
          (2 + ‖S.bracket.toContinuousBilinearMap‖) * ((2 * K) * t ^ (-w))) :=
      mul_le_mul_of_nonneg_left (hCurv t ht x) hWeight
    _ = t ^ w * ‖curvature S (B' t) x 0 1‖ +
          (2 + ‖S.bracket.toContinuousBilinearMap‖) * (2 * K) := by
      have hMul : t ^ w * t ^ (-w) = 1 := by
        rw [← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero]
      rw [mul_add]
      congr 1
      calc
        _ = ((2 + ‖S.bracket.toContinuousBilinearMap‖) * (2 * K)) *
            (t ^ w * t ^ (-w)) := by ring
        _ = _ := by rw [hMul, mul_one]
    _ ≤ _ := add_le_add hShifted le_rfl

open scoped Matrix.Norms.Elementwise in
/-- Internal (#104, TeX L15456–15482). The prescribed rough construction
gives the connection and Higgs witnesses in the same initial gauge. It
transfers the background scalar value cap with factor two and keeps the
explicit additive curvature error. -/
theorem exists_short_gauge_witness_of_admissible_heat_profile
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧
      ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
      ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
      ∀ {C₀ K : ℝ}, 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ → 1 ≤ K →
      covariantHeatJetOrderTwoNormCurv S κ (-κ) T B u₀ ≤ ENNReal.ofReal K →
      (gronwallPertLoss S C₀ T B 2).toReal * T ^ ((1 - κ) / 2) * K ≤ c₀ →
      ∀ {H₀ : TestDual V} {φ₀ : ℝ → Torus2 → V} {M : ℝ},
      let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
      IsCovHeatPropagation act κ T B H₀ φ₀ →
      (∀ t ∈ Ioc (0 : ℝ) T, ∀ x, t ^ (κ / 2) * ‖φ₀ t x‖ ≤ M) →
      ∃ (g : Torus2 → S.G) (B₀ : C(Torus2, OneFormVal 𝔤))
        (A : TestDual (OneFormVal 𝔤)) (H : TestDual V)
        (B_g : ℝ → Torus2 → OneFormVal 𝔤) (φ : ℝ → Torus2 → V),
        ⇑B₀ = B 0 ∧ IsHolderGauge S (1 - κ) g ∧
        IsGaugeActionConn S κ g (torusContinuousTestDual B₀ + u₀) A ∧
        IsGaugeActionHiggs S κ g H₀ H ∧ IsInitialClassFlow S κ T A B_g ∧
        IsCovHeatPropagation act κ T B_g H φ ∧
        (∀ t ∈ Ioc (0 : ℝ) T, ∀ x, t ^ (κ / 2) * ‖φ t x‖ ≤ 2 * M) ∧
        ∀ t ∈ Ioc (0 : ℝ) T, ∀ x,
          let w := (1 + κ) / 2
          t ^ w * twoFormNorm (curvature S (B_g t) x) ≤
            t ^ w * twoFormNorm (curvature S (B t) x) +
              (2 + ‖S.bracket.toContinuousBilinearMap‖) * (2 * K) := by
  obtain ⟨cSolve, _, _, hcSolve, hcSolve₁, _, _, hSolve⟩ :=
    S.exists_rough_yangMills_on_admissible_horizon_with_gauge_velocity hκ hκ'
  obtain ⟨_, cHeat, _, hcHeat, hCompare⟩ :=
    Proofs.exists_scalarHeat_gaugeInv_difference_le S hκ hκ'
  refine ⟨min cSolve (cHeat / 2), lt_min hcSolve (half_pos hcHeat),
    (min_le_left _ _).trans hcSolve₁, ?_⟩
  intro T hT hT₁ B hB u₀ hu₀ C₀ K hC₀ hK hJet hSmall H₀ φ₀ M act hφ₀ hProfile
  obtain ⟨_, u, g, B₀, Z, _, hu, hgSmooth, _, hgVel, hg, hgCont, hYM, hB₀, hZ,
    hGauge, hRep, _, hJets, _, _, hCurv, _, _⟩ :=
    hSolve hT hT₁ hB hu₀ hC₀ hK hJet (hSmall.trans (min_le_left _ _))
  let B_g (t : ℝ) := S.matrixGaugeActionConn (g t) (B t + ⇑(u t))
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hFlow : IsYMFlowFrom S κ T (Z 0) B_g := ⟨hT, hYM, Z, hZ, rfl, hRep⟩
  have hInitial := isInitialClassFlow_of_rough_curvature_comparison S hκ hT₁ hK₀
    hB hFlow (fun t ht x => (hCurv t ht).1 x)
  have hH₀ : H₀ ∈ negHolderSpace (-κ) := by
    obtain ⟨W, hW, hW₀, _⟩ := hφ₀.2.1
    rw [← hW₀]
    exact hW.1 0 ⟨le_rfl, hT.le⟩
  obtain ⟨H, hgH, hH⟩ := exists_isGaugeActionHiggs_and_mem_negHolderSpace S
    (hg 0 ⟨le_rfl, hT.le⟩) hH₀
  obtain ⟨φ, hφ, _⟩ := hInitial.exists_scalarPropagation_covHolderNorm_lt_top S hκ hκ' hT₁ hH
  have hOpen : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (prod_mono_left Ioc_subset_Icc_self),
      fun t ht => hB.2 t (interior_mono Ioc_subset_Icc_self ht)⟩
  obtain ⟨p, hp⟩ := (existsUnique_isCovHeatKernel_of_liftedEvolution S hT hOpen).1
  have hgLim :
      Tendsto (fun t => holderNormLtOne (1 - κ) (gaugeMatrix S (g 0) - gaugeMatrix S (g t)))
        (𝓝[Icc 0 T] 0) (𝓝 0) := by
    refine (hgCont 0 ⟨le_rfl, hT.le⟩).congr' (Filter.Eventually.of_forall fun t => ?_)
    rw [← holderNormLtOne_neg ⟨by linarith, by linarith⟩
      (gaugeMatrix S (g t) - gaugeMatrix S (g 0)), neg_sub]
  have hU (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) : ‖u t x‖ ≤ (2 * K) * t ^ (-(κ / 2)) := by
    rw [Real.rpow_neg ht.1.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos ht.1 _)).2 (by rw [mul_comm]; exact (hJets t ht x).1)
  have hDU (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) (j : Fin 2) :
      ‖covD S.bracket (B t) j (fun y => u t y j) x‖ ≤ (2 * K) * t ^ (-((1 + κ) / 2)) := by
    rw [Real.rpow_neg ht.1.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos ht.1 _)).2
      (by rw [mul_comm]; exact (hJets t ht x).2.1 j j)
  let F (t : ℝ) := curvature S (B t)
  let P := (gronwallPertLoss S C₀ T B 2).toReal
  let Q := 1 + (curvNorm S B F 0 T 1).toReal
  let b := (1 - κ) / 2
  have hC₀₀ : 0 ≤ C₀ := (by positivity : 0 ≤ 108 * ‖S.bracket.toContinuousBilinearMap‖).trans hC₀
  have h12 : curvNorm S B F 0 T 1 ≤ curvNorm S B F 0 T 2 :=
    curvNorm_mono_k S B F 0 T (by decide)
  have hFinite := ne_top_of_le_ne_top (curvNorm_ne_top_of_isYMFlowOn S hT hB) h12
  have hQP : Q ≤ P := by
    have hBound : 1 + curvNorm S B F 0 T 1 ≤ gronwallPertLoss S C₀ T B 2 := calc
      _ ≤ 1 + curvNorm S B F 0 T 2 := add_le_add le_rfl h12
      _ ≤ (1 + curvNorm S B F 0 T 2) ^ 2 := by
        rw [pow_two]
        exact le_mul_of_one_le_right bot_le le_self_add
      _ ≤ gronwallPertLoss S C₀ T B 2 :=
        le_mul_of_one_le_left bot_le (one_le_gronwallFactor hC₀₀ F 0 T)
    have hReal := ENNReal.toReal_mono (gronwallPertLoss_ne_top_of_isYMFlowOn S hT hB) hBound
    rwa [ENNReal.toReal_add ENNReal.one_ne_top hFinite, ENNReal.toReal_one] at hReal
  have hSmallHeat : Q * ((2 * K) * T ^ b) ≤ cHeat := calc
    _ ≤ P * ((2 * K) * T ^ b) := mul_le_mul_of_nonneg_right hQP (by positivity)
    _ = 2 * (P * T ^ b * K) := by ring
    _ ≤ 2 * (cHeat / 2) :=
      mul_le_mul_of_nonneg_left (hSmall.trans (min_le_right _ _)) (by norm_num)
    _ = cHeat := by ring
  have hM : 0 ≤ M :=
    (mul_nonneg (Real.rpow_nonneg hT.le _) (norm_nonneg _)).trans
      (hProfile T ⟨hT, le_rfl⟩ 0)
  have hHiggs := hCompare hT hT₁ hB hu hg hgSmooth hgLim hgVel hgH hφ hφ₀ hp
    (by positivity : 0 ≤ 2 * K) hM hU hDU hProfile hSmallHeat
  refine ⟨g 0, B₀, Z 0, H, B_g, φ, hB₀, hg 0 ⟨le_rfl, hT.le⟩, hGauge, hgH,
    hInitial, hφ, fun t ht x => (hHiggs t ht x).2, ?_⟩
  intro t ht x w
  have hWeight : 0 ≤ t ^ w := Real.rpow_nonneg ht.1.le _
  have hCancel : t ^ w * t ^ (-w) = 1 := by
    rw [← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero]
  rw [twoFormNorm_curvature_eq_norm, twoFormNorm_curvature_eq_norm]
  calc
    _ ≤ t ^ w * (‖curvature S (B t) x 0 1‖ +
          (2 + ‖S.bracket.toContinuousBilinearMap‖) * ((2 * K) * t ^ (-w))) :=
      mul_le_mul_of_nonneg_left ((hCurv t ht).1 x).1 hWeight
    _ = _ := by
      rw [mul_add]
      congr 1
      calc
        _ = ((2 + ‖S.bracket.toContinuousBilinearMap‖) * (2 * K)) * (t ^ w * t ^ (-w)) := by ring
        _ = _ := by rw [hCancel, mul_one]

/-- Internal (#104, TeX L15418–15482). Construct the paired short witness
from the shifted background while measuring the curvature and Gronwall
caps on the original background. -/
theorem exists_short_gauge_witness_after_shift_of_heat_profile
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c ≤ 1 ∧
      ∀ {C₀ a T G K : ℝ}, 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
      0 < a → 0 < T → T ≤ 1 → 1 ≤ K →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 (a + T)) B →
      ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
      ∀ {H₀ : TestDual V} {φ₀ : ℝ → Torus2 → V} {M : ℝ},
      let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
      let B' := fun t => B (a + t)
      let F := fun t => curvature S (B t)
      covariantHeatJetOrderTwoNormCurv S κ (-κ) T B' u₀ ≤ ENNReal.ofReal K →
      gronwallFactor C₀ F 0 T * (1 + curvNorm S B F 0 T 0) ^ (100 : ℕ) ≤ ENNReal.ofReal G →
      C * G * T ^ ((1 - κ) / 2) * K ≤ c →
      IsCovHeatPropagation act κ T B' H₀ φ₀ →
      (∀ t ∈ Ioc (0 : ℝ) T, ∀ x, t ^ (κ / 2) * ‖φ₀ t x‖ ≤ M) →
      ∃ (g : Torus2 → S.G) (B₀ : C(Torus2, OneFormVal 𝔤))
        (A : TestDual (OneFormVal 𝔤)) (H : TestDual V)
        (B_g : ℝ → Torus2 → OneFormVal 𝔤) (φ : ℝ → Torus2 → V),
        ⇑B₀ = B a ∧ IsHolderGauge S (1 - κ) g ∧
        IsGaugeActionConn S κ g (torusContinuousTestDual B₀ + u₀) A ∧
        IsGaugeActionHiggs S κ g H₀ H ∧ IsInitialClassFlow S κ T A B_g ∧
        IsCovHeatPropagation act κ T B_g H φ ∧
        (∀ t ∈ Ioc (0 : ℝ) T, ∀ x, t ^ (κ / 2) * ‖φ t x‖ ≤ 2 * M) ∧
        ∀ {C_F : ℝ},
          (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
            t ^ ((1 + κ) / 2) * twoFormNorm (F t x) ≤ C_F) →
          ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
            t ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B_g t) x) ≤
              C_F + (2 + ‖S.bracket.toContinuousBilinearMap‖) * (2 * K) := by
  obtain ⟨C, hC, hShift⟩ := exists_gronwallPertLoss_shift_le_of_isYMFlowOn S
  obtain ⟨c, hc, hc₁, hPair⟩ := exists_short_gauge_witness_of_admissible_heat_profile S hκ hκ'
  refine ⟨C, c, hC, hc, hc₁, ?_⟩
  intro C₀ a T G K hC₀ ha hT hT₁ hK B hB u₀ hu₀ H₀ φ₀ M act B' F hJet hGr hSmall hφ₀ hProfile
  have hC₀₀ : 0 ≤ C₀ := (by positivity : 0 ≤ 108 * ‖S.bracket.toContinuousBilinearMap‖).trans hC₀
  obtain ⟨hB', hSup, hPert⟩ := hShift hC₀₀ ha hT hT₁ hB
  have hG : 0 ≤ G := by
    have hOne : 1 ≤ ENNReal.ofReal G := calc
      _ ≤ gronwallFactor C₀ F 0 T * (1 + curvNorm S B F 0 T 0) ^ (100 : ℕ) := by
        simpa only [one_mul] using mul_le_mul' (one_le_gronwallFactor hC₀₀ F 0 T)
          (one_le_pow₀ (show (1 : ℝ≥0∞) ≤ 1 + curvNorm S B F 0 T 0 from le_self_add)
            (n := 100))
      _ ≤ _ := hGr
    exact (ENNReal.ofReal_pos.mp (zero_lt_one.trans_le hOne)).le
  have hBound : gronwallPertLoss S C₀ T B' 2 ≤ ENNReal.ofReal (C * G) :=
    hPert.trans ((mul_le_mul' le_rfl hGr).trans_eq (ENNReal.ofReal_mul hC.le).symm)
  have hReal : (gronwallPertLoss S C₀ T B' 2).toReal ≤ C * G :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC.le hG))
  have hSmall' : (gronwallPertLoss S C₀ T B' 2).toReal * T ^ ((1 - κ) / 2) * K ≤ c :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hReal (Real.rpow_nonneg hT.le _)) (zero_le_one.trans hK)).trans
        hSmall
  obtain ⟨g, B₀, A, H, B_g, φ, hB₀, hg, hgA, hgH, hInit, hφ, hCap, hCurv⟩ :=
    hPair hT hT₁ hB' hu₀ hC₀ hK hJet hSmall' hφ₀ hProfile
  refine ⟨g, B₀, A, H, B_g, φ, by simpa only [B', add_zero] using hB₀,
    hg, hgA, hgH, hInit, hφ, hCap, ?_⟩
  intro C_F hF t ht x
  let w := (1 + κ) / 2
  have hWeight : 0 ≤ t ^ w := Real.rpow_nonneg ht.1.le _
  have hC_F : 0 ≤ C_F := (mul_nonneg hWeight (Real.sqrt_nonneg _)).trans (hF t ht x)
  have hShifted : t ^ w * twoFormNorm (curvature S (B' t) x) ≤ C_F := by
    apply (ENNReal.ofReal_le_ofReal_iff hC_F).mp
    rw [ENNReal.ofReal_mul hWeight]
    refine (mul_le_mul' le_rfl ((le_iSup (fun z : Torus2 =>
      ENNReal.ofReal (twoFormNorm (curvature S (B' t) z))) x).trans (hSup t ht))).trans ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun z => ?_
    rw [← ENNReal.ofReal_mul hWeight]
    exact ENNReal.ofReal_le_ofReal (hF t ht z)
  exact (hCurv t ht x).trans (add_le_add hShifted le_rfl)

private theorem norm_scalarPropagation_le_of_slice_bound (S : YMHSetting n 𝔤 V)
    {κ U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {Φ₀ : TestDual V} {Ψ : ℝ → Torus2 → V}
    (hB : IsYMFlowOn S (Ioc 0 U) B)
    (hΨ : IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ U B Φ₀ Ψ)
    {s t M : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ U)
    (hM : ∀ x, ‖Ψ s x‖ ≤ M) (x : Torus2) : ‖Ψ t x‖ ≤ M := by
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  have hsub : Icc s t ⊆ Ioc 0 U := fun r hr => ⟨hs.trans_le hr.1, hr.2.trans ht⟩
  have hClass : IsClassicalSolOn (fun r => covLap act (B r)) (Icc s t) Ψ :=
    ⟨hΨ.1.1.mono (prod_mono hsub Subset.rfl), fun r hr => hΨ.1.2 r (interior_mono hsub hr)⟩
  obtain ⟨u, _, hu, huc⟩ := Proofs.kernel_bundle_classical hst hClass
  have hSmooth (r : ℝ) (hr : r ∈ Ioo s t) : ContDiff ℝ 1 (B r ∘ torusProj) :=
    (contDiff_torusLift_slice hB.1 (hsub (Ioo_subset_Icc_self hr))).of_le (by simp)
  have hdom := Proofs.norm_le_flatHeatEvolution_of_isClassicalSolOn_covLap
    act S.inner_rhoStar_left hst hSmooth huc x
  rw [congrFun (hu t ⟨hst, le_rfl⟩) x] at hdom
  refine hdom.trans ((Proofs.pointwise_flatHeat_mono _ (g := ContinuousMap.const Torus2 M)
    (fun y => ?_) x).trans_eq ?_)
  · change ‖u s y‖ ≤ M
    rw [congrFun (hu s ⟨le_rfl, hst⟩) y]
    exact hM y
  · rw [flatHeatEvolution_const, ContinuousMap.const_apply]

private theorem weighted_profile_bound_to_one {T a C : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1)
    (ha : 0 ≤ a) {f : ℝ → Torus2 → ℝ} (hf : ∀ s x, 0 ≤ f s x)
    (hShort : ∀ s ∈ Ioc 0 T, ∀ x, s ^ a * f s x ≤ C)
    (hTail : ∀ t ∈ Ioc T 1,
      (∀ x, f T x ≤ T ^ (-a) * C) → ∀ x, f t x ≤ T ^ (-a) * C) :
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, t ^ a * f t x ≤ T ^ (-a) * C := by
  have hC : 0 ≤ C :=
    (mul_nonneg (Real.rpow_nonneg hT.le _) (hf T 0)).trans (hShort T ⟨hT, le_rfl⟩ 0)
  have hScale := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT hT₁ (neg_nonpos.mpr ha)
  intro t ht x
  by_cases hle : t ≤ T
  · exact (hShort t ⟨ht.1, hle⟩ x).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hScale hC)
  · have hAtT (y : Torus2) : f T y ≤ T ^ (-a) * C := by
      calc
        f T y = T ^ (-a) * (T ^ a * f T y) := by
          rw [← mul_assoc, ← Real.rpow_add hT, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hShort T ⟨hT, le_rfl⟩ y)
          (Real.rpow_nonneg hT.le _)
    exact (mul_le_of_le_one_left (hf t x) (Real.rpow_le_one ht.1.le ht.2 ha)).trans
      (hTail t ⟨lt_of_not_ge hle, ht.2⟩ hAtT x)

/-- Internal (#104, TeX L15466–15470 and L15522–15527). Continue the
initial-class flow and scalar solution to the unit horizon. Both trajectories
agree on the short slab. The two weighted bounds have the stated inverse
powers of the short horizon. -/
theorem IsInitialClassFlow.exists_unit_extension_with_weighted_profiles
    (S : YMHSetting n 𝔤 V) {κ T : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT₁ : T ≤ 1)
    {A₀ : TestDual (OneFormVal 𝔤)} {Φ₀ : TestDual V}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {Ψ : ℝ → Torus2 → V}
    (hB : IsInitialClassFlow S κ T A₀ B)
    (hΨ : IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B Φ₀ Ψ)
    {C_F C_Ψ : ℝ}
    (hF : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      t ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B t) x) ≤ C_F)
    (hV : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2, t ^ (κ / 2) * ‖Ψ t x‖ ≤ C_Ψ) :
    ∃ (B' : ℝ → Torus2 → OneFormVal 𝔤) (Ψ' : ℝ → Torus2 → V),
      IsInitialClassFlow S κ 1 A₀ B' ∧
      IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ 1 B' Φ₀ Ψ' ∧
      covHolderNorm ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ (-κ) 1 B' Φ₀ < ⊤ ∧
      EqOn B' B (Ioc 0 T) ∧ EqOn Ψ' Ψ (Ioc 0 T) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : Torus2,
        t ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B' t) x) ≤
          T ^ (-((1 + κ) / 2)) * C_F) ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : Torus2, t ^ (κ / 2) * ‖Ψ' t x‖ ≤ T ^ (-(κ / 2)) * C_Ψ := by
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  have hT : 0 < T := hB.1.1
  have hΦ₀ : Φ₀ ∈ negHolderSpace (-κ) := by
    obtain ⟨w, hw, hw₀, _⟩ := hΨ.2.1
    rw [← hw₀]
    exact hw.1 0 ⟨le_rfl, hT.le⟩
  obtain ⟨B', hB', hAgreeB⟩ := hB.exists_extend S hκ hT₁
  obtain ⟨Ψ', hΨ', hNorm⟩ :=
    hB'.exists_scalarPropagation_covHolderNorm_lt_top S hκ hκ' le_rfl hΦ₀
  have hRest : IsPropagationFrom (fun r => covLap act (B' r)) κ T Φ₀ Ψ' :=
    isPropagationFrom_of_horizon_le hT₁ hΨ'
  have hShort : IsCovHeatPropagation act κ T B Φ₀ Ψ' := by
    refine ⟨⟨hRest.1.1, fun r hr x => ?_⟩, hRest.2⟩
    simpa only [hAgreeB (interior_subset hr)] using hRest.1.2 r hr x
  obtain ⟨Z, hZ, _, hZrep⟩ := hB.1.2.2
  have hAgreeΨ : EqOn Ψ' Ψ (Ioc 0 T) :=
    (existsUnique_isCovHeatPropagation S hκ hκ' hT hB.1.2.1 ⟨Z, hZ, hZrep⟩
      hB.2.1 hB.2.2 hΦ₀).2 Ψ' Ψ hShort hΨ
  have hFlow : IsYMFlowOn S (Ioc 0 1) B' := hB'.1.2.1
  refine ⟨B', Ψ', hB', hΨ', hNorm, hAgreeB, hAgreeΨ, ?_, ?_⟩
  · let f (t : ℝ) (x : Torus2) := twoFormNorm (curvature S (B' t) x)
    have hExponent : 0 ≤ (1 + κ) / 2 := div_nonneg (add_nonneg zero_le_one hκ.le) zero_le_two
    refine weighted_profile_bound_to_one hT hT₁ hExponent (f := f)
      (fun t x => Real.sqrt_nonneg _) (fun t ht x => ?_) (fun t ht hAtT x => ?_)
    · simpa only [f, hAgreeB ht] using hF t ht x
    · have hNonneg : 0 ≤ T ^ (-((1 + κ) / 2)) * C_F :=
        (Real.sqrt_nonneg _).trans (hAtT 0)
      have hMono := Proofs.antitoneOn_iSup_twoFormNorm_curvature_of_isYMFlowOn S hFlow
        ⟨hT, hT₁⟩ ⟨hT.trans ht.1, ht.2⟩ ht.1.le
      exact (ENNReal.ofReal_le_ofReal_iff hNonneg).mp
        ((le_iSup (fun y => ENNReal.ofReal (f t y)) x).trans
          (hMono.trans (iSup_le fun y => ENNReal.ofReal_le_ofReal (hAtT y))))
  · refine weighted_profile_bound_to_one hT hT₁ (div_nonneg hκ.le zero_le_two)
      (f := fun t x => ‖Ψ' t x‖)
      (fun _ _ => norm_nonneg _) (fun t ht x => ?_) (fun t ht hAtT x => ?_)
    · simpa only [hAgreeΨ ht] using hV t ht x
    · exact norm_scalarPropagation_le_of_slice_bound S hFlow hΨ' hT ht.1.le ht.2 hAtT x

/-- A short weighted witness in a fixed gauge bounds the time-one
gauge-invariant norm with the explicit loss in the short horizon. -/
theorem exists_gaugeInvNorm_le_of_short_weighted_witness
    (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ T : ℝ}, 0 < κ → κ < 1 / 2 → T ≤ 1 →
      ∀
      {A₀ A : TestDual (OneFormVal 𝔤)} {Φ₀ Φ : TestDual V} {g : Torus2 → S.G}
      {B : ℝ → Torus2 → OneFormVal 𝔤} {Ψ : ℝ → Torus2 → V},
      IsGaugeActionConn S κ g A₀ A → IsGaugeActionHiggs S κ g Φ₀ Φ →
      IsInitialClassFlow S κ T A B →
      IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B Φ Ψ →
      ∀ {C_F C_Ψ : ℝ}, 0 ≤ C_F →
      (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
        t ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B t) x) ≤ C_F) →
      (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2, t ^ (κ / 2) * ‖Ψ t x‖ ≤ C_Ψ) →
      let A_F := T ^ (-((1 + κ) / 2)) * C_F
      let A_Ψ := T ^ (-(κ / 2)) * C_Ψ
      let D := ENNReal.ofReal C * (1 + ENNReal.ofReal (6 * A_F)) * ENNReal.ofReal (2 * A_F)
      gaugeInvNorm S κ A₀ Φ₀ ≤ ENNReal.ofReal A_F + (D + D) + ENNReal.ofReal A_Ψ := by
  obtain ⟨C, hC, hBound⟩ := exists_gaugeInvNorm_le_of_weighted_curvature_and_higgs_witness S
  refine ⟨C, hC, ?_⟩
  intro κ T hκ hκ' hT₁ A₀ A Φ₀ Φ g B Ψ hgA hgΦ hB hΨ C_F C_Ψ hC_F hF hV
  obtain ⟨B', Ψ', hB', hΨ', hNorm, _, _, hF', hV'⟩ :=
    hB.exists_unit_extension_with_weighted_profiles S hκ hκ' hT₁ hΨ hF hV
  have hA : A ∈ negHolderSpace (-κ) := by
    obtain ⟨hT, _, W, hW, hW₀, _⟩ := hB'.1
    rw [← hW₀]
    exact hW.1 0 ⟨le_rfl, hT.le⟩
  have hΦ : Φ ∈ negHolderSpace (-κ) := by
    obtain ⟨w, hw, hw₀, _⟩ := hΨ'.2.1
    rw [← hw₀]
    exact hw.1 0 (by simp)
  have hw : IsGaugeInvNormWitness S κ A₀ Φ₀ g A Φ B' Ψ' :=
    ⟨hgA, hgΦ, ⟨hA, hΦ, B', hB', hNorm⟩, hB', hΨ'⟩
  exact hBound hκ hκ' (mul_nonneg (Real.rpow_nonneg hB.1.1.le _) hC_F) hw
    (fun t ht x => by simpa only [twoFormNorm_curvature_eq_norm] using hF' t ht x) hV'

/-- Internal (#104, TeX L15373–15401, L15475, L15525–15527). A short
initial-class flow and its scalar heat profile, with the short weighted caps
appearing at the end of the source proof, give the inverse-step gauge norm
bound. The resulting constant depends on the cap constants and the fixed
setting, but not on `T`, `κ`, or `γ₀`. -/
theorem exists_gaugeInvNorm_le_of_short_flow_log_caps
    (S : YMHSetting n 𝔤 V) {C_F C_Ψ : ℝ}
    (hC_F : 0 ≤ C_F) (hC_Ψ : 0 ≤ C_Ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ T γ₀ : ℝ}, 0 < κ → κ < 1 / 2 → 0 < T →
      T ≤ Real.exp (-1) → 2 < γ₀ →
      ∀ {A₀ A : TestDual (OneFormVal 𝔤)} {Φ₀ Φ : TestDual V} {g : Torus2 → S.G}
        {B : ℝ → Torus2 → OneFormVal 𝔤} {Ψ : ℝ → Torus2 → V},
      IsGaugeActionConn S κ g A₀ A → IsGaugeActionHiggs S κ g Φ₀ Φ →
      IsInitialClassFlow S κ T A B →
      IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B Φ Ψ →
      (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
        t ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B t) x) ≤
          C_F * T ^ (-(1 : ℝ)) * |Real.log T|) →
      (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
        t ^ (κ / 2) * ‖Ψ t x‖ ≤ C_Ψ * T ^ (-(1 / γ₀))) →
      gaugeInvNorm S κ A₀ Φ₀ ≤ ENNReal.ofReal (C * T ^ (-(3 + κ)) * |Real.log T| ^ 2) := by
  obtain ⟨Cw, hCw, hBound⟩ := exists_gaugeInvNorm_le_of_short_weighted_witness S
  let Cout : ℝ := 1 + C_F * (1 + 4 * Cw) + 24 * Cw * C_F ^ 2 + C_Ψ
  have hCout : 0 < Cout := by
    dsimp [Cout]
    positivity
  refine ⟨Cout, hCout, ?_⟩
  intro κ T γ₀ hκ hκ' hT hTsmall hγ₀ A₀ A Φ₀ Φ g B Ψ hgA hgΦ hB hΨ hF hV
  let hlogAbs : ℝ := |Real.log T|
  let capF : ℝ := C_F * T ^ (-(1 : ℝ)) * hlogAbs
  let capΨ : ℝ := C_Ψ * T ^ (-(1 / γ₀))
  let AF : ℝ := T ^ (-((1 + κ) / 2)) * capF
  let AΨ : ℝ := T ^ (-(κ / 2)) * capΨ
  let p : ℝ := (3 + κ) / 2
  let α : ℝ := κ / 2 + 1 / γ₀
  let X : ℝ := T ^ (-p) * hlogAbs
  let Q : ℝ := T ^ (-(3 + κ)) * hlogAbs ^ 2
  let D : ℝ≥0∞ := ENNReal.ofReal Cw * (1 + ENNReal.ofReal (6 * AF)) *
    ENNReal.ofReal (2 * AF)
  have hT₁ : T ≤ 1 := hTsmall.trans
    (by simpa only [Real.exp_zero] using
      (Real.exp_le_exp.mpr (show (-1 : ℝ) ≤ 0 by norm_num)))
  have hlogT : Real.log T ≤ -1 := by
    calc
      Real.log T ≤ Real.log (Real.exp (-1)) := Real.log_le_log hT hTsmall
      _ = -1 := Real.log_exp _
  have hlog_ge_one : 1 ≤ hlogAbs := by
    dsimp [hlogAbs]
    rw [abs_of_nonpos (hlogT.trans (by norm_num))]
    linarith
  have hcapF : 0 ≤ capF := by
    dsimp [capF]
    exact mul_nonneg (mul_nonneg hC_F (Real.rpow_nonneg hT.le _)) (abs_nonneg _)
  have hcapΨ : 0 ≤ capΨ := by
    dsimp [capΨ]
    exact mul_nonneg hC_Ψ (Real.rpow_nonneg hT.le _)
  have hAFcap : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      t ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B t) x) ≤ capF := by
    simpa only [capF, hlogAbs] using hF
  have hVcap : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      t ^ (κ / 2) * ‖Ψ t x‖ ≤ capΨ := by
    simpa only [capΨ] using hV
  have hInv := hBound hκ hκ' hT₁ hgA hgΦ hB hΨ hcapF hAFcap hVcap
  have hAFeq : AF = C_F * X := by
    dsimp [AF, capF, X, hlogAbs]
    calc
      T ^ (-((1 + κ) / 2)) * (C_F * T ^ (-(1 : ℝ)) * |Real.log T|) =
          C_F * (T ^ (-((1 + κ) / 2)) * T ^ (-(1 : ℝ))) * |Real.log T| := by ring
      _ = C_F * T ^ (-((1 + κ) / 2) + (-(1 : ℝ))) * |Real.log T| := by
        rw [← Real.rpow_add hT]
      _ = C_F * (T ^ (-((3 + κ) / 2)) * |Real.log T|) := by
        rw [show -((1 + κ) / 2) + (-(1 : ℝ)) = -((3 + κ) / 2) by ring]
        ring
      _ = C_F * (T ^ (-p) * |Real.log T|) := by
        rw [show -p = -((3 + κ) / 2) by dsimp [p]]
  have hQeq : Q = X ^ 2 := by
    dsimp [Q, X]
    have hexp : -(3 + κ) = -p + -p := by dsimp [p]; ring
    calc
      T ^ (-(3 + κ)) * |Real.log T| ^ 2 =
          T ^ (-p + -p) * |Real.log T| ^ 2 := by rw [hexp]
      _ = (T ^ (-p) * T ^ (-p)) * |Real.log T| ^ 2 := by
        rw [Real.rpow_add hT]
      _ = (T ^ (-p) * |Real.log T|) ^ 2 := by ring
  have hXone : 1 ≤ X := by
    dsimp [X]
    have hp : 0 ≤ p := by dsimp [p]; positivity
    have hpow : 1 ≤ T ^ (-p) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT hT₁ (neg_nonpos.mpr hp)
    calc
      1 = 1 * 1 := by norm_num
      _ ≤ T ^ (-p) * hlogAbs := mul_le_mul hpow hlog_ge_one (by norm_num)
        (le_trans (by norm_num) hpow)
  have hXnonneg : 0 ≤ X := le_trans (by norm_num) hXone
  have hXleQ : X ≤ Q := by
    rw [hQeq]
    calc
      X = X * 1 := by ring
      _ ≤ X * X := mul_le_mul_of_nonneg_left hXone hXnonneg
      _ = X ^ 2 := by ring
  have hγ₀inv : 1 / γ₀ ≤ (1 : ℝ) / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hαp : α ≤ p := by dsimp [α, p]; nlinarith [hκ'.le, hγ₀inv]
  have hpowα : T ^ (-α) ≤ T ^ (-p) :=
    Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith)
  have hpowToX : T ^ (-p) ≤ X := by
    dsimp [X]
    calc
      T ^ (-p) = T ^ (-p) * 1 := by ring
      _ ≤ T ^ (-p) * hlogAbs := mul_le_mul_of_nonneg_left hlog_ge_one
        (Real.rpow_nonneg hT.le _)
  have hAΨeq : AΨ = C_Ψ * T ^ (-α) := by
    dsimp [AΨ, capΨ, α]
    calc
      T ^ (-(κ / 2)) * (C_Ψ * T ^ (-(1 / γ₀))) =
          C_Ψ * (T ^ (-(κ / 2)) * T ^ (-(1 / γ₀))) := by ring
      _ = C_Ψ * T ^ (-(κ / 2) + (-(1 / γ₀))) := by rw [← Real.rpow_add hT]
      _ = C_Ψ * T ^ (-((κ / 2) + 1 / γ₀)) := by congr 2; ring
  have hAFQ : AF ≤ C_F * Q := by
    rw [hAFeq]
    exact mul_le_mul_of_nonneg_left hXleQ hC_F
  have hAFsq : AF ^ 2 = C_F ^ 2 * Q := by
    rw [hAFeq, hQeq]
    ring
  have hAΨQ : AΨ ≤ C_Ψ * Q := by
    rw [hAΨeq]
    calc
      C_Ψ * T ^ (-α) ≤ C_Ψ * T ^ (-p) :=
        mul_le_mul_of_nonneg_left hpowα hC_Ψ
      _ ≤ C_Ψ * X := mul_le_mul_of_nonneg_left hpowToX hC_Ψ
      _ ≤ C_Ψ * Q := mul_le_mul_of_nonneg_left hXleQ hC_Ψ
  have hAF0 : 0 ≤ AF := by positivity
  have hAΨ0 : 0 ≤ AΨ := by positivity
  have hP0 : 0 ≤ Cw * (1 + 6 * AF) * (2 * AF) := by positivity
  have hD : D = ENNReal.ofReal (Cw * (1 + 6 * AF) * (2 * AF)) := by
    dsimp [D]
    have hsum : (1 : ℝ≥0∞) + ENNReal.ofReal (6 * AF) =
        ENNReal.ofReal (1 + 6 * AF) := by
      simpa only [ENNReal.ofReal_one] using
        (ENNReal.ofReal_add (p := (1 : ℝ)) (q := 6 * AF) (by norm_num) (by positivity)).symm
    rw [hsum, ← ENNReal.ofReal_mul hCw.le,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ Cw * (1 + 6 * AF))]
  have hTotal : ENNReal.ofReal AF + (D + D) + ENNReal.ofReal AΨ =
      ENNReal.ofReal (AF + 4 * Cw * AF + 24 * Cw * AF ^ 2 + AΨ) := by
    let P : ℝ := Cw * (1 + 6 * AF) * (2 * AF)
    have hP0' : 0 ≤ P := by dsimp [P]; exact hP0
    rw [hD]
    calc
      ENNReal.ofReal AF + (ENNReal.ofReal P + ENNReal.ofReal P) + ENNReal.ofReal AΨ =
          ENNReal.ofReal (AF + (P + P) + AΨ) := by
        rw [← ENNReal.ofReal_add hP0' hP0', ← ENNReal.ofReal_add hAF0 (add_nonneg hP0' hP0'),
          ← ENNReal.ofReal_add (add_nonneg hAF0 (add_nonneg hP0' hP0')) hAΨ0]
      _ = ENNReal.ofReal (AF + 4 * Cw * AF + 24 * Cw * AF ^ 2 + AΨ) := by
        congr 1
        dsimp [P]
        ring
  have hQ0 : 0 ≤ Q := by positivity
  have hAFterm : 4 * Cw * AF ≤ (4 * Cw * C_F) * Q := by
    calc
      4 * Cw * AF ≤ 4 * Cw * (C_F * Q) :=
        mul_le_mul_of_nonneg_left hAFQ (by positivity)
      _ = (4 * Cw * C_F) * Q := by ring
  have hAFsqterm : 24 * Cw * AF ^ 2 = (24 * Cw * C_F ^ 2) * Q := by
    rw [hAFsq]
    ring
  have hTerms : AF + 4 * Cw * AF + 24 * Cw * AF ^ 2 + AΨ ≤
      (C_F + 4 * Cw * C_F + 24 * Cw * C_F ^ 2 + C_Ψ) * Q := by
    nlinarith [hAFQ, hAFterm, hAFsqterm, hAΨQ]
  have hRealBound : AF + 4 * Cw * AF + 24 * Cw * AF ^ 2 + AΨ ≤ Cout * Q := by
    calc
      AF + 4 * Cw * AF + 24 * Cw * AF ^ 2 + AΨ ≤
          (C_F + 4 * Cw * C_F + 24 * Cw * C_F ^ 2 + C_Ψ) * Q := hTerms
      _ ≤ Cout * Q := by
        apply mul_le_mul_of_nonneg_right _ hQ0
        dsimp [Cout]
        nlinarith [hC_F, hC_Ψ, hCw.le]
  calc
    gaugeInvNorm S κ A₀ Φ₀ ≤ ENNReal.ofReal AF + (D + D) + ENNReal.ofReal AΨ := hInv
    _ = ENNReal.ofReal (AF + 4 * Cw * AF + 24 * Cw * AF ^ 2 + AΨ) := hTotal
    _ ≤ ENNReal.ofReal (Cout * Q) :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCout.le hQ0)).2 hRealBound
    _ = ENNReal.ofReal (Cout * T ^ (-(3 + κ)) * |Real.log T| ^ 2) := by
      congr 1
      dsimp [Q, hlogAbs]
      ring

/-- The inverse-step logarithmic weight is bounded by a fourth inverse power
on the capped window used in the deterministic-time moment proof. -/
theorem rpow_neg_three_add_mul_log_sq_le_inv_four {κ T : ℝ}
    (hκ : κ ≤ 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1) :
    T ^ (-(3 + κ)) * |Real.log T| ^ 2 ≤ 16 * (T⁻¹) ^ (4 : ℕ) := by
  have hLog : |Real.log T| = Real.log T⁻¹ := by
    rw [Real.log_inv, abs_of_nonpos (Real.log_nonpos hT.le hT₁)]
  have hQuarter : |Real.log T| ≤ 4 * T ^ (-(1 / 4 : ℝ)) := calc
    _ ≤ (T⁻¹) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) := by
      rw [hLog]
      exact Real.log_le_rpow_div (inv_nonneg.mpr hT.le) (by norm_num)
    _ = _ := by rw [← Real.rpow_neg_eq_inv_rpow]; ring
  have hHalf : (T ^ (-(1 / 4 : ℝ))) ^ 2 = T ^ (-(1 / 2 : ℝ)) := by
    rw [pow_two, ← Real.rpow_add hT]
    congr 1
    norm_num
  calc
    _ ≤ T ^ (-(3 + κ)) * (4 * T ^ (-(1 / 4 : ℝ))) ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hQuarter 2)
        (Real.rpow_nonneg hT.le _)
    _ = 16 * T ^ (-(3 + κ) + -(1 / 2 : ℝ)) := by
      rw [mul_pow, hHalf, Real.rpow_add hT]
      ring
    _ ≤ 16 * T ^ (-4 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith))
        (by norm_num)
    _ = _ := by rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_ofNat]

end YangMillsGlobal

end
