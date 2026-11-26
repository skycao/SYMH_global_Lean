module

public import YangMillsGlobal.Frozen.InvNorm.GaugeInvNormOf
public import YangMillsGlobal.Frozen.InvNorm.GaugeInvNorm
public import YangMillsGlobal.Frozen.InvNorm.GaugeInvNormWellDefined
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Semicontinuity.Basic
import YangMillsGlobal.Heat.CurvatureMidpointRestart
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.RoughBackgroundAdmissibleCurvatureNorm
import YangMillsGlobal.YMFlow.RoughBackgroundInitialClass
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
import Mathlib.Tactic.Ring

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

end YangMillsGlobal

end
