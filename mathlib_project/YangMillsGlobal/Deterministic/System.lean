module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import YangMillsGlobal.Deterministic.ConnectionCorrection
public import YangMillsGlobal.Frozen.CurvNorm.CovariantDerivativeWord
public import YangMillsGlobal.Frozen.CurvNorm.CovariantDerivativeWords
public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Heat.CovLapCurv
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Renorm.Bil
public import YangMillsGlobal.YMFlow.RoughBackground

import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.Prelim.CovariantCommutators

/-! # The deterministic Higgs and connection system

Internal definitions and identities for §5 of `Yang-Mills_Global.tex` (L6704–6760, #103).
-/


@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal TensorProduct Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The action ρ_* of a connection component on Higgs values (L1050–1056, L6708–6720).
It is reducible, so lemmas stated with the unfolded action, such as those for
`deterministicHiggsCurrent`, apply by rewriting. -/
abbrev higgsAct (S : YMHSetting n 𝔤 V) : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V :=
  (ContinuousLinearMap.coeLM ℝ).comp S.ρStar

/-- The cubic damping term |u|² u. The minus sign is supplied by each equation
(L6710, L6748). -/
noncomputable def higgsCube (u : V) : V := ‖u‖ ^ 2 • u


/-- The first- and zeroth-order terms 2 ρ_*(C_j) ∇_{B,j} u + ρ_*(C_j) ρ_*(C_j) u from the
expansion of the Higgs Laplacian at B + C (L6718–6720). In the flat torus metric the
contraction of an upper and a lower index uses the same direction twice. -/
noncomputable def deterministicHiggsPerturbation (S : YMHSetting n 𝔤 V)
    (B C : Torus2 → OneFormVal 𝔤) (u : Torus2 → V) (x : Torus2) : V :=
  (∑ j : Fin 2, (2 : ℝ) • S.ρStar (C x j) (covD (higgsAct S) B j u x)) +
    ∑ j : Fin 2, S.ρStar (C x j) (S.ρStar (C x j) (u x))

theorem deterministicHiggsForce_eq_perturbation_sub_cube (S : YMHSetting n 𝔤 V)
    (B C : Torus2 → OneFormVal 𝔤) (H : Torus2 → V) (x : Torus2) :
    deterministicHiggsForce S B C H x =
      deterministicHiggsPerturbation S B C H x - higgsCube (H x) :=
  rfl

/-- The shifted Higgs operator Δ_{B+C} u − ρ_*(∇_B^j C_j) u (L6710, L6716, L6748, L6751).
The sign is minus because `backgroundCovDivergence` is ∑_j ∇_{B,j} C_j. -/
noncomputable def deterministicHiggsOperator (S : YMHSetting n 𝔤 V)
    (B C : Torus2 → OneFormVal 𝔤) (u : Torus2 → V) (x : Torus2) : V :=
  covLap (higgsAct S) (B + C) u x - S.ρStar (backgroundCovDivergence S B C x) (u x)

section Traces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


/-- Weak right trace at time zero, tested against test functions, for the total Higgs field,
whose initial datum may be rough (L6711, L6742). -/
def HasWeakInitialTrace (T : ℝ) (u : ℝ → Torus2 → E) (u₀ : TestDual E) : Prop :=
  ∀ φ : testFunctions,
    Tendsto (fun t => ∫ x, (φ : Torus2 → ℝ) x • u t x)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 (u₀ φ))

/-- Uniform right trace zero for the connection correction (L6709, L7741). Only positive
times enter, so the value of `u` at time zero is not used. -/
def HasUniformZeroInitialTrace (T : ℝ) (u : ℝ → Torus2 → E) : Prop :=
  Tendsto (fun t => ⨆ x : Torus2, ‖u t x‖ₑ) (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0)

/-- Lʳ right trace for the initial datum of the large Higgs component or of the regular
linear Higgs part (L6748–6749, L6815–6816, L7033–7040). -/
def HasLpInitialTrace (r T : ℝ) (u : ℝ → Torus2 → E) (u₀ : Torus2 → E) : Prop :=
  MemLp u₀ (ENNReal.ofReal r) volume ∧
    Tendsto (fun t => eLpNorm (u t - u₀) (ENNReal.ofReal r) volume)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0)

end Traces

/-- The background of §5 (L6155–6165, L6704): a Yang–Mills flow on (0, T] with the
initial trace of `IsYMFlowFrom`, and finite M₀ and M₁. In two dimensions F_B is determined
by its (0, 1) component, which carries the weights t^((1+κ)/2) and t^(1+κ/2). -/
def IsDeterministicBackground (S : YMHSetting n 𝔤 V) (κ T : ℝ)
    (B₀ : TestDual (OneFormVal 𝔤)) (B : ℝ → Torus2 → OneFormVal 𝔤) : Prop :=
  IsYMFlowFrom S κ T B₀ B ∧
    (⨆ t ∈ Ioc 0 T, ⨆ x : Torus2,
      ENNReal.ofReal (t ^ ((1 + κ) / 2)) * ‖curvature S (B t) x 0 1‖ₑ) < ⊤ ∧
    (∑ i : Fin 2, ⨆ t ∈ Ioc 0 T, ⨆ x : Torus2,
      ENNReal.ofReal (t ^ (1 + κ / 2)) *
        ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ₑ) < ⊤

/-- The §5 system in the printed shifted-connection form (L6706–6711): `C` solves the
background DeTurck equation with zero initial trace, and `H` solves the shifted Higgs
equation with initial datum `H₀`, both classically on (0, T]. -/
def IsDeterministicSystemSol (S : YMHSetting n 𝔤 V) (T : ℝ)
    (B C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V) (H₀ : TestDual V) : Prop :=
  0 < T ∧
    IsClassicalSolOn (fun t ψ x => covLapCurv S S.bracket (B t) ψ x +
      deterministicConnectionForce S (B t) ψ (H t) x) (Ioc 0 T) C ∧
    IsClassicalSolOn (fun t φ x => deterministicHiggsOperator S (B t) (C t) φ x - higgsCube (φ x))
      (Ioc 0 T) H ∧
    HasUniformZeroInitialTrace T C ∧ HasWeakInitialTrace T H H₀

/-- The same system in the background form used for mild solutions and in §8
(L6890–6896, L7736–7743). -/
def IsExpandedDeterministicSystemSol (S : YMHSetting n 𝔤 V) (T : ℝ)
    (B C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V) (H₀ : TestDual V) : Prop :=
  0 < T ∧
    IsClassicalSolOn (fun t ψ x => covLapCurv S S.bracket (B t) ψ x +
      deterministicConnectionForce S (B t) ψ (H t) x) (Ioc 0 T) C ∧
    IsClassicalSolOn (fun t φ x => covLap (higgsAct S) (B t) φ x +
      deterministicHiggsForce S (B t) (C t) φ x) (Ioc 0 T) H ∧
    HasUniformZeroInitialTrace T C ∧ HasWeakInitialTrace T H H₀

/-- A split of the total Higgs initial datum H₀ = h₀⁺ + h₀⁻ into a regular Lʳ function h₀⁺,
embedded by integration, and a rough distribution h₀⁻ (L6711, L6729, L6742). -/
def IsHiggsDataSplit (r : ℝ) (H₀ : TestDual V) (h₀ : Torus2 → V) (Hrough₀ : TestDual V) :
    Prop :=
  MemLp h₀ (ENNReal.ofReal r) volume ∧ IsRepresentedBy (H₀ - Hrough₀) h₀ ∧
    IsDistribution Hrough₀


/-- The regular Higgs part H − L, where L is the rough linear part (L6713–6716,
L6890–6893). -/
def regularHiggs (H L : ℝ → Torus2 → V) : ℝ → Torus2 → V := H - L

/-- The velocity of the regular Higgs part R at L6716, with L the rough linear part and H the
total field. On smooth slices with R = H − L it is Δ_B R + `deterministicHiggsForce S B C H`
(L6890–6893). -/
noncomputable def regularHiggsVelocity (S : YMHSetting n 𝔤 V)
    (B C : Torus2 → OneFormVal 𝔤) (H L R : Torus2 → V) (x : Torus2) : V :=
  deterministicHiggsOperator S B C R x + deterministicHiggsPerturbation S B C L x -
    higgsCube (H x)

/-- The large component h⁺: the nonlinear solution driven by the already constructed C
(L6745–6749), with the regular datum as its Lʳ initial trace. -/
def IsLargeHiggs (S : YMHSetting n 𝔤 V) (r T : ℝ)
    (B C : ℝ → Torus2 → OneFormVal 𝔤) (h₀ : Torus2 → V) (h : ℝ → Torus2 → V) : Prop :=
  IsClassicalSolOn (fun t φ x => deterministicHiggsOperator S (B t) (C t) φ x - higgsCube (φ x))
      (Ioc 0 T) h ∧
    HasLpInitialTrace r T h h₀

/-- The regular linear evolution with Lʳ initial trace (L6814–6817, L6894–6900). -/
def IsRegularLinearHiggs (S : YMHSetting n 𝔤 V) (r T : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (h₀ : Torus2 → V) (L : ℝ → Torus2 → V) : Prop :=
  IsClassicalSolOn (fun t => covLap (higgsAct S) (B t)) (Ioc 0 T) L ∧ HasLpInitialTrace r T L h₀

/-- The remainder H − H_rlin − h⁺. It solves the equation at L6750–6752, or its Δ_B form at
L7054–7057. For the other zero-data remainder at L6894–6896, subtract H_slin from
`regularHiggs` instead. -/
def higgsRemainder (H L h : ℝ → Torus2 → V) : ℝ → Torus2 → V := regularHiggs H L - h

/-- The remainder velocity in the shifted-connection form (L6750–6752). The negative cubic
difference is evaluated at the total and the large field. -/
noncomputable def higgsRemainderVelocity (S : YMHSetting n 𝔤 V)
    (B C : Torus2 → OneFormVal 𝔤) (H L h w : Torus2 → V) (x : Torus2) : V :=
  deterministicHiggsOperator S B C w x + deterministicHiggsPerturbation S B C L x -
    (higgsCube (H x) - higgsCube (h x))

/-- The forcing of the same remainder with linear part Δ_B (L7054–7057). -/
noncomputable def higgsRemainderForce (S : YMHSetting n 𝔤 V)
    (B C : Torus2 → OneFormVal 𝔤) (H L h w : Torus2 → V) (x : Torus2) : V :=
  deterministicHiggsPerturbation S B C (L + w) x - (higgsCube (H x) - higgsCube (h x))

section Equivalence

/-! The two presentations of the Higgs equations agree on smooth slices: expanding
Δ_{B+C} around Δ_B (`prelim:eq-linearization-5`, L2792–2794, as used at L6718–6720 and
L7054–7057) cancels the divergence term. -/

private theorem deterministicHiggsOperator_eq (S : YMHSetting n 𝔤 V)
    {B C : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (hC : ContDiff ℝ 1 (C ∘ torusProj)) {u : Torus2 → V} (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (x : Torus2) :
    deterministicHiggsOperator S B C u x =
      covLap (higgsAct S) B u x + deterministicHiggsPerturbation S B C u x := by
  have h := covLap_add_connection_sub_act_backgroundCovDivergence S (higgsAct S) S.ρStar_act
    hB hC hu x
  simp only [deterministicHiggsOperator, deterministicHiggsPerturbation]
  rw [add_assoc] at h
  exact h

private theorem deterministicHiggsPerturbation_sub (S : YMHSetting n 𝔤 V)
    (B C : Torus2 → OneFormVal 𝔤) {u v : Torus2 → V} (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (hv : ContDiff ℝ 1 (v ∘ torusProj)) (x : Torus2) :
    deterministicHiggsPerturbation S B C (u - v) x =
      deterministicHiggsPerturbation S B C u x - deterministicHiggsPerturbation S B C v x := by
  simp only [deterministicHiggsPerturbation, covD_sub_of_contDiff (higgsAct S) B hu hv,
    Pi.sub_apply, map_sub, smul_sub, Finset.sum_sub_distrib]
  abel

private theorem deterministicHiggsPerturbation_add (S : YMHSetting n 𝔤 V)
    (B C : Torus2 → OneFormVal 𝔤) {u v : Torus2 → V} (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (hv : ContDiff ℝ 1 (v ∘ torusProj)) (x : Torus2) :
    deterministicHiggsPerturbation S B C (u + v) x =
      deterministicHiggsPerturbation S B C u x + deterministicHiggsPerturbation S B C v x := by
  have hc (j : Fin 2) : covD (higgsAct S) B j (u + v) x =
      covD (higgsAct S) B j u x + covD (higgsAct S) B j v x :=
    Proofs.covD_add_of_differentiable (higgsAct S) B (hu.differentiable one_ne_zero)
      (hv.differentiable one_ne_zero) j x
  simp only [deterministicHiggsPerturbation, hc, Pi.add_apply, map_add, smul_add,
    Finset.sum_add_distrib]
  abel

private theorem contDiff_slice_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} {u : ℝ → Torus2 → E}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ)) (ht : t ∈ Ioc 0 T) (k : ℕ) : ContDiff ℝ k (u t ∘ torusProj) := by
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 2 → ℝ => (t, y)) :=
    contDiff_const.prodMk contDiff_id
  have h := hu.comp (s := univ) hg.contDiffOn (fun y _ => ⟨ht, mem_univ _⟩)
  exact (contDiffOn_univ.1 h).of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))

theorem deterministicHiggsOperator_sub_higgsCube_eq (S : YMHSetting n 𝔤 V)
    {B C : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (hC : ContDiff ℝ 1 (C ∘ torusProj)) {u : Torus2 → V} (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (x : Torus2) :
    deterministicHiggsOperator S B C u x - higgsCube (u x) =
      covLap (higgsAct S) B u x + deterministicHiggsForce S B C u x := by
  rw [deterministicHiggsOperator_eq S hB hC hu x, deterministicHiggsForce_eq_perturbation_sub_cube]
  abel

theorem isDeterministicSystemSol_iff_isExpanded (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V} {H₀ : TestDual V}
    (hB : IsYMFlowOn S (Ioc 0 T) B) :
    IsDeterministicSystemSol S T B C H H₀ ↔ IsExpandedDeterministicSystemSol S T B C H H₀ := by
  have key : ∀ {C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V},
      IsClassicalSolOn (fun t ψ x => covLapCurv S S.bracket (B t) ψ x +
        deterministicConnectionForce S (B t) ψ (H t) x) (Ioc 0 T) C →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => H q.1 (torusProj q.2))
        (Ioc 0 T ×ˢ univ) →
      ∀ t ∈ interior (Ioc 0 T), ∀ x,
        deterministicHiggsOperator S (B t) (C t) (H t) x - higgsCube (H t x) =
          covLap (higgsAct S) (B t) (H t) x + deterministicHiggsForce S (B t) (C t) (H t) x := by
    intro C H hC hH t ht x
    rw [interior_Ioc] at ht
    have ht' := Ioo_subset_Ioc_self ht
    exact deterministicHiggsOperator_sub_higgsCube_eq S (contDiff_slice_of_contDiffOn hB.1 ht' 1)
      (contDiff_slice_of_contDiffOn hC.1 ht' 1) (contDiff_slice_of_contDiffOn hH ht' 2) x
  constructor
  · rintro ⟨hT, hC, ⟨hHs, hHv⟩, h0, h1⟩
    refine ⟨hT, hC, ⟨hHs, fun t ht x => ?_⟩, h0, h1⟩
    have := hHv t ht x
    beta_reduce at this ⊢
    rwa [key hC hHs t ht x] at this
  · rintro ⟨hT, hC, ⟨hHs, hHv⟩, h0, h1⟩
    refine ⟨hT, hC, ⟨hHs, fun t ht x => ?_⟩, h0, h1⟩
    have := hHv t ht x
    beta_reduce at this ⊢
    rwa [← key hC hHs t ht x] at this

theorem regularHiggsVelocity_sub_eq (S : YMHSetting n 𝔤 V)
    {B C : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (hC : ContDiff ℝ 1 (C ∘ torusProj)) {H L : Torus2 → V} (hH : ContDiff ℝ 2 (H ∘ torusProj))
    (hL : ContDiff ℝ 2 (L ∘ torusProj)) (x : Torus2) :
    regularHiggsVelocity S B C H L (H - L) x =
      covLap (higgsAct S) B (H - L) x + deterministicHiggsForce S B C H x := by
  have hR : ContDiff ℝ 2 ((H - L) ∘ torusProj) := hH.sub hL
  rw [regularHiggsVelocity, deterministicHiggsOperator_eq S hB hC hR x,
    deterministicHiggsForce_eq_perturbation_sub_cube,
    deterministicHiggsPerturbation_sub S B C (hH.of_le (by norm_num)) (hL.of_le (by norm_num)) x]
  abel

theorem higgsRemainderVelocity_eq (S : YMHSetting n 𝔤 V)
    {B C : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (hC : ContDiff ℝ 1 (C ∘ torusProj)) {H L h w : Torus2 → V}
    (hL : ContDiff ℝ 1 (L ∘ torusProj)) (hw : ContDiff ℝ 2 (w ∘ torusProj)) (x : Torus2) :
    higgsRemainderVelocity S B C H L h w x =
      covLap (higgsAct S) B w x + higgsRemainderForce S B C H L h w x := by
  rw [higgsRemainderVelocity, higgsRemainderForce, deterministicHiggsOperator_eq S hB hC hw x,
    deterministicHiggsPerturbation_add S B C hL (hw.of_le (by norm_num)) x]
  abel

end Equivalence

section Norms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Weighted mixed norm ‖weight · ∇^w u‖_{Lᵖ_t L^q_x} of one ordered spatial derivative word
on (0, T] (L2540–2545, L6733–6736). The time face t = 0 is null. -/
noncomputable def weightedWordMixedNorm (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T : ℝ) (p q : ℝ≥0∞)
    (weight : ℝ → ℝ) (u : ℝ → Torus2 → E) (w : List (Fin 2)) : ℝ≥0∞ :=
  eLpNorm (fun t =>
    (eLpNorm (fun x => weight t • covariantDerivativeWord act (B t) (u t) w x)
      q volume)) p (volume.restrict (Ioc 0 T))

/-- The sum over the ordered derivative words of degree j (L2540–2545). -/
noncomputable def weightedDerivativeMixedNorm (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T : ℝ) (p q : ℝ≥0∞)
    (weight : ℝ → ℝ) (u : ℝ → Torus2 → E) (j : ℕ) : ℝ≥0∞ :=
  ((covariantDerivativeWords j).map (weightedWordMixedNorm act B T p q weight u)).sum

/-- N_ψ(T; a) = max_{0≤j≤2} ‖t^((j+a)/2) ∇_B^(j) ψ‖_{L^∞_{t,x}} (L6828–6835). Take a = 0
and `oneFormAct S.bracket` for the connection correction, and a = κ and `higgsAct S` for
H, H_reg and H_rlin. -/
noncomputable def deterministicContinuityNorm (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T a : ℝ) (u : ℝ → Torus2 → E) : ℝ≥0∞ :=
  ⨆ j : Fin 3,
    weightedDerivativeMixedNorm act B T ⊤ ⊤
      (fun t => t ^ (((j : ℕ) + a) / 2)) u j

/-- The unweighted sup of the remainder plus the t^(1/2)-weighted sup of its gradient
(L6786–6788, L7060–7062). -/
noncomputable def higgsRemainderNorm (S : YMHSetting n 𝔤 V) (T : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (w : ℝ → Torus2 → V) : ℝ≥0∞ :=
  weightedDerivativeMixedNorm (higgsAct S) B T ⊤ ⊤ (fun _ => 1) w 0 +
    weightedDerivativeMixedNorm (higgsAct S) B T ⊤ ⊤ (fun t => t ^ (1 / 2 : ℝ)) w 1

/-- max_{0≤j≤1} ‖t^(j/2) ∇_B^(j) C‖_{L^∞_t L²_x}, the left side of the connection energy
estimate (L6735–6738). -/
noncomputable def connectionEnergyNorm (S : YMHSetting n 𝔤 V) (T : ℝ)
    (B C : ℝ → Torus2 → OneFormVal 𝔤) : ℝ≥0∞ :=
  ⨆ j : Fin 2,
    weightedDerivativeMixedNorm (oneFormAct S.bracket) B T ⊤ 2
      (fun t => t ^ (((j : ℕ) : ℝ) / 2)) C j

/-- ‖𝐁(H ⊗ ∇_{B+C} H)‖_{L¹_t L²_x} + ‖t^(1/2) 𝐁(H ⊗ ∇_{B+C} H)‖_{L²_{t,x}}, the forcing
norms of the Higgs current in the connection energy estimate (L6735–6736, L7374–7377). -/
noncomputable def higgsCurrentForceNorm (S : YMHSetting n 𝔤 V) (T : ℝ)
    (B C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V) : ℝ≥0∞ :=
  let J := fun t => deterministicHiggsCurrent S (B t + C t) (H t)
  weightedDerivativeMixedNorm (oneFormAct S.bracket) B T 1 2 (fun _ => 1) J 0 +
    weightedDerivativeMixedNorm (oneFormAct S.bracket) B T 2 2 (fun t => t ^ (1 / 2 : ℝ)) J 0

/-- The forcing norm N₂(G) of L6864–6867 and L6906–6908, with the sum over ordered words of
L2540–2545 inside the L² term and inside the Volterra term at each order. The Volterra
supremum is taken outside that sum. -/
noncomputable def mixedForceNormN2 (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T : ℝ) (G : ℝ → Torus2 → E) : ℝ≥0∞ :=
  weightedDerivativeMixedNorm act B T 1 ⊤ (fun _ => 1) G 0 +
    ∑ j : Fin 2,
      let w := fun t : ℝ => t ^ ((((j : ℕ) : ℝ) + 1) / 2)
      weightedDerivativeMixedNorm act B T 2 ⊤ w G j +
        ⨆ u ∈ Icc 0 T, weightedDerivativeMixedNorm act B u 1 ⊤
          (fun t => w t * (u - t) ^ (-(1 / 2 : ℝ))) G j

end Norms

/-- The smallness expression c(T) = M_T(B, 10) (T^(1/2−1/r) ‖h₀⁺‖_{Lʳ} +
T^((1−κ)/2) ‖h₀⁻‖_{C^{−κ}_{B(0),T}}) of L6728–6729 and L6782–6788, with the frozen
background-relative Hölder norm and M_T. -/
noncomputable def deterministicSmallness (S : YMHSetting n 𝔤 V) (C₀ κ r T : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (h₀ : Torus2 → V) (Hrough₀ : TestDual V) : ℝ≥0∞ :=
  gronwallPertLoss S C₀ T B 10 *
    (ENNReal.ofReal (T ^ (1 / 2 - 1 / r)) * eLpNorm h₀ (ENNReal.ofReal r) volume +
      ENNReal.ofReal (T ^ ((1 - κ) / 2)) * covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀)

end YangMillsGlobal

end
