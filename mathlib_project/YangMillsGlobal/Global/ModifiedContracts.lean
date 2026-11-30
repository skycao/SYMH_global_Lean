/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedIteration
public import YangMillsGlobal.Global.UniformMomentBounds
public import YangMillsGlobal.Stochastic.NearYMWholeSlabComposition
public import YangMillsGlobal.Stochastic.NearYMWholeSlabCurvatureJets

import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.YMFlow.FlowCalculus

/-! # Wave 2 statement sheet for the modified iteration (§11.3) -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Kern" => (ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn)

/-- Internal (#98; TeX L14134–14258, L14300–14328). Quantify over every lawful run on
the ordinary preparation at the shared coefficients. The bounds are chosen before the
probability space, initial data and run. A bound depending on δ is a function of δ. -/
@[expose] def ForModifiedRuns (S : YMHSetting n 𝔤 V) (Bound : Type*)
    (Q : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → Bound → ℝ → Split 𝔤 V →
      ∀ {ϰ a ε δ γ₀ : ℝ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
        (𝓕 : Filtration ℝ≥0 mΩ), ModifiedData S ϰ a ε δ γ₀ → Coefficients →
        ModifiedRun S ϰ a ε δ γ₀ 𝓕 → Measure Ω → (Ω → ℝ → TestDual Noise) → Prop) : Prop :=
  ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2,
  ∀ᶠ γ₁ : ℝ in 𝓝[>] 4, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
  ∃ c₄max cᵣmax : ℝ, 0 < c₄max ∧ 0 < cᵣmax ∧
  ∀ c₄ ∈ Ioc 0 c₄max, ∀ cᵣ ∈ Ioc 0 cᵣmax, ∀ Krough > (0 : ℝ),
  ∃ KmidMin > (0 : ℝ), ∀ Kmid ≥ KmidMin,
  ∃ ε₀ ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)), ∀ ε ∈ Ioc 0 ε₀,
  ∃ CchangeMin > (0 : ℝ), ∀ Cchange ≥ CchangeMin,
  let k : Coefficients := ⟨γ₁, c₄, cᵣ, Kmid, Cchange⟩
  ∃ δ₀ > (0 : ℝ), ∃ B : Bound,
  ∀ ρ ∈ mollifierClass, ∀ δ ∈ Ioc 0 δ₀,
  ∀ (D : ModifiedData S ϰ a ε δ γ₀) (E : Set (Input S ϰ a ε δ γ₀)),
    OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E →
    ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous] (W : Ω → ℝ → TestDual Noise),
      IsCylindricalWiener 𝓕 P W → (∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N) →
      ∀ (L₀ : ℝ), 1 ≤ L₀ → ∀ (z : Split 𝔤 V) (hz : IsLAdmissible S ϰ a ε δ γ₀ ⌈L₀⌉₊ z),
        z.Aminus ∈ negHolderSpace (-kappaOf ϰ) → z.Hminus ∈ negHolderSpace (-kappaOf ϰ) →
        ∀ R : ModifiedRun S ϰ a ε δ γ₀ 𝓕,
          IsModifiedRun D k χ ρ P 𝓕 W ⟨(z, ⌈L₀⌉₊), hz⟩ R →
          Q C₀ χ ρ B L₀ z 𝓕 D k R P W

section RunRows

variable {𝓕 : Filtration ℝ≥0 mΩ} (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
  (R : ModifiedRun S ϰ a ε δ γ₀ 𝓕) (P : Measure Ω) (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V))

/-- Internal (#98; TeX L14526–14558). J5b's curvature expansion and independent crude
curvature bound on active completion, including the first slab. -/
@[expose] def TransferExpansionAt (C : ℝ) : Prop :=
  ∀ m : ℕ, ∀ᵐ x ∂P,
    let j := m + 1
    let T := R.T j x
    let d := D.base.plan (R.state m x)
    let A := d.B T + d.C T
    x ∈ R.active D k j → x ∈ R.whole D W j →
    curvatureL2 S (R.plannedPlus D W j x) ^ 2 ≤
      curvatureL2 S A ^ 2 + R.second D k W j x +
        C * T ^ (-1 / 2 - 3 * kappaOf ϰ / 2 - 3 * lambda1Of ϰ) ∧
    curvatureL2 S (R.plannedPlus D W j x) ^ 2 ≤ C * T ^ (-4 : ℝ)

/-- Internal (#98; TeX L14394–14444). J6 applies the dyadic estimates to the modified
residuals. `RemainderAtSplit` keeps the zero-Higgs connection cap, which implies the
printed comparison at the cap that includes the Higgs. -/
@[expose] def ModifiedRemainderAt (Krem : ℝ → ℝ) : Prop :=
  ∀ m : ℕ, ∀ᵐ x ∂P,
    let j := m + 1
    let i := R.runInput W m x
    let τ := R.τ D W j x
    let z := (R.state j x).val.1
    let U := endpointLinear D k i
    let Z := (D.base.path i).Z τ
    let Tplus := (min (timeScale1 S ε δ (rOf ϰ) γ₀ z.Aplus z.Hplus) (timeScale2 S ε z.Aplus)).toReal
    ∀ β, 2 * deltaLossOf ϰ ≤ β → β < 1 - lambdaOf ϰ →
      RemainderAtSplit S ϰ ε δ γ₀ (Krem β) τ β z U Z ∧
      globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (β - 2 * deltaLossOf ϰ) ε δ (rOf ϰ) γ₀
        z.Aplus (z.Aminus - U) ≤ ENNReal.ofReal
          (Krem β * τ ^ ((1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ) *
            (τ ^ (-β / 2) + Tplus ^ (-β / 2)))

/-- Internal (#98; TeX L14449–14484). J7 gives the prepared-slab bounds from every
incoming state and the adjacent-slab bounds with the previous endpoint's linear fields. -/
@[expose] def ModifiedBasicAt (C₀ C : ℝ) : Prop :=
  (∀ m : ℕ, ∀ᵐ x ∂P,
    let b := R.state m x
    PreparedSlabBounds S C₀ ϰ a γ₀ (R.T (m + 1) x) b.val.1 (D.base.plan b)) ∧
  ∀ m : ℕ, ∀ᵐ x ∂P,
    let j := m + 1
    let b := R.state j x
    let i := R.runInput W m x
    let τ := R.τNN D W j x
    OrdinaryBasicBounds S ϰ a ε δ γ₀ C (R.TNN (j + 1) x) τ b.val.2
      (D.base.plan b) b.val.1 (endpointLinear D k i) ((D.base.path i).Z τ)

/-- Internal (#98; TeX L14489–14518). J8 bounds the energy of the untransferred
endpoint, using the first-group sum from `TermData` for each step after the initial one. -/
@[expose] def ModifiedExpansionAt (C : ℝ) : Prop :=
  (∀ᵐ x ∂P,
    let τ := R.τ D W 1 x
    let z := (D.base.path (R.runInput W 0 x)).state τ
    (covEnergy S (rOf ϰ) k.γ₁ 3 z.Aplus z.Hplus).toReal ≤
      R.X k 0 x - R.decActual D k W 1 x / 4 + C * τ ^ (-7 / 4 : ℝ)) ∧
  ∀ m : ℕ, ∀ᵐ x ∂P,
    let j := m + 1
    let τ := R.τ D W (j + 1) x
    let z := (D.base.path (R.runInput W j x)).state τ
    (covEnergy S (rOf ϰ) k.γ₁ 3 z.Aplus z.Hplus).toReal ≤
      R.X k j x - R.decActual D k W (j + 1) x / 4 +
        C * τ ^ (-1 + kappaOf ϰ) + R.first (j + 1) x

/-- Internal (#98; TeX L14713–14726). Sum of the two actual endpoint linear norm powers
for the slab out of `t_m`. Both use the selected outgoing smooth connection. -/
@[expose] noncomputable def endpointNormPowerSum (p : ℝ) (m : ℕ) (x : Ω) : ℝ≥0∞ :=
  let j := m + 1
  let i := R.runInput W m x
  let z := (R.state j x).val.1
  let κ := kappaOf ϰ
  let r := rOf ϰ
  globalCovHolderNormCurv S S.bracket κ (-κ) ε δ r γ₀ z.Aplus (endpointLinear D k i) ^ p +
    globalCovHolderNorm S (higgsAct S) κ (-κ) ε δ r γ₀ z.Aplus
      ((D.base.path i).Z (R.τ D W j x)) ^ p

/-- Internal (#98; TeX L14713–14722; strengthened). J9 conditions the completed endpoint
norms at the partial history `H j` (the stopped history at `t_m` joined with the connection path
through the planned midpoint). The Gaussian growth `(C √p)^p` is not printed; it is kept for the
level tail of J12. -/
@[expose] def CompletedAt (C : ℝ) : Prop :=
  0 < C ∧ ∀ (m : ℕ) (p : ℝ), 2 ≤ p →
    let j := m + 1
    let F := (R.whole D W j).indicator (endpointNormPowerSum D k R W p m)
    AEMeasurable F P ∧
      condLExp (R.H D k W j) P F ≤ᵐ[P] fun _ => ENNReal.ofReal ((C * Real.sqrt p) ^ p)

/-- Internal (#98; TeX L14723–14740). J10 conditions the shortened endpoint norms at
the incoming history, for every real moment order at least one. -/
@[expose] def ShortenedAt (Cp : ℝ → ℝ) : Prop :=
  ∀ p ≥ 1, 0 < Cp p ∧ ∀ m : ℕ,
    let F := (R.whole D W (m + 1))ᶜ.indicator (endpointNormPowerSum D k R W p m)
    AEMeasurable F P ∧ condLExp (R.G m) P F ≤ᵐ[P] fun _ => ENNReal.ofReal (Cp p)

/-- Internal (#98; TeX L14958–14968, L15133–15163). Pointwise lift of a real
absolute power for a conditional moment. -/
@[expose] noncomputable def absMomentIntegrand (p : ℝ) (f : Ω → ℝ) : Ω → ℝ≥0∞ :=
  fun x => ENNReal.ofReal |f x| ^ p

/-- Internal (#98; TeX L15026–15028, L15141–15147, L15256–15262). J11/E gives the
unrestricted forecast energy and both crude transfer-row moments. The second-group bound
uses the incoming history and the first forecast uses the mixed history. -/
@[expose] def UnrestrictedAt (Cp : ℝ → ℝ) : Prop :=
  ∀ p ≥ 1, 0 < Cp p ∧ ∀ m : ℕ,
    let j := m + 1
    AEMeasurable (R.XstarENN D k W j) P ∧
    AEMeasurable (R.second D k W j) P ∧ AEMeasurable (R.firstForecast D k W (j + 1)) P ∧
    (condLExp (R.G m) P (fun x => R.XstarENN D k W j x ^ p) ≤ᵐ[P]
      fun x => ENNReal.ofReal (Cp p * R.T j x ^ (-10 * p))) ∧
    (condLExp (R.G m) P (absMomentIntegrand (2 * p) (R.second D k W j)) ≤ᵐ[P]
      (R.active D k j).indicator (fun x => ENNReal.ofReal (Cp p * R.T j x ^ (-4 * p)))) ∧
    condLExp (R.H D k W j) P (absMomentIntegrand (2 * p) (R.firstForecast D k W (j + 1))) ≤ᵐ[P]
      fun x => ENNReal.ofReal (Cp p * R.T₂ D k W j x ^ (-4 * p))

/-- Internal (#98; TeX L14645–14710, L15017–15024). J12 covers the three pieces
of the disagreement event, including the level-excess estimate before taking the tower. -/
@[expose] def RareAt (c C : ℝ) : Prop :=
  0 < c ∧ 0 < C ∧ ∀ m : ℕ,
    let j := m + 1
    let A := R.whole D W j
    let B := A ∩ R.excess D k W j
    let N := A ∩ {x | (R.state j x).val.2 = R.forecastLevel D k W j x} ∩
      {x | R.τNN D W (j + 1) x ≠ R.T₂NN D k W j x}
    let levelTail := fun x => ENNReal.ofReal (Real.exp (-c * R.Xstar D k W j x ^ (a / 5)))
    let nextTail := fun x =>
      ENNReal.ofReal (Real.exp (-c * R.Xstar D k W j x ^ (lambda1Of ϰ / 10)))
    MeasurableSet[mΩ] (R.agree D k W j) ∧
    (∀ᵐ x ∂P, x ∈ (R.agree D k W j)ᶜ → x ∈ Aᶜ ∪ B ∪ N) ∧
    (condLExp (R.G m) P (Aᶜ.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P]
      fun x => ENNReal.ofReal (C * Real.exp (-c * R.T j x ^ (-lambda1Of ϰ)))) ∧
    (condLExp (R.G m) P (N.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P]
      fun x => ENNReal.ofReal C * condLExp (R.G m) P nextTail x) ∧
    (condLExp (R.G m) P (B.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P]
      fun x => ENNReal.ofReal C * condLExp (R.G m) P levelTail x) ∧
    condLExp (R.H D k W j) P (B.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P]
      fun x => ENNReal.ofReal C * levelTail x

/-- Internal (#98; TeX L14956–15077, L15129–15163). F bounds the errors in
decrease, durations, the integer cap and the two first-group sums discarded on disagreement.
The level moment is conditional at the preceding actual history. -/
@[expose] def RareErrorsAt (C : ℝ → ℝ → ℝ) : Prop :=
  ∀ α p : ℝ, 0 < α → 0 < p → 0 < C α p ∧ ∀ m : ℕ, ∀ᵐ x ∂P,
    let j := m + 1
    let integer := {y | R.T (j + 1) y = (R.L j y)⁻¹}
    let bad := (R.agree D k W j)ᶜ
    let K := ENNReal.ofReal (C α p)
    condLExp (R.G m) P
      (absMomentIntegrand p (R.decPlanned D k (j + 1) - R.decActual D k W (j + 1))) x ≤ K ∧
    condLExp (R.G m) P (absMomentIntegrand p (fun y => R.τ D W (j + 1) y ^ (-α) -
      R.T (j + 1) y ^ (-α))) x +
      condLExp (R.G m) P (absMomentIntegrand p (fun y => R.T (j + 1) y ^ (-α) -
        R.T₂ D k W j y ^ (-α))) x ≤ K ∧
    condLExp (R.G m) P (integer.indicator (fun y => ENNReal.ofReal (R.T (j + 1) y ^ (-p)))) x ≤ K ∧
    condMoment P (R.G m) p (R.L j) x ≤ K * condMoment P (R.G m) (p / 10) (R.X k j) x + K ∧
    condLExp (R.G m) P (bad.indicator (absMomentIntegrand p (R.first (j + 1)))) x ≤ K ∧
    condLExp (R.G m) P (bad.indicator (absMomentIntegrand p (R.firstForecast D k W (j + 1)))) x ≤ K

/-- Internal (#98; TeX L14636–14641, L15079–15093, L15111–15128). G identifies
the two first-group sums on agreement and bounds the signed conditional mean with the
same coefficient as the ordinary C7 estimate. -/
@[expose] def FirstMeanAt : Prop :=
  ∀ m : ℕ,
    let j := m + 1
    let E := R.agree D k W j
    ((E.indicator (R.first (j + 1))) =ᵐ[P] (E.indicator (R.firstForecast D k W (j + 1)))) ∧
    SignedConditionalBound P (R.H D k W j) (E.indicator (R.first (j + 1)))
      (fun x => k.Cchange / R.T₂ D k W j x)

/-- Internal (#98; TeX L15101–15107, L15244–15251). Finiteness of both conditional
parts in the signed conditional mean, with the ambient σ-algebra kept explicit. -/
@[expose] def FiniteConditionalParts (G : MeasurableSpace Ω) (f : Ω → ℝ) : Prop :=
  AEMeasurable f P ∧ (∃ h : G ≤ mΩ, SigmaFinite (P.trim h)) ∧
  ∀ᵐ x ∂P, condLExp G P (fun y => ENNReal.ofReal (f y)) x < ⊤ ∧
    condLExp G P (fun y => ENNReal.ofReal (-f y)) x < ⊤

/-- Internal (#98; TeX L15101–15107, L15244–15251). Signed mean via the positive
and negative conditional integrals, used where `FiniteConditionalParts` holds. -/
@[expose] noncomputable def signedMean (G : MeasurableSpace Ω) (f : Ω → ℝ) (x : Ω) : ℝ :=
  (condLExp G P (fun y => ENNReal.ofReal (f y)) x).toReal -
    (condLExp G P (fun y => ENNReal.ofReal (-f y)) x).toReal

/-- Internal (#98; TeX L15096–15109). H centers the agreement-restricted first group
at the mixed history, then bounds its fluctuation and positive excess at the prior history. -/
@[expose] def FirstFluctuationAt (Cp : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, 0 < p → 0 < Cp p ∧ ∀ m : ℕ,
    let j := m + 1
    let F := (R.agree D k W j).indicator (R.first (j + 1))
    let Z := F - signedMean P (R.H D k W j) F
    FiniteConditionalParts P (R.H D k W j) F ∧
    ∀ᵐ x ∂P,
      condLExp (R.G m) P (absMomentIntegrand (p : ℝ) Z) x ≤ ENNReal.ofReal (Cp p) *
        condLExp (R.G m) P (fun y => ENNReal.ofReal
          (R.T₂ D k W j y ^ ((p : ℝ) * (-1 + 2 * kappaOf ϰ)))) x ∧
      condMoment P (R.G m) (p : ℝ) (fun y => Z y - R.T₂ D k W j y ^ (-1 + kappaOf ϰ)) x ≤
        ENNReal.ofReal (Cp p)

/-- Internal (#98; TeX L14746–14752). I bounds the signed completed second group
on activity and strict subcap. The constants of the negative logarithmic term precede δ. -/
@[expose] def NearYMExpectationAt (b η C : ℝ) : Prop :=
  0 < b ∧ 0 < η ∧ 0 ≤ C ∧ ∀ m : ℕ,
    let j := m + 1
    let A := R.active D k j ∩ {x | R.T j x < (R.L m x)⁻¹}
    SignedConditionalBound P (R.G m) ((A ∩ R.whole D W j).indicator (R.second D k W j))
      (A.indicator (fun x => -b * |Real.log (R.T j x)| ^ (1 + η) / R.T j x + C))

/-- Internal (#98; TeX L15239–15252). J centers the completed second group at the
incoming history and bounds the excess above the subcap-centered threshold after a tower. -/
@[expose] def SecondFluctuationAt (Cp : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, 0 < p → 0 < Cp p ∧ ∀ m : ℕ,
    let j := m + 1
    let step := j + 1
    let F := (R.whole D W step).indicator (R.second D k W step)
    let Fstrict := (R.whole D W step ∩ {x | R.T step x < (R.L j x)⁻¹}).indicator
      (R.second D k W step)
    FiniteConditionalParts P (R.G j) F ∧ FiniteConditionalParts P (R.G j) Fstrict ∧
    (∀ᵐ x ∂P, condLExp (R.G j) P (absMomentIntegrand (p : ℝ) (F - signedMean P (R.G j) F)) x ≤
      (R.active D k step).indicator (fun y => ENNReal.ofReal
        (Cp p * R.T step y ^ ((p : ℝ) * (-1 + 2 * kappaOf ϰ)))) x) ∧
    ∀ᵐ x ∂P, condMoment P (R.G m) (p : ℝ)
      (fun y => F y - signedMean P (R.G j) Fstrict y - R.T step y ^ (-1 + kappaOf ϰ)) x ≤
        ENNReal.ofReal (Cp p)

/-- Internal (#98; TeX L14315–14331, L14908–14950). K gives the recursion for each
noninitial step and the separate first-step estimate in the original real initial level. -/
@[expose] def MainAt (L₀ K : ℝ) (Cp : ℝ → ℝ) : Prop :=
  0 ≤ K ∧ (∀ p ≥ 1, 0 < Cp p) ∧
  ∃ Y : ℕ → Ω → ℝ,
    (∀ j : ℕ, 1 ≤ j → Measurable[R.G (j + 1), borel ℝ] (Y (j + 1))) ∧
    (∀ m : ℕ, ∀ᵐ x ∂P,
      let j := m + 1
      R.X k (j + 1) x ≤ R.X k j x - 3 * k.Cchange * (R.T (j + 1) x)⁻¹ + Y (j + 1) x + K) ∧
    (∀ (m : ℕ) (p : ℝ), 1 ≤ p →
      let j := m + 1
      condMoment P (R.G m) p (fun x => Y (j + 1) x - 2 * k.Cchange * (R.T (j + 1) x)⁻¹)
        ≤ᵐ[P] fun _ => ENNReal.ofReal (Cp p)) ∧
    ∀ p ≥ 1, condLExp (𝓕 0) P (fun x => R.XENN k 1 x ^ p) ≤ᵐ[P]
      fun x => ENNReal.ofReal (Cp p) * (R.XENN k 0 x ^ (4 * p) + ENNReal.ofReal L₀ ^ (4 * p))

/-- Internal (#98; TeX L14299–14310, L15298–15344). L takes versions with a
common full-measure event for the real-horizon supremum and limsup. The spatial energy
at a crossing is evaluated at the successor of the crossing index. -/
@[expose] def UniformAt (L₀ : ℝ) (Cp : ℝ → ℝ) : Prop :=
  (∀ᵐ x ∂P, Tendsto (fun m => R.t m x) atTop (𝓝 ⊤)) ∧
  (∀ t > (0 : ℝ), ∀ᵐ x ∂P, ∃ m : ℕ, 1 ≤ m ∧ t ≤ R.tReal m x) ∧
  ∀ p ≥ 1, 0 < Cp p ∧ ∃ (Zn : ℕ → Ω → ℝ≥0∞) (Zt : ℝ → Ω → ℝ≥0∞),
    (∀ m, AEMeasurable (R.XENN k m) P ∧ Measurable[𝓕 0] (Zn m) ∧
      Zn m =ᵐ[P] condLExp (𝓕 0) P (fun x => R.XENN k m x ^ p)) ∧
    (∀ t > 0, AEMeasurable (fun x => R.XENN k (R.crossing D W t x + 1) x) P ∧
      Measurable[𝓕 0] (Zt t) ∧
      Zt t =ᵐ[P] condLExp (𝓕 0) P (fun x => R.XENN k (R.crossing D W t x + 1) x ^ p)) ∧
    ∀ᵐ x ∂P,
      let B := ENNReal.ofReal (Cp p) * (R.XENN k 0 x ^ (4 * p) + ENNReal.ofReal L₀ ^ (4 * p))
      (⨆ m, Zn m x) ≤ B ∧ limsup (fun m => Zn m x) atTop ≤ ENNReal.ofReal (Cp p) ∧
      (⨆ t > 0, Zt t x) ≤ B ∧ limsup (fun t => Zt t x) atTop ≤ ENNReal.ofReal (Cp p)

/-- Internal (#98; TeX L14335–14388). The landed inverse-moment and cap estimates
in source indexing. The gamma correction uses the ordinary tail coefficient c. -/
@[expose] def ModifiedInverseAt (c : ℝ) (Cshort : ℝ → ℝ) : Prop :=
  0 < c ∧
  (∀ (m : ℕ) (x : Ω), (R.T (m + 1) x)⁻¹ ≤ 2 / ε * R.X k m x + δ⁻¹ + ε⁻¹ + R.L m x) ∧
  ∀ p ≥ 1, 0 ≤ Cshort p ∧ ∀ m : ℕ,
    let j := m + 1
    let ℓ := lambda1Of ϰ
    let C := p / (ℓ * c ^ (1 + p / ℓ)) * Real.Gamma (p / ℓ)
    Measurable[mΩ] (R.τNN D W j) ∧
    (condLExp (R.G m) P (fun x => ENNReal.ofReal (R.τ D W j x ^ (-p))) ≤ᵐ[P]
      fun x => ENNReal.ofReal (R.T j x ^ (-p) + C)) ∧
    condLExp (R.G m) P ((R.whole D W j)ᶜ.indicator (fun x => ENNReal.ofReal (R.τ D W j x ^ (-p))))
      ≤ᵐ[P] fun _ => ENNReal.ofReal (Cshort p)

/-- Internal (#98; TeX L14712–14740). Combined endpoint moments after applying the
tower to the completed branch and adding the shortened branch. -/
@[expose] def ModifiedMomentsAt (Cp : ℝ → ℝ) : Prop :=
  ∀ p ≥ 1, 0 < Cp p ∧ ∀ m : ℕ,
    let F := endpointNormPowerSum D k R W p m
    AEMeasurable F P ∧ condLExp (R.G m) P F ≤ᵐ[P] fun _ => ENNReal.ofReal (Cp p)

end RunRows

/-- Internal (#98; TeX L14526–14558). J5b's quantitative transfer expansion. -/
@[expose] def transferExpansionGoal (S : YMHSetting n 𝔤 V) : Prop :=
  ForModifiedRuns.{uLaw} S ℝ fun _ _ _ C _ _ {_ _ _ _ _ _} [_] _ D k R P W =>
    0 < C ∧ TransferExpansionAt D k R P W C

/-- Internal (#98; TeX L14394–14444). J6's endpoint remainder estimates. -/
@[expose] def modifiedRemainderGoal (S : YMHSetting n 𝔤 V) : Prop :=
  ForModifiedRuns.{uLaw} S (ℝ → ℝ) fun _ _ _ Krem _ _ {_ _ _ _ _ _} [_] _ D k R P W =>
    (∀ β, 0 < Krem β) ∧ ModifiedRemainderAt D k R P W Krem

/-- Internal (#98; TeX L14449–14484). J7's basic and adjacent-slab bounds. -/
@[expose] def modifiedBasicGoal (S : YMHSetting n 𝔤 V) : Prop :=
  ForModifiedRuns.{uLaw} S ℝ fun C₀ _ _ C _ _ {_ _ _ _ _ _} [_] _ D k R P W =>
    0 < C ∧ ModifiedBasicAt D k R P W C₀ C

/-- Internal (#98; TeX L14489–14518). J8's initial and repeated energy expansions. -/
@[expose] def modifiedExpansionGoal (S : YMHSetting n 𝔤 V) : Prop :=
  ForModifiedRuns.{uLaw} S ℝ fun _ _ _ C _ _ {_ _ _ _ _ _} [_] _ D k R P W =>
    0 < C ∧ ModifiedExpansionAt D k R P W C

/-- Internal (#98; TeX L14713–14722; strengthened). J9's completed moments, with the
Gaussian coefficient allowed to depend on δ. -/
@[expose] def modifiedCompletedGoal (S : YMHSetting n 𝔤 V) : Prop :=
  ForModifiedRuns.{uLaw} S (ℝ → ℝ) fun _ _ _ C _ _ {_ _ _ δ _ _} [_] _ D k R P W =>
    CompletedAt D k R P W (C δ)

/-- Internal (#98; TeX L14723–14740). J10's shortened moments, with constants in δ and p. -/
@[expose] def modifiedShortenedGoal (S : YMHSetting n 𝔤 V) : Prop :=
  ForModifiedRuns.{uLaw} S (ℝ → ℝ → ℝ) fun _ _ _ C _ _ {_ _ _ δ _ _} [_] _ D k R P W =>
    ShortenedAt D k R P W (C δ)

/-- Internal (#98; TeX L15026–15028, L15141–15147, L15256–15262). Merged J11/E,
with all three unrestricted positive-lag moment estimates. -/
@[expose] def unrestrictedForecastGoal (S : YMHSetting n 𝔤 V) : Prop :=
  ForModifiedRuns.{uLaw} S (ℝ → ℝ → ℝ) fun _ _ _ C _ _ {_ _ _ δ _ _} [_] _ D k R P W =>
    UnrestrictedAt D k R P W (C δ)

/-- Internal (#98; TeX L14645–14710, L15017–15024). J12's three rare events with
coefficients uniform over the allowed δ interval. -/
@[expose] def modifiedRareGoal (S : YMHSetting n 𝔤 V) : Prop :=
  ForModifiedRuns.{uLaw} S (ℝ × ℝ) fun _ _ _ B _ _ {_ _ _ _ _ _} [_] _ D k R P W =>
    RareAt D k R P W B.1 B.2

/-- Internal (#98; TeX L14956–15077, L15129–15163). F's rare-error and level balances. -/
@[expose] def rareErrorsGoal (S : YMHSetting n 𝔤 V) : Prop :=
  ForModifiedRuns.{uLaw} S (ℝ → ℝ → ℝ → ℝ) fun _ _ _ C _ _ {_ _ _ δ _ _} [_] _ D k R P W =>
    RareErrorsAt D k R P W (C δ)

/-- Internal (#98; TeX L15079–15093). G's signed first-group mean at the common
coefficient, uniform over both predictable offsets. -/
@[expose] def firstMeanGoal (S : YMHSetting n 𝔤 V) : Prop :=
  ForModifiedRuns.{uLaw} S Unit fun _ _ _ _ _ _ {_ _ _ _ _ _} [_] _ D k R P W =>
    FirstMeanAt D k R P W

/-- Internal (#98; TeX L15096–15109). H's centered first-group moment and excess. -/
@[expose] def firstFluctuationGoal (S : YMHSetting n 𝔤 V) : Prop :=
  ForModifiedRuns.{uLaw} S (ℝ → ℕ → ℝ) fun _ _ _ C _ _ {_ _ _ δ _ _} [_] _ D k R P W =>
    FirstFluctuationAt D k R P W (C δ)

/-- Internal (#98; TeX L14746–14752). I's near-Yang–Mills signed mean on active strict
subcap. The negative coefficient and logarithmic exponent are uniform in δ. -/
@[expose] def nearYMExpectationGoal (S : YMHSetting n 𝔤 V) : Prop :=
  ForModifiedRuns.{uLaw} S (ℝ × ℝ × (ℝ → ℝ)) fun _ _ _ B _ _ {_ _ _ δ _ _} [_] _ D k R P W =>
    NearYMExpectationAt D k R P W B.1 B.2.1 (B.2.2 δ)

/-- Internal (#98; TeX L15239–15252). J's centered second-group moment and excess. -/
@[expose] def secondFluctuationGoal (S : YMHSetting n 𝔤 V) : Prop :=
  ForModifiedRuns.{uLaw} S (ℝ → ℕ → ℝ) fun _ _ _ C _ _ {_ _ _ δ _ _} [_] _ D k R P W =>
    SecondFluctuationAt D k R P W (C δ)

/-- Internal (#98; TeX L14315–14331, L14886–14953). K's main iteration on every lawful
run in the shared parameter regime. -/
@[expose] def mainIterationGoal (S : YMHSetting n 𝔤 V) : Prop :=
  ForModifiedRuns.{uLaw} S ((ℝ → ℝ) × (ℝ → ℝ → ℝ))
    fun _ _ _ B L₀ _ {_ _ _ δ _ _} [_] _ _ k R P _ =>
      MainAt k R P L₀ (B.1 δ) (B.2 δ)

/-- Internal (#98; TeX L14299–14310, L15298–15344). L's discrete and physical-time
uniform bounds on every lawful run in the shared parameter regime. -/
@[expose] def uniformIterationGoal (S : YMHSetting n 𝔤 V) : Prop :=
  ForModifiedRuns.{uLaw} S (ℝ → ℝ → ℝ) fun _ _ _ C L₀ _ {_ _ _ δ _ _} [_] _ D k R P W =>
    UniformAt D k R P W L₀ (C δ)

/-- Internal (#98; TeX L14300–15109, L15239–15344). Bounds for the common-run assembly.
The main and uniform constants and all three endpoint moment constants allow δ dependence. -/
structure StepBounds where
  transfer : ℝ
  remainder : ℝ → ℝ
  basic : ℝ
  expansion : ℝ
  rareCoefficient : ℝ
  rareConstant : ℝ
  inverseShortened : ℝ → ℝ
  completed : ℝ → ℝ
  shortened : ℝ → ℝ → ℝ
  moments : ℝ → ℝ → ℝ

/-- Internal (#98; TeX L14645–15344). The common-run bounds for M's remaining rows and
main and uniform conclusions. -/
structure PacketBounds extends StepBounds where
  unrestricted : ℝ → ℝ → ℝ
  rareErrors : ℝ → ℝ → ℝ → ℝ
  firstFluctuation : ℝ → ℕ → ℝ
  decayCoefficient : ℝ
  decayExponent : ℝ
  decayError : ℝ → ℝ
  secondFluctuation : ℝ → ℕ → ℝ
  mainK : ℝ → ℝ
  mainMoments : ℝ → ℝ → ℝ
  uniform : ℝ → ℝ → ℝ

/-- Internal (#98; TeX L14335–14740). The common step rows used in J13 and M. -/
@[expose] def StepEstimatesAt {𝓕 : Filtration ℝ≥0 mΩ} (D : ModifiedData S ϰ a ε δ γ₀)
    (k : Coefficients) (R : ModifiedRun S ϰ a ε δ γ₀ 𝓕) (P : Measure Ω)
    (W : Ω → ℝ → TestDual Noise) (c C₀ : ℝ) (B : StepBounds) : Prop :=
  0 < B.transfer ∧ 0 < B.basic ∧ 0 < B.expansion ∧ (∀ β, 0 < B.remainder β) ∧
  ModifiedInverseAt D k R P W c B.inverseShortened ∧ TransferExpansionAt D k R P W B.transfer ∧
  ModifiedRemainderAt D k R P W B.remainder ∧ ModifiedBasicAt D k R P W C₀ B.basic ∧
  ModifiedExpansionAt D k R P W B.expansion ∧ CompletedAt D k R P W (B.completed δ) ∧
  ShortenedAt D k R P W (B.shortened δ) ∧ RareAt D k R P W B.rareCoefficient B.rareConstant ∧
  ModifiedMomentsAt D k R P W (B.moments δ)

/-- Internal (#98; TeX L14335–14740). J13 assembles the step estimates with one shared
run and the ordinary estimates on its own base. -/
@[expose] def modifiedStepEstimatesGoal (S : YMHSetting n 𝔤 V) : Prop :=
  WithModifiedRun.{uLaw} S StepBounds
    fun _ _ C₀ _ c _ _ B _ _ {_ _ _ _ _ _} [_] _ D k R P W =>
      StepEstimatesAt D k R P W c C₀ B

/-- Internal (#98; TeX L14299–14331, L14335–14740, L15298–15344). J13/M's full source
review packet places the step estimates, recursion and uniform moments on one witness. -/
@[expose] def modifiedPacketGoal (S : YMHSetting n 𝔤 V) : Prop :=
  WithModifiedRun.{uLaw} S PacketBounds
    fun _ _ C₀ _ c _ _ B L₀ _ {_ _ _ δ _ _} [_] _ D k R P W =>
      StepEstimatesAt D k R P W c C₀ B.toStepBounds ∧
      UnrestrictedAt D k R P W (B.unrestricted δ) ∧ RareErrorsAt D k R P W (B.rareErrors δ) ∧
      FirstMeanAt D k R P W ∧ FirstFluctuationAt D k R P W (B.firstFluctuation δ) ∧
      NearYMExpectationAt D k R P W B.decayCoefficient B.decayExponent (B.decayError δ) ∧
      SecondFluctuationAt D k R P W (B.secondFluctuation δ) ∧
      MainAt k R P L₀ (B.mainK δ) (B.mainMoments δ) ∧ UniformAt D k R P W L₀ (B.uniform δ)

/-- Internal (#98; TeX L13080–13093). Continuity of the spatial Jensen integrand
and integrability of the iterated main term follow from continuity on the closed window. -/
private theorem nearYMMainTerm_integrable_of_continuousOn {σ U : ℝ} {A : ℝ → Torus2 → ℝ}
    (hA : ContinuousOn (Function.uncurry A) (Icc (0 : ℝ) σ ×ˢ (univ : Set Torus2))) :
    (∀ s ∈ Icc (0 : ℝ) σ, Continuous (fun y => A s y ^ 2 * Real.exp (2 * A s y * (U - s)))) ∧
    IntegrableOn (fun s => ∫ y : Torus2, A s y ^ 2 * Real.exp (2 * A s y * (U - s))) (Ioc 0 σ) := by
  let f (s : Icc (0 : ℝ) σ) (y : Torus2) := A s y ^ 2 * Real.exp (2 * A s y * (U - s))
  have hA' : Continuous (fun p : Icc (0 : ℝ) σ × Torus2 => A p.1 p.2) :=
    hA.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.property, mem_univ p.2⟩)
  have hf : Continuous (Function.uncurry f) := by
    dsimp [Function.uncurry, f]
    exact (hA'.pow 2).mul (Real.continuous_exp.comp
      ((continuous_const.mul hA').mul
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))))
  refine ⟨?_, ?_⟩
  · intro s hs
    let s' : Icc (0 : ℝ) σ := ⟨s, hs⟩
    change Continuous (Function.uncurry f ∘ fun y : Torus2 => (s', y))
    exact hf.comp (continuous_const.prodMk continuous_id)
  have hIntegral : Continuous (fun s : Icc (0 : ℝ) σ => ∫ y : Torus2, f s y) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := volume) hf
        (isCompact_univ : IsCompact (univ : Set Torus2)))
  have hWindow : ContinuousOn
      (fun s => ∫ y : Torus2, A s y ^ 2 * Real.exp (2 * A s y * (U - s))) (Icc (0 : ℝ) σ) :=
    continuousOn_iff_continuous_domRestrict.mpr hIntegral
  exact hWindow.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- Internal (#98; TeX L13080–13093). On the closed smooth slab the actual adjoint
curvature coefficient is continuous, as is the spatial Jensen integrand. The main-term
Bochner integral over the first window is integrable. -/
theorem nearYMMainTerm_integrable (S : YMHSetting n 𝔤 V) {σ U : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hU : 0 < U) (hσ : σ ≤ U) (hB : IsYMFlowOn S (Icc 0 U) B) :
    let A (s : ℝ) (y : Torus2) := ‖(S.bracket (curvature S (B s) y 0 1)).toContinuousLinearMap‖
    (∀ s ∈ Icc (0 : ℝ) σ, Continuous (A s)) ∧
    (∀ s ∈ Icc (0 : ℝ) σ, Continuous (fun y => A s y ^ 2 * Real.exp (2 * A s y * (U - s)))) ∧
    IntegrableOn (fun s => ∫ y : Torus2, A s y ^ 2 * Real.exp (2 * A s y * (U - s))) (Ioc 0 σ) := by
  intro A
  let F (p : ℝ × Torus2) := curvature S (B p.1) p.2 0 1
  have hLift : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => F (p.1, torusProj p.2))
      (Icc 0 U ×ˢ univ) :=
    contDiffOn_curvature S hU (m := 1) (hB.1.of_le (by simp))
  have hF : ContinuousOn F (Icc 0 U ×ˢ univ) := continuousOn_torus_slab_of_lift hLift.continuousOn
  have hAd : ContinuousOn (Function.uncurry A) (Icc 0 U ×ˢ univ) :=
    (S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn hF).norm
  have hA : ContinuousOn (Function.uncurry A) (Icc 0 σ ×ˢ univ) :=
    hAd.mono (Set.prod_mono (Icc_subset_Icc_right hσ) Subset.rfl)
  refine ⟨?_, nearYMMainTerm_integrable_of_continuousOn (U := U) (A := A) hA⟩
  intro s hs
  change Continuous (Function.uncurry A ∘ fun y : Torus2 => (s, y))
  exact hA.comp_continuous (continuous_const.prodMk continuous_id) (fun y => ⟨hs, mem_univ y⟩)

/-- Internal (#98; TeX L2205–2224, L12824–13100, L14768–14798). D/job 6 gives the
negative signed expectation for the smooth first-half convolution at the terminal time
and identifies it with propagation of the tested midpoint for any index κ′ in `(0, 2]`. -/
@[expose] def wholeSlabDecayGoal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
  ∀ C₁ C₂ : ℝ, 0 < C₁ → 0 < C₂ → ∃ b η T₀ : ℝ, 0 < b ∧ 0 < η ∧ 0 < T₀ ∧
    ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Conn) (hW : IsCylindricalWiener 𝓕 P W),
    ∀ (T : ℝ), T ∈ Ioo 0 T₀ → ∀ (B : ℝ → Torus2 → Conn) (q : Kern),
      IsYMFlowOn S (Icc 0 T) B → IsCovHeatKernelCurv S S.bracket T B q →
      lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
      nearYMWholeSlab_dissipation S B 0 T ≤ C₁ / Real.sqrt T →
      C₂ * |Real.log T| / T ≤ curvatureL2 S (B T) →
      ∃ Z : Torus2 × Ω → Conn, StronglyMeasurable Z ∧ MemLp Z 2 ((volume : Measure Torus2).prod P) ∧
        (∀ x : Torus2, ∀ᵐ w ∂P, Tendsto
          (fun r => noisePathIntegral (W w) (fun s y => q s y T x) r (T / 2))
          (𝓝[>] (0 : ℝ)) (𝓝 (Z (x, w)))) ∧
        (∀ {κ' : ℝ}, 0 < κ' → κ' ≤ 2 →
          ∀ {Ψ : Ω → TestDual Conn} {v : Ω → ℝ → Torus2 → Conn},
          NearYMWholeSlabTestedMidpoint hW q (T / 2) Ψ →
          (∀ᵐ w ∂P, IsCovHeatPropagationCurv S S.bracket κ' (T / 2)
            (fun r => B (T / 2 + r)) (Ψ w) (v w)) →
          ∀ᵐ w ∂P, ∀ x : Torus2, v w (T / 2) x = Z (x, w)) ∧
        let cost := fun w => ∫ x : Torus2, inner ℝ (curvature S (B T) x 0 1)
          (S.bracket (Z (x, w) 0) (Z (x, w) 1))
        Integrable cost P ∧ (∫ w, cost w ∂P) ≤ -b * |Real.log T| ^ (1 + η) / T

end YangMillsGlobal.Modified
