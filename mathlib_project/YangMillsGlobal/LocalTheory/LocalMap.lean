module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YInl
public import YangMillsGlobal.Frozen.Local.YInr
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Params.Lambda1Of
public import YangMillsGlobal.Frozen.Params.ThetaOf
public import YangMillsGlobal.Frozen.Renorm.Bil
public import YangMillsGlobal.Frozen.Renorm.CasimirGG
public import YangMillsGlobal.Frozen.Renorm.CasimirGV
public import YangMillsGlobal.Frozen.Renorm.CasimirVG
public import YangMillsGlobal.Frozen.Renorm.CRho
public import YangMillsGlobal.Frozen.Renorm.SigmaSq
public import YangMillsGlobal.Frozen.Section5.DeterministicConnectionForce
public import YangMillsGlobal.Frozen.Section5.DeterministicHiggsOperator
public import YangMillsGlobal.Frozen.Section5.HiggsCube
public import YangMillsGlobal.Frozen.Section8.EnhancedData
public import YangMillsGlobal.Frozen.Section8.EnhancedAnsatzLinear
public import YangMillsGlobal.LocalTheory.LocalBall

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# The local fixed-point map

The five guarded outputs of the §8.5 map, its blockwise Duhamel rows, the §8.2 deterministic
blocks, and the carrier lemmas for their support and norms.

Source `Yang-Mills_Global.tex`, L10575–10625, L8115–8189, L7904–7914.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal TensorProduct

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

@[expose] section

/-! ## (a) Sector sets, capped scale sets, guarded blockwise Duhamel sums -/

/-- Internal (`local:eq-ll-theta`, `local:def-paraproduct`, L7948–7962). Admissible pairs
`(M, N) = (2^{v.1}, 2^{v.2})` with `M ≪_θ N` (`M ≤ N^{1−θ}`). The `≻` sector is this type with
the roles of the two factors exchanged. Literally the `Pairs` of `nlStochasticLow_bilinear_le`. -/
abbrev LowHighPairs (T θ : ℝ) : Type :=
  {v : ℕ × ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ v.1 ∧ lowDyadicScale T ≤ (2 : ℝ) ^ v.2 ∧
    (2 : ℝ) ^ v.1 ≤ ((2 : ℝ) ^ v.2) ^ (1 - θ)}

/-- Internal (L7950–7962). Admissible resonant pairs `M ∼_θ N` (neither `≪_θ` nor `≫_θ`);
literally the `Pairs` of `nlYHighHigh_bilinear_le`/`nlTotalDerivative_bilinear_le` and the
`Res` of `makeEnhancedData`. -/
abbrev ResonantPairs (T θ : ℝ) : Type :=
  {v : ℕ × ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ v.1 ∧ lowDyadicScale T ≤ (2 : ℝ) ^ v.2 ∧
    ¬ ((2 : ℝ) ^ v.1 ≤ ((2 : ℝ) ^ v.2) ^ (1 - θ)) ∧
    ¬ ((2 : ℝ) ^ v.2 ≤ ((2 : ℝ) ^ v.1) ^ (1 - θ))}

/-- Internal (L7950–7962). Admissible nonresonant pairs `M ≁_θ N`; the `Pairs` of
`nlNonres_bilinear_le`. -/
abbrev NonresonantPairs (T θ : ℝ) : Type :=
  {v : ℕ × ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ v.1 ∧ lowDyadicScale T ≤ (2 : ℝ) ^ v.2 ∧
    ((2 : ℝ) ^ v.1 ≤ ((2 : ℝ) ^ v.2) ^ (1 - θ) ∨
      (2 : ℝ) ^ v.2 ≤ ((2 : ℝ) ^ v.1) ^ (1 - θ))}

/-- Internal (L7962–7964, `Q(U_⋆, V_⋆) := Σ_{M,N ≥ N_lo}`). All admissible pairs; the `Pairs`
of `nlRemainders_bilinear_le`. -/
abbrev AdmissiblePairs (T : ℝ) : Type :=
  {v : ℕ × ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ v.1 ∧ lowDyadicScale T ≤ (2 : ℝ) ^ v.2}

/-- Internal (R-042 (1)). The capped admissible scales `N_lo ≤ 2^k`, `k ≤ J`; at `J = m + 1`
the `cap` of B1–B4 and P1. -/
noncomputable def cappedScales (T : ℝ) (J : ℕ) : Finset ℕ :=
  (Finset.range (J + 1)).filter fun k => lowDyadicScale T ≤ (2 : ℝ) ^ k

/-- Internal (L7950). The admissible scales `l ≤ k` with `2^l ≪_θ 2^k`; the `low k` of B1–B4
and P1. -/
noncomputable def lowScales (T θ : ℝ) (k : ℕ) : Finset ℕ :=
  (Finset.range (k + 1)).filter fun l =>
    lowDyadicScale T ≤ (2 : ℝ) ^ l ∧ (2 : ℝ) ^ l ≤ ((2 : ℝ) ^ k) ^ (1 - θ)

/-- Internal (R-039, R-046 (1)). The guarded post-Duhamel sector sum
`K ↦ Σ'_{v} 𝒟_K(F v)`. The guard is the `tsum` convention: off summability the value is the
junk `0`; the row estimates conclude per-pair finiteness and absolute summability. -/
noncomputable def pairDuhamel {ι : Type*}
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ)
    (F : ι → ℝ → Torus2 → Y) : ℕ → ℝ → Torus2 → Y :=
  fun k t x => ∑' v : ι, dyadicDuhamel K χ ((2 : ℝ) ^ k) (F v) t x

/-- Internal (`local:Duh-LWP-block`, L7887–7892). Blocks of a function-level forcing. -/
noncomputable def blockDuhamel (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ)
    (F : ℝ → Torus2 → Y) : ℕ → ℝ → Torus2 → Y :=
  fun k t x => dyadicDuhamel K χ ((2 : ℝ) ^ k) F t x

/-- Internal (normalising guard, L10586, R-046 (3)). Keeps a block only at admissible scales and
times `c/N² < t ≤ T`; it is exactly the complement of the vanishing set of
`IsLocalBlockSupported T c`. On `(0, T]` at admissible scales it changes nothing for the Duhamel
outputs when `c ≤ 1/16` (`dyadicDuhamel_eq_zero_of_le`, HorizonRestriction.lean:346). -/
noncomputable def localBlockGuard {E : Type*} [Zero E] (T c : ℝ)
    (φ : ℕ → ℝ → Torus2 → E) : ℕ → ℝ → Torus2 → E :=
  fun j t x =>
    if lowDyadicScale T ≤ (2 : ℝ) ^ j ∧ c / ((2 : ℝ) ^ j) ^ 2 < t ∧ t ≤ T then φ j t x else 0

/-- Internal (the A-024 support premise, R-039 "support constant"; R-046 (4)). The blocks vanish
at admissible scales for `t ∈ [0, T]` with `t < c/N²`. This is literally the support premise of
the row estimates P1–P8 (stated there inline for `Y`-valued sequences). For the §8.2 blocks and
the Duhamel-type quadratic objects it follows from `supp χ ⊆ [1/16, 16]`; for the actual linear
blocks it is a #106 deliverable. Unlike `IsLocalBlockSupported`, nothing is asserted after `T`. -/
def VanishesEarly {E : Type*} [Zero E] (T c : ℝ) (φ : ℕ → ℝ → Torus2 → E) : Prop :=
  ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Icc (0 : ℝ) T,
    t < c / ((2 : ℝ) ^ j) ^ 2 → φ j t = 0

/-! ## (b) The deterministic block pair of §8.2 (L7904–7914; R-044 (4)) -/

/-- Internal (`local:eq-Sdet-N`, L7904–7906). `S_N = 𝒟^F_{B,N}(RHS of local:eq-Sdet)`; the body
is the inline block of the sealed `deterministic_components_solution_norms` (A-030). -/
noncomputable def deterministicConnBlocks (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (χ : ℝ → ℝ)
    (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V) :
    ℕ → ℝ → Torus2 → OneFormVal 𝔤 :=
  fun j => dyadicDuhamel q χ ((2 : ℝ) ^ j)
    (fun t => deterministicConnectionForce S (B t) (C t) (H t))

/-- Internal (`local:eq-higgsdet-N`, L7908–7914; R-044 (1)). `h_N = χ_N(t) v(t) + 𝒟_{B,N}(…)`,
the source-time-zero block being `χ_N(t)·v(t,x)` for the class-2κ propagation `v`; the body is the
inline block of the sealed A-030 statement. -/
noncomputable def deterministicHiggsBlocks (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V)
    (χ : ℝ → ℝ) (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V)
    (v : ℝ → Torus2 → V) : ℕ → ℝ → Torus2 → V :=
  fun j t x => dyadicCutoffN χ ((2 : ℝ) ^ j) t • v t x +
    dyadicDuhamel p χ ((2 : ℝ) ^ j) (fun s y =>
      deterministicHiggsOperator S (B s) (C s) (H s) y -
        covLap (higgsAct S) (B s) (H s) y - higgsCube (H s y)) t x

/-! ## (c) Unified unknowns `W`, `R` and the deterministic part (L10600–10607) -/

/-- Internal (L10601). The deterministic part `S_⋆ ⊕ h_⋆` as a `Y`-valued sequence. -/
noncomputable def localDetY (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V) :
    ℕ → ℝ → Torus2 → Y :=
  fun j t x => yInl (Sd j t x) + yInr (hd j t x)

/-- Internal (L10604–10605). The remainder `R_⋆ ⊕ φ_{R,⋆}`:
`R = quad + phiquad + X^w + X^b + Y`, `φ_R = mixedquad + φ_X + φ_Y`. -/
noncomputable def localRemY (D : EnhancedData 𝔤 V) (u : LocalUnknowns 𝔤 V) :
    ℕ → ℝ → Torus2 → Y :=
  fun j t x =>
    yInl (D.ansatz.quadraticConn j t x + D.ansatz.quadraticHiggsCurrent j t x +
        u.xWhite j t x + u.xBlack j t x + u.yConn j t x) +
      yInr (D.ansatz.quadraticMixed j t x + u.xHiggs j t x + u.yHiggs j t x)

/-- Internal (L8141, L8177–8178). The smooth unknowns `Y_⋆ ⊕ φ_{Y,⋆}`. -/
noncomputable def localSmoothY (u : LocalUnknowns 𝔤 V) : ℕ → ℝ → Torus2 → Y :=
  fun j t x => yInl (u.yConn j t x) + yInr (u.yHiggs j t x)

/-- Internal (L10601–10602). `W_⋆ ⊕ φ_{W,⋆} = (S + R) ⊕ (h + φ_R)`, blockwise, written as
`Wd + Wr` so that the row estimates (input `fun j t x => Wd j t x + Wr j t x`) apply by `rfl`. -/
noncomputable def localW (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (D : EnhancedData 𝔤 V) (u : LocalUnknowns 𝔤 V) : ℕ → ℝ → Torus2 → Y :=
  fun j t x => localDetY Sd hd j t x + localRemY D u j t x

/-- Internal (L8141). `(S + Y) ⊕ (h + φ_Y)`, blockwise. -/
noncomputable def localDetSmoothY (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤)
    (hd : ℕ → ℝ → Torus2 → V) (u : LocalUnknowns 𝔤 V) : ℕ → ℝ → Torus2 → Y :=
  fun j t x => localDetY Sd hd j t x + localSmoothY u j t x

/-- Internal. `∇_{B,i} Ψ_k` for the `Y`-valued linear blocks `g = linear ⊕ philinear`; the `dg`
of B1–B4. -/
noncomputable def linDeriv (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (g : ℕ → ℝ → Torus2 → Y) (i : Fin 2) (k : ℕ) (t : ℝ) (x : Torus2) : Y :=
  covD (yAct S) (B t) i (g k t) x

/-- Internal (L9254). The capped linear function `Ψ ⊕ φ_lin = Σ_{k ∈ cap J} g_k`. -/
noncomputable def linSum (T : ℝ) (J : ℕ) (g : ℕ → ℝ → Torus2 → Y) : ℝ → Torus2 → Y :=
  fun t x => ∑ k ∈ cappedScales T J, g k t x

/-- Internal (L7930–7934). The function `Σ'_{N ≥ N_lo} W_N` of a block sequence (the `Wsum` of
B1–B4, the `w` of P7, P8). -/
noncomputable def blockSum (T : ℝ) (W : ℕ → ℝ → Torus2 → Y) : ℝ → Torus2 → Y :=
  fun t x => ∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, W j t x

/-! ## (d) The three X forcings (L8115–8127) and the five Y/φ_Y forcing groups (L8131–8189) -/

section Forcings


/-- Internal (`local:eq-Xwhiteop-K`, L8115–8116). `[W_{⋆,j} ≺ (2∇^jΨ − ∇Ψ_j)]`, capped; the
`Fwh` of B1. -/
noncomputable def xWhiteForcing (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T θ : ℝ) (J : ℕ)
    (g W : ℕ → ℝ → Torus2 → Y) : ℝ → Torus2 → Y := fun t x =>
  ∑ k ∈ cappedScales T J, ∑ l' ∈ lowScales T θ k,
    yInl (WithLp.toLp 2 (fun a : Fin 2 => ∑ j : Fin 2,
      ((2 : ℝ) • S.bracket ((W l' t x).fst j) ((linDeriv S B g j k t x).fst a) -
        S.bracket ((W l' t x).fst j) ((linDeriv S B g a k t x).fst j))) : OneFormVal 𝔤)

/-- Internal (`local:eq-Xblackop-K`, L8117–8118). `𝐁(φ_{W,⋆} ≺ ∇φ_lin)`; the `Fbl` of B1. -/
noncomputable def xBlackForcing (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T θ : ℝ) (J : ℕ)
    (g W : ℕ → ℝ → Torus2 → Y) : ℝ → Torus2 → Y := fun t x =>
  ∑ k ∈ cappedScales T J, ∑ l' ∈ lowScales T θ k,
    yInl (WithLp.toLp 2 (fun a : Fin 2 =>
      bil S ((W l' t x).snd ⊗ₜ[ℝ] (linDeriv S B g a k t x).snd)) : OneFormVal 𝔤)

/-- Internal (`local:eq-phixop-K`, L8119–8120). `2 W^j_⋆ ≺ ∇_j φ_lin`; the `Fφ` of B2. -/
noncomputable def xHiggsForcing (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T θ : ℝ) (J : ℕ)
    (g W : ℕ → ℝ → Torus2 → Y) : ℝ → Torus2 → Y := fun t x =>
  ∑ k ∈ cappedScales T J, ∑ l' ∈ lowScales T θ k,
    yInr ((2 : ℝ) • ∑ j : Fin 2, S.ρStar ((W l' t x).fst j) (linDeriv S B g j k t x).snd)

/-- Internal (L8121–8123). `𝒳_K(W) = 𝒳^w_K(W) + 𝒳^b_K(W)`; the `X` of B1/B3. -/
noncomputable def xOp (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) (T θ : ℝ) (J : ℕ)
    (g W : ℕ → ℝ → Torus2 → Y)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ) :
    ℕ → ℝ → Torus2 → Y := fun k t x =>
  dyadicDuhamel K χ ((2 : ℝ) ^ k) (xWhiteForcing S B T θ J g W) t x +
    dyadicDuhamel K χ ((2 : ℝ) ^ k) (xBlackForcing S B T θ J g W) t x

/-- Internal (L8119–8120). `φ_{X,K}(W)`; the `Xφ` of B2/B4. -/
noncomputable def xHiggsOp (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) (T θ : ℝ) (J : ℕ)
    (g W : ℕ → ℝ → Torus2 → Y)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ) :
    ℕ → ℝ → Torus2 → Y := fun k t x =>
  dyadicDuhamel K χ ((2 : ℝ) ^ k) (xHiggsForcing S B T θ J g W) t x

/-- Internal (group G1: L8132–8137 and L8173, the data entries). `𝐋_b(quad, ∇Ψ) + (σ²+C_ρ)
Cov^𝔤_𝔤(Ψ) + 𝐋_b(phiquad, ∇Ψ) + 2𝐁(mixedquad ⊜ ∇φ_lin) + (σ²+C_ρ) Cov^𝔤_V(Ψ)` on the `𝔤²`
slot and `2(quad + phiquad)^j ⊜ ∇_jφ_lin + (σ²+C_ρ) Cov^V_𝔤(φ_lin) − 2(∇_jΨ^j) ⊜ mixedquad` on
the `V` slot, i.e. the derivative entries of `makeEnhancedData` (L9284–9302). -/
noncomputable def dataRowForcing (D : EnhancedData 𝔤 V) : ℝ → Torus2 → Y := fun t x =>
  yInl (D.derivative.connBracket t x + D.derivative.higgsCurrentBracket t x +
      (2 : ℝ) • D.derivative.mixedCurrent t x) +
    yInr ((2 : ℝ) • D.derivative.connHiggs t x + (2 : ℝ) • D.derivative.higgsCurrentHiggs t x -
      (2 : ℝ) • D.derivative.divConnMixed t x)


/-- Internal (group G2, row B1: L8139 first term and L8140 first counterterm). The `term` of
`paracontrolled_specific_one` with `W` and `g`. -/
noncomputable def paraRowOne (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T θ : ℝ) (J : ℕ)
    (g W : ℕ → ℝ → Torus2 → Y)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ) (cst : ℝ) : ℝ → Torus2 → Y := fun t x =>
  yInl (WithLp.toLp 2 (fun i : Fin 2 =>
    (∑' v : ResonantPairs T θ, ∑ j : Fin 2,
      ((2 : ℝ) • S.bracket ((xOp S B T θ J g W K χ v.1.1 t x).fst j)
          ((linDeriv S B g j v.1.2 t x).fst i - (linDeriv S B g i v.1.2 t x).fst j) +
        (2 : ℝ) • S.bracket ((xOp S B T θ J g W K χ v.1.1 t x).fst i)
          ((linDeriv S B g j v.1.2 t x).fst j))) +
    cst • casimirGG S (stdOrthonormalBasis ℝ 𝔤) ((blockSum T W t x).fst i)) : OneFormVal 𝔤)

/-- Internal (group G2, row B2: L8139 second term and L8140 second counterterm). -/
noncomputable def paraRowTwo (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T θ : ℝ) (J : ℕ)
    (g W : ℕ → ℝ → Torus2 → Y)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ) (cst : ℝ) : ℝ → Torus2 → Y := fun t x =>
  yInl (WithLp.toLp 2 (fun k : Fin 2 =>
    (2 : ℝ) • (∑' v : ResonantPairs T θ,
      bil S ((xHiggsOp S B T θ J g W K χ v.1.1 t x).snd ⊗ₜ[ℝ] (linDeriv S B g k v.1.2 t x).snd)) +
    cst • casimirGV S (stdOrthonormalBasis ℝ V) ((blockSum T W t x).fst k)) : OneFormVal 𝔤)

/-- Internal (group G2, row B3: L8174 first two terms). -/
noncomputable def paraRowThree (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T θ : ℝ) (J : ℕ)
    (g W : ℕ → ℝ → Torus2 → Y)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ) (cst : ℝ) : ℝ → Torus2 → Y := fun t x =>
  yInr ((2 : ℝ) • (∑' v : ResonantPairs T θ, ∑ j : Fin 2,
      S.ρStar ((xOp S B T θ J g W K χ v.1.1 t x).fst j) (linDeriv S B g j v.1.2 t x).snd) +
    cst • casimirVG S (stdOrthonormalBasis ℝ 𝔤) (blockSum T W t x).snd)

/-- Internal (group G2, row B4: L8174 last term). -/
noncomputable def paraRowFour (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T θ : ℝ) (J : ℕ)
    (g W : ℕ → ℝ → Torus2 → Y)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ) : ℝ → Torus2 → Y := fun t x =>
  yInr (-((2 : ℝ) • ∑' v : ResonantPairs T θ, ∑ j : Fin 2,
    S.ρStar ((linDeriv S B g j v.1.2 t x).fst j) (xHiggsOp S B T θ J g W K χ v.1.1 t x).snd))

end Forcings

section PairForcings


/-- Internal (group G3, resonant, L8141 and L8177–8178). For the pair `(M, N)` (`M` the
stochastic index, `N` the unknown index) with `W = (S+Y) ⊕ (h+φ_Y)`:
`𝐋_b(W_N, ∇Ψ_M) + 2𝐁(φ_{W,N} ⊗ ∇φ_{lin,M})` on `𝔤²` and
`2 W^j_N ∇_jφ_{lin,M} − 2 (∇_jΨ^j_M) φ_{W,N}` on `V` (`𝐋_b` as in L8076). -/
noncomputable def highHighPairForcing (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (g W : ℕ → ℝ → Torus2 → Y) (M N : ℕ) : ℝ → Torus2 → Y := fun t x =>
  yInl (WithLp.toLp 2 (fun a : Fin 2 =>
      (∑ j : Fin 2,
        ((2 : ℝ) • S.bracket ((W N t x).fst j)
            ((linDeriv S B g j M t x).fst a - (linDeriv S B g a M t x).fst j) +
          (2 : ℝ) • S.bracket ((W N t x).fst a) ((linDeriv S B g j M t x).fst j))) +
      (2 : ℝ) • bil S ((W N t x).snd ⊗ₜ[ℝ] (linDeriv S B g a M t x).snd)) : OneFormVal 𝔤) +
    yInr ((2 : ℝ) • (∑ j : Fin 2, S.ρStar ((W N t x).fst j) (linDeriv S B g j M t x).snd) -
      (2 : ℝ) • ∑ j : Fin 2, S.ρStar ((linDeriv S B g j M t x).fst j) (W N t x).snd)

/-- Internal (group G4, resonant total derivatives, L8144–8145 and the first term of L8180).
`−2∇^j[W_N, Ψ^j_M] + ∇[W^j_N, Ψ_{j,M}] − ∇𝐁(φ_{W,N} ⊗ φ_{lin,M})` on `𝔤²` and
`2∇_j(Ψ^j_M φ_{W,N})` on `V`, each derivative a covariant derivative of the pair product. -/
noncomputable def totalDerivativePairForcing (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (g W : ℕ → ℝ → Torus2 → Y) (M N : ℕ) : ℝ → Torus2 → Y := fun t x =>
  (∑ j : Fin 2, covD (yAct S) (B t) j (fun y =>
      yInl (WithLp.toLp 2 (fun a : Fin 2 =>
        (-2 : ℝ) • S.bracket ((W N t y).fst a) ((g M t y).fst j)) : OneFormVal 𝔤)) x) +
    (∑ a : Fin 2, covD (yAct S) (B t) a (fun y =>
      yInl (WithLp.toLp 2 (Pi.single a
        ((∑ j : Fin 2, S.bracket ((W N t y).fst j) ((g M t y).fst j)) -
          bil S ((W N t y).snd ⊗ₜ[ℝ] (g M t y).snd))) : OneFormVal 𝔤)) x) +
    ∑ j : Fin 2, covD (yAct S) (B t) j (fun y =>
      yInr ((2 : ℝ) • S.ρStar ((g M t y).fst j) (W N t y).snd)) x

/-- Internal (group G5, `≻`, L8147 and the second term of L8180). For `M ≪_θ N` (`M` the
stochastic index): `[W_{j,N}, 2∇^jΨ_M − ∇Ψ_{j,M}] + 𝐁(φ_{W,N} ⊗ ∇φ_{lin,M})` on `𝔤²` and
`2 W^j_N ∇_jφ_{lin,M}` on `V`. -/
noncomputable def stochasticLowPairForcing (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (g W : ℕ → ℝ → Torus2 → Y) (M N : ℕ) : ℝ → Torus2 → Y := fun t x =>
  yInl (WithLp.toLp 2 (fun a : Fin 2 =>
      (∑ j : Fin 2,
        ((2 : ℝ) • S.bracket ((W N t x).fst j) ((linDeriv S B g j M t x).fst a) -
          S.bracket ((W N t x).fst j) ((linDeriv S B g a M t x).fst j))) +
      bil S ((W N t x).snd ⊗ₜ[ℝ] (linDeriv S B g a M t x).snd)) : OneFormVal 𝔤) +
    yInr ((2 : ℝ) • ∑ j : Fin 2, S.ρStar ((W N t x).fst j) (linDeriv S B g j M t x).snd)

/-- Internal (group G6, `≁`, L8150 and the third term of L8180). For `M ≁_θ N` (`M` the
stochastic index): `[Ψ^j_M, 2∇_jW_N − ∇W_{j,N}] + 𝐁(φ_{lin,M} ⊗ ∇φ_{W,N})` on `𝔤²` and
`2 Ψ^j_M ∇_jφ_{W,N}` on `V`. -/
noncomputable def nonresonantPairForcing (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (g W : ℕ → ℝ → Torus2 → Y) (M N : ℕ) : ℝ → Torus2 → Y := fun t x =>
  yInl (WithLp.toLp 2 (fun a : Fin 2 =>
      (∑ j : Fin 2,
        ((2 : ℝ) • S.bracket ((g M t x).fst j) ((covD (yAct S) (B t) j (W N t) x).fst a) -
          S.bracket ((g M t x).fst j) ((covD (yAct S) (B t) a (W N t) x).fst j))) +
      bil S ((g M t x).snd ⊗ₜ[ℝ] (covD (yAct S) (B t) a (W N t) x).snd)) : OneFormVal 𝔤) +
    yInr ((2 : ℝ) • ∑ j : Fin 2, S.ρStar ((g M t x).fst j) (covD (yAct S) (B t) j (W N t) x).snd)

/-- Internal (the bilinear form of L8152, L8184 for one input sequence `U`, pair `(M, N)`):
`[U_{j,M}, 2∇^jU_N − ∇U^j_N] + 𝐁(φ_{U,M} ⊗ ∇φ_{U,N})` on `𝔤²` and `2 U^j_M ∇_jφ_{U,N}` on `V`. -/
noncomputable def remainderPairProduct (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (U : ℕ → ℝ → Torus2 → Y) (M N : ℕ) :
    ℝ → Torus2 → Y := fun t x =>
  yInl (WithLp.toLp 2 (fun a : Fin 2 =>
      (∑ j : Fin 2,
        ((2 : ℝ) • S.bracket ((U M t x).fst j) ((covD (yAct S) (B t) j (U N t) x).fst a) -
          S.bracket ((U M t x).fst j) ((covD (yAct S) (B t) a (U N t) x).fst j))) +
      bil S ((U M t x).snd ⊗ₜ[ℝ] (covD (yAct S) (B t) a (U N t) x).snd)) : OneFormVal 𝔤) +
    yInr ((2 : ℝ) • ∑ j : Fin 2, S.ρStar ((U M t x).fst j) (covD (yAct S) (B t) j (U N t) x).snd)

/-- Internal (group G7, L8152 and L8184, read on all admissible pairs as
`Q(W_⋆, ∇W_⋆) − Q(S_⋆, ∇S_⋆)` of `local:def-paraproduct`; see author question AQ1).
The `F` of `nlRemainders_bilinear_le` summed over its bilinear maps. -/
noncomputable def remainderPairForcing (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (W Wd : ℕ → ℝ → Torus2 → Y) (M N : ℕ) :
    ℝ → Torus2 → Y := fun t x =>
  remainderPairProduct S B W M N t x - remainderPairProduct S B Wd M N t x

end PairForcings

section FunctionForcings


/-- Internal (group G8, power rows L8155–8158 and L8186–8188, as functions). With
`u = Ψ ⊕ φ_lin + W ⊕ φ_W` and `s = S ⊕ h`:
`[u_j,[u^j,u]] − [s_j,[s^j,s]] − σ Cov^𝔤_𝔤(u) + 𝐁(φ_u ⊗ u φ_u) − 𝐁(h ⊗ s h) − σ Cov^𝔤_V(u)` on
`𝔤²`, and `u^j u_j φ_u − s^j s_j h − 2σ Cov^V_𝔤(φ_u) − |φ_u|²φ_u + (dim V + 2) σ φ_u + |h|²h`
on `V` (σ = σ²_{ρ,ε}). -/
noncomputable def powerRowForcing (S : YMHSetting n 𝔤 V) (σ : ℝ) (u s : ℝ → Torus2 → Y) :
    ℝ → Torus2 → Y := fun t x =>
  yInl (WithLp.toLp 2 (fun a : Fin 2 =>
      (∑ j : Fin 2, S.bracket ((u t x).fst j) (S.bracket ((u t x).fst j) ((u t x).fst a))) -
      (∑ j : Fin 2, S.bracket ((s t x).fst j) (S.bracket ((s t x).fst j) ((s t x).fst a))) -
      σ • casimirGG S (stdOrthonormalBasis ℝ 𝔤) ((u t x).fst a) +
      bil S ((u t x).snd ⊗ₜ[ℝ] S.ρStar ((u t x).fst a) (u t x).snd) -
      bil S ((s t x).snd ⊗ₜ[ℝ] S.ρStar ((s t x).fst a) (s t x).snd) -
      σ • casimirGV S (stdOrthonormalBasis ℝ V) ((u t x).fst a)) : OneFormVal 𝔤) +
    yInr ((∑ j : Fin 2, S.ρStar ((u t x).fst j) (S.ρStar ((u t x).fst j) (u t x).snd)) -
      (∑ j : Fin 2, S.ρStar ((s t x).fst j) (S.ρStar ((s t x).fst j) (s t x).snd)) -
      ((2 : ℝ) * σ) • casimirVG S (stdOrthonormalBasis ℝ 𝔤) (u t x).snd -
      higgsCube (u t x).snd + (((Module.finrank ℝ V : ℝ) + 2) * σ) • (u t x).snd +
      higgsCube (s t x).snd)

/-- Internal (group G9, L8160 and L8189). `−(1/8π) Cov^𝔤_V(u)` on `𝔤²` and `−𝖬 φ_u` on `V`. -/
noncomputable def countertermRowForcing (S : YMHSetting n 𝔤 V) (u : ℝ → Torus2 → Y) :
    ℝ → Torus2 → Y := fun t x =>
  yInl (WithLp.toLp 2 (fun a : Fin 2 =>
      (-(1 / (8 * Real.pi)) : ℝ) • casimirGV S (stdOrthonormalBasis ℝ V) ((u t x).fst a)) :
        OneFormVal 𝔤) +
    yInr (-(S.mass (u t x).snd))

end FunctionForcings

/-! ## (e) The map Γ_ε on `LocalUnknowns` (L10594–10599) -/

section Map


/-- Internal (L8131–8189 under the R-046 (1) carrier). The `Y`-valued blocks of the joint
smooth remainder `Y_⋆ ⊕ φ_{Y,⋆}`: one `𝒟_K` per function-level group (G1, B1–B4, G8, G9) and
one post-Duhamel sector sum per paraproduct group (G3–G7), all with `𝒟^F ⊕ 𝒟 = yKernel q p`. -/
noncomputable def localYBlocks (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T ϰ : ℝ) (χ : ℝ → ℝ)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V) (ρ : ℝ → ℝ) (m : ℕ) (D : EnhancedData 𝔤 V)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (u : LocalUnknowns 𝔤 V) : ℕ → ℝ → Torus2 → Y :=
  let θ := thetaOf ϰ
  let ε : ℝ := ((2 : ℝ) ^ m)⁻¹
  let σ := sigmaSq ρ ε
  let cst := sigmaSq ρ ε + cRho ρ ε
  let K := yKernel q p
  let J := m + 1
  let g := D.ansatz.linear
  let W := localW Sd hd D u
  let Wd := localDetY Sd hd
  let Ws := localDetSmoothY Sd hd u
  let uFun : ℝ → Torus2 → Y := fun t x => linSum T J g t x + blockSum T W t x
  let sFun : ℝ → Torus2 → Y := blockSum T Wd
  fun k t x =>
    blockDuhamel K χ (dataRowForcing D) k t x +
    blockDuhamel K χ (paraRowOne S B T θ J g W K χ cst) k t x +
    blockDuhamel K χ (paraRowTwo S B T θ J g W K χ cst) k t x +
    blockDuhamel K χ (paraRowThree S B T θ J g W K χ cst) k t x +
    blockDuhamel K χ (paraRowFour S B T θ J g W K χ) k t x +
    pairDuhamel K χ (fun v : ResonantPairs T θ => highHighPairForcing S B g Ws v.1.1 v.1.2) k t x +
    pairDuhamel K χ (fun v : ResonantPairs T θ =>
      totalDerivativePairForcing S B g W v.1.1 v.1.2) k t x +
    pairDuhamel K χ (fun v : LowHighPairs T θ =>
      stochasticLowPairForcing S B g W v.1.1 v.1.2) k t x +
    pairDuhamel K χ (fun v : NonresonantPairs T θ =>
      nonresonantPairForcing S B g W v.1.1 v.1.2) k t x +
    pairDuhamel K χ (fun v : AdmissiblePairs T =>
      remainderPairForcing S B W Wd v.1.1 v.1.2) k t x +
    blockDuhamel K χ (powerRowForcing S σ uFun sFun) k t x +
    blockDuhamel K χ (countertermRowForcing S uFun) k t x

/-- Internal (the map Γ_ε of L10594–10599). The five outputs: `X^w_K = 𝒟^F_K(…)` (L8124),
`X^b_K` (L8126), `φ_{X,K} = 2𝒟_K(…)` (L8127), `Y_K`, `φ_{Y,K}` (L8131–8189), each through the
normalising guard at `c = 1/16` (L10586). The data `D` enters through its entries; `Sd`, `hd`
are the §8.2 blocks in the theorems below. -/
noncomputable def localMap (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T ϰ : ℝ) (χ : ℝ → ℝ)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V) (ρ : ℝ → ℝ) (m : ℕ) (D : EnhancedData 𝔤 V)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (u : LocalUnknowns 𝔤 V) : LocalUnknowns 𝔤 V :=
  let θ := thetaOf ϰ
  let K := yKernel q p
  let J := m + 1
  let g := D.ansatz.linear
  let W := localW Sd hd D u
  { xWhite := localBlockGuard T (1 / 16) fun k t x =>
      (dyadicDuhamel K χ ((2 : ℝ) ^ k) (xWhiteForcing S B T θ J g W) t x).fst
    xBlack := localBlockGuard T (1 / 16) fun k t x =>
      (dyadicDuhamel K χ ((2 : ℝ) ^ k) (xBlackForcing S B T θ J g W) t x).fst
    xHiggs := localBlockGuard T (1 / 16) fun k t x =>
      (dyadicDuhamel K χ ((2 : ℝ) ^ k) (xHiggsForcing S B T θ J g W) t x).snd
    yConn := localBlockGuard T (1 / 16) fun k t x =>
      (localYBlocks S B T ϰ χ q p ρ m D Sd hd u k t x).fst
    yHiggs := localBlockGuard T (1 / 16) fun k t x =>
      (localYBlocks S B T ϰ χ q p ρ m D Sd hd u k t x).snd }

end Map

/-! ## (f) Norm quantities of the estimates -/

/-- Internal. The deterministic block size: the sum, over the seven `(α, η)` used by the row
estimates P1–P8 (all with `0 ≤ α ≤ 2`, `η ≤ 0`, `α + η ≤ −κ`, hence controlled by §8.2), of the
component norms of `S_⋆` and `h_⋆`. -/
noncomputable def detBlockSize (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T ϰ : ℝ) (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V) : ℝ≥0∞ :=
  let κ := kappaOf ϰ
  let pairs : List (ℝ × ℝ) :=
    [(2 * κ, -3 * κ), (1 - 3 * κ, -1 + 2 * κ), (1 + 2 * κ, -1 - 3 * κ),
      (lambdaOf ϰ - κ, -lambdaOf ϰ), (1 - reg1Of ϰ, -1 + reg1Of ϰ - κ),
      (reg1Of ϰ + κ, -reg1Of ϰ - 2 * κ), (5 * κ, -lambdaOf ϰ)]
  (pairs.map fun αη =>
    solNorm (oneFormAct S.bracket) B T αη.1 αη.2 Sd +
      solNorm (higgsAct S) B T αη.1 αη.2 hd).sum

/-- Internal (R-046 (3)). `‖(R, φ_R)‖_{S^{1−ϱ₁,−λ}}` as a component sum (L9551–9553). -/
noncomputable def remainderNorm (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T ϰ : ℝ) (D : EnhancedData 𝔤 V) (u : LocalUnknowns 𝔤 V) : ℝ≥0∞ :=
  solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) (-lambdaOf ϰ)
      (D.ansatz.quadraticConn + D.ansatz.quadraticHiggsCurrent + u.xWhite + u.xBlack +
        u.yConn) +
    solNorm (higgsAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ)
      (D.ansatz.quadraticMixed + u.xHiggs + u.yHiggs)

/-- Internal (R-046 (3)). `‖𝒴‖_{S^{1+ϱ₂,−λ}}` as a component sum. -/
noncomputable def smoothNorm (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T ϰ : ℝ) (u : LocalUnknowns 𝔤 V) : ℝ≥0∞ :=
  solNorm (oneFormAct S.bracket) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) u.yConn +
    solNorm (higgsAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) u.yHiggs

/-- Internal (`local:eq-main-self-map`, L10611–10625, the six-term right-hand side) with
`ξ = |||Ξ|||`, `h` the deterministic size, `R = ‖𝓡‖`, `Y = ‖𝒴‖`. -/
noncomputable def mainSelfMapBound (T ϰ : ℝ) (ξ h R Yn : ℝ≥0∞) : ℝ≥0∞ :=
  let a := ENNReal.ofReal (T ^ ((1 / 2 : ℝ) - lambda1Of ϰ))
  let b := ENNReal.ofReal (T ^ (-lambda1Of ϰ))
  let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
  a * ξ ^ 3 + b * ξ * (h + r * R + r * Yn) + a * R * (h + r * R) +
    a * (ξ + r * R) * (h + ξ + r * R) ^ 2 + a * (h + ξ + r * R) + a * ξ ^ 2 * (h + r * R)

/-- Internal (the linearisation of `mainSelfMapBound` in the unknowns, L10610 "standard (but
tedious) modifications"): the contraction factor for two unknowns with remainder norms `R, R'`. -/
noncomputable def contractionFactor (T ϰ : ℝ) (ξ h R R' : ℝ≥0∞) : ℝ≥0∞ :=
  let a := ENNReal.ofReal (T ^ ((1 / 2 : ℝ) - lambda1Of ϰ))
  let b := ENNReal.ofReal (T ^ (-lambda1Of ϰ))
  let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
  b * ξ * r + a * (h + r * (R + R')) + 3 * a * r * (h + ξ + r * (R + R')) ^ 2 + a * r +
    a * ξ ^ 2 * r

end

/-! ## Support of the map -/

/-- Internal (L10586). The guard produces a supported block sequence. -/
private theorem isLocalBlockSupported_localBlockGuard {E : Type*} [Zero E]
    (T c : ℝ) (φ : ℕ → ℝ → Torus2 → E) :
    IsLocalBlockSupported T c (localBlockGuard T c φ) := by
  intro j t h
  refine funext fun x => ite_eq_right ?_
  rintro ⟨hj, ht, hT⟩
  exact h.elim (fun h' => h' hj) (fun h' => h'.elim (not_le_of_gt ht) (not_lt_of_ge hT))

section

variable (S : YMHSetting n 𝔤 V)

/-- Internal (T1; L10586). Every output of Γ_ε is normalised at `c = 1/16`. -/
theorem localMap_isLocalBlockSupported (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (χ : ℝ → ℝ) (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V) (ρ : ℝ → ℝ) (m : ℕ) (D : EnhancedData 𝔤 V)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (u : LocalUnknowns 𝔤 V) :
    let Γu := localMap S B T ϰ χ q p ρ m D Sd hd u
    IsLocalBlockSupported T (1 / 16) Γu.xWhite ∧ IsLocalBlockSupported T (1 / 16) Γu.xBlack ∧
      IsLocalBlockSupported T (1 / 16) Γu.xHiggs ∧
      IsLocalBlockSupported T (1 / 16) Γu.yConn ∧
      IsLocalBlockSupported T (1 / 16) Γu.yHiggs := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact isLocalBlockSupported_localBlockGuard _ _ _

end

/-! ## Duhamel guards and the deterministic blocks -/

section Guard

/-- Internal. On `(0, T]`, the guard leaves an admissible block unchanged if the block vanishes
up to time `c / N²`. -/
theorem localBlockGuard_eq_on_Ioc_of_early {E : Type*} [Zero E] {T c : ℝ} {j : ℕ}
    {φ : ℕ → ℝ → Torus2 → E} (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j)
    (hφ : ∀ t ∈ Ioc (0 : ℝ) T, t ≤ c / ((2 : ℝ) ^ j) ^ 2 → φ j t = 0) :
    EqOn (localBlockGuard T c φ j) (φ j) (Ioc 0 T) := by
  intro t ht
  funext x
  by_cases hearly : t ≤ c / ((2 : ℝ) ^ j) ^ 2
  · exact (ite_eq_right (fun h => (not_lt_of_ge hearly) h.2.1)).trans
      (congrFun (hφ t ht hearly) x).symm
  · exact ite_eq_left ⟨hj, lt_of_not_ge hearly, ht.2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Internal (L10586). The guard preserves the Duhamel block on the solution interval at an
admissible scale. -/
theorem localBlockGuard_dyadicDuhamel_eqOn [CompleteSpace E] {T : ℝ} {j : ℕ}
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j)
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (f : ℝ → Torus2 → E) :
    EqOn (localBlockGuard T (1 / 16) (fun k => dyadicDuhamel K χ ((2 : ℝ) ^ k) f) j)
      (dyadicDuhamel K χ ((2 : ℝ) ^ j) f) (Ioc 0 T) := by
  refine localBlockGuard_eq_on_Ioc_of_early hj fun t _ h => funext fun x => ?_
  exact dyadicDuhamel_eq_zero_of_le hχ K _ f (by simpa only [div_div] using h) x

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (L10586). Normalizing a Duhamel block at an admissible scale preserves its
solution block norm. -/
theorem solBlockNorm_localBlockGuard_dyadicDuhamel [CompleteSpace E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤) {T : ℝ} (α η : ℝ)
    {j : ℕ} {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j)
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (f : ℝ → Torus2 → E) :
    solBlockNorm act B T α η ((2 : ℝ) ^ j)
        (localBlockGuard T (1 / 16) (fun k => dyadicDuhamel K χ ((2 : ℝ) ^ k) f) j) =
      solBlockNorm act B T α η ((2 : ℝ) ^ j) (dyadicDuhamel K χ ((2 : ℝ) ^ j) f) :=
  solBlockNorm_congr_Ioc α η _ (localBlockGuard_dyadicDuhamel_eqOn hχ hj K f)

end Guard

/-- Internal (L7904–7907). The deterministic connection blocks vanish before the cutoff time. -/
theorem deterministicConnBlocks_vanishesEarly (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (C : ℝ → Torus2 → OneFormVal 𝔤)
    (H : ℝ → Torus2 → V) (T : ℝ) :
    VanishesEarly T (1 / 16) (deterministicConnBlocks S B q χ C H) := by
  intro j _ t _ ht
  have h := ht.le
  rw [div_div] at h
  exact funext fun x => dyadicDuhamel_eq_zero_of_le hχ q _
    (fun s => deterministicConnectionForce S (B s) (C s) (H s)) h x

/-- Internal (L7908–7914). Both terms of the deterministic Higgs blocks vanish before the cutoff
time. -/
theorem deterministicHiggsBlocks_vanishesEarly (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (C : ℝ → Torus2 → OneFormVal 𝔤)
    (H v : ℝ → Torus2 → V) (T : ℝ) :
    VanishesEarly T (1 / 16) (deterministicHiggsBlocks S B p χ C H v) := by
  intro j _ t _ ht
  have hN : 0 < ((2 : ℝ) ^ j) ^ 2 := by positivity
  have hcut : dyadicCutoffN χ ((2 : ℝ) ^ j) t = 0 := by
    rw [dyadicCutoffN]
    by_contra hne
    exact (not_lt_of_ge (hχ.2.2.1 hne).1)
      (by simpa only [mul_comm] using (lt_div_iff₀ hN).1 ht)
  have h := ht.le
  rw [div_div] at h
  funext x
  simp only [deterministicHiggsBlocks, hcut, zero_smul, zero_add, Pi.zero_apply]
  exact dyadicDuhamel_eq_zero_of_le hχ p _ _ h x

/-! ## Projections of the Duhamel integral -/

section DuhamelProjections

variable (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
  (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V) (χ : ℝ → ℝ) (N : ℝ)
  (f : ℝ → Torus2 → OneFormVal 𝔤) (g : ℝ → Torus2 → V) (t : ℝ) (x : Torus2)

/-- Internal (L8218–8241). The connection projection of a joint Duhamel integral with
integrable block integrand is the connection Duhamel integral. -/
theorem dyadicDuhamel_yKernel_fst
    (h : IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel (yKernel q p) χ N t x z.1 z.2
      (yInl (f z.1 z.2) + yInr (g z.1 z.2))) (Ioo 0 t ×ˢ univ)) :
    (dyadicDuhamel (yKernel q p) χ N (fun s y => yInl (f s y) + yInr (g s y)) t x).fst =
      dyadicDuhamel q χ N f t x := by
  let L := WithLp.fstL 2 ℝ (OneFormVal 𝔤) V
  change L (dyadicDuhamel _ _ _ _ _ _) = _
  rw [dyadicDuhamel, ← L.integral_comp_comm h, dyadicDuhamel]
  congr 1
  funext z
  simp only [dyadicKernel, smul_apply, map_smul]
  change dyadicCutoffN χ N (t - z.1) • q z.1 z.2 t x (f z.1 z.2 + 0) = _
  rw [add_zero]

/-- Internal (L8218–8241). The Higgs projection of a joint Duhamel integral with
integrable block integrand is the Higgs Duhamel integral. -/
theorem dyadicDuhamel_yKernel_snd
    (h : IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel (yKernel q p) χ N t x z.1 z.2
      (yInl (f z.1 z.2) + yInr (g z.1 z.2))) (Ioo 0 t ×ˢ univ)) :
    (dyadicDuhamel (yKernel q p) χ N (fun s y => yInl (f s y) + yInr (g s y)) t x).snd =
      dyadicDuhamel p χ N g t x := by
  let L := WithLp.sndL 2 ℝ (OneFormVal 𝔤) V
  change L (dyadicDuhamel _ _ _ _ _ _) = _
  rw [dyadicDuhamel, ← L.integral_comp_comm h, dyadicDuhamel]
  congr 1
  funext z
  simp only [dyadicKernel, smul_apply, map_smul]
  change dyadicCutoffN χ N (t - z.1) • p z.1 z.2 t x (0 + g z.1 z.2) = _
  rw [zero_add]

end DuhamelProjections

/-! ## Projections in the solution block norms -/

omit [FiniteDimensional ℝ 𝔤] in
private theorem solBlockNorm_actionProjection_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {act' : 𝔤 →ₗ[ℝ] F →ₗ[ℝ] F}
    (L : E →L[ℝ] F) (hAct : ∀ X v, act' X (L v) = L (act X v))
    (hL : ∀ v, ‖L v‖ₑ ≤ ‖v‖ₑ) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T α η M : ℝ) (φ : ℝ → Torus2 → E) :
    solBlockNorm act' B T α η M (fun t x => L (φ t x)) ≤ solBlockNorm act B T α η M φ := by
  by_cases hφ : IsParabolicC10On act B T φ
  · let W := spaceTimeDerivativeWord act B T φ
    let W' := spaceTimeDerivativeWord act' B T (fun t x => L (φ t x))
    have hWord (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) :
        ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, W' w t x = L (W w t x) := by
      induction w with
      | nil => intros; rfl
      | cons a w ih =>
        intro t ht x
        cases a with
        | none =>
          have h8 : parabolicOrder w ≤ 8 := by
            simp only [parabolicOrder_cons, Option.elim_none] at hw
            omega
          have h10 : parabolicOrder w ≤ 10 := by omega
          have heq : EqOn (fun s => W' w s x) (fun s => L (W w s x)) (Ioc 0 T) :=
            fun s hs => ih h10 s hs x
          have hd := (hφ w h10).2.1 h8 t ht x
          change derivWithin (fun s => W' w s x) (Ioc 0 T) t =
            L (derivWithin (fun s => W w s x) (Ioc 0 T) t)
          rw [derivWithin_congr heq (heq ht)]
          exact (L.hasFDerivAt.comp_hasDerivWithinAt t hd.hasDerivWithinAt).derivWithin
            (uniqueDiffOn_Ioc 0 T t ht)
        | some i =>
          have h9 : parabolicOrder w ≤ 9 := by
            simp only [parabolicOrder_cons, Option.elim_some] at hw
            omega
          have h10 : parabolicOrder w ≤ 10 := by omega
          have heq : W' w t = fun y => L (W w t y) := funext (ih h10 t ht)
          have hd := (hφ w h10).2.2 h9 t ht x i
          have hp := (L.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt).deriv
          change covD act' (B t) i (W' w t) x = L (covD act (B t) i (W w t) x)
          rw [heq, covD, covD, torusPartial, torusPartial, map_add, hAct]
          exact congrArg (fun u => u + L (act (B t x i) (W w t x))) hp
    have hClass : IsParabolicC10On act' B T (fun t x => L (φ t x)) := by
      intro w hw
      obtain ⟨hc, ht', hx⟩ := hφ w hw
      refine ⟨(L.continuous.comp_continuousOn hc).congr
        (fun z hz => hWord w hw z.1 hz.1 z.2), ?_, ?_⟩
      · intro h8 t ht x
        exact (L.differentiableAt.comp_differentiableWithinAt t (ht' h8 t ht x)).congr
          (fun s hs => hWord w hw s hs x) (hWord w hw t ht x)
      · intro h9 t ht x i
        change DifferentiableAt ℝ (fun s : ℝ => W' w t
          (x + Pi.single i (s : AddCircle (2 * Real.pi)))) 0
        rw [show W' w t = fun y => L (W w t y) from funext (hWord w hw t ht)]
        exact L.differentiableAt.comp 0 (hx h9 t ht x i)
    simp only [solBlockNorm, ite_eq_left hClass, ite_eq_left hφ, weightedSpaceTimeSup]
    refine iSup_mono fun m => mul_le_mul_right (List.sum_le_sum fun w hw => ?_) _
    have hw' : parabolicOrder w ≤ 10 := by
      rw [(mem_spaceTimeWords_iff _ _).mp hw]
      exact Nat.le_of_lt_succ m.isLt
    unfold weightedWordSup
    exact iSup_mono fun t => iSup_mono fun ht => iSup_mono fun x => by
      change ENNReal.ofReal (t ^ (-η / 2)) * ‖W' w t x‖ₑ ≤
        ENNReal.ofReal (t ^ (-η / 2)) * ‖W w t x‖ₑ
      rw [hWord w hw' t ht x]
      exact mul_le_mul_right (hL _) _
  · exact (le_top : _ ≤ ⊤).trans_eq (by simp only [solBlockNorm, ite_eq_right hφ])

/-- Internal (L8261). Projecting a joint solution block onto its connection component
does not increase the solution block norm. -/
theorem solBlockNorm_y_fst_le (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T α η M : ℝ) (φ : ℝ → Torus2 → Y) :
    solBlockNorm (oneFormAct S.bracket) B T α η M (fun t x => (φ t x).fst) ≤
      solBlockNorm (yAct S) B T α η M φ :=
  solBlockNorm_actionProjection_le (WithLp.fstL 2 ℝ (OneFormVal 𝔤) V) (fun _ _ => rfl)
    (WithLp.enorm_fst_le (OneFormVal 𝔤)) B T α η M φ

/-- Internal (L8261). Projecting a joint solution block onto its Higgs component
does not increase the solution block norm. -/
theorem solBlockNorm_y_snd_le (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T α η M : ℝ) (φ : ℝ → Torus2 → Y) :
    solBlockNorm (higgsAct S) B T α η M (fun t x => (φ t x).snd) ≤
      solBlockNorm (yAct S) B T α η M φ :=
  solBlockNorm_actionProjection_le (WithLp.sndL 2 ℝ (OneFormVal 𝔤) V) (fun _ _ => rfl)
    (WithLp.enorm_snd_le (OneFormVal 𝔤)) B T α η M φ

end YangMillsGlobal.Proofs
