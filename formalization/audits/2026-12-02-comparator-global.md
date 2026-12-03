# `lake comparator` check of `global_soft` and `global_hard` (`3331e73`)

Lean's `lake comparator --paranoid` (toolchain `leanprover/lean4:v4.36.0-rc2`) was run against
`YangMillsGlobal.global_soft` and `YangMillsGlobal.global_hard` at commit `3331e73`. Claude Code
(Claude Opus 5.5) ran it at Sky Cao's request on Penn cluster compute nodes, outside the agent
container, and wrote this record. The public statement is
[#695](https://github.com/skycao/SYMH_global_Lean/issues/695). **Result: PASS in both runs.**

## Inputs

| File | sha256 |
|---|---|
| `comparator.json` | `8adbf63faa0120a35bcc334f01c56f8f1eb98db17231424594302bece3b7d385` |
| `YangMillsGlobal/ComparatorChallenge.lean` | `c27135ba816ce89121d40c800d028de6318f10134bb45eb6b6ecfb2374fa76fe` |
| `YangMillsGlobal/ComparatorSolution.lean` | `008f4fa3dad15de48eed4cc2f01ad30f6785ee8e17fc1f28b777039adc199498` |

- **Challenge.** It restates both theorems with `by sorry` proofs. Its `theorem` declarations, opens,
  `universe u` and `variable` blocks are character-identical to those in
  `Frozen/Main/GlobalSoft.lean` and `Frozen/Main/GlobalHard.lean` at `3331e73` (checked with `diff`).
  It imports the frozen definition modules that the statements use.
- **Solution.** It imports only the two frozen theorem files, whose proofs are
  `by exact YangMillsGlobal.Proofs.global_soft S` and `… global_hard S`.
- **Permitted axioms.** `propext`, `Classical.choice`, `Quot.sound`.
- These files are not library modules, and the Challenge's `sorry` proofs must never enter
  `mathlib_project/`. Their full text is at the end of this record.

## Runs

| | Run 1 | Run 2 (from source) |
|---|---|---|
| Date | 2026-12-01 | 2026-12-02 |
| Slurm job | 11431781 (`epyc-4-7`) | 11521010 (`epyc-4-9`) |
| Compiled files | reused: the shared Mathlib packages and a copy of a worktree build at `eb6d988` (no `.lean` file changed from there to `3331e73`); a `lake build --no-build` guard confirmed they were up to date | none reused: a fresh `git archive` with no `.lake`; the comparator cloned the dependencies at the `lake-manifest.json` revisions and compiled everything inside its sandbox |
| Wall time | 56 min | 5 h 57 min |
| Outcome | `Your solution is okay!`, exit 0 | `Your solution is okay!`, exit 0 |

## Result of run 2

- **Statements.** The proved theorems have exactly the Challenge's statements, and every definition
  those statements depend on is identical in both.
- **Axioms.** The proofs use only `propext`, `Classical.choice` and `Quot.sound`.
- **Kernel checks.** All six checkers accepted. Run 1 gave the same results and the same counts.

| Checker | Result |
|---|---|
| Lean paranoid kernel (`leanchecker-paranoid`) | accepted |
| lean4lean | accepted (92,203 declarations) |
| nanoda | accepted |
| con-leche | accepted (92,202 declarations, `--verified`) |
| con-ron | accepted (92,202 declarations, `--verified`) |
| Lean default kernel (`leanchecker`) | accepted |

- **Provenance.**
  - The Challenge build completed 6,681 jobs and the Solution build 10,811.
  - After the run, none of the 5,401 `.olean` files predated the start of the job.
  - All nine dependencies were at their pinned revisions, Mathlib at `9d581dff`.

## Environment

- **Sandbox.** Lake's bubblewrap sandbox was enabled (no `--inadvisably-no-sandbox`). Only dependency
  resolution had network access.
- **CPU cap.** The cluster's nodes have a node-wide open-file table of 131,072 entries. Lean takes its
  CPU count from `/sys/devices/system/cpu/online`, not from the Slurm allocation, and the sandbox
  clears `LEAN_NUM_THREADS`. So run 2 started the comparator inside an outer `bwrap` that binds a
  file reading `0-7` over that path. Lake therefore ran about 8 Lean processes at a time, and
  open-file use peaked at about 85k. The comparator and its sandbox settings were not changed.

## Scope

The comparator checks that the Lean proofs prove the frozen Lean statements using only the
standard axioms. It does not check whether those statements, and the definitions behind them,
faithfully express the theorems of `Yang-Mills_Global.tex`. That rests on the author approvals
A-014 (`global_soft`, PR #40) and A-016 (`global_hard`, PR #54) and their audits.

## Log excerpt (run 2)

Lines from the job log, filtered. The comparator's own messages and the checkers' output reach
the log through separate streams, so the order of the count lines is approximate. The "checked
92203 declarations" line is lean4lean's (the string is in the `lean4lean` binary).

```text
host: epyc-4-9  cpus: 24  start: Wed Dec  2 11:15:04 AM EST 2026
Lake version 5.0.0-src+b35cb10 (Lean version 4.36.0-rc2)
leanprover/lean4:v4.36.0-rc2
Resolving dependencies
Building YangMillsGlobal.ComparatorChallenge
Build completed successfully (6681 jobs).
Exporting #[…] from YangMillsGlobal.ComparatorChallenge
Building YangMillsGlobal.ComparatorSolution
Build completed successfully (10811 jobs).
Exporting #[…] from YangMillsGlobal.ComparatorSolution
Running Lean paranoid kernel on solution
Lean paranoid kernel accepts the solution
Running lean4lean kernel on solution
checked 92203 declarations
lean4lean kernel accepts the solution
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running con-leche kernel on solution
con-leche: accepted 92202 declarations (--verified)
con-leche kernel accepts the solution
Running con-ron kernel on solution
con-ron: accepted 92202 declarations (--verified)
con-ron kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
lake comparator exit code: 0  end: Wed Dec  2 05:11:50 PM EST 2026
olean files: 5401  older than this run's start: 0
aesop 7d11bfa88558f8d3d90afdf6bd877ed70001498d
batteries d4c39b228d4a06f3b00748c2c445a7b9f056a6e3
Cli c09cb1e4f1e6e1c231a1175a12b681b075054a1b
importGraph b8cc5dd0a36233b88a6ed5a7dbf1207d09338c60
LeanSearchClient c61286b7b63cbfd563b28e11e81d0a18233a044a
mathlib 9d581dfff2e41de989072ea63abf3daf69311520
plausible 129d1ba9a16bc0660f46c79e9fb041ef5d5d80de
proofwidgets 16259c0d07d61ee37d999d05b5cf96338b8daa11
Qq b0256621cb88178e9ad932a53633077b3029e621
```

## Inputs (full text)

<details>
<summary><code>comparator.json</code></summary>

```json
{
  "challenge_module": "YangMillsGlobal.ComparatorChallenge",
  "solution_module": "YangMillsGlobal.ComparatorSolution",
  "theorem_names": [
    "YangMillsGlobal.global_soft",
    "YangMillsGlobal.global_hard"
  ],
  "permitted_axioms": [
    "propext",
    "Classical.choice",
    "Quot.sound"
  ]
}
```

</details>

<details>
<summary><code>YangMillsGlobal/ComparatorSolution.lean</code></summary>

```lean
/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Main.GlobalSoft
public import YangMillsGlobal.Frozen.Main.GlobalHard

/-! # Sealed global well-posedness theorems for the comparator -/

public section
```

</details>

<details>
<summary><code>YangMillsGlobal/ComparatorChallenge.lean</code></summary>

```lean
/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.InvNorm.GaugeInvNorm
public import YangMillsGlobal.Frozen.Main.IsGlobalSYMHSol
public import YangMillsGlobal.Frozen.Main.IsSmoothRoughSplit
public import YangMillsGlobal.Frozen.Noise.IsCylindricalWiener
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.SmoothData.CovEnergy
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNorm
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNormCurv

/-! # Comparator challenge for the frozen global well-posedness theorems -/

public section

section GlobalSoft

open scoped Topology NNReal
open Filter MeasureTheory

namespace YangMillsGlobal

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Frozen statement of the soft global well-posedness theorem (A-014). -/
theorem global_soft (S : YMHSetting n 𝔤 V) :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∃ C : ℝ → ℝ,
      ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous]
        (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)), IsCylindricalWiener 𝓕 P W →
        (∀ s : Set Ω, P s = 0 → MeasurableSet[𝓕 0] s) →
      ∀ (A₀ : TestDual (OneFormVal 𝔤)) (Φ₀ : TestDual V),
        A₀ ∈ negHolderSpace (-kappaOf ϰ) → Φ₀ ∈ negHolderSpace (-kappaOf ϰ) →
      ∀ ρ ∈ mollifierClass,
      ∃ (A : Ω → ℝ → TestDual (OneFormVal 𝔤)) (Φ : Ω → ℝ → TestDual V)
        (τ : ℕ → Ω → WithTop ℝ≥0),
        IsGlobalSYMHSol S (kappaOf ϰ) ρ 𝓕 P W A₀ Φ₀ A Φ τ ∧
        ∀ p : ℝ, 1 ≤ p →
          (∀ t : ℝ, 0 ≤ t →
            AEMeasurable (fun ω => gaugeInvNorm S (kappaOf ϰ) (A ω t) (Φ ω t)) P) ∧
          (⨆ t ∈ Set.Ici (0 : ℝ), ∫⁻ ω, gaugeInvNorm S (kappaOf ϰ) (A ω t) (Φ ω t) ^ p ∂P) < ⊤ ∧
          limsup (fun t : ℝ => ∫⁻ ω, gaugeInvNorm S (kappaOf ϰ) (A ω t) (Φ ω t) ^ p ∂P) atTop ≤
            ENNReal.ofReal (C p) :=
  by sorry

end YangMillsGlobal

end GlobalSoft

section GlobalHard

open scoped Topology NNReal ENNReal
open Filter MeasureTheory

namespace YangMillsGlobal

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Frozen statement of the hard global well-posedness theorem (A-016). -/
theorem global_hard (S : YMHSetting n 𝔤 V) :
    ∀ᶠ γ₀ in 𝓝[>] (2 : ℝ), ∀ᶠ γ₁ in 𝓝[>] (4 : ℝ), ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
    ∃ ε₀ : ℝ, (0 < ε₀ ∧ ε₀ ≤ 10 ^ (-10 : ℤ)) ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∃ (C : ℝ → ℝ) (C' : TestDual (OneFormVal 𝔤) → TestDual V → ℝ → ℝ),
      ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous]
        (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)), IsCylindricalWiener 𝓕 P W →
        (∀ s : Set Ω, P s = 0 → MeasurableSet[𝓕 0] s) →
      ∀ (A₀ : TestDual (OneFormVal 𝔤)) (Φ₀ : TestDual V),
        A₀ ∈ negHolderSpace (-kappaOf ϰ) → Φ₀ ∈ negHolderSpace (-kappaOf ϰ) →
      ∀ ρ ∈ mollifierClass,
      ∃ (A : Ω → ℝ → TestDual (OneFormVal 𝔤)) (Φ : Ω → ℝ → TestDual V)
        (τ : ℕ → Ω → WithTop ℝ≥0)
        (Asmooth Arough : Ω → ℝ → TestDual (OneFormVal 𝔤))
        (Φsmooth Φrough : Ω → ℝ → TestDual V)
        (fA : Ω → ℕ → Torus2 → OneFormVal 𝔤) (fΦ : Ω → ℕ → Torus2 → V),
        IsGlobalSYMHSol S (kappaOf ϰ) ρ 𝓕 P W A₀ Φ₀ A Φ τ ∧
        IsSmoothRoughSplit (kappaOf ϰ) 𝓕 P A Φ τ Asmooth Arough Φsmooth Φrough fA fΦ ∧
        ∀ p : ℝ, 1 ≤ p →
          (∀ m : ℕ, 1 ≤ m →
            AEMeasurable (fun ω => covEnergy S (rOf ϰ) γ₁ 3 (fA ω m) (fΦ ω m)) P ∧
            AEMeasurable (fun ω => globalCovHolderNormCurv S S.bracket (kappaOf ϰ)
              (-kappaOf ϰ) ε₀ δ (rOf ϰ) γ₀ (fA ω m) (Arough ω ((τ m ω).untopA : ℝ))) P ∧
            AEMeasurable (fun ω => globalCovHolderNorm S
              ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (kappaOf ϰ) (-kappaOf ϰ) ε₀ δ
              (rOf ϰ) γ₀ (fA ω m) (Φrough ω ((τ m ω).untopA : ℝ))) P) ∧
          (⨆ m ≥ 1, ∫⁻ ω, covEnergy S (rOf ϰ) γ₁ 3 (fA ω m) (fΦ ω m) ^ p ∂P) ≤
              ENNReal.ofReal (C' A₀ Φ₀ p) ∧
          limsup (fun m : ℕ => ∫⁻ ω, covEnergy S (rOf ϰ) γ₁ 3 (fA ω m) (fΦ ω m) ^ p ∂P)
              atTop ≤ ENNReal.ofReal (C p) ∧
          (⨆ m ≥ 1, ∫⁻ ω, globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ) ε₀ δ
              (rOf ϰ) γ₀ (fA ω m) (Arough ω ((τ m ω).untopA : ℝ)) ^ p ∂P) +
            (⨆ m ≥ 1, ∫⁻ ω, globalCovHolderNorm S ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
              (kappaOf ϰ) (-kappaOf ϰ) ε₀ δ (rOf ϰ) γ₀ (fA ω m)
              (Φrough ω ((τ m ω).untopA : ℝ)) ^ p ∂P) ≤
            ENNReal.ofReal (C p) :=
  by sorry

end YangMillsGlobal

end GlobalHard

end
```

</details>
