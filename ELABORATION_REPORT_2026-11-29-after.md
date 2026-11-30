# Lean elaboration after cleanup · 2026-11-29

The two clean builds cover the full `YangMillsGlobal` library after the dead-code sweep. The [baseline report](ELABORATION_REPORT_2026-11-29-baseline.md) records the sweep and the initial profiles.

The after build measured `968bf33244ddb8ec135f7e686b230bc0328f01ee` on `epyc-3-10-agents`, from 2026-11-29T21:52:41Z to 2026-11-29T22:16:13Z. Both builds used Lean 4.36.0-rc2, Mathlib `9d581dfff2e41de989072ea63abf3daf69311520`, 20 available CPUs, `LEAN_NUM_THREADS=4`, and GNU Time 1.9-0.2. Each worktree started with an empty project artifact directory and the same read-only, node-local dependency cache.

## Clean build comparison

| Metric | Baseline | After | Change |
| --- | ---: | ---: | ---: |
| Elapsed time (s) | 1,415.90 | 1,411.95 | -0.28% |
| User CPU (s) | 8,139.09 | 8,122.38 | -0.21% |
| System CPU (s) | 578.78 | 579.42 | +0.11% |
| CPU utilization (%) | 615 | 616 | +0.16% |
| Peak RSS (KiB) | 2,667,492 | 2,633,136 | -1.29% |
| Sum of logged module durations (s) | 5,146.46 | 5,124.54 | -0.43% |
| Implied build parallelism (×) | 3.63 | 3.63 | -0.15% |
| Logged duration per tracked non-comment line (ms) | 10.02 | 9.97 | -0.48% |
| Timed project modules | 1,457 | 1,457 | +0.00% |
| Lake jobs | 11,024 | 11,024 | +0.00% |
| .lean files in tree | 1,459 | 1,459 | +0.00% |
| Total lines (counted files) | 573,382 | 573,706 | +0.06% |
| Non-comment code lines | 513,783 | 514,080 | +0.06% |

Both builds exited successfully with zero errors and zero dependency compiles. The build logs cover 1,457 project modules, including the #108 endpoint module. The tracked Lean tree also includes two bootstrap modules. The tracked line counts exclude comment-only files, of which there were zero in both snapshots.
The elapsed difference is 3.95 s. With one clean build per revision, this small difference falls within the uncertainty of the comparison. Use the isolated profiles below for evidence about the two proof edits.

## Compiler and linter warnings

| Warning category | Editable before | Editable after | Frozen before | Frozen after |
| --- | ---: | ---: | ---: | ---: |
| `deprecated API` | 133 | 0 | 2 | 2 |
| `linter.concreteInstances` | 1 | 0 | 0 | 0 |
| `linter.style.cdot` | 3 | 0 | 0 | 0 |
| `linter.style.emptyLine` | 5 | 0 | 0 | 0 |
| `linter.style.haveILetI` | 17 | 0 | 0 | 0 |
| `linter.style.header` | 486 | 481 | 1,581 | 1,581 |
| `linter.style.longLine` | 247 | 3 | 29 | 29 |
| `linter.style.multiGoal` | 3 | 0 | 0 | 0 |
| `linter.style.show` | 47 | 0 | 0 | 0 |
| `linter.style.whitespace` | 36 | 1 | 0 | 0 |
| `linter.tacticAnalysis.introMerge` | 5 | 1 | 0 | 0 |
| `linter.unnecessarySeqFocus` | 9 | 0 | 0 | 0 |
| `linter.unreachableTactic` | 16 | 0 | 0 | 0 |
| `linter.unusedSectionVars` | 96 | 37 | 0 | 0 |
| `linter.unusedSimpArgs` | 68 | 0 | 0 | 0 |
| `linter.unusedTactic` | 46 | 0 | 0 | 0 |
| `linter.unusedVariables` | 168 | 5 | 0 | 0 |
| `redundant expose` | 1 | 0 | 1 | 1 |
| **Total** | **1,387** | **528** | **1,613** | **1,613** |

Editable warnings fell by 859 (61.93%). Excluding missing copyright headers, editable diagnostics fell from 908 to 49. All 133 editable deprecation warnings cleared. The after build's 481 editable header-linter diagnostics comprise 479 missing copyright headers and two duplicate imports. Both measured builds used the original linter settings, before the project chose its license header. The frozen diagnostics come from the approved frozen files.

## Build-time distribution

| Module duration | Baseline count | After count |
| --- | ---: | ---: |
| ≥10 s | 83 | 81 |
| ≥20 s | 7 | 7 |
| ≥30 s | 3 | 3 |
| ≥40 s | 2 | 2 |

| Namespace | Baseline duration sum (s) | After duration sum (s) | Change |
| --- | ---: | ---: | ---: |
| Stochastic | 1,177.80 | 1,175.10 | -0.23% |
| Global | 713.60 | 703.90 | -1.36% |
| Heat | 689.70 | 692.00 | +0.33% |
| LocalTheory | 654.80 | 651.00 | -0.58% |
| Frozen | 586.01 | 587.01 | +0.17% |
| YMFlow | 587.90 | 583.30 | -0.78% |
| Deterministic | 288.30 | 284.60 | -1.28% |
| Proofs | 218.60 | 218.90 | +0.14% |
| InvNorm | 92.90 | 91.10 | -1.94% |
| Gauge | 43.50 | 44.00 | +1.15% |
| SYMHEps | 35.60 | 36.00 | +1.12% |
| Prelim | 31.75 | 31.93 | +0.58% |
| Probability | 7.80 | 7.70 | -1.28% |
| Analysis | 5.50 | 5.50 | +0.00% |
| Noise | 4.60 | 4.60 | +0.00% |
| (root) | 4.70 | 4.50 | -4.26% |
| SmoothData | 3.40 | 3.40 | +0.00% |

| Slowest modules after cleanup | Baseline build (s) | After build (s) | Change |
| --- | ---: | ---: | ---: |
| `Deterministic.IterationBackground` | 59.00 | 57.00 | -3.39% |
| `YMFlow.DeTurck.Nonlinear` | 45.00 | 45.00 | +0.00% |
| `Stochastic.CutoffPowerThree` | 31.00 | 31.00 | +0.00% |
| `Global.OrdinaryLifetimeAtThree` | 24.00 | 24.00 | +0.00% |
| `Heat.PositiveTimeKernel` | 22.00 | 22.00 | +0.00% |
| `YMFlow.DeTurck.Persistence` | 21.00 | 22.00 | +4.76% |
| `Stochastic.CutoffDerivativeLastContractionRows` | 20.00 | 20.00 | +0.00% |
| `LocalTheory.LocalDataDifferenceRows` | 18.00 | 18.00 | +0.00% |
| `LocalTheory.LocalCutoffRecombinationThree` | 18.00 | 18.00 | +0.00% |
| `Stochastic.CutoffParaMeanDefect` | 18.00 | 18.00 | +0.00% |
| `LocalTheory.LocalSelfMapPower` | 17.00 | 17.00 | +0.00% |
| `Stochastic.CutoffDerivativeWick` | 17.00 | 17.00 | +0.00% |
| `Global.OrdinaryForecastMajorantTwo` | 16.00 | 17.00 | +6.25% |
| `Global.ModifiedNearYMExpectationFour` | 17.00 | 17.00 | +0.00% |
| `LocalTheory.NonlinearPowerStochastic` | 17.00 | 16.00 | -5.88% |
| `LocalTheory.LocalDataDifferencePara` | 16.00 | 16.00 | +0.00% |
| `LocalTheory.LocalDataDifferenceRowsTwo` | 16.00 | 16.00 | +0.00% |
| `LocalTheory.LocalMainGuards` | 16.00 | 16.00 | +0.00% |
| `Stochastic.CutoffParaMeanDefectThree` | 16.00 | 16.00 | +0.00% |
| `Stochastic.CutoffDerivativeFirstContractionsThree` | 16.00 | 16.00 | +0.00% |
| `Global.OrdinaryRoughJumpSeven` | 16.00 | 16.00 | +0.00% |
| `Stochastic.CutoffDerivativeLastContractionThree` | 16.00 | 16.00 | +0.00% |
| `Heat.PositiveTimeDifferentiated` | 15.00 | 15.00 | +0.00% |
| `LocalTheory.LocalSelfMapY` | 15.00 | 15.00 | +0.00% |
| `Heat.PositiveTimeRegularity` | 14.00 | 14.00 | +0.00% |
| `YMFlow.RoughBackgroundWeightedSecondJetTrace` | 14.00 | 14.00 | +0.00% |
| `LocalTheory.ParacontrolledStructure` | 14.00 | 14.00 | +0.00% |
| `LocalTheory.LocalContractionPower` | 14.00 | 14.00 | +0.00% |
| `LocalTheory.LocalContractionLinear` | 14.00 | 14.00 | +0.00% |
| `LocalTheory.LocalCutoffClassical` | 14.00 | 14.00 | +0.00% |

The estimated longest weighted import chain in the baseline is 730.40 s across 104 modules. The sum of module durations divided by four is 1,286.62 s.
The estimated longest weighted import chain in the after is 725.40 s across 104 modules. The sum of module durations divided by four is 1,281.14 s.

## Targeted elaboration changes

| Module and change | Cumulative simp before | Cumulative simp after isolated edit | Own-file elapsed before | Own-file elapsed after isolated edit |
| --- | ---: | ---: | ---: | ---: |
| `YMFlow.DeTurck.Nonlinear`, specialize the sum in the cubic proof to the two `Fin 2` terms | 7.73 s | 6.42 s (−16.9%) | 46.11 s | 46.18 s |
| `LocalTheory.LocalDataDifferenceRows`, restrict simp sets in the early vanishing proof | 9.91 s | 3.32 s (−66.5%) | 21.30 s | 20.88 s |

Both variants compile, and both reduced the phase that motivated the edit. The isolated wall-clock measurements moved much less than the simp totals. The warning changes are a separate commit and are included in the second clean build.

## Matched warm own-file profiles

Each cell shows baseline → after in seconds. These cumulative profiler times may overlap across Lean tasks.

| Module | Elapsed | Import | Elaboration | Interpretation | Simp | Tactics | Type checking | Instances |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `Deterministic.IterationBackground` | 59.12 → 60.26 | 2.02 → 2.02 | 0.91 → 0.93 | 13.50 → 13.70 | 0.16 → 0.16 | 36.30 → 37.10 | 0.59 → 0.57 | 1.20 → 1.19 |
| `YMFlow.DeTurck.Nonlinear` | 46.11 → 46.30 | 0.80 → 0.80 | 4.94 → 5.01 | 3.00 → 2.98 | 7.73 → 6.26 | 2.65 → 2.64 | 33.30 → 33.50 | 17.80 → 17.80 |
| `Stochastic.CutoffPowerThree` | 34.73 → 34.85 | 2.04 → 2.27 | 2.11 → 2.11 | 2.91 → 2.92 | 0.54 → 0.54 | 16.00 → 16.10 | 1.74 → 1.71 | 19.50 → 19.50 |
| `Global.OrdinaryLifetimeAtThree` | 27.80 → 27.57 | 2.52 → 2.43 | 1.82 → 1.81 | 1.77 → 1.76 | 2.46 → 2.49 | 8.39 → 8.48 | 3.61 → 3.59 | 10.20 → 10.20 |
| `Heat.PositiveTimeKernel` | 24.43 → 24.39 | 0.87 → 0.86 | 5.65 → 5.62 | 1.42 → 1.44 | 0.71 → 0.71 | 7.54 → 7.50 | 5.57 → 5.61 | 23.60 → 23.60 |
| `YMFlow.DeTurck.Persistence` | 23.86 → 24.05 | 0.82 → 0.81 | 13.90 → 13.90 | 0.80 → 0.80 | 0.31 → 0.31 | 3.22 → 3.23 | 15.30 → 15.30 | 19.50 → 19.50 |
| `Stochastic.CutoffDerivativeLastContractionRows` | 23.53 → 23.31 | 2.03 → 1.96 | 2.51 → 2.52 | 2.08 → 2.07 | 0.29 → 0.29 | 15.10 → 15.00 | 1.95 → 2.00 | 20.70 → 20.60 |
| `Stochastic.CutoffParaMeanDefect` | 21.94 → 21.58 | 1.89 → 1.86 | 2.92 → 2.93 | 1.68 → 1.65 | 2.65 → 2.64 | 18.50 → 18.40 | 1.75 → 1.75 | 11.80 → 11.80 |
| `LocalTheory.LocalCutoffRecombinationThree` | 22.04 → 20.69 | 1.94 → 1.69 | 2.15 → 2.17 | 1.80 → 1.79 | 0.38 → 0.38 | 29.30 → 29.70 | 1.79 → 1.83 | 5.19 → 5.17 |
| `LocalTheory.LocalDataDifferenceRows` | 21.30 → 20.90 | 1.76 → 1.62 | 2.82 → 2.81 | 3.00 → 2.94 | 9.91 → 3.33 | 12.70 → 12.70 | 1.32 → 1.26 | 6.28 → 5.67 |

## Verification

- The exact printed types and axiom sets of the general skew-action Mehler remainder, the curvature parametrix value and gradient bounds, and the source-zero curvature parametrix matched the baseline. Each uses only `propext`, `Classical.choice`, and `Quot.sound`.
- Twelve public theorem types retained their parameters and binder order when formerly inferred section instances were made explicit. Additional unused section parameters were kept where the public interface required them.
- Every new public `omit` is paired with an explicit instance binder of the same type. Renamed unused binders retain the mathematical hypotheses and their positions. The source review checked the generic skew-action premises and named uses within the repository.
- The repository gate passed at the measured Lean revision, including the frozen-anchor guard, axiom audit, and fresh kernel replay of the 1,456-module root closure. Kernel replay also passed on `Heat.ClosedSourceParametrix` as a separate module. The reviewed source graph lint passed.

## Reproduction and measurement limits

The [baseline report](ELABORATION_REPORT_2026-11-29-baseline.md#method-and-limits) gives the commands used for both measurements. Each run used a single clean build. Wall time and individual module duration changes include shared-node scheduling and cache effects. Phase deltas are the evidence for the two isolated tactic edits. GNU Time reports maximum resident memory for the command and its children. The build was performed with the full library target and the original project settings.
