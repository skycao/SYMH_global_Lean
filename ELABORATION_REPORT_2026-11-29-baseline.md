# Lean elaboration baseline · 2026-11-29

## Setup

| Item | Value |
| --- | --- |
| Measured revision | `16a846f0b6f6b54c5d4251483b23daaee7b9cf9d` |
| Build window (UTC) | 20:50:57–21:14:33 |
| Host | `epyc-3-10-agents`, 20 available CPUs, shared Slurm node |
| Lean and Mathlib | Lean 4.36.0-rc2 and Mathlib `9d581dfff2e41de989072ea63abf3daf69311520` |
| Build target | `YangMillsGlobal` |
| Concurrency | `LEAN_NUM_THREADS=4`, four Lean processes observed during the parallel part of the build |
| Timer | GNU Time from Debian package `time` 1.9-0.2, invoked with `-v` |

This baseline starts after the dead-code sweep. The sweep removed 12 unused private declarations across ten files, deleting 138 lines. It checked declaration tokens outside comments and literals, registration attributes, and import reachability. It retained public declarations, registered lemmas and instances, and the general skew Lie action results from #108. Four unused-name candidates in the Mehler implementation were retained within that work. The first full build and the exact type and axiom probes for #108 validated the sweep.

## Repository size and build coverage

| Metric | Count |
| --- | ---: |
| Tracked Lean files | 1,459 |
| Comment-only files | 0 |
| Total physical lines | 573,382 |
| Non-comment code lines | 513,783 |
| Non-module files | 0 |
| Built and timed modules in `YangMillsGlobal` | 1,457 |
| Modules reachable from the root import | 1,456 |
| Lake jobs, including dependency checks and build facets | 11,024 |

The tracked files include two bootstrap modules under `MathlibProject`. The explicit `YangMillsGlobal` target builds the campaign and all its modules, including `Heat/ClosedSourceParametrix.lean` from #108. That file is outside the root module's import closure.

## Build and diagnostic summary

| Metric | Baseline |
| --- | ---: |
| Wall time | 1,415.90 s (23m 35.90s) |
| User CPU | 8,139.09 s |
| System CPU | 578.78 s |
| CPU utilization | 615% |
| Peak RSS reported by GNU Time | 2,667,492 KiB |
| Sum of logged module durations | 5,146.46 s |
| Implied parallelism, duration sum ÷ wall time | 3.63× |
| Logged duration per non-comment line, using the tracked-tree size | 10.02 ms/line |

The build exited 0 with zero errors, zero unauthorized placeholders, and zero dependency compiles in the log. Every project module had a visible duration. The forbidden-construct, module, frozen-anchor, and reviewed graph checks passed on this revision.

| Warning kind | Editable | Frozen |
| --- | ---: | ---: |
| Header and module docstring | 486 | 1,581 |
| Line length | 247 | 29 |
| Unused variables | 168 | 0 |
| Deprecated API | 133 | 2 |
| Unused section variables | 96 | 0 |
| Unused simp arguments | 68 | 0 |
| `show` that changes the goal | 47 | 0 |
| Unused tactics | 46 | 0 |
| Whitespace | 36 | 0 |
| `haveI` or `letI` style | 17 | 0 |
| Unreachable tactics | 16 | 0 |
| Unnecessary sequence focus | 9 | 0 |
| Consecutive `intro` calls | 5 | 0 |
| Empty lines within commands | 5 | 0 |
| Isolated tactic bullets | 3 | 0 |
| Multi-goal tactics | 3 | 0 |
| Concrete instances | 1 | 0 |
| Redundant `@[expose]` | 1 | 1 |
| **Total** | **1,387** | **1,613** |

Of the 486 editable header-linter diagnostics, 479 request copyright headers, five request module docstrings, and two flag duplicate imports. The project has no approved license header in the measured tree.

## Slow modules

| Logged module duration | Count |
| --- | ---: |
| ≥10 s | 83 |
| ≥20 s | 7 |
| ≥30 s | 3 |
| ≥40 s | 2 |

| Namespace | Timed modules | Sum of module durations |
| --- | ---: | ---: |
| Stochastic | 254 | 1177.80s |
| Global | 131 | 713.60s |
| Heat | 178 | 689.70s |
| LocalTheory | 97 | 654.80s |
| YMFlow | 139 | 587.90s |
| Frozen | 442 | 586.01s |
| Deterministic | 48 | 288.30s |
| Proofs | 92 | 218.60s |
| InvNorm | 21 | 92.90s |
| Gauge | 17 | 43.50s |
| SYMHEps | 9 | 35.60s |
| Prelim | 14 | 31.75s |
| Probability | 6 | 7.80s |
| Analysis | 4 | 5.50s |
| (root) | 1 | 4.70s |
| Noise | 2 | 4.60s |
| SmoothData | 2 | 3.40s |

| Module | Build time |
| --- | ---: |
| `Deterministic.IterationBackground` | 59.00s |
| `YMFlow.DeTurck.Nonlinear` | 45.00s |
| `Stochastic.CutoffPowerThree` | 31.00s |
| `Global.OrdinaryLifetimeAtThree` | 24.00s |
| `Heat.PositiveTimeKernel` | 22.00s |
| `YMFlow.DeTurck.Persistence` | 21.00s |
| `Stochastic.CutoffDerivativeLastContractionRows` | 20.00s |
| `LocalTheory.LocalDataDifferenceRows` | 18.00s |
| `LocalTheory.LocalCutoffRecombinationThree` | 18.00s |
| `Stochastic.CutoffParaMeanDefect` | 18.00s |
| `LocalTheory.NonlinearPowerStochastic` | 17.00s |
| `LocalTheory.LocalSelfMapPower` | 17.00s |
| `Stochastic.CutoffDerivativeWick` | 17.00s |
| `Global.ModifiedNearYMExpectationFour` | 17.00s |
| `LocalTheory.LocalDataDifferencePara` | 16.00s |
| `LocalTheory.LocalDataDifferenceRowsTwo` | 16.00s |
| `LocalTheory.LocalMainGuards` | 16.00s |
| `Stochastic.CutoffParaMeanDefectThree` | 16.00s |
| `Stochastic.CutoffDerivativeFirstContractionsThree` | 16.00s |
| `Global.OrdinaryRoughJumpSeven` | 16.00s |
| `Global.OrdinaryForecastMajorantTwo` | 16.00s |
| `Stochastic.CutoffDerivativeLastContractionThree` | 16.00s |
| `Heat.PositiveTimeDifferentiated` | 15.00s |
| `LocalTheory.LocalSelfMapY` | 15.00s |
| `Heat.PositiveTimeRegularity` | 14.00s |
| `YMFlow.RoughBackgroundWeightedSecondJetTrace` | 14.00s |
| `LocalTheory.ParacontrolledStructure` | 14.00s |
| `LocalTheory.LocalContractionPower` | 14.00s |
| `LocalTheory.LocalContractionLinear` | 14.00s |
| `LocalTheory.LocalCutoffRecombinationTwo` | 14.00s |

## Warm own-file profiles

All times are seconds. Phase totals accumulate across Lean tasks and can exceed elapsed time.

| Module | Elapsed | Import | Elaboration | Interpretation | Simp | Tactic execution | Type checking | Typeclass inference |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `Deterministic.IterationBackground` | 59.12 | 2.02 | 0.91 | 13.50 | 0.16 | 36.30 | 0.59 | 1.20 |
| `YMFlow.DeTurck.Nonlinear` | 46.11 | 0.80 | 4.94 | 3.00 | 7.73 | 2.65 | 33.30 | 17.80 |
| `Stochastic.CutoffPowerThree` | 34.73 | 2.04 | 2.11 | 2.91 | 0.54 | 16.00 | 1.74 | 19.50 |
| `Global.OrdinaryLifetimeAtThree` | 27.80 | 2.52 | 1.82 | 1.77 | 2.46 | 8.39 | 3.61 | 10.20 |
| `Heat.PositiveTimeKernel` | 24.43 | 0.87 | 5.65 | 1.42 | 0.71 | 7.54 | 5.57 | 23.60 |
| `YMFlow.DeTurck.Persistence` | 23.86 | 0.82 | 13.90 | 0.80 | 0.31 | 3.22 | 15.30 | 19.50 |
| `Stochastic.CutoffDerivativeLastContractionRows` | 23.53 | 2.03 | 2.51 | 2.08 | 0.29 | 15.10 | 1.95 | 20.70 |
| `Stochastic.CutoffParaMeanDefect` | 21.94 | 1.89 | 2.92 | 1.68 | 2.65 | 18.50 | 1.75 | 11.80 |
| `LocalTheory.LocalCutoffRecombinationThree` | 22.04 | 1.94 | 2.15 | 1.80 | 0.38 | 29.30 | 1.79 | 5.19 |
| `LocalTheory.LocalDataDifferenceRows` | 21.30 | 1.76 | 2.82 | 3.00 | 9.91 | 12.70 | 1.32 | 6.28 |

## Findings

1. `LocalDataDifferenceRows` has four individual simplification calls at 2.25–2.35 s. Start with the proof of early vanishing and measure a restricted simp set.
2. `DeTurck.Nonlinear` has individual simplification calls of 2.27 and 4.37 s over the polynomial's continuous-linear-map expressions. Its kernel type checking is an additional cost. Measure a specialized two-term sum rewrite in the cubic proof.
3. `IterationBackground` has several slow tactic events, substantial blocked time, and only 0.16 s attributed to the simp engine. Trace the elaboration around individual tactic sites before choosing a rewrite.
4. The three slow stochastic and heat files with the largest instance-search totals do not show a single comparably large closed instance search in these profiles. A cache would require more granular evidence.
5. The estimated longest weighted project import chain is 730.40 s across 104 modules. Summed durations divided by four give 1,286.62 s. At this concurrency the measured build is limited more by the available build slots than by that estimated chain.

## Method and limits

The worktree had no project build directory at launch. The shared pinned packages and toolchain were read-only and node-local. A fresh project build produced the project artifacts. The serial profiles used the warm build in that worktree and the project options from the Lake configuration.

```bash
python3 /vast/home/s/skycao/agent-home/.agents/skills/lean-elaboration-test/scripts/count_lean_lines.py HEAD
/path/to/gnu-time -v -o baseline.time nice -n 5 lake build YangMillsGlobal > baseline.build.log 2>&1
nice -n 5 lake env lean --profile -Dpp.unicode.fun=true -DrelaxedAutoImplicit=false \
  -DmaxSynthPendingDepth=3 -Dlinter.mathlibStandardSet=true <module-file>
```

Peak RSS is GNU Time's maximum for the command and its children. The duration sum uses rounded Lake module durations. Share of wall time attributable to an individual tactic remains approximate because of overlapping Lean tasks, blocked time, and shared-node scheduling. The subsequent measured patches and the second full build provide the comparison.
