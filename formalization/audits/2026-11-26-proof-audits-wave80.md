# Proof audits, wave 80: #98 mollifier-uniform refactor

One independent Claude Opus 5.5 audit per refactor job, read-only. No auditor wrote the job it
audited.

**Why.** The frozen `global_soft` and `global_hard` statements choose their constants before the
mollifier (`Frozen/Main/GlobalSoft.lean` L46–53, `GlobalHard.lean` L60–68; R-029, R-031; TeX L14300).
The #98 internal goals chose some bounds after `ρ`, although the leaf estimates were already uniform.

**Plan.** The plan was reviewed twice. It listed every site that chose a witness after `ρ` and split
the work into jobs A–H with disjoint files. No new estimate was needed.

| Job | Files | Verdict | Main points |
| --- | --- | --- | --- |
| A | `OrdinaryAdjacentBasic`, `OrdinaryStepEnergy{,Two}` | PASS | All 66 legacy declarations are unchanged in statement and docstring. The new `…_uniform_internal` statements are the legacy ones with `∀ ρ` moved after `∃ C`. `C` is supplied before `ρ` is introduced. |
| B | `ModifiedContracts`, `ModifiedIteration` | PASS WITH NOTES | `ForModifiedRuns`: `∃ δ₀, ∃ B, ∀ ρ, ∀ δ`. `WithModifiedRun`: `∃ Krem B C, …, ∀ ρ, ∀ δ`. Both are pure strengthenings, and no row definition changed. |
| C | seven leaf files (`ModifiedRemainder` … `ModifiedRareEvents`) | PASS WITH NOTES | In all eight goal proofs the bound is placed in `refine` before `intro ρ`. Witness origins were traced. `ModifiedAdjacentBasic` uses job A's helper, which is correct but larger than the minimal change. |
| D | `ModifiedForecastMoments{Two,Three,Four}`, `ModifiedFirstMeanTwo` | PASS WITH NOTES | Two selectors are strengthened to `∀ p, ∃ Cp, ∀ ρ`. The fixed-window sources give `Cp` before `ρ`, while the measurable kernels stay after `ρ`. |
| E | `ModifiedRareErrors{,Two}` | PASS WITH NOTES | Eight helpers are strengthened to `∃ X, …, ∀ {ρ}, …`. Deleting the moved binder gives back the old statements word for word. The repacking at each δ chooses before `ρ`. `ModifiedRareErrors.lean` is at the 1500-line cap. |
| F1–F3 | `ModifiedFirstFluctuations{,Three}`, `ModifiedSecondFluctuationsTwo`, `ModifiedNearYMExpectationFour` | PASS / PASS / PASS WITH NOTES | Only proof bodies changed. Witnesses come before `ρ`, and `b` and `η` stay independent of δ. |
| G | `ModifiedIterationExists`, `ModifiedStepPacket` | PASS | `withModifiedRun_of_forModifiedRuns_internal` concludes for one bound record, a strict strengthening. The per-`ρ` choice and the fallback mollifier are removed. One `max (C₇ Kmid) Cmin` serves both the trigger and the mean. |
| H | `ModifiedMainIteration`, `ModifiedUniformMoments` (`ModifiedPacket` unchanged) | PASS WITH NOTES | All witnesses are common before `ρ`. The literal real-horizon supremum and limsup are rechecked. **End to end:** no `∀ ρ, ∃` on the chain to `modifiedPacketGoal_internal_thm` or `uniformIterationGoal_internal_thm` still feeds a number to a #98 goal; the remaining such sites choose only maps, kernels or versions. |

Every public `…Goal_internal_thm` header is unchanged. The goals are strengthened through the new
combinator shapes. Each job's targeted builds passed, and job H's single build of the root module
`YangMillsGlobal` passed. Every audited theorem prints standard axioms only.

## Lead's checks

- The refactor diff (26 files, +449/−334) touches no file changed on `main` since `a5c6598`. It was
  applied onto `main` `0aff3db`, and every file is byte-identical to the built worker state.
- The legacy #100 helpers keep their types, because the sealed provider
  `Proofs/Section11/OrdinaryRestartAt.lean` imports them. The gate re-runs the axiom audit and the
  kernel replay over it.
- The full gate on the combined state (`main` `0aff3db` + this wave; `scripts/check_all.sh`): CHECK-ALL OK.
  This audit record was added after the gate (documentation only).
