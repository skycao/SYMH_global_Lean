# Audits for the seal of `global_hard` (#95) and the #98 random-start provider

Each job had one independent read-only audit by Claude Opus 5.5, and no auditor audited its own
work. Two research scans (J292, J293) planned the work. An independent plan review returned READY
WITH FIXES. A design worker (J299) wrote the statements for waves B and C, and an independent
statement review returned READY WITH FIXES (F1 and F2 for wave C).

| Job | File | Verdict | Main points |
| --- | --- | --- | --- |
| J300 (Job 5) | `Global/ModifiedRestart.lean` | PASS WITH NOTES | The shared adapter builds `IsGlobalSYMHSol` on the run's clock through `exists_isGlobalSYMHSol_of_regularStoppedSlabs`, with wave A adaptedness and `IsClosedStep`. The restart datum stays distinct from the previous state, and the readback holds on one event. One designed conjunct of `stoppedClock_of_positive_durations_internal` was vacuous because of a nested `WithTop` cast. It was corrected in place to the typed form `θ m ω = (((θ m ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0)`, proved by `stoppedClock_eq_coe_untopD_internal`. The final assembly audit spot-checked that fix. |
| J302 (Job 6, M5) | `Global/StoppedRepresentative.lean` | PASS WITH NOTES | Both statements match the design exactly, and all Job 5 inputs are used unconditionally. All three clauses of `IsSmoothRoughSplit` are proved, including strong traces at the left end and the next admissible state at the right end. M5's identifications are exact. No `set_option` appears; a heartbeat timeout was fixed with explicit arguments. |
| J301 (M4) | `Global/HardMoments.lean` | PASS WITH NOTES | The unconditional packet projects the sealed `modifiedIterationConsumerEstimates`. It matches the sup, limsup and rough-sum shapes of `global_hard`, and the constants come in the frozen order. The 2^{4p} rounding loss is already inside the sealed uniform constant. Unconditioning uses `lintegral_condLExp` and `limsup_lintegral_le` correctly. |
| J304 (wave C) | `Global/HardAssembly.lean`, `Proofs/Main/GlobalHard.lean` | PASS WITH NOTES; ready to seal | A line-by-line diff shows the assembly and the provider types equal the frozen `global_hard`. Each clause comes from an audited result on one run, with the deterministic initial split at ⌈L₀⌉ (R-058). The quarantine held during development. Review fixes F1 and F2 are applied. |
| J303 (#98) | `Global/ModifiedRandomStart.lean` | PASS WITH NOTES | `randomStartGoal` matches Sky's request on #104 and is stronger, since it is uniform over all later steps. The conditioning is on the stopped σ-algebra at `R.t J`. The proof applies #87 at each fixed index and splits over `{J = m}`; it is valid. The constant comes before ρ. For #104: positivity of the durations a.s. must come from `RunData`, and an a.s.-finite index must be redefined on a null set. |

## Lead's checks

- The seal: the frozen body is `by exact YangMillsGlobal.Proofs.global_hard S`. The prefix and
  suffix hashes are unchanged, and the manifest state is SEALED. The root module imports the
  anchor.
- The full gate passed on the combined state `main` `211e283` + this landing (commit `bab1513`).
  `scripts/check_all.sh` printed every success marker: FORBIDDEN-LINT OK (1454 files),
  `check_lean_modules: PASS`, FROZEN-ANCHOR GUARD OK, a successful library build, AXIOM-AUDIT OK,
  ROOT-CLOSURE OK (1449 project modules; all 441 SEALED anchors inside), KERNEL-REPLAY OK and
  CHECK-ALL OK.

## Seal audit

An independent read-only audit by Claude Opus 5.5 of `211e283..bab1513` returned **PASS WITH
NOTES**:
- In the frozen file only the proof line changed, and the suffix hash recomputes to the manifest
  value.
- In the manifest only the state changed, and the `implementation` field names the provider.
- The provider's theorem text (36 lines) and the type of `global_hard_internal` are identical to
  the frozen statement, with `S` as the only binder.
- No changed or new module reaches `global_soft`'s anchor or provider, transitively.
- The root imports are correct, and none of the eight changed `.lean` files has a forbidden
  construct.
- The records match the code. In particular, C and C′ come before Ω and ρ, C′ depends on A₀ and Φ₀
  only through L₀, and only `global_soft_v1` remains DRAFT_SORRY.

Notes:
- N1: a stale "DRAFT_SORRY" sentence about `global_hard` in the PROGRESS main-theorems paragraph is
  fixed in this documentation commit.
- N2: the landing owner must confirm the gate markers, which are recorded above.
