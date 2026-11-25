# Proof audits, wave 35 (#105): recovery of the cutoff solution (finding F-§8-rec)

Each job had one independent Claude Opus 5.5 audit, read-only. No auditor wrote what it audited.
Together the two jobs close finding F-§8-rec internally: a guarded fixed point of the local map
gives the mild identity, and the mild identity gives the classical SYMH-ε cutoff solution.

## J141 (3a): from a guarded fixed point to the mild identity (PASS WITH NOTES)

The job adds four files:
- `LocalTheory/LocalCutoffRecombination.lean` (1344 lines);
- `LocalTheory/LocalCutoffRecombinationTwo.lean` (1045 lines);
- `LocalTheory/LocalCutoffRecombinationThree.lean` (1082 lines);
- `LocalTheory/LocalCutoffNonlinearity.lean` (61 lines). The lead wrote it verbatim from an audited
  probe. It defines `cutoffNonlinearity` and `CutoffMildIdentity`.

**Result.** The files prove `Proofs.cutoffMildIdentity_of_localMap_fixedPoint`: a guarded fixed
point of the local map, recombined with the capped linear part, satisfies the mild identity of the
cutoff solution. It also has a continuous first jet and a t^{−3/4} envelope.

**Checks.**
- The statement is the brief's fixed text.
- `#print axioms` gives standard axioms only for all 62 public declarations, and `leanchecker`
  exited 0 on all four modules.
- `cutoffNonlinearity` is exactly the SYMH-ε coordinate nonlinearity.
- Every sum exchange rests on a genuine summable majorant, with no ⊤ shortcut.
- The recombination of all map rows into P(U,U), the cubic and the counterterms is proved, not
  assumed. The deterministic row is proved from `IsDeterministicSystemSol`.

**Notes.**
- **Unused premises.** Four premises of the fixed statement are not used: `ρ ∈ mollifierClass`, the
  `p'` kernel and the two continuity norms. The continuity norms are needed downstream.
- **Quadratic identity.** It enters as a data premise on the input. Its discharge is a #106
  obligation, deterministic once the linear paths are smooth.
- **Build option.** The files need the lakefile option `maxSynthPendingDepth = 3`, which is a
  project-wide setting. A plain `lake env lean` without the lakefile's `-D` options fails.

## J142 (3b): from the mild identity to the classical solution (PASS WITH NOTES)

The job adds `LocalTheory/LocalCutoffClassical.lean` (1172 lines) and
`LocalTheory/LocalCutoffClassicalTwo.lean` (1496 lines).

**Result.** The files prove `Proofs.isSYMHEpsSol_of_cutoffMildIdentity`, which gives every
conjunct of the frozen `IsSYMHEpsSol`.

**Checks, conjunct by conjunct.**
- **Velocities.** They hold on `Ioo 0 T`, through `hasDerivAt_symhEpsRhs_of_coordinate_velocities`.
- **Smoothness.** The solution is jointly C^∞ on `Ioc 0 T`, including the right endpoint.
- **Traces.** The strong 𝒞^{−κ} traces hold on `Icc 0 T`.
- **Bounds.** Both weighted bounds are proved.

**How the proof gets there.**
- The restart at a > 0 uses kernel composition. Fubini is justified by the t^{−3/4} envelope.
- The covariant-to-flat conversion and the uniform-approximation limit are derived, not assumed.
- A bootstrap step completes the regularity argument.
- `#print axioms` gives standard axioms only, and `leanchecker` exited 0.

**Notes.**
- **Unused premise.** The connection continuity-norm premise is not used, because the bound follows
  from the uniform zero trace.
- **Copyright header.** Both files carried an unapproved copyright header comment before `module`.

## Header cleanup

Six worker files carried a "Copyright (c) 2026 The YangMillsGlobal contributors. All rights
reserved." header comment before `module`. The project has not approved such a header, and HARD
RULE 5 puts `module` first. The comment is removed from all six; no code changes:
- four already landed in waves 31–33: `LocalAssemblyAdapters`, `LocalClosedReconstruction`,
  `LocalDeterministicReconstruction` and `RoughVariationOfConstants`;
- the two J142 files.

The worker briefs now forbid such headers.
