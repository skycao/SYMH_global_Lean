# Proof audits, wave 31 (#105), and a guard fix

Each job had one independent Claude Opus 5.5 audit, read-only. No auditor wrote the code it
audited. These are internal steps toward a proof of the frozen `covariant_local_wellposedness_v1`
(L1795–1814). A gap analysis, itself independently audited, identified them.

## J136: transfer of one canonical cutoff family (PASS WITH NOTES)

The new file `LocalTheory/LocalLimitTransfer.lean` (174 lines) proves
`Proofs.isSYMHLimitOn_of_canonicalFamily`.
- **The theorem.** One family of dyadic cutoff solutions, whose representatives converge in
  𝒞^{−κ} uniformly on (0, T], gives the frozen `IsSYMHLimitOn` for every eligible background,
  kernel, forcing and solution.
- **How it uses the sealed anchors.** The uniqueness anchors are applied only where their
  statements allow: kernels for 0 < s < t ≤ T, and solutions on `Ioc 0 T`.
- **Checks.**
  - Every quantifier of `IsSYMHLimitOn` is covered, and nothing is vacuous.
  - The statement is the one fixed in the brief.
  - `#print axioms` gives standard axioms only, and `leanchecker` exited 0.
- **Public helpers.** `initialClass_allRoughSplit`, `noiseApprox_congr_kernel` and
  `noiseApprox_eqOn`.
- **Notes.**
  - `initialClass_allRoughSplit` is not used in this file. It is kept as a reusable helper.
  - The main theorem is a conditional reduction lemma. It is not the source result.

## J137: closed-cylinder block reconstruction (PASS)

The new file `LocalTheory/LocalClosedReconstruction.lean` (185 lines) proves
`Proofs.exists_closedCylinder_blockReconstruction`.
- **The theorem.** Dyadic block families with finite, convergent `solNorm` at a positive
  exponent, vanishing early, reconstruct to continuous fields on `[0, T] × 𝕋²` that vanish at
  t = 0. They converge uniformly; the topology is compact-open on a compact domain.
- **Checks.**
  - The per-block bound is a genuine chain through `solBlockNorm`.
  - The M-test uses the geometric weights (2^j)^{−α}.
  - The limit's early vanishing is derived, not assumed.
  - The conclusion is non-vacuous: F and U are unique.
  - `#print axioms` gives standard axioms only, and `leanchecker` exited 0.

## Guard fix: `local`/`scoped` declarations in frozen files

An audit of the #102 candidate found a gap: `check_frozen_anchors.py` did not count an anonymous
`local instance` or a `scoped instance` as a declaration. Such a line could have hidden a second
declaration in a frozen file.

The fix adds `local` and `scoped` to the declaration regex's modifier group, together with two
mutation cases in `scripts/test_guards.py`. `GUARD-TESTS OK` reports 71 cases, up from 69. The
guard passes on every current frozen file, and none of them contains such a line.
