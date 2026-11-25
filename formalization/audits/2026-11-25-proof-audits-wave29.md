# Proof audit: #102 refactor, the Ad curved difference theorems derived from the general ones

An independent Claude Opus 5.5 agent audited the worker job below once, read-only. The auditor
did not write the job.

| Job | Change | File | Verdict |
|---|---|---|---|
| J129 (#102) | five public theorems re-proved as `adjointRepresentation` instances of the general theorems; definitions kept verbatim; private helpers removed | `YMFlow/RoughBackgroundCurvedDifference.lean` (1198 → 144 lines, sha256 `36938a1d…4f6f`) | PASS |

- **Statements.** After whitespace normalisation, the definitions, statements and docstrings are
  identical to the previous version. Theorems built from the HEAD text are proved by the new
  ones. The `pp.all` output matches for all eight declarations.
- **Imports.** No import cycle is introduced. The root module is still the only importer, and
  nothing used the removed helpers.
- **Proofs.** Each proof is a single `exact` of the audited general theorem (J120, J122). It is
  applied at the adjoint representation (J126), and no new hypotheses are introduced.
- **Checks.** Axioms are standard, and the lint and module checks pass.
