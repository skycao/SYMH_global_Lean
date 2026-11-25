# Proof audit: #102 refactor, the Ad curved Lᵖ bounds derived from the general ones

An independent Claude Opus 5.5 agent audited the worker job below once, read-only. The auditor
did not write the job.

| Job | Change | File | Verdict |
|---|---|---|---|
| J127 (#102) | five public theorems re-proved from the general `…_of_act` versions; 16 private helpers removed | `YMFlow/RoughBackgroundCurvedHeatLpBounds.lean` (977 → 127 lines, sha256 `b24fd7f9…dc20`) | PASS |

- **Statements.** All five statements and docstrings are identical after whitespace
  normalisation. Exact-type examples built from the old source elaborate. The auditor elaborated
  the old source independently and found the `pp.all` types byte-identical (827,511 bytes).
- **Nothing lost.** No public declaration was lost. None of the removed helper names occurs
  anywhere else.
- **Downstream.** `RoughBackgroundSameGaugeComparison.lean` compiles unchanged.
- **Imports.** There is no import cycle: the general files do not import this file.
- **Checks.** Only standard axioms are used. The lint, module and frozen-anchor checks pass.
