# Review of the public-release changes (#700)

A review agent that had not written the changes checked them on 2026-12-26, before they were
committed. It edited nothing and ran no Lean build. This record is the lead's summary of its report.

**Verdict: FAIL, on wording only.** The four README errors below were then corrected. The corrected
text has not been reviewed again.

## Findings and what was done

| # | Finding | Action |
|---|---|---|
| 1 | README said that every frozen declaration was approved "word for word". Some approvals (A-036, A-037, A-038) were of a packet or a described change, and later approved edits changed headers and formatting (R-061, R-062). | Reworded; links `RULINGS.md` |
| 2 | README could be read as one solution being the limit for all mollifiers. In Lean the solution and the stopping times may depend on the mollifier. | Reworded |
| 3 | README's scope list gave wrong sections for the invariant measure and the strong Feller property, and left out the Markov process. | Corrected |
| 4 | README's line count was out of date (581,192 lines, not 570,000). | Corrected |
| 5 | Eight comments in `Frozen/Section10/` and `Proofs/Section10/` still call inputs of proved theorems "Missing" or "still `sorry`". | Lean files left unchanged; noted in README and `HANDOFF.md` |
| 6 | Commit metadata contains personal email addresses. | None: publishing the full history was already decided |
| 7 | Leftover stale text in `HANDOFF.md`, `CONTRIBUTING.md` and `ONBOARDING.md`. | Corrected, except the `HANDOFF.md` entry on #108's §4 work, which quotes an author's request |

## What the review confirmed

- The manifest has 442 anchors, 350 definitions and 92 theorems, all SEALED.
- The README's descriptions of `global_soft` and `global_hard` match the Lean statements.
- The section "How it was checked" matches the comparator record. Since `3331e73`, only `README.md`
  differs under `mathlib_project/`.
- All relative links and section anchors in the changed files resolve.
- A pattern search for common tokens and private keys found nothing in the tracked files or the git
  history. No personal absolute paths remain in tracked files.
