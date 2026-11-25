# #103 §5.3 freeze (A-035, R-051): the one-step deterministic energy inequality

All audits below were run by independent Claude Opus 5.5 agents, read-only. None of them wrote
what it audited.

## 1. Statement review of the draft: READY WITH FIXES

The transcription of `pr:iteration_detarministic_bounds` (L7235–7287) and `le:D_BS_F_BS`
(L7611–7619) is faithful clause by clause:
- the budgets and quantifier order (L2524);
- the gauge direction;
- the four-term inequality, the crude bound and the decrease;
- the derivative bound.

HARD RULE 2 holds. The review asked for five fixes, applied before the author questions:
- **F1.** Expose `RoughSameGaugeHeatBounds` of the chosen witness. #100 needs it for the third
  Higgs budget (L13770–13782).
- **F2.** Expose `∃ B₀, IsDeterministicBackground S κ T B₀ B`. A-026, S2–S6 need it on this path.
- **F3.** Add finiteness clauses for the two energies and the terminal derivative norm.
- **F4.** Add the excess crude clause `E ≤ E₀ − ½·Dec + C t^{−7/4}`, used by #98 L14514–14516
  (FINDINGS F-§5.3-crude).
- **F5.** Use the printed decrease comparison of L7284.

It also recorded the finding on L14966 (FINDINGS F-§5.3-dec).

## 2. Pre-approval audit of the exact text: READY

The packet is git-ignored under `formalization/candidates/Section5Iteration103/`. Its
`MANIFEST.sha256` has SHA-256 `cc97e46aa70eec9be8629d6ace24e308bb6ce80d3f455849a52eafa0cfca23c4`.
The audit checked five things:
- **Split.** It matches the draft. The only differences are the wrapping of one application and
  the `:=\n  by sorry` form. All texts compile, with only the two expected `sorry` warnings.
- **Fixes and decisions.** F1–F5 and every decision of R-051 are reflected, with no other change.
- **Fidelity.** Constants, signs, exponents, factors and quantifier order match the TeX.
  Every premise is data, and the constructed objects appear only as conclusions.
- **Junk values.** None is a problem. The existential fields are pinned down by sealed
  uniqueness anchors.
- **Conventions.** The Lean conventions hold.

Two optional notes were not applied, and the author approved the text as audited:
- the reference energy in the decrease clause has no finiteness clause;
- identifying `P₀` uses injectivity of the gauge action, which is not a frozen lemma.

## 3. Freeze check: PASS WITH NOTES

Each frozen file is its approved split file byte for byte, with the frozen header comment
added (two lines). The theorem files also carry the proof markers around the approved `by sorry`
body, and the import of an empty quarantined provider under `Proofs/Section5/`. The two
definitions are SEALED. The two theorems are `DRAFT_SORRY` and stay out of the root import
closure.

The independent check verified:
- the packet hashes and the approval comment;
- the byte identity of the frozen files with the split text, apart from the header and markers;
- the quarantine: only the anchor imports each provider, and nothing imports the two theorem
  modules;
- the manifest. It is a pure addition of 4 entries, with recomputed file, prefix and suffix
  hashes and definition closures. The totals are 328 SEALED and 5 `DRAFT_SORRY`.
- the source ranges against the pinned TeX;
- every claim in the records.

The check ran no Lean. The lead recomputed the four ABI hashes with `scripts/abi_hash.py`, and
all four match. Notes, all cosmetic:
- the definition headers use the two-line form, as 26 earlier frozen files do;
- 52 older manifest entries list closures smaller than the full transitive public closure. The
  guard accepts these, and the new entries are complete.
