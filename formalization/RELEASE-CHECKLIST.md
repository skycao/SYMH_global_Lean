# Release checklist (public release of the formalization)

Written 2026-11-16 by the orchestrator; required by ruling R-019. Nothing here authorizes a
release: every external action (new public repository, push, visibility change, archive or
registry upload) needs the explicit go-ahead of an approver. One author's approval suffices
(ruling R-020): any of the four authors in `CONTRIBUTING.md` §1.1, through their own GitHub
account.

Work through the steps in order and record each result, with commands, outputs and dates, in
`formalization/PROGRESS.md` under a "Release" entry.

## Outcome for the release of 2026-12 (#700)

Sky Cao decided the following on 2026-12-26
([record](https://github.com/skycao/SYMH_global_Lean/issues/700)). Where it differs from the steps
below, this section applies. The steps are kept as written on 2026-11-16.

- **§1, §3 (what ships).** This repository itself becomes public, with its full history, issues,
  pull requests and audit records. There is no curated copy or trial tree.
- **§2 (scrub).** Internal labels, source line numbers and the authors' notes in the TeX stay. Two
  personal paths were removed from the current files; older commits still contain them.
- **§4 (Lean integrity).** Another full run is waived. The `lake comparator --paranoid` check of
  2026-12-02 stands in for it ([record](audits/2026-12-02-comparator-global.md)).
  - It built both global theorems and all dependencies from source at the pinned revisions, and
    six kernels accepted the proofs with only the three standard axioms.
  - It checked commit `3331e73`. Since then only `README.md` has changed under `mathlib_project/`.
  - It covers `global_soft`, `global_hard` and what they depend on. The other sealed anchors rest on
    the last full gate, `CHECK-ALL OK` with the kernel replay of all 442 anchors
    ([PR #694](https://github.com/skycao/SYMH_global_Lean/pull/694), whose merge is `3331e73`).
- **§5 (reader-facing files).** The root `README.md` is new. `FINDINGS.md` serves as the errata
  list. There is no `CITATION.cff`.
- **§6 (hosted CI).** None ships. GitHub does not run the workflow files in
  `mathlib_project/.github/`, because they are not at the repository root.
- **§7 (review).** An independent review of the release changes found wording errors, which were
  corrected ([record](audits/2026-12-26-public-release-review.md)).

## 1. Release contract

Decide and record before any editing:

- [ ] Exact source revision: the commit of this repository, the pinned `.tex` (git blob from
      commit `54eeb35`, sha256 `ab21a814…6b7c`, see `AGENTS.md`), toolchain
      `leanprover/lean4:v4.36.0-rc2`, Mathlib `v4.36.0-rc2` at rev `9d581dff`.
- [ ] What ships: the Lean library (`mathlib_project/`), which verification scripts, which
      documents (README, errata, selected audits), licenses and metadata. Everything not on
      the allowlist stays private.
- [ ] Proof-status policy: which theorems are claimed PROVED; how `DRAFT_SORRY` anchors
      (FROZEN_UNPROVED) are labeled or excluded. Never present a draft as proved.
- [ ] Whether the paper text (`Yang-Mills_Global.tex`) or excerpts ship, and under which
      license (a code license does not cover the manuscript).
- [ ] One-time export or maintained mirror; how later changes are synced.
- [ ] Optional destinations (registry, archive, comparator challenges) and their current rules.

## 2. Scrub (private sources first, statements unchanged)

- [ ] Remove or replace private paths, usernames, scratch locations, internal labels
      (anchor ids, issue/packet names, session numbers) and unstable line-number citations in
      shipped code comments and docs; use paper labels and theorem numbers instead.
- [ ] Never change a statement while scrubbing: binders, carriers, quantifiers, hypotheses,
      conclusions, constants and endpoint conditions stay byte-identical in meaning. Any change
      to a frozen declaration is a new approval (exact text, by hash).
- [ ] Keep provenance: paper citation, authorship, third-party licenses (Mathlib is
      Apache-2.0).

## 3. Selective sync to a trial tree

- [ ] Sync the allowlist into a disposable directory (no commit); inspect the full tree.
- [ ] Forbidden-reference lint on the trial tree: private repository names, absolute paths,
      `/Users/`, scratch and temp directories, internal issue labels, credentials and tokens,
      excluded tooling, unpublished-source paths. Burn findings down to zero.

## 4. Lean integrity, on the exact trial tree

- [ ] **Provenance of Mathlib (R-019).** No kernel replay detects tampering the kernel
      accepts (e.g. Mathlib rebuilt from modified source). Check that the dependency build
      files come from the genuine pinned revision. The robust form: in a fresh checkout of
      the trial tree, with an empty `.lake/`, build Mathlib **from source** at the commit
      pinned in `lake-manifest.json` (no `lake exe cache get`), after checking that this
      commit is the official `leanprover-community/mathlib4` tag `v4.36.0-rc2`. Do the same
      for every other package in `lake-manifest.json`. (Expect a long build; run it once per
      release.)
- [ ] In that fresh checkout: `scripts/check_all.sh` → `CHECK-ALL OK` (forbidden lint, module
      check, frozen-anchor guard, build, axiom audit, and the kernel replay: one
      `leanchecker --fresh` replay of the root closure plus per-module replays outside it).
- [ ] `python3 scripts/test_guards.py` → `GUARD-TESTS OK`.
- [ ] Axiom report for every advertised theorem: only `propext`, `Classical.choice`,
      `Quot.sound`; drafts show `sorryAx` and are labeled FROZEN_UNPROVED.
- [ ] Optional second kernel: replay the root closure with an independent checker shipped in
      the toolchain (`lean4lean` or `nanoda`), if it handles the closure's size.
- [ ] Imports resolve only through the declared, pinned dependencies (no path dependencies,
      symlinks or copied build trees).
- [ ] Statement fidelity: every public statement and definition compared again against the
      pinned `.tex` and its approval record (A-…) after any rename or module move; frozen-file
      hashes unchanged (guard OK).

## 5. Reader-facing files

- [ ] README: what is formalized and the corresponding source results; honest status of every
      result (PROVED / FROZEN_UNPROVED / not formalized); deviations and rulings that affect
      meaning (e.g. R-008, R-012, R-013, R-015); toolchain and dependency pins; how to build,
      run the gate and reproduce the checks; license and citation.
- [ ] Errata and deviations: `docs/ERRATA-AND-DEVIATIONS.md` from `formalization/FINDINGS.md`,
      with counts, verified against the pinned source; README section linking it.
- [ ] Quoted Lean statements in the README are verbatim substrings of their source files.
- [ ] Markdown math renders on GitHub (no `\operatorname`, `\newcommand`; `\lt`/`\gt` before
      letters); check the rendered page.
- [ ] `LICENSE`, citation metadata (`CITATION.cff`), repository metadata consistent.

## 6. Hosted CI (if shipped)

- [ ] A build-and-audit workflow running the gate; manual-dispatch until release, then on
      pushes and pull requests. Free runner disk space first (the full replay needs it).
- [ ] Every workflow green on the exact commit before the repository becomes public.

## 7. Independent review and release gate

- [ ] A reviewer who did not do the scrub inspects the exact trial tree: statement fidelity,
      proof status and draft quarantine, axioms, fresh-checkout reproducibility, forbidden
      references and secrets, README accuracy, licenses. Record the report in
      `formalization/audits/`; resolve or justify every finding.
- [ ] Present the tree, README, verification results, open limitations and the planned
      external actions to an approver (one author suffices, R-020); publish only within that
      explicit approval, recorded with a GitHub trace from the approver's account.
