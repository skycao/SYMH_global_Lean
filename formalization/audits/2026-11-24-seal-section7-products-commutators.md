# Seal audit: §7.3 products and §7 Duhamel commutators (A-024, A-025)

Date 2026-11-24. Auditor: an independent Claude Opus 5.5 agent that did not write the frozen files,
providers or records. Checkout: verification worktree, commit `4650a967af7d87924a62aed5f2180c2a92cd00ff`
(parent `main` `59a027f`). Read-only; probes in a temporary directory, deleted afterwards.

**Verdict: PASS WITH NOTES.** Nothing makes a seal unsound or a record wrong.

## Findings

0. **Approved texts.** The fenced Lean blocks of Bjoern Bringmann's comments
   [7133720144](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7133720144) and
   [7134273136](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7134273136) have
   SHA-256 `5982c6cf…326e` and `37fd1fe6…2106`, as recorded in A-024 and A-025.
1. **Exact text: PASS.** All 9 frozen theorems and all 8 provider theorems are byte-identical to
   the approved blocks from `theorem` to `:=`; one theorem per file. Elaborating the approved
   blocks in their approved context gives types alpha-equivalent (`Expr ==`) to the frozen
   constants, with matching universe parameters; the extra `open scoped NNReal` is harmless. The
   `d` notation `fun j : ℕ => (2 : ℝ) ^ j` is the evident intended meaning (used only as `d j`,
   compared with `lowDyadicScale T`; defined so in the reviewed draft and in
   `LocalTheory/ProductEstimates.lean`).
2. **Source fidelity: PASS.** Each manifest range opens at its label
   (`kernel:lem-commutator-integral` L8736, `kernel:lem-commutator-derivative` L8793,
   `local:lem-product-estimate` L8858, `local:lem-product-negative-regularity` L8922,
   `local:lem-low-high` L8959, `local:lem-high-high` L9020, `local:lem-high-low` L9131); sector
   and exponent spot checks found no mismatch and nothing junk-provable.
3. **Manifest: PASS.** 187 → 196 entries; the first 187 unchanged (pure insertion before the
   closing `]`); field sets mirror existing SEALED and DRAFT_SORRY entries; approvals, rulings and
   split policies as intended; `FROZEN-ANCHOR GUARD OK`; all nine `abi_sha256` values reproduce
   with `scripts/abi_hash.py`.
4. **Seals and quarantine: PASS.** Each sealed body is one `by exact …` line; `#print axioms` gives
   `[propext, Classical.choice, Quot.sound]` for the 8 sealed anchors, their providers and the 7
   landed `YangMillsGlobal.Proofs` theorems; the DRAFT_SORRY anchor shows `sorryAx` as expected,
   its provider is empty and referenced nowhere else, and the root module imports only the 8
   sealed anchors. `FORBIDDEN-LINT OK`, `check_lean_modules: PASS`.
5. **Provider consumption: PASS.** Each §7.3 provider is `YangMillsGlobal.Proofs.<name> S` from
   `LocalTheory/ProductEstimates.lean` (landed in #509); the derivative provider is byte-identical
   to the separately audited worker file.
6. **Records: PASS.** R-039 and R-040 quote the author verbatim and summarize faithfully; the
   `DEPGRAPH.md` manifest hash matches; `lint_graph.sh --reviewed --check` exits 0.

## Notes (non-blocking)

- (a) The PROGRESS.md anchor-status table has no rows for these anchors (the table is already
  behind the manifest for A-021–A-023). The anchors are SEALED; PROVED status is not claimed.
- (b) `DEPGRAPH.md` does not bind the new contract ids as graph roots; binding them needs graph
  nodes and is follow-up topology work.
- (c) The approved §7.3 fence begins inside the `variable` command; the frozen binder line follows
  the reviewed draft (cosmetic; recorded in A-024).
- (d) Tooling observation: `#check` under `pp.all` showed `⋯` elisions in a probe; the lead may
  want to confirm that `scripts/abi_hash.py` covers deeply nested subterms.
