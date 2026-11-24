# Seal audit: §7 integral Duhamel commutator (A-025)

Date 2026-11-24. Auditor: an independent Claude Opus 5.5 agent that did not write the seal, the
provider or the proofs. Checkout: verification worktree, commit `047f0115d1a2b50df30dbc79e02fb5e10ee3f57a`
(parent `main` `0ece4f2`). Read-only; probes in a temporary directory, deleted afterwards.

**Verdict: PASS WITH NOTES.** Nothing blocks the seal.

1. **Frozen-area diff: PASS.** Exactly three changes: the body `by sorry` →
   `by exact YangMillsGlobal.Proofs.Section7.weighted_dyadicDuhamel_bilinear_commutator_le S`;
   the manifest `state` DRAFT_SORRY → SEALED for `weighted_dyadicDuhamel_bilinear_commutator_le_v1`
   (no hash, ABI, closure or implementation field changed); one root import of the anchor.
   `FROZEN-ANCHOR GUARD OK`; `scripts/abi_hash.py` reproduces `c453d937…038b`.
2. **Statement text: PASS.** The theorem text from `theorem` to `:=` is byte-identical in the
   sealed file, the frozen file at `0ece4f2` and the provider.
3. **Axioms and kernel replay: PASS.** `#print axioms` for the anchor and the provider export:
   `[propext, Classical.choice, Quot.sound]`; `lake env leanchecker
   YangMillsGlobal.Frozen.Section7.WeightedDyadicDuhamelBilinearCommutator` exits 0.
4. **Consumption: PASS.** The provider uses `Proofs.weighted_dyadicDuhamel_bilinear_commutator_core`
   through the Y adapters; the core uses C2, C2b and C3. Only the anchor imports the provider.
5. **Changed existing files: PASS.** `LocalTheory/DuhamelCommutator.lean` and
   `YMFlow/RoughBackgroundScalarDuhamel.lean` change no pre-existing public statement.
6. **Records: PASS.** PROGRESS entry (SEALED, no PROVED claim), A-025 row, DEPGRAPH manifest hash,
   proof-audit record; `lint_graph.sh --reviewed --check` exits 0.

Notes (non-blocking): N1 link this record from the A-025 row and the PROGRESS entry (done);
N2 the provider's module docstring still says "QUARANTINED while the anchor is `DRAFT_SORRY`"
(stale, harmless; to be updated in a later Lean change); N3 the PROGRESS anchor-status table lacks
rows for the A-024 and A-025 anchors (pre-existing gap); N4 the per-module `leanchecker` noted as
due in the W25-G audit was run here for the anchor module, and `check_all.sh` covers the rest.
