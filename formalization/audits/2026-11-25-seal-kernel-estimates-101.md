# Seal audit: `curved_kernel_difference_gaussian_posSource_v1` and `mixed_spatial_kernel_gaussians_posSource_v1` (#101)

An independent Claude Opus 5.5 agent audited both seals read-only. It wrote neither the providers,
the internal proofs nor the seal edits. **Verdict: PASS WITH NOTES for each anchor.** Nothing
blocks.

Object: branch `land/combo-1` on `main` `ac7e0df` (A-031, R-045). The anchors are:
- `YangMillsGlobal.curved_kernel_difference_gaussian_posSource` (`eq:qB-pB-difference-pointwise-bounds`,
  TeX L4333–4335, L4350–4351, L4355–4359);
- `YangMillsGlobal.mixed_spatial_kernel_gaussians_posSource`
  (`prop:qB-mixed-derivatives-ptwise-bounds`, TeX L4734–4743).

## Checks

1. **Frozen files.** In each file only the proof region changes: `by sorry` becomes `by exact
   YangMillsGlobal.Proofs.Heat.<name> S act hLie hSkew`. The recomputed prefix and suffix hashes
   equal the manifest's. The guard prints `FROZEN-ANCHOR GUARD OK`.
2. **Manifest.** There are exactly two changes, the two `state` lines (`DRAFT_SORRY` to `SEALED`).
   The `implementation` entries name the providers used. The new manifest sha256 `8a91cde4…ad92e0`
   equals the `FROZEN_MANIFEST` line of `DEPGRAPH.md`.
3. **Providers.**
   - Their text, from `variable` to `:=`, is byte-identical to the frozen text.
   - Each proof is the single term `Proofs.<name>_internal S act hLie hSkew`.
   - Only the frozen anchors import the providers.
   - The anchors' closures (356 and 365 modules) contain no `DRAFT_SORRY` anchor or provider.
4. **Kernel level.**
   - The two anchors, the two providers and the two internal theorems each depend only on
     `propext`, `Classical.choice` and `Quot.sound`.
   - For each anchor, its type is `Expr`-equal to the provider's type and to the internal
     theorem's.
5. **Root.** The root imports both sealed anchors. The manifest now has 235 SEALED anchors and
   3 `DRAFT_SORRY` anchors (`global_soft_v1`, `global_hard_v1`, `covariant_local_wellposedness_v1`).
6. **Statement fidelity.**
   - The difference bound is `W·M·(1 + M^(k−1))·g`, where `k − 1` in ℕ matches `(k−1)∨0`.
   - The mixed bounds are measured as in the source:
     - the source factor from time 0, the terminal factor on `[s, t]`;
     - `min(s, t−s)^(−m/2)`;
     - the Gronwall factor only in the q-clause.
   - Only data hypotheses appear (D1, D4, D5, D6, D7, D9; HARD RULE 2).
   - Neither statement is vacuous:
     - both kernel classes are nonempty, by the landed general-act existence theorems;
     - each right-hand side is `⊤` only where the source bound is void;
     - for `F = 0` the difference bound is a genuine claim.
7. **Form.** The forbidden-construct lint and the module check pass.

## Notes

- **Landing.** The seven new modules must land in the same commit as the seals.
- **Frozen docstring.** The mixed anchor's module docstring also cites L4714–4720, the dagger
  notation the statement relies on. This text is frozen and the seal does not change it.
- **Provider imports.** On `main`, `LocalTheory/ParacontrolledSpecific.lean` imports the provider of
  the SEALED anchor `trichotomy_two_v1`. HARD RULE 4 allows this, because the anchor is sealed, but
  it departs from the convention that only the frozen anchor imports its provider. This is recorded
  for a later cleanup.

The full gate (`scripts/check_all.sh`) on the combined candidate is recorded in the landing PR.
