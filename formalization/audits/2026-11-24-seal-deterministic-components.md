# Section 8.2 seal: `local:prop-higgsdet-sdet`

This seal freezes and seals `deterministic_components_solution_norms_v1` (`local:prop-higgsdet-sdet`,
TeX L9360–9371), implementing A-030 and R-044. The frozen file is
`Frozen/Section8/DeterministicComponents.lean`. Its thin provider re-exports the internal
`Proofs.deterministic_components_solution_norms_internal`. That theorem landed in #548, and its proof
audit is `2026-11-24-proof-audit-deterministic-solution-norms.md`.

An independent seal audit of commit `af6d9e0` passed every item:

- **Statement.**
  - The candidate's SHA-256 matches the approved candidate.
  - The frozen theorem and the provider statement are byte-identical to the candidate from `theorem`
    to the final `:=`; the `let` lines are inside that region.
  - The proof region is one line of 85 bytes.
- **Types and axioms.**
  - Scratch `type_of%` examples type-check the anchor against the internal theorem, the internal
    theorem against the anchor, and the anchor against the provider export.
  - The anchor and the internal theorem use only `propext`, `Classical.choice` and `Quot.sound`. No
    binder type contains a `sorry`.
- **Manifest.**
  - The new entry is appended; nothing else in the manifest changes.
  - The source range is exactly the proposition environment, and the split policy is `NOT_SPLIT`,
    citing R-044.
  - All 78 definition-closure hashes match, `abi_hash.py` reproduces the ABI hash, and the
    frozen-anchor guard passes.
- **Imports.** The root imports the anchor, and only the anchor imports the provider.
- **Records.** The DEPGRAPH manifest hash matches. R-044 to R-047 and A-030 agree with the author's
  comments on #105, #101 and #103.
- **HARD RULE 2.** Assumption B and higgs-initial are as printed. The remaining hypotheses only
  identify the objects (kernels, the data split and the propagation).

The landing gate `scripts/check_all.sh` on the combined state confirms the root closure and the
kernel replay.
