# Section 8.4 e1 seal and covariant local well-posedness freeze

The two anchors implement A-029 and R-043. `trichotomy_one_v1` (`local:eq-trichotomy-e1`,
TeX L10129–10137) is frozen and SEALED. Its thin provider re-exports the internal
`Proofs.trichotomy_one_internal` (#539, proof audit J23). `covariant_local_wellposedness_v1`
(`main:thm-covariant-local`, L1795–1814) is frozen as `DRAFT_SORRY`, with an empty quarantined
provider.

An independent seal and freeze audit of commit `7316bc5` passed:

- **Statements.** Both candidate SHA-256 values match. Each frozen theorem, and the e1 provider, is
  byte-identical to its candidate from `theorem` to `:=`. The theorem docstrings are replaced by
  shortened module docstrings (A-029 wording).
- **Types and axioms.** Two scratch `example`s check the e1 anchor type against the internal
  theorem, one in each direction. Both anchors use only `propext`, `Classical.choice` and
  `Quot.sound`, except that local well-posedness also has `sorryAx` from its registered draft
  body. No binder type contains a `sorry`.
- **Manifest.** The manifest diff only appends.
  - The source ranges are checked against the `.tex`.
  - e1 is in the split group `local:lem-trichotomy` (`INDEPENDENT_BY_AUTHOR`, R-037), like e2 and
    e3. Local well-posedness is `NOT_SPLIT` (R-043).
  - `abi_hash.py` reproduces both hashes, and the frozen-anchor guard passes.
- **Imports.** The root module imports the sealed e1 anchor and not the draft anchor. Only the
  draft anchor imports its provider, and that provider imports nothing from the anchor.
- **Records.** The DEPGRAPH manifest hash matches, the reviewed graph check passes, and R-043 and
  A-029 match the #105 decision and approval comments. The audit noted that R-043 left out the
  lead's commitment to check that §5 uses the curvature bounds only qualitatively; that is now
  added.
- **Fidelity.** e1 matches L10129–10137: Assumption B, the equivariant linear image, the dyadic
  separation, and both Duhamel forms. Local well-posedness matches L1795–1814: the quantifier order
  C₀, γ₀, ϰ; uniform c₀ and c; conditions (1) and (2); and one measurable event with the printed
  probability, continuity on the closed `[0, T]` and `IsSYMHLimitOn`. No hypothesis is a proof
  step or a bridge.

The landing gate `scripts/check_all.sh` on the combined state confirms the Lean-level root closure
and the kernel replay.
