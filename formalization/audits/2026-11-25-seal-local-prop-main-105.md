# #105 `local:prop-main` freeze and seal (A-034, R-046, R-049)

All audits below were run by independent Claude Opus 5.5 agents, read-only. None of them wrote
what it audited.

## 1. Statement audits of the candidate (three rounds)

The approved text is git-ignored under `formalization/candidates/LocalPropMain105/`. Its
`MANIFEST.sha256` has SHA-256 `256a3b5167ced46bb819b46912bd1592082b678bd5b7a4b25ac323ef36dfa482`.
The approval is in the [#105 comment](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7175019890),
for the [packet](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7174878685).

The rounds, as reported in the packet comment:
- **Round 1: READY WITH FIXES** (docstrings).
- **Round 2: READY WITH FIXES** (TeX citations).
- **Round 3: READY.** Every TeX citation in the 57 docstrings was checked against the pinned
  source.

## 2. Freeze-and-seal audit: PASS WITH NOTES

**Packet and frozen files.**
- The packet manifest hash and every listed file verify. The pinned TeX matches its SHA-256.
- Each of the 56 definition files is its split file byte for byte, plus a one-line header whose
  id matches the declaration.
- The theorem file differs from its split file only by the header, the provider import after the
  last public import, and the proof markers around
  `by exact YangMillsGlobal.Proofs.Section8.localPropMain S`. The prefix and suffix hashes were
  recomputed and match the manifest.

**Provider.** Its theorem text from `theorem` to `:=` is byte-identical to the frozen theorem's.
Only the frozen anchor imports it. Its import closure reaches no `DRAFT_SORRY` anchor. Its private
lemmas prove the five early-support facts for every noise path.

**Landed homes.** In `LocalBall.lean`, `LocalMap.lean` and `LocalMainGuards.lean` the only added
lines are public imports of the frozen modules. Exactly the 47 moved declarations are removed,
each identical to its split version after docstrings are stripped. No theorem, variable, `open`
or notation line is removed. No file uses a qualified `Proofs.<moved name>`.

**Root and manifest.**
- The root adds exactly the 57 frozen imports.
- `frozen-anchors.json` is a pure addition of 57 entries: 56 definitions and 1 theorem, all
  SEALED, A-034, NOT_SPLIT under R-049.
- Paths, exports, kinds, file hashes and definition closures were recomputed and match.
- 11 ABI hashes were spot-checked and match.
- The source ranges are plausible for each declaration.

**Genuineness.** The frozen statement differs from the landed
`Proofs.localMap_fixedPoints_tendsto_combined_blockwise` only by the path binder `w`, the five
`VanishesEarly` hypotheses (proved in the provider) and the concrete inputs. The combined theorem
has no estimate, proof step or bridge hypothesis. `#print axioms YangMillsGlobal.localPropMain`
gives `[propext, Classical.choice, Quot.sound]`.

**Checks.** The frozen-anchor guard, the forbidden-construct lint, the module check and the
source-graph check (`lint_graph.sh --reviewed --check`) all pass.

**Notes, and how they were resolved.**
1. The records claimed a proof audit and linked this file before it existed. The PROGRESS row now
   cites the seal audit and the full gate, and this file records the audit. The landing waited
   for the gate's success markers.
2. The PR text held placeholders for the gate and audit results. They are filled in before the PR
   opens.
3. The RULINGS header wording was imprecise. It now states one header line for the definitions
   and two for the theorem.
4. Cosmetic, deferred: the module docstring of `LocalTheory/LocalMap.lean` still describes the
   moved definitions as living in that file.
5. The HANDOFF update of the #103 §5.3 status belongs to the lead's current-state record and
   lands with this change.
