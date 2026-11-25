# Proof audit: #105 AQ2 option (b), T7 for every solution pair

An independent Claude Opus 5.5 agent audited the worker job once, read-only. It did not write the
code. The job implements the route that the research probe J107 found. J107 edited no files, and
this audit checked its findings through the code.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J108 (#105, AQ2 (b)) | `deterministicSystemSol_eqOn_of_lossBound`, `detBlockSize_congr_Ioc`, `localMap_fixedPoints_tendsto_forAllPairs_blockwise` | `LocalTheory/LocalMainAllPairs.lean` (457 lines, sha256 `60286e1e…9735`) | PASS WITH NOTES |

## Uniqueness lemma

The hypotheses are genuine: the flow and loss premises of T7, two solutions, and the finite
norms.

The proof runs as follows:
1. Assumption B gives `IsDeterministicBackground` at weight `2κ`.
2. `N_h(κ) → N_h(2κ)` by `deterministicContinuityNorm_mono_weight`, which applies in the correct
   direction because `T ≤ 1`.
3. The prefix theorem at `2κ` gives agreement on an initial interval.
4. The slab theorem continues it. This uses the expanded classical solutions restricted to
   `Ioc t₀ T`, the C¹ paths, and equality at `t₀`.

## T7 variant

- **Statement.** A token-level diff against the landed T7 shows that the only changes are the
  closed existential conjunct and the universal tail over pairs with finite norms. All binders,
  premises, `let`s and conclusions are verbatim.
- **Implication probe.** The variant implies the landed T7. The probe checks this, and its type
  equals the landed type by `rfl`.
- **Faithfulness.** The statement is the faithful reading of AQ2 (b). Existence is kept, so the
  tail is never vacuous (R-044 (2)).

## Checks

- **Block norms.** The block congruence is used correctly: blocks depend only on `(0, T]`.
- **Junk values.** No `toReal` or `essSup` occurs, and the `t = 0` slice is never used.
- **Axioms.** Standard. The source was compiled with `#print axioms` appended.
- **Lint and module check.** Both pass.
- **Imports.** 553 modules, with no `DRAFT_SORRY` anchor or provider.

## Notes

- **N1.** The wider `N_h(2κ)` uniqueness of R-044 (3) is not stated as a declaration. A separate
  lemma would be about 10 lines.
- **N2.** About 190 lines duplicate the T7 assembly.
- **N3.** The guarded and limit variants that prepare AQ6 and AQ4 (b) are built on the witness
  form. Combining them with (b) needs a small assembly but no new mathematics.
