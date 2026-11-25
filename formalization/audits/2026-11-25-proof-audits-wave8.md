# Proof audits: T5 data, power and counterterm rows

One worker job (J82, two rounds) produced two files. Each file was audited once, read-only, by an
independent Claude Opus 5.5 agent that did not write it. No proof needed a fix.

| Round | Declarations | File | Verdict |
|---|---|---|---|
| J82, round 1 (#105 J11b, part 2) | `localMap_countertermRow_dataDifference_le` (G9), `localMap_dataRow_dataDifference_le` (G1), `localPowerRow_dataDifference_expansion`, `localPowerRow_dataDifference_eqOn_of_zero` | `LocalTheory/LocalDataDifferenceRowsTwo.lean` (1388 lines, sha256 `c6f9b3c6…dcfd`) | PASS WITH NOTES |
| J82, round 2 | `localMap_powerRow_dataDifference_le` (G8) | `LocalTheory/LocalDataDifferencePower.lean` (901 lines, sha256 `73a6ef81…c2b1`) | PASS WITH NOTES |

## Checks

- **Statements.** The premises are T5's (scan S34-T `Reviewed.lean` L697–726), verbatim, including
  both size constraints.
  - Each conclusion is the difference of the `localYBlocks` summand at `(D, m)` and at `(D', m')`,
    bounded with the SEALED `enhancedDataDistance`.
  - Each statement was checked by an exact-type `example` with negative controls: σ taken at the
    wrong cutoff, the wrong exponent, and the wrong kernel.
- **R-046 (4).**
  - σ is removed through the proved Wick identity in favour of the whole `powerTwo` and `powerThree`
    entries. `σ_m − σ_{m'}` never appears.
  - The counterterm row involves neither σ nor `cRho`.
- **Analysis.**
  - The joint integrability of G1 is derived, from continuity on a compact set.
  - The terms of G8 are bounded by `nlPowerStochastic_diff_le`, `nlPowerStochastic_le` and P7c. The
    exponent count gives `486·C·M²·dist`, at most the cube.
  - The originals' integrability and summability are established before subtracting.
  - The case of zero distance is a genuine equality, term by term and almost everywhere. The `⊤`
    cases are honest.
- **Form.** The axioms are standard. The forbidden-construct lint and the module check pass, and no
  import closure contains a `DRAFT_SORRY` anchor or provider.

## Notes

- **Duplicated helpers.** About 22 helpers of the power file duplicate private helpers in
  `LocalDataDifferenceRowsTwo.lean` and `LocalDataDifferenceRows.lean`. A shared helper module would
  save about 250–300 lines.
- **A local definition.** One proof uses a proof-local named `let` for a `NormedSpace` structure.
  It is not an instance declaration.
