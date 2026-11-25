# Proof audits: T5 paracontrolled rows and assembly; #102 admissible package

Each worker job below was audited once, read-only, by an independent Claude Opus 5.5 agent that
did not write it. No proof needed a fix.

| Job | Declarations | File(s) | Verdict |
|---|---|---|---|
| J78 (#105 J11a) | `localMap_paraRows_dataDifference_le` and 14 public helpers | `LocalTheory/LocalDataDifferencePara.lean` (1348 lines, sha256 `aa7c8300…`), `LocalDataDifferenceParaMain.lean` (1200 lines, sha256 `05e463b0…`) | PASS WITH NOTES |
| J87 (#105 J11) | `localMapRemainderRowDataDifference`, `localMap_dataDifference_le_of_remainderRow` | `LocalTheory/LocalDataDifference.lean` (311 lines, sha256 `35e5e48e…fd278`) | PASS WITH NOTES |
| J86 (#102 Job 1) | `RoughAdmissibleWitness`, `admissible_timescale_general_internal_thm` | `YMFlow/RoughBackgroundAdmissibleGeneral.lean` (334 lines, sha256 `30cb86bc…a6f730`) | PASS WITH NOTES |

## J78

- **Statement.** The premises are T5's (scan S34-T `Reviewed.lean` L697–726), verbatim. The
  conclusion bounds the four `paraRow*` summands of `localYBlocks` at `(D, m)` minus those at
  `(D', m')`, with each cutoff's counterterm constant, by the SEALED `enhancedDataDistance`.
  Defeq probes and negative controls identify the rows.
- **R-046 (4).** The counterterm constants sit inside the paracontrolled raw tensor. Their
  difference `cst_m − cst_{m'}` appears only inside the whole-entry difference `p − p'`, which is
  bounded through `(ξ+ξ')·dist`.
- **Proof.**
  - The rows are taken at a common cap `max(m, m')+1`.
  - Integrability and finite resonant sums are established before subtracting.
  - The degenerate cases are honest: at zero distance the proof shows the two counterterm constants
    are equal.
  - The cube count gives `384·ΣC_j`.

## J87

- **Statement.** It is T5 verbatim, with the sealed distance, plus the hypothesis `hG7`. The name
  is distinct, and the docstring says the theorem is conditional (HARD RULE 2).
- **The hypothesis.** `hG7` bounds exactly the difference of the G7 summand, the 10th of
  `localYBlocks`, as `rfl` checks with four negative controls. It is plausibly provable via a
  two-packet P6b.
- **Assembly.**
  - It uses all the rows and `hG7`.
  - The guard commutes with subtraction (proved) and is removed only on `Ioc 0 T`, at admissible
    scales.
  - The 12 summands come from a proved equality, and the `ℝ≥0∞` arithmetic is honest.

## J86

- **Statement.**
  - The witness definition equals the draft of scan J83, by `rfl`.
  - The theorem is the draft with exactly the review's quantifier fix: the threshold
    `108‖bracket‖` is chosen before κ.
- **Fidelity to L6286–6312.**
  - Every clause matches the source or is stronger, and the theorem has only data hypotheses.
  - Three conventions need the authors' approval with the #102 packet:
    - the order-one curvature clause is a sum over directions;
    - so is the energy dissipation;
    - the order-two norm sums the four ordered second derivatives.
- **Proof.** It projects the landed prescribed-horizon theorem. Finiteness is established before
  any `toReal`.

## Checks common to all three

The axioms are standard. The forbidden-construct lint and the module check pass, and no import
closure contains a `DRAFT_SORRY` anchor or provider.

## Notes

- The G7 rows (self-map, contraction, data difference) remain the only open hypotheses of the
  internal §8.5 chain. They wait for the author's answer to AQ1.
- One private helper of J78 duplicates another (cosmetic).
