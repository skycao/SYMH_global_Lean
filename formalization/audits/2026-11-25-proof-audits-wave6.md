# Proof audits: T4 assembly (conditional on G7), #103 S1

Each worker job below was audited once, read-only, by an independent Claude Opus 5.5 agent that
did not write it. No proof needed a fix.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J79 (#105 J9) | `localMapRemainderRowContraction`, `localMap_contraction_le_of_remainderRow` | `LocalTheory/LocalContraction.lean` (290 lines, sha256 `723599d9…27a3`) | PASS WITH NOTES |
| J77 (#103 S1 (a)) | `exists_largeHiggs_internal` | `Deterministic/LargeHiggsStartup.lean` (1117 lines, sha256 `05c3aafd…0eb0c0`) | PASS WITH NOTES |

## J79

- **Statement.** It is T4 from scan S34-T `Reviewed.lean` verbatim, with the amendment `R ≠ ⊤`,
  plus the hypothesis `hG7`. The name is distinct, and the docstring says the helper is conditional
  and never the source result (HARD RULE 2).
- **The hypothesis.** `hG7` bounds exactly the difference of the G7 summand, the 10th of
  `localYBlocks`. A probe checks this by `Iff.rfl`, with negative controls. P6a makes the bound
  plausibly provable; the exponent check is `ϰ² ≥ ϰ³² − ϰ⁶⁴ + ϰ⁴` for small ϰ.
- **Assembly.**
  - It uses all six row theorems and `hG7`.
  - The G1 difference cancels by a proved identity, and the guard commutes with subtraction, also
    proved.
  - The guard is removed only on `Ioc 0 T`, at admissible scales.
  - All 12 summands are kept, and the `ℝ≥0∞` arithmetic is honest.
- **Form.** The axioms are standard. The forbidden-construct lint and the module check pass, and
  the closure is clean.

## J77

- **Statement and hypotheses.**
  - The statement equals the packet's default `exists_largeHiggs` (`FinalH.lean` L106–118), up to
    the name.
  - It has exactly the packet's hypotheses, with no finite-norm premise. Every finite norm used
    inside the proof is proved there.
- **Mathematics.** Each step is genuine and kernel-checked:
  - The derivatives of `C` cancel, through the landed
    `deterministicHiggsOperator_sub_higgsCube_eq`.
  - `C` is bounded through its uniform zero trace, the fourth clause of
    `IsDeterministicSystemSol`.
  - The short-time solution is a weighted fixed point, from the landed contraction, and it has a
    genuine Lʳ trace.
  - A restart at `a = U/2 > 0` on a smooth closed slab gives a finite connection norm, which feeds
    the landed continuation.
  - Uniqueness in the strong Lʳ-trace class is proved by an energy argument.
  - The pieces glue into `IsLargeHiggs` on all of `(0, T]`.
- **Form.** The axioms are standard; they were printed in a clean verification checkout. The
  forbidden-construct lint and the module check pass, and the closure is clean.

## Notes

- **J79.** The self-map row and the contraction row of G7 are two separate unproved hypotheses.
  Both wait for the author's answer to AQ1.
- **J77.**
  - The file declares seven named private local instances, the same pattern as landed files.
  - The proof does not use the C and H equations; mathematically, h⁺ depends only on C and h₀.
  - The private uniqueness lemma could serve S2 if made public.
