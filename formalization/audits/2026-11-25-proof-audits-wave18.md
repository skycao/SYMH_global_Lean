# Proof audits: #105 AQ6 guards; the scalar coefficients

An independent Claude Opus 5.5 agent audited each worker job once, read-only. No auditor wrote
the job it audited.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J106 (#105, AQ6) | `localMapPairGuards`, `localMapGuards`, `localMap_guards_on_ball_blockwise`, `localMap_fixedPoints_tendsto_guarded_blockwise` | `LocalTheory/LocalMainGuards.lean` (1195 lines, sha256 `4fa763c1…2cc2`) | PASS WITH NOTES |
| J110 (#105) | three integrability lemmas | `LocalTheory/LocalMainScalars.lean` (59 lines, sha256 `be140e83…d28a`) | PASS WITH NOTES |

## J106

- **Completeness.** The auditor went through `localMap` independently and listed every place
  where an integral or sum could take a junk value:
  - the three X Duhamel integrals;
  - the seven Y block forcings;
  - the five pair sums;
  - the four resonant sums;
  - the reconstructions of `W` and `Wd`.

  Each one is covered, and the bindings in the predicate are textually the map's.
- **The guards are genuine.** Probes confirm three facts:
  - a finite `nlNorm` implies integrability at every admissible scale and every positive time;
  - a non-integrable forcing gives `⊤`;
  - the pair sums and block sums are genuine `HasSum`s.
- **Ball theorem.** Its hypotheses are genuine T6 data. Each guard comes from a landed P-lemma
  guard clause. G1 rests on continuity on the compact cylinder.
- **Strengthened T7.** A diff against the landed T7 shows only the new name and the added guard
  conjunct. It keeps the same `K`, and its horizon, a minimum, is chosen before the data.
  A probe recovers the landed T7.

## J110

The statements are the exact bodies of the frozen definitions: `sigmaSq` and `cRho` each equal
their integrals by `rfl` alongside the lemmas. The hypotheses are genuine: `ρ ∈ mollifierClass`
and `ε > 0`.

## Checks common to both

- Axioms: standard axioms only.
- Lint and module checks pass.
- No closure contains a `DRAFT_SORRY` anchor or provider.

## Notes

- **The scalar coefficients.** The guard predicate does not include `sigmaSq` and `cRho`; J110
  covers them separately.
- **Classical derivatives.** These come from ball membership rather than from the predicate, so
  the frozen statement should keep `u_m ∈ 𝔹`.
- **Combined options.** The guarded form is built on the witness form. Combining it with AQ1 (b)
  or AQ2 (b) needs a small reassembly.
