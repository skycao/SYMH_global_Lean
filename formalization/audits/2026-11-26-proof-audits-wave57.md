# Proof audits, wave 57: #100 H13 concrete

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited.

## J217 — H13 concrete: measurable causal certificate

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- Files (lines):
  - `Global/OrdinaryCertificateMeasurability.lean` (474);
  - `Global/OrdinaryCertificateMeasurabilityTwo.lean` (1418);
  - `Global/OrdinaryCertificateSize.lean` (1138);
  - `Global/OrdinaryCertificateSizeTwo.lean` (926).
- Statements:
  - `exists_measurable_causal_ordinaryCertificate_internal` takes data and standard preparation premises only. It gives measurable causal sections `G q`, a measurable causal lifetime `D` with `D =ᵐ ordinaryLifetime`, and adapted events and a stopping time for a right-continuous filtration; with the null-set convention (a data assumption), `certifiedAt` is exactly adapted and `ordinaryLifetime` is a stopping time.
  - `exists_measurable_causal_ordinarySize_internal` has the correct binder order. Its finiteness guard is non-vacuous and is discharged a.s. in the certificate theorem.
- Faithfulness: every reconstructed field (bands, quadratic Duhamel blocks, derivative rows, paracontrolled fields, Wick powers) is matched to the frozen field by a proved equality, and the final step closes against the frozen `sizeAt`/`enhancedDataSize`. All public conditional helpers are discharged.
- Causality is a proved field of every construction (prefix dependence, lag support).
- H4's `hadapted` is discharged (F-§11-stop).
- Forbidden constructs: none. Module form OK. The import closure (889 modules; every reached anchor SEALED) avoids the DRAFT_SORRY anchors. HARD RULE 2 OK. Naming OK.
- Notes:
  - one unused public lemma (`measurable_certificateNegHolderNorm_internal`), kept as reusable;
  - uneven `@[expose]` on helper defs, none of which appears in a statement;
  - the universe of Ω is fixed, which is acceptable.
