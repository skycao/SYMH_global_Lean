# Proof audit: #102, the orthogonal adjoint representation as data

An independent Claude Opus 5.5 agent audited the worker job once, read-only. The auditor did not
write the job.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J126 (#102) | `adjointRepresentation`, its continuity, `adjointRepresentationDeriv`, `adjointRepresentation_exp`, two corollaries | `YMFlow/RoughBackgroundAdjointRepresentation.lean` (188 lines, sha256 `976e8ec1…0970`) | PASS WITH NOTES |

## Findings

- **Representation.** It is genuinely `Ad`:
  - the conjugation formula holds;
  - the isometry is `norm_matrixAdjointOperator_apply`, which follows from `inner_Ad`;
  - the monoid laws are proved from the `Ad` composition lemmas;
  - continuity is proved honestly through the Lipschitz estimate;
  - the derivative is `S.bracket`, by `rfl`.
- **Exponential identity.** It has exactly the `hExp` shape and is accepted as `hExp` in both
  instance conventions. The proof shows that `exp(−sA) ι(exp(s·ad X) Y) exp(sA)` has derivative 0
  and is therefore constant.
- **Corollaries.** The adjoint curved clause has a type syntactically equal to the landed one. The
  gauge-action identification holds by `Iff.rfl`. No hypotheses were added.
- **Checks.** Only standard axioms are used. The lint and module checks pass. No `DRAFT_SORRY`
  anchor or provider is in the closure.

## Note

The statement of `adjointRepresentation_exp` elaborates under the file's named local
matrix-topology instance. That instance is definitionally equal to the default one, and the
statement was accepted in every context tested.
