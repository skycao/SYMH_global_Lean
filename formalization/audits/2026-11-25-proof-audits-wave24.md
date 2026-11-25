# Proof audits: #102, the general difference equation and restart

An independent Claude Opus 5.5 agent audited each worker job below once, read-only. The auditor
did not write the job it audited.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J120 (plan Job 2) | 3 definitions, 10 lemmas and theorems | `YMFlow/RoughBackgroundCurvedDifferenceGeneral.lean` (507 lines, sha256 `309b78dd…e85c`) | PASS WITH NOTES |
| J121 (plan Job 3) | three `…_of_act` results | `YMFlow/RoughBackgroundCurvedRestartGeneral.lean` (328 lines, `6ea49ec0…acaf7`) | PASS WITH NOTES |

## J120

- **Forcing.** The auditor derived the forcing by hand and it matches: signs, factors of 2, the
  bracket order, and the connection quantities at `S`.
- **Mutation tests.** Mutants changing the flux factor, the divergence sign, the bracket order,
  the `rotBlock` factor, the quadratic sign or the residual sign all fail to compile.
- **Placement.** The premises sit at `S`, at `S.withRepresentation` and at `componentSetting`, as
  the plan requires.
- **Hypotheses.** All hypotheses are genuine.
- **Classical equation.** It is the intended equation and is not vacuous.
- **Probe.** The auditor derived the landed `roughCurvedDifference_classical` from the general
  theorem at the `Ad` instance.

## J121

- **Statements.** Each statement is the landed one with the action and fiber changed:
  - the restart identity also needs skewness;
  - the gradient estimate also needs the Lie identity and skewness;
  - the midpoint bound needs neither, since it depends on the action only through its norm.
- **Probes.** The probes recover the landed statements.
- **Proof details.** Pointwise bounds are recovered from the essential supremum by continuity.
  Integrability is established before integrals are compared.

## Checks common to both

- Axioms: standard only.
- Lint and module checks pass.
- No closure contains a `DRAFT_SORRY` anchor or provider.

## Notes

- **J120, inherited horizon gap.** The difference with J91's horizon carries over: the
  propagations live on the witness horizon `T`, while the draft clause uses `t₀ ≤ T`.
- **J120, mass.** `mass := 0` is harmless here.
- **J121, `hκ`.** The midpoint lemma keeps `hκ`, which is probably unused.
- **J121, gradient constant.** It is uniform over actions.
