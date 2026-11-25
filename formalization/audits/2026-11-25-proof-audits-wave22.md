# Proof audit: #102, the curvature-free comparison for every orthogonal representation

An independent Claude Opus 5.5 agent audited the worker job below once, read-only. The auditor
did not write the code. The job implements the route found by the research probe J114, which
edited no files.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J115 (#102) | `YMHSetting.withRepresentation`, six coincidence lemmas, `eventually_exists_roughRepresentationSameGaugeComparison` | `YMFlow/RoughBackgroundRepresentationComparison.lean` (124 lines, sha256 `a6c88492…7574`) | PASS WITH NOTES |

## Findings

- **Constructor.** It copies the connection fields of `S`. The representation fields are an
  orthogonal representation with its derivative and the exponential identity, as at L1052. These
  are data, not proof steps.
- **Mass.** Setting `mass := 0` is harmless: no definition the theorem uses mentions `mass`.
- **Name.** The name is fresh. Placing an internal definition in the `YMHSetting` namespace has
  precedent.
- **Theorem.** It states the connection-side premises at `S` and the representation side at
  `S'`. `W` is fixed before the constants. The recovery probe at `W := V` gives the landed Higgs
  clause's exact type.
- **Coincidence lemmas.** All are `rfl` or `Iff.rfl`, with no hidden hypotheses.
- **Checks.** The axioms are standard, the lint and module checks pass, and no `DRAFT_SORRY`
  anchor or provider appears in the closure.

## Notes

- Only the curvature-free part of L6343–6365 is covered. The curved clause remains `Ad`-only.
- The restrictions of the landed Higgs clause carry over unchanged.
- The statement opens with `let S' := …`. A frozen version might write the setting inline.
- `V` appears only because `S` carries the connection data.
