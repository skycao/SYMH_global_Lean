# Proof audits: §5 large-Higgs existence (#103)

There were three worker jobs: J20, its continuation J20b, and J20c. The two delivered files were
audited by two independent Claude Opus 5.5 agents, neither of which wrote them; both worked
read-only. Both verdicts are PASS WITH NOTES, and neither audit needed a proof fix.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J20, J20b | Five internal lemmas: `exists_largeHiggs_shortTime`, `exists_largeHiggs_finiteJet_prefix`, `exists_largeHiggs_shortTime_finite`, `largeHiggs_eqOn_of_eq_left`, `exists_largeHiggs_awayZero_value_bound` | `Deterministic/LargeHiggsExistence.lean` (1268 lines, sha256 `1a7b65ba…51cd3`) | PASS WITH NOTES |
| J20c | `exists_largeHiggs_of_finite_connectionContinuityNorm` (L6748–6749; reviewed in scan S25-E) | `Deterministic/LargeHiggsContinuation.lean` (757 lines, sha256 `38b586d5…7374e5c`) | PASS WITH NOTES |

## J20/J20b: `LargeHiggsExistence.lean`

- **Build and axioms.** A copy elaborates with plain `lake env lean`, with no errors, warnings or
  `sorry`. All five public theorems use only `propext`, `Classical.choice` and `Quot.sound`.
  Four of them were restated as `example`s outside the file's sections and checked against the
  delivered constants.
- **Form.** The forbidden-construct lint and the module check pass. The file has 1268 lines, and no
  line exceeds 100 code points. All seven local instances are named. The 409-module import closure
  contains no draft anchor and no provider.
- **Internal status.** All five public docstrings say "Internal", and the 34 other declarations are
  `private`. `exists_largeHiggs_finiteJet_prefix` assumes a weighted first-jet bound, which makes it
  a distinctly named conditional helper. `exists_largeHiggs_shortTime_finite` then discharges that
  bound.
- **Meaning.**
  - The hypotheses are jointly satisfiable: B = C = 0 with constant data gives the ODE h′ = −|h|²h.
  - The finiteness conclusions bound genuine ENNReal essential suprema.
  - `largeHiggs_eqOn_of_eq_left` assumes continuity of the difference on the closed slab, which
    fits positive restart overlaps.
  - The value bound `exists_largeHiggs_awayZero_value_bound` picks its constant M before U and u.
    So it is uniform in the horizon and the solution, which matches L7033–7035.
- **Notes.** `exists_largeHiggs_finiteJet_prefix` uses only the classical part of its `IsLargeHiggs`
  hypothesis. Its docstring line references are approximate.

## J20c: `LargeHiggsContinuation.lean`

- **Statement.** The text diff against `DraftE.lean` L149–163 shows a verbatim match. An `example`
  restates the draft in a fresh namespace and elaborates against the theorem. The axioms are the
  three standard ones.
- **Form.** The lint and module check pass. The file has 757 lines, with a longest line of 100 code
  points. Its one local instance is private and named. The 412-module import closure contains no
  draft anchor and no provider. The fixed theorem is the only public declaration, and the other 22
  are `private`.
- **Meaning.**
  - The witness lives on the full horizon, satisfies `h 0 = h₀`, and has the strong Lʳ trace.
  - The finiteness of the weighted norm is genuine. It holds on the prefix, by the startup lemma,
    and on `[U, T]`, by compactness with `U > 0`.
  - The value bound, the first-jet bound and the restart window are chosen before the
    continuation, so they are uniform. The gluing is consistent by overlap uniqueness.
- **Note.** The hypotheses `hL` and `hκr` are redundant on this route. They belong to the approved
  statement and the source setting, so this is not a fidelity concern.
- **Landing.** Both modules land together, with root imports. The proof reproves private helpers
  of `SystemPositiveSlab.lean` and `SystemExistence.lean`, which are candidates for a later shared
  public helper.
