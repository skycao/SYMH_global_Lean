# Proof audits: #102, first steps toward the curved clause for every representation

Each worker job below was audited once, read-only, by an independent Claude Opus 5.5 agent that
did not write it. The jobs are Jobs 1, 4 and 5 of the scoping plan J116, a research scan that
edited no files.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J117 (plan Job 1) | `componentSetting` and 12 lemmas | `YMFlow/RoughBackgroundComponentRepresentation.lean` (179 lines, sha256 `adfae174…8e3a`) | PASS WITH NOTES |
| J118 (plan Job 4) | three `…_of_act` terminal theorems | `YMFlow/RoughBackgroundCurvedTerminalLpGeneral.lean` (622 lines, `319e4282…f935`) | PASS WITH NOTES |
| J119 (plan Job 5) | four `…_of_act` source theorems | `YMFlow/RoughBackgroundCurvedSourceLpGeneral.lean` (708 lines, `cab7c0bc…b63f`) | PASS |

## J117

- **Construction.** `componentSetting` is built through `withRepresentation`. Its parts are:
  - the componentwise `piLpCongrRight`, a monoid homomorphism with honest `map_one` and `map_mul`
    proofs;
  - continuity on the finite-dimensional space;
  - the diagonal lift as a real algebra homomorphism;
  - `ρ_exp`, proved through `NormedSpace.map_exp`.
- **Identities.** All identities hold by `rfl`.
- **Instantiations.** The file instantiates the sealed `existsUnique_isGaugeActionHiggs` and the
  generic zero-trace theorem. Every hypothesis is genuine, and the witness form discharges the
  gauge hypotheses.

## J118 and J119

- **Statements.** Each statement is the landed `Ad` statement with only the action and the fiber
  changed, plus two hypotheses: the Lie identity `hLie` and the skewness `hSkew`. These are
  genuine properties of a representation derivative, discharged by `ρStar_act` and
  `inner_rhoStar_left`.
- **Specialisation.** Probes at `act := S.bracket` recover the landed `Ad` statements exactly.
- **Proofs.** The proofs are the landed ones, renamed. The generic Gaussians are used correctly:
  - J118 uses the internal twin of the sealed terminal anchor, and bounds its loss on `[s,t]` by
    `2·gronwallPertLoss(T,1)`;
  - J119 uses the generic source Gaussian, and its integration by parts holds for any skew action.
- **Junk values.** Row integrability is proved, not assumed. `M ≠ ⊤` is established before
  `toReal` is applied, and `p = ∞` is handled separately.

## Checks common to all three

All three use standard axioms only and pass the forbidden-construct lint and the module check.
None of their import closures contains a `DRAFT_SORRY` anchor or its provider.

## Notes

- **`componentSetting` has zero mass.** It must never be fed into a mass-dependent statement as
  if it were the source setting.
- **J118.** Its docstring still names the prefix `[0, t₀]`, but the generic proof uses `[s, t]`.
- **Duplicated helpers.** J118 and J119 duplicate the private helpers of the landed `Ad` file. The
  `Ad` theorems could later be re-derived from the generic versions.
