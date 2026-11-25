# Proof audits: §8.5 contraction rows, #103 S5

Each worker job below was audited once, read-only, by an independent Claude Opus 5.5 agent that
did not write it. None needed a proof fix after the statement corrections described below.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J73 (#105 J9a) | `localMap_xRows_contraction_le`, `localMap_pairRows_contraction_le` (G3–G6), `localMap_paraRows_contraction_le` (G2), `localMap_countertermRow_contraction_le` (G9) | `LocalTheory/LocalContractionLinear.lean` (1491 lines, sha256 `47d8600f…08df`) | PASS WITH NOTES |
| J76 (#105 J9b, G8) | `localMap_powerRow_contraction_le` | `LocalTheory/LocalContractionPower.lean` (588 lines, sha256 `11a44c77…e1ca0a4`) | PASS WITH NOTES |
| J74 (#103 S5) | `exists_deterministicHiggs_remainder_current_and_linear_bounds_internal` | `Deterministic/HiggsRemainderCurrentLinear.lean` (861 lines, sha256 `f7dd3d3c…c138`) | PASS WITH NOTES |

## Statement corrections during J73

The orchestrator corrected the brief twice, each time after a precise counterexample from the
worker. The counterexamples were not formalized; they were checked mathematically.

1. **Per-row factor.** A bound of each row by its own term (for example `b·ξ·r`) is false. A
   singular deterministic block `hd` makes the integrands non-integrable, and the junk Bochner value
   0 makes the row difference blow up. The row bound therefore uses the full `contractionFactor`,
   which is `⊤` exactly when `detBlockSize = ⊤`.
2. **Ball radius.** T4 is false at ball radius `R = ⊤`. Take two unknowns whose `xHiggs` and
   `yHiggs` components cancel in `localW` and carry a singular piece. Their distance and remainder
   norms stay finite, but G3, which sees the smooth components, jumps. The internal T4 gets the
   premise `R ≠ ⊤`. This is justified because the source's radius `T^{−1/γ₀−λ₂}` is finite and the
   planned T6 and T7 use only that radius.

The auditor checked that neither counterexample refutes the amended statements.

## Checks common to all three

- **Statements.**
  - For the contraction rows, the premises are T4's (scan S34-T `Reviewed.lean` L658–683) plus
    `R ≠ ⊤`, checked mechanically. The conclusions use the norms of `localUnknownsDist`. Defeq
    probes with negative controls identify the summands.
  - For J74, the statement equals the packet text (`FinalH.lean` L234–269) up to the name.
- **Axioms.** Only `propext`, `Classical.choice` and `Quot.sound`. The J74 axioms were printed in a
  clean verification checkout, because the worker checkout has a stale build of the §5 existence
  anchor.
- **Build and form.** The forbidden-construct lint and the module check pass. No file uses
  `set_option` or declares an instance.
- **Imports.** No import closure contains a `DRAFT_SORRY` anchor or provider.
- **HARD RULE 2.** Only the premises of the amended T4, or of the packet, appear.

## Per job

- **J73.**
  - The case split is honest: `dist = 0` gives `u = u'`, an infinite factor gives `⊤`, and
    otherwise all sizes are finite.
  - Integrability and summability of both original rows are established before subtracting.
  - Linearity in `W` is shown by exact identities. `covD` linearity comes from C¹ slices under
    finite norms.
- **J76.**
  - The multilinear expansion of `wick3_σ(x) − wick3_σ(x')` is derived from `wickCubic_expand`.
  - P7b and P7c are applied with genuine inputs, and the guards are established before
    subtracting.
  - The bound `a·r·z² ≤ 3·a·r·z² ≤ contractionFactor` holds.
- **J74.**
  - `R < ⊤` follows from smallness: `b = G·Q` with `G ≥ 1`.
  - The witnesses come from A-026 and landed lemmas.
  - L6822 is genuine: the PDE for `h − Lreg` is proved, Duhamel is applied on `[a, t]`, and the
    limit `a → 0⁺` goes through the L⁴ trace on the actual torus measure.

## Notes

- `LocalContractionLinear.lean` has 1491 lines; further additions need a new file.
- J74 has an in-proof `let : LocallyCompactSpace …`. It is term-level, not a file-level instance.
