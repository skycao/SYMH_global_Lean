# Proof audits, wave 60: #100 C7 rough-jump input and forecast rows

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited.

## J225 — C7 rough-jump forecast square

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- Files: `Global/OrdinaryRoughJump{,Two,Three,Four,Five,Six,Seven}.lean` (934, 576, 1406, 912, 1475, 600 and 855 lines).
- Statements: `roughJumpForecastSquare_internal` and `ordinaryForecastDeterministicBounds_internal` equal the J221 scoping texts token for token.
  - The premises are genuine parameter ranges (`0<ϰ`, `κ<1/8`, `0<a`, `4a+α/4<(1−κ)/2`, `0<Krough`) plus structural data.
  - The final theorems take no further hypotheses.
  - No small-parameter hierarchy is needed beyond these ranges; the deterministic bounds keep it as filters.
- Source fidelity: the five-term bound matches TeX L13989–13993 and the budgets L13997–13999. The lag power is the C7 power −3/8−2κ throughout.
- Proof integrity:
  - the reduction chain is fully discharged;
  - integrability and the moment identity come from a genuine Itô-isometry argument;
  - right-hand-side junk values only strengthen the bound;
  - no ⊤ shortcuts.
- Forbidden constructs: none. Module form OK. `@[expose]` OK. The import closure (872 modules) avoids the DRAFT_SORRY anchors. HARD RULE 2 OK. Naming OK.
- Notes:
  - a standard local instance on `Conn →L[ℝ] Conn` (no leak);
  - harmless generalisations: noise window start `s ∈ [0,T/2]`, arbitrary `Lnext`;
  - §10's L12590 prints −3/8−κ, while C7 uses the weaker −3/8−2κ, which is consistent (since t < 1). Recorded in FINDINGS.

## J227 — C7 forecast window rows

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- File: `Global/OrdinaryForecastRows.lean` (886 lines).
- Statement: the research contract plus the lead-approved smoothness conjunct for the forecast Higgs field `H`. The repair followed a Lean-verified counterexample with a non-integrable `H`.
  - `WienerFull` is a genuine full-measure property for every cylindrical Wiener process.
  - The identification with `IsTransfer` holds for every pair of linear limits on `E`, and `E` is proved full from both H5 events.
- Proof route:
  - H5 is applied to both windows, with the terminal time included.
  - Every helper is private.
  - There is no "0 off E" shortcut: the rows satisfy `IsTransfer` everywhere, and their measurability is honest.
- Forbidden constructs: none. Module form OK. The import closure (983 modules; every frozen module in it SEALED) avoids the DRAFT_SORRY anchors. HARD RULE 2 OK. Naming OK.
- Notes:
  - It must land together with `OrdinaryCertificateMeasurability` (landing in wave 57) and `OrdinaryRoughJump` (J225, in progress).
  - The measurability hypothesis on `A` is unused.
  - The row identification mixes the two windows as the contract specifies. Check it against TeX at freeze time.
