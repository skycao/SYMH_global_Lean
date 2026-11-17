# Delta re-audit: GaugeInvNorm candidate, draft 2

Date: 2026-11-17. Auditor: the same independent Claude Opus 5.5 sub-agent that wrote
`audits/2026-11-17-preapproval-gauge-inv-norm.md` (not the candidate author). Read-only; scratch
`mktemp -d`, Lean files deleted after use.

**Verdict: PASS.** Draft 2 resolves F1 (BLOCKING) and F2; all other conclusions of the draft 1
audit stand unchanged.

```text
DECLARATION_FIDELITY: PASS (all five declarations)
DRAFT_ALLOWLIST: PASS (only the theorem body is `sorry`)
PROOF_STATUS: FROZEN_UNPROVED (once frozen as DRAFT_SORRY)
gaugeInvNormOf: BODY_MATCH OK, PUBLIC_CARRIER OK, DEFINITION_VERDICT PASS
```

## (a) Byte diff draft 1 → draft 2

- Draft 2 `formalization/candidates/GaugeInvNorm.lean.txt`: sha256
  `1679d0222f47dc4dcc7eef1d3f04f54893d230f7e25556fe944c0539136e5dc7`, recomputed, matches.
- Draft 1 reconstructed in scratch by reverting exactly the stated edits on a copy of draft 2
  (body: drop the two added parenthesis pairs; L1928–1933 → L1927–1933 everywhere;
  L6622–6624 → L6622–6625 everywhere). The reconstruction hashes to
  `a97937c1dfb9e173c29813df6f4a54dd14cb4ae3e763e9c6fe0a59b61c406b0d`, the audited draft 1. So the
  stated edits are the *entire* difference.
- `diff draft1 draft2`: 5 hunks, exactly
  - L12 (header): `L1927–1933` → `L1928–1933` and `L6622–6625` → `L6622–6624`;
  - L40 (`IsGaugeInvNormWitness` docstring): `L1927–1933` → `L1928–1933`;
  - L59–61 (`gaugeInvNormOf` body): `(⨆ x, … curvature …)` and `(⨆ x, … covDTwoForm …)` parenthesized,
    verbatim the F1 fix;
  - L64 (`gaugeInvNorm` docstring): `L1927–1933` → `L1928–1933`;
  - L73 (theorem docstring): `L6622–6625` → `L6622–6624`.
  No other byte changed (theorem statement, witness predicate, `covDTwoForm`, `gaugeInvNorm`,
  imports identical).

## (b) Elaboration

`nice -n 5 lake env lean <scratch>/draft2.lean` from `mathlib_project/`: exactly one diagnostic,
`77:8: warning: declaration uses 'sorry'` (the theorem).

## (c) Probes on draft 2 (candidate verbatim + probes; real proofs)

- **P1** fully bracketed source formula
  `⨆ s ∈ Ioc 0 1, ofReal (s^(κ/2)) * (((ofReal (s^((1:ℝ)/2)) * (⨆ x, ofReal |F(x)|)) +
  (ofReal s * (∑ i, ⨆ x, ofReal |∇_iF(x)|))) + (⨆ x, ‖Ψ s x‖ₑ))` `= gaugeInvNormOf S κ B Ψ` by
  `rfl`: **succeeds** (failed on draft 1).
- **P2** (negative control) the greedy reading by `rfl`: **fails**, as it must.
- **P4** B ≡ 0, Ψ ≡ c, 0 ≤ κ: `gaugeInvNormOf S κ (fun _ _ => 0) (fun _ _ => c) = ‖c‖ₑ`:
  **proved** (directly on draft 2's `gaugeInvNormOf`).

## (d) Other conclusions

Unchanged: five-bin table (SOURCE 2, STANDING 1, TYPING 12, RULED 2, EXCESS 0); theorem judged
TRUE; witness design per R-024 (F3 harmless); notes F4 (⊤ outside κ ∈ (0, 1/2)), F5 (consumption
proof obligations), F6 (freeze split, R-024 GitHub trace still pending per R-017) remain as notes.
The new citations are correct against the pinned source (L1928 `\begin{definition}`, L1933
`\end{definition}`, L6622 `\begin{lemma}`, L6624 `\end{lemma}`).
