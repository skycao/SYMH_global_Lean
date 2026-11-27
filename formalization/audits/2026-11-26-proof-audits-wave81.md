# Proof audits, wave 81: #95 first wave and the #98 interior lemma

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited. The #95 plans (two research scans) were checked by an independent review first
(READY WITH FIXES; its fixes were applied in the briefs).

| Job | File | Verdict | Main points |
| --- | --- | --- | --- |
| J294 | `Global/ModifiedRestart.lean` | PASS WITH NOTES | Seven internal declarations over the frozen vocabulary; no #98 name or module in the import closure. M1 matches L15353–15357: the energy term is the literal `10^(1/10)` and `covEnergy … 0 0 = 10`, and the norms are shown finite before `.toReal`. R-058: the frozen `IsLAdmissible … ⌈L₀⌉₊` gives a frozen `RestartState`. Slab adaptedness has explicit σ-algebras, holds for every ω in the slab, and has the shape of #407's `hadA`/`hadΦ`. The closed traces match L13510–13512. The endpoint identity is correct; it needs integrability of the original representative. |
| J295 | `Global/StoppedRepresentative.lean` | PASS WITH NOTES | It gives the `AEMeasurable` clauses of `global_hard` (L78–83), clause 2 of `IsSmoothRoughSplit` exactly, and the `fA`/`fΦ` representation. The null-set completeness transfer is sound and uses completeness only at time 0. Every σ-algebra is named explicitly. Theorem 3 is conditional on an a.s. endpoint identity; the assembly supplies it. |
| J296 | `Global/HardMoments.lean` | PASS WITH NOTES | M3 is unconditional and proved against the frozen `covHolderNormOf` and `globalCovHolderNorm(Curv)`: monotone weights, YM-flow and propagation uniqueness, the sum of the two propagations as witness. The unconditioning helpers have the form of `global_hard`'s moment clauses; `lintegral_condLExp` and `limsup_lintegral_le` are used correctly. Three helpers are conditional by design (internal only). |
| J297 | `Global/ModifiedInteriorRemainder.lean` | PASS WITH NOTES | Only `private` was removed and a docstring added; statement and proof are unchanged. The docstring is accurate: the constants `e` and `Crem` come before the mollifier and the slab data. Data hypotheses only. |

Carry-over notes for #95's later waves:
- the 2^{4p} loss from ⌈L̃₀⌉ ≤ 2L̃₀;
- the restart datum at time 0 is distinct from the previous state;
- the energy envelope must also cover m = 0;
- `τ ≤ ε₀` comes from `cap ≤ ε₀`;
- the endpoint identity is specialized to `modifiedSplitAt` after #98's seal.

## Lead's checks

The full gate on the combined state (`main` `8b48fdb` + this wave; `scripts/check_all.sh`): CHECK-ALL OK.
This line was added after the gate (documentation only).
