# Pre-approval audit: Phase 2 definitional layer 2 (drafts 1 and 2)

- Date: 2026-11-13. Auditor: independent subagent (Opus 5.5), not the author of the draft.
- Target: `formalization/candidates/Layer2.lean.txt` (git-ignored). Draft 1 sha256
  `56f0e700…3e3b`; draft 2 sha256 `b44b2b518539d19be2260d770b7881f05aefcc8b5f2028cf051f6cfaa66f58b6`.
- Source: `def:Holder-space` L3413–3415; Remark L1816–1818; ℐ_T L1649–1658; `main:def-invnorm`
  L1928–1933; `thm:global_soft` L1940–1954; `thm:global_hard` L2229–2249; L2598–2615.
  Rulings: R-010, R-013, R-014, R-015.

## Draft 1: HOLD

| Declaration | Verdict |
|---|---|
| `testFunctions`, `cNorm`, `IsDistribution`, `freqAngle`, `trigCos`, `trigSin`, `twoFormNorm` | PASS |
| `TestDual`, `IsRepresentedBy`, `heatFlow` | PASS-WITH-NOTES (junk off intended domain) |
| `holderNorm` | FAIL (junk 0 on non-distributions; correct only for α < 0) |
| `holderSpace` | PASS-WITH-NOTES (`IsDistribution` conjunct necessary and sufficient) |
| `IsContHolderOn` | PASS-WITH-NOTES |
| `IsRightLimitHolder`, `TendstoHolderUniformlyOn` | FAIL as consumable (finding 1) |
| L^∞_{t,loc} 𝒞^{−κ}_x | MISSING |

Findings: (1) HIGH — a Hamel-basis functional with u(cos_k) = e^{|k|³} has a non-summable heat
series, so `holderNorm = 0` (proved in Lean); the convergence/right-limit predicates then accept
non-distribution limits. Fix: guard the norm (∞ off distributions). (2) MEDIUM — correct only for
α < 0; rename / document. (3) MEDIUM — add an L^∞_loc predicate. (4) LOW — integrals/series need a
complete E (all consumers finite-dimensional). (5) LOW — document junk values. (6) NOTE — module
form at freeze.

Verified in Lean (draft 1): elaboration clean; standard axioms only; heat-flow normalization
(constant mode ↦ 1; mode k₀ ↦ e^{−t|k₀|²} cos(k₀·x)); `twoFormNorm² = ½ Σ ⟪Q_ij, Q_ij⟫` (L2606);
`freqAngle k (torusProj y) = ↑(k·y)`. Judgment: for α < 0 the heat-flow norm is equivalent to
B^α_{∞,∞} (Bahouri–Chemin–Danchin Thm 2.34; Triebel II §2.6.4; used by Chandra–Chevyrev–Hairer–Shen),
so `holderSpace α` is the source's 𝒞^α as a set.

## Draft 2: no blocking findings; ready for author approval

Changes: `negHolderNorm` = `if α < 0 ∧ IsDistribution u then sup else ⊤`; renames to
`negHolderSpace`, `IsContNegHolderOn`, `IsRightLimitNegHolder`, `TendstoNegHolderUniformlyOn`; new
`IsLocBddNegHolder`; junk values documented. Other declarations byte-identical to draft 1.

| Declaration | Verdict |
|---|---|
| unchanged declarations | PASS / PASS-WITH-NOTES as above |
| `negHolderNorm`, `IsRightLimitNegHolder` | PASS |
| `negHolderSpace` | PASS-WITH-NOTES (empty for α ≥ 0) |
| `IsContNegHolderOn`, `TendstoNegHolderUniformlyOn` | PASS-WITH-NOTES (I an interval; trivial on I = ∅) |
| `IsLocBddNegHolder` | PASS-WITH-NOTES (pointwise bound, no time measurability; documented) |

Proved in Lean (draft 2): `negHolderNorm α u < ⊤ → α < 0 ∧ IsDistribution u`; the old
counterexample gives ⊤; distributions closed under + and −; right limits force u(s) eventually a
distribution; uniform limits of distributions are distributions (`l.NeBot`); `negHolderSpace α = ∅`
for α ≥ 0; for α < 0 on distributions the norm equals the draft-1 supremum. Argued (proof phase):
triangle inequality and definiteness on distributions, hence uniqueness of right limits (needs a
polynomial bound on `cNorm k (trigCos k')`).

Residual notes: every statement must keep `0 < κ` (for α ≥ 0 the predicates are degenerate);
consumers should unfold `negHolderNorm` through lemmas; 𝒢_{1−κ} needs its own positive-regularity
Hölder definition in a later layer; module form at freeze.
