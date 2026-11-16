# Independent pre-approval audit: layer 4b (the gauge action)

Date: 2026-11-14. Auditor: independent Claude Opus 5.5 sub-agent, not the candidate author.
Report recorded by the orchestrator (Claude, session 6). The auditor edited nothing in the
repository; its scratch directory was deleted.

Candidate: `formalization/candidates/Layer4b.lean.txt` (git-ignored).
Draft 1 SHA256: `605d4ea272dd07d76d1e5ba7e96447f87e9a839e4f0c7253e921adf70ae52cac`.

**Verdict (draft 1): no BLOCKING and no FIX REQUIRED findings.** This is a pre-approval
audit, not human approval or a proof-status seal.

| Declaration | Verdict |
|---|---|
| `IsSmoothGaugeActionConn` | PASS WITH NOTES (findings 1, 2) |
| `IsGaugeActionConn` | PASS WITH NOTES (finding 5) |
| `IsGaugeActionHiggs` | PASS WITH NOTES (findings 1, 5) |
| `existsUnique_isGaugeActionConn` | PASS |
| `existsUnique_isGaugeActionHiggs` | PASS WITH NOTES (finding 3: proof cost) |

## Answers to the brief

- **Faithfulness.** ι(B_j) = g ι(A_j) g⁻¹ − (∂_j g) g⁻¹ is Ad_g A − dg g⁻¹ (L1070), with the
  sign convention of the frozen `covD`: in the matrix picture ∇_{g•A}(g w) = g ∇_A w (L1092).
  `gaugeMatrix S g⁻¹ x` is the pointwise inverse; probe P1 shows it is the two-sided matrix
  inverse of `gaugeMatrix S g x`. `S.ρ (gseq k x) (Φseq k x)` is ρ(g)Φ (L1071).
- **∀ versus ∃ over approximating sequences.** The ∀-form is correct, and both ∃! statements
  are true for 0 < κ < 1/2. For smooth g, (∂_j g) g⁻¹ ∈ range ι follows from `mem_range_ι`
  and `isClosed_G` (γ(s/m)^m → exp(sX) with γ(t) = g(x+te_j)g(x)⁻¹), so the smooth image
  exists and is unique (ι injective). Joint continuity: multiplication
  𝒞^{1−κ} × 𝒞^{−κ} → 𝒞^{−κ} is bounded since (1−κ) + (−κ) > 0; ∂_j: 𝒞^{1−κ} → 𝒞^{−κ} is
  bounded; g⁻¹ = gᵀ. Smooth actions along approximating sequences are Cauchy, interleaving
  shows the limit does not depend on the sequence, and 𝒞^{−κ} ⊂ `TestDual` is complete.
  For the Higgs field, ρ∘g_k → ρ∘g in 𝒞^β for some β > κ is needed (finding 3).
  No hypothesis is missing.
- **Non-vacuity and junk values.** `IsHolderGauge` and `negHolderSpace` supply approximating
  sequences (probe P2: the `IsHolderGauge` witness feeds the ∀ hypothesis verbatim), so the
  ∀ is never vacuous for admissible data. `torusPartial` is only applied to smooth g_k; all
  represented functions are continuous. The ∞-guard of `negHolderNorm` forces the image to
  be a distribution in 𝒞^{−κ}_x (probe P5). Uniqueness holds over all of `TestDual`: a
  distribution with zero heat-flow norm has zero Fourier coefficients, hence is 0.
- **Hypotheses (HARD RULE 2).** `IsHolderGauge S (1 − κ) g` and membership in
  `negHolderSpace (−κ)` are domain hypotheses; they force 0 < κ < 1/2 (probe P4).
- **Use in the theorem layer.** `∃ g, IsGaugeActionConn S κ g A B ∧ IsGaugeActionHiggs S κ g Φ Ψ`
  expresses item (ii) of both global theorems and `main:def-invnorm` with one common g
  (L1076–1078, L15682). Since the theorems conclude this relation, the ∀-form is the
  demanding (safe) direction; proving item (ii) will need the ∃! theorems first.
- **Conventions.** Module header, four `public import`s (all needed), `@[expose] public
  section`, naming: fine. `open scoped ENNReal` unused but harmless.

## Findings (none blocking)

1. Docstring line numbers: the formula is at L1070 (cited L1072); Higgs at L1071; the
   well-definedness remark at L1073–1075 (cited L1072–1075).
2. `IsSmoothGaugeActionConn` did not require g smooth; for non-smooth g it silently means
   B = Ad_g A (`torusPartial` junk 0). Recommended: add an `IsSmoothGauge S g` conjunct.
3. Proof cost: `existsUnique_isGaugeActionHiggs` needs ρ Lipschitz on G for the matrix
   metric, which from the frozen `YMHSetting` requires that exp of a small ball of 𝔤 covers a
   neighbourhood of 1 in G (the core of Cartan's closed-subgroup theorem, absent from
   Mathlib). The statement is true. The one-form ∃! does not need this.
4. Optional: a pair definition `IsGaugeAction S κ g (A, Φ) (B, Ψ)`. Ad as a map can stay
   deferred for these statements, but `main:thm-covariant-local` (L1644) and L2059 will need
   an Ad relation or map in a later layer.
5. Optional: say in the docstrings that the image lies in 𝒞^{−κ}_x and that independence of
   the approximating sequence is carried by the ∃! theorem.

Probes (all elaborated): P1 inverse; P2 witness compatibility; P3 identity gauge acts
trivially in the smooth relation; P4 0 < κ < 1/2; P5 finite `negHolderNorm` implies
`IsDistribution`. Axioms of `IsGaugeActionConn`: `propext`, `Classical.choice`, `Quot.sound`.

## Orchestrator response (draft 2)

Applied findings 1, 2 and 5; finding 4 not adopted (the inline conjunction with one common g
reads literally); finding 3 recorded as a proof dependency for the Higgs ∃!. Draft 2 SHA256:
`3e2c2b7fc0cef7a81297df3b4c352252f2995305a85b6edf280dfae187fc5a43`; elaborates with only the
two intended `sorry` warnings.

## Re-audit of draft 2 (same auditor)

Hash verified. The auditor reconstructed draft 1 exactly (hash `605d4ea2…2cac`) and diffed it
against draft 2. The only changes are the announced ones: the `IsSmoothGauge S g ∧` conjunct
(the only body change) and the docstring edits; header, imports, other bodies and both
theorem statements are byte-identical. Elaborates with only the two `sorry` warnings.
Probe P6: the per-k approximating tuples admitted by `IsGaugeActionConn` are exactly those of
draft 1 (the new conjunct is redundant there), so non-vacuity is unchanged. P1–P5 rerun and
pass; P3′: `IsSmoothGaugeActionConn S 1 A A` (smoothness by `contDiff_const`).

| Declaration | Verdict (draft 2) |
|---|---|
| `IsSmoothGaugeActionConn` | PASS |
| `IsGaugeActionConn` | PASS |
| `IsGaugeActionHiggs` | PASS |
| `existsUnique_isGaugeActionConn` | PASS |
| `existsUnique_isGaugeActionHiggs` | PASS WITH NOTES (finding 3, proof cost) |

New cosmetic note: once each declaration has its own frozen module, the backticked theorem
names in the definition docstrings do not resolve to imports (harmless; doc-gen may not link).
