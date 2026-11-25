# Proof audits: §8.4 projected estimates and propagation linearity (#105)

Two worker jobs were audited, each once and read-only, by an independent Claude Opus 5.5 agent that
had not written the code. Both verdicts are PASS WITH NOTES, and neither audit needed a proof fix.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J31 | `paracontrolled_specific_one`, `_two`, `_three`, `_four` (B1–B4, scan S31-L) | `LocalTheory/ParacontrolledSpecific.lean` (1084 lines, sha256 `183fc0ab…f8f4`) | PASS WITH NOTES |
| J28 | `isCovHeatPropagation_zero`, `IsCovHeatPropagation.add`, `.smul`, `.sub` | `Heat/CovHeatPropagationLinear.lean` (211 lines, sha256 `77ba2f7d…274c`) | PASS WITH NOTES |

## J31: `ParacontrolledSpecific.lean`

- **Statements.** B1–B4 are verbatim the reviewed text, apart from the `Internal` prefix. The
  auditor generated the exact-type `example`s mechanically. They elaborate both in the file and
  from a separate importing module. A mutation control is rejected. Only the standard axioms
  appear.
- **Form.** The lint and the module check pass. The file declares no instances, and its
  357-module import closure contains no draft anchor and no provider. `ParacontrolledMap.lean` is
  unchanged.
- **Meaning.** The four terms match L10487–10500. B1 was spot-checked end to end:
  - The private operators `specificWhite`, `specificBlack` and `specificOutputOne` are the
    source's Q^w, Q^b and 𝐋_l.
  - The counterterm sign +cst·Cov follows from Bk1 and Bz1, as at L10531–10536.
- **Junk values.**
  - Duhamel sums are split only under row and input integrability.
  - The case of zero data with an infinite solution norm goes through the pointwise identity and
    the sealed B0′.
  - Every resonant `tsum` is made finite before projecting.
- **Notes.**
  - Its private slot maps duplicate J29's private helpers.
  - The file declares an unused local notation.

## J28: `CovHeatPropagationLinear.lean`

The first brief's statements were false. The worker stopped and gave two counterexamples:
- for `κ = 0`, the zero datum does not propagate, because `negHolderNorm 0 = ⊤`;
- additivity fails on a background whose slices are not differentiable.

The corrected statements add `0 < κ` and, for `add` and `sub`, smooth positive-time slices of the
background. L6230 itself requires a smooth background.

- **Statements.** All four theorems match the corrected texts, with the permitted changes:
  - the unused `FiniteDimensional 𝔤` instance is dropped from `zero` and `smul`;
  - smoothness is written `ContDiff ℝ (⊤ : ℕ∞)`.

  Only the standard axioms appear.
- **Meaning.**
  - `smul` holds for arbitrary backgrounds, because `deriv_fun_const_smul_field` needs no
    differentiability.
  - The auditor re-proved the κ = 0 counterexample in Lean and checked the additivity
    counterexample by hand.
  - The trace bounds are genuine.
- **Notes.**
  - Dot notation does not resolve, because the theorems live in `Proofs`; callers use the full
    names.
  - `hκ` may be unnecessary in `smul`, `add` and `sub`.
