# Proof audits: #102 restart identification; #103 S6 long-horizon extension; T6/T7 refactor

Each worker job below was audited once, read-only, by an independent Claude Opus 5.5 agent that
did not write it.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J92 (#102 Job 7) | 12 public lemmas | `YMFlow/RoughBackgroundRestartIdentification.lean` (708 lines, sha256 `1f14fd17…9d06`) | PASS WITH NOTES |
| J93 (#103 S6, long-horizon part) | 2 public theorems | `Deterministic/RestartHorizonExtension.lean` (716 lines, sha256 `69543633…0a96`) | PASS WITH NOTES |
| J95 (#105, refactor) | T6 and T7 unchanged; 8 lemmas made public | `LocalTheory/LocalFixedPoint.lean` (885 lines, `1f7cd8e4…`), `LocalMainProposition.lean` (353 lines, `a9a33c20…`) | PASS WITH NOTES |

## J92

- **Statements.** All are genuine data.
  - Two premises are conclusions of other results: the identification relation `hAB` in the
    intertwining and norm lemmas, and the construction's output bundle `RoughAdmissibleWitness`
    in the identification theorem. Both are allowed because these are internal helpers with
    distinct names.
  - No premise trivialises a conclusion.
- **Conventions.** `B = g·A`, `w₀ = Ad(g)u₀` and `w₀ = ρ(g)u₀`. The jets use the operators of
  the norm definitions.
- **Membership premise.** `w₀ ∈ 𝒞^{−κ}` can be supplied by the existence lemmas for both
  actions.
- **Probes.**
  - P1: the identification theorem instantiated in S6's shape compiles, with `Bs := B(t+·)`
    and `⇑c = C t`.
  - P2–P4: the `⊤` split for `NF`, `N` and `NV` at prefix horizons compiles.
- **Junk values.**
  - The step from the essential supremum to a pointwise bound uses closedness and full support,
    and is applied only to continuous fields.
  - The membership-from-finite-norm lemmas are not true for junk reasons: at `T = 0` the trace
    still forces membership.

## J93

- **Constant order.** `K` is chosen after `C₀` and `ϰ` only, before the horizons, the flow and
  the data.
- **Grönwall hypothesis.** It is S6's, verbatim.
- **Arithmetic.** The stronger exponent needs `δ ≤ κ/2`, which is proved: `δ = κ⁴`.
- **Infimum.** The infimum argument is sound: trace, then membership, then existence on `T'`,
  then restriction, then uniqueness on `T`. The `⊤` branch is handled with a weight `≥ 1`.
- **Consumer probe.** A probe derives S6's long clause from the theorem and a hypothetical short
  clause, with `K'' = K·K'`. It compiles.

## J95

- **Main statements unchanged.** Both statements and their docstrings match main up to
  whitespace. Exact-type examples with main's source signatures elaborate. The `pp.all` types are
  byte-identical against main's oleans and against the new ones.
- **The eight newly public lemmas.** Their statements are unchanged from the private versions.
  `localFixedPoint_quadratic_le` is T7's old private lemma, moved to T6. They carry genuine
  hypotheses only, with `Internal` docstrings and fresh names.
- **Nothing weakened.** The only change in T7's proof replaces an inline argument by the same
  bound from T6.
- **Downstream.** No other module uses a removed name. The root imports T6 directly.

## Checks common to all three

- **Axioms.** Standard axioms only.
- **Lint and module check.** The forbidden-construct lint and the module check pass.
- **Imports.** No closure contains a `DRAFT_SORRY` anchor or provider.

## Notes

- **Docstring.** The docstring of `eventually_restartHorizon_covHolderNorms_le` calls its factor
  "the S6 factor". That is right only for the same-flow estimate. The S6 assembly must compose
  `…_without_additional_loss` with the short clause.
- **S6 assembly inputs.**
  - The restart datum is `c = A 0 − B t`.
  - The #102 comparison must use the same action predicates and the witness gauge `g₀ = g 0`.
    Otherwise it needs J88's uniqueness as a bridge.
