# Proof audits: wave 29, the §5 uniqueness provider (#103)

One worker job, audited once by an independent Claude Opus 5.5 agent that did not write it
(read-only).

| Job | Declarations | Files | Verdict |
|---|---|---|---|
| W29-J10 | `Proofs.exists_deterministicSystem_eqOn_short_prefix`; the provider `Proofs.Section5.deterministicSystemSol_eqOn_of_continuityNorm_lt_top` | `Deterministic/SystemUniqueness.lean` (appended, one proof-only import), `Proofs/Section5/DeterministicSystemUniqueness.lean` | PASS WITH NOTES |

## W29-J10: uniqueness in the finite continuity-norm class (R-041 (a))

**Statement.** The provider's statement is byte-identical to the frozen anchor from `theorem` to
`:=`, up to whitespace, under the same `open` lines and `variable` block. In a scratch file,
`type_of% @frozen = type_of% @provider` closes by `with_reducible rfl`, and an `example` restating
the frozen text, closed by the provider, elaborates.

**Quarantine.**
- The provider imports nothing from the anchor module, and only the anchor imports the provider.
- Its import closure (393 modules) contains none of the 14 `DRAFT_SORRY` anchors or providers.
- Guard, forbidden-construct lint and module check pass.
- Axioms are `propext`, `Classical.choice`, `Quot.sound` for the provider and the three helpers
  it uses.

**Soundness.**
- `D t^{1/2−κ} → 0` gives `t₀ = min T ε / 2 ∈ (0, T)` with `D t₀^{1/2−κ} < 1`.
- The difference norm is shown finite before any `toReal`, and the contradiction uses
  `ENNReal.mul_lt_mul_left` with both `≠ 0` and `≠ ⊤`, so there is no `⊤` loophole.
- A zero norm gives pointwise equality, via the true supremum of continuous fields on positive
  slabs.
- On `[t₀, T]`:
  - B is smooth on the closed slab, from `IsYMFlowOn (Ioc 0 T)` and `t₀ > 0`;
  - the classical solutions restrict to the slab, and the C¹ paths come from that smoothness;
  - the equality at `t₀` comes from the prefix.
- `kappaOf ϰ = ϰ^64 ∈ (0, 1/2)` for small ϰ.
- Every frozen hypothesis is used.

**Fit.** This is the R-041 option (a) companion. The consumers at L6706, L7210, L7324 and L7415
apply it on `[0, t]` through the `*_mono_horizon` restriction lemmas.

**Notes (non-blocking).**
- Besides the appended theorem, `SystemUniqueness.lean` gains one plain import of
  `Deterministic.SystemRestriction`. It is not circular and brings in no draft module.
- The seal had to land with or after the W28 files, which landed in #531.
