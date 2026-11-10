# Seal audit: `gronwall_v1` → `YangMillsGlobal.gronwall` (2026-11-10)

Auditor: fresh independent Opus 5.5 subagent (wrote none of the anchor,
provider, or helpers; not a prior auditor or graph reviewer).

    DECLARATION_FIDELITY: PASS
    SEAL_INTEGRITY: PASS
    HYPOTHESIS_DISCHARGE: PASS
    AXIOM_CLOSURE: PASS
    PROOF_STATUS: PROVED   (auditor key; orchestrator key = full fresh kernel replay)

## Pinning

Source sha256 `ab21a814…96b7c` (L3551–3561); `FROZEN-ANCHOR GUARD OK`; ABI
`ad70d845…d65366` recomputed = manifest; prefix `28ece6ba…78cb`, suffix
`169ad007…b164` recomputed by the auditor; frozen file reduced to the A-001
candidate hashes to `8be2cfa5…a723` (only listed additions + body change);
compiled artifact newer than source; frozen source compiles directly.

## Binder table

SOURCE 7 (`hf_nonneg`, `ha_nonneg`, `hb_nonneg`, `ha`, `hf`, `hb`, `h`), STANDING 0,
TYPING 2 (`T`; `f a b`), RULED 0, EXCESS 0.

## Seal

Body: `by exact YangMillsGlobal.Proofs.gronwall T f a b hf_nonneg ha_nonneg hb_nonneg ha hf hb h`
(1 line, 92 bytes). Exact-type `example` (Mathlib + provider only) compiles;
`with_reducible rfl` anchor type = provider type; `pp.all` types byte-identical
(24898 chars each).

## Hypothesis discharge

Provider has exactly the anchor's binders. Every premise of
`le_mul_exp_lintegral_of_le_add_lintegral` supplied at the call site
(`ht.1`; `(hasm t _).enorm`; `hfin` from `ha.ne`; `hf.ne`;
`eLpNorm_top_restrict_Icc_mono`; main bound from anchor `h` + b-norm
monotonicity + L¹ bound via `ae_enorm_le_eLpNorm_top_restrict_Icc`). Inner
helpers' premises proved inside. Mathlib-only below.

## Axioms

`[propext, Classical.choice, Quot.sound]` for `YangMillsGlobal.gronwall`,
`YangMillsGlobal.Proofs.gronwall`, and all six helper theorems.

## Kernel / lint / quarantine

Per-module `leanchecker YangMillsGlobal.Frozen.Prelim.Gronwall`: exit 0.
`FORBIDDEN-LINT OK (7 files)`; manual grep found no `set_option`, `attribute`,
`instance`, attributes, metaprogramming, `sorry`, `axiom`, `opaque`, `unsafe`,
`private`. Provider imported only by the frozen anchor. Non-vacuity instance
(f = a = b = 0, T = 1) compiles.

## Non-blocking findings

1. Provider does not use `hf_nonneg`, `ha_nonneg`, `hb_nonneg`, `hb` (sound:
   norms use ‖·‖; b ∉ L^∞ ⇒ RHS = ∞). They are source premises, not excess.
2. Project-wide `maxSynthPendingDepth = 3` in lakefile (standard Mathlib setting).
3. Root `YangMillsGlobal.lean` does not import the sealed anchor yet.
4. Seal-rule patch (`by exact P x1 … xn`) reasonable; verified directly here.
