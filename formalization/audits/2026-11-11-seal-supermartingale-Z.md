# Seal audit: `supermartingale_Z_bound_v1` → `YangMillsGlobal.supermartingale_Z_bound` (2026-11-11)

Auditor: fresh independent Opus 5.5 subagent (wrote none of the anchor, provider,
helpers; not a prior auditor or graph reviewer).

    DECLARATION_FIDELITY: PASS
    SEAL_INTEGRITY: PASS
    HYPOTHESIS_DISCHARGE: PASS
    AXIOM_CLOSURE: PASS
    PROOF_STATUS: PROVED   (auditor key; orchestrator key = full fresh kernel replay OK)

## Pinning
FROZEN-ANCHOR GUARD OK; ABI `8ee78150…97e3` recomputed = manifest; source sha256
verified; auditor's own reduction of the frozen file to the A-002 candidate hashes to
`ffe161aa…bb3`; `git diff` vs the committed draft changes exactly the body line.

## Binder table
SOURCE 16, STANDING 0, TYPING 4 (Ω, mΩ, P, IsProbabilityMeasure), RULED 1 (the
recursion hypothesis via `condLExp`, R-001/A-002), EXCESS 0. `∃ C` after c,K,p,r,α and
before Ω.

## Semantics
`condLExp` is Mathlib's; `ofReal` clipping weakens the premise and is a.e. equivalent in
the conclusion (Z ≥ 10 a.s.); `zH` = H_m with β = α/p; `zAbove R Z j n` =
{Z_j>R,…,Z_{j+n}>R} ({ν>n} for j = 0); Step 4's `hexc (k+1) n` is the source's
time-shifted bound; Step 5 is the source's last-visit decomposition.

## Seal
One-line application of exactly the provider to the 12 explicit binders in order;
provider statement textually identical; transient exact-type `example` (Mathlib +
provider only) compiles.

## Hypothesis discharge (provider)
`le_ofReal_max_rpow` (needs 0 < p) converts E^(1/p) ≤ ofReal g to E ≤ ofReal(max g 0 ^ p);
`zLemma_exists_R_A` from anchor hypotheses; Step 1 bounds used only at z = Z m ω with
10 ≤ Z m ω (from h10); Step 3 side conditions (α ≤ p, r < p, 1 ≤ R, positivity) derived,
large-value premise = `hlarge`; Step 4: `hsmall`, `hexc` (= Step 3 via `min_le_right`);
Step 5: γ > 1, 0 ≤ R, 0 < r, A,B ≥ 0, nonnegativity from h10, Step 3 at j = 0, Step 4.
σ-finiteness by instance search; measurability from adaptedness. No undischarged premise.

## Axioms / kernel / lint
[propext, Classical.choice, Quot.sound] for the anchor, provider, and every helper
(Steps 1, 3, 4, 5, zH lemmas, 5 condLExp lemmas); AXIOM-AUDIT OK. Per-module
leanchecker: Frozen, Proofs, 10 helper modules exit 0. FORBIDDEN-LINT OK; no
set_option/attribute/instance/sorry/axiom/opaque; two proved private lemmas
(`le_ofReal_max_rpow`, `zLemma_step3_zH_iter`) outside the statement. Provider imported
only by the frozen anchor; root imports only Frozen modules.

## Non-blocking findings
1. `check_lean_modules.py` without `--files` sees only tracked files (the landing gate
   `check_all.sh` already adds `--files` for untracked files).
2. Unused binders `hK`, `hr` in the provider (sound: implied / not needed), `hp`, `hA` in Step 4.
3. Root docstring "audit pending" — updated at landing.
4. `zH`, `zAbove` not `@[expose]` (internal; acceptable).
