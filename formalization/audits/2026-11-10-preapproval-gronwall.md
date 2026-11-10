# Pre-approval statement audit: `YangMillsGlobal.gronwall`

- Date: 2026-11-10. Auditor: independent subagent (Opus 5.5), not the author.
- Target: candidate sha256 `e17896b86aa2fbbe94b997e4675527f3c056650e35e971ff99cc806dd650aa69`
  (scratchpad probe; untracked), source `lemma:gronwall` lines 3551–3561.

## Verdict

    DECLARATION_FIDELITY: PASS
    PROOF_STATUS: FROZEN_UNPROVED (pre-approval)

## Binder table (bins)

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `T : ℝ` | TYPING | "[0,T]" |
| 2–4 | `f a b : ℝ → ℝ` | TYPING | "f,a,b : [0,T] → [0,∞)" (off-[0,T] values unused) |
| 5–7 | `hf_nonneg`, `ha_nonneg`, `hb_nonneg` | SOURCE | codomain [0,∞) |
| 8 | `ha : MemLp a 1 (volume.restrict (Icc 0 T))` | SOURCE | a ∈ L¹([0,T]) |
| 9 | `hf : MemLp f ∞ (…)` | SOURCE | f ∈ L^∞([0,T]) |
| 10 | `hb : MemLp b ∞ (…)` | SOURCE | b ∈ L^∞([0,T]) |
| 11 | `h : ∀ t ∈ Icc 0 T, …` | SOURCE | displayed hypothesis |

SOURCE 7, STANDING 0, TYPING 4, RULED 0, EXCESS 0.

## Key semantic findings

- `eLpNorm _ ∞` = ess sup of `‖·‖ₑ = ofReal |·|`; `eLpNorm _ 1` = `∫⁻ ‖·‖ₑ`;
  `MemLp` (this Mathlib) = `AEStronglyMeasurable ∧ eLpNorm < ∞`.
- Junk `toReal ∞ = 0` cannot occur (L¹ norm on [0,t] ≤ on [0,T] < ∞, checked in Lean).
- Carrier ℝ → ℝ with premises only on [0,T]: no invented off-domain semantics.
- No `0 < T`: T ≤ 0 is trivially true; harmless generalization.

## Strength / truth

Equivalent to the source for T > 0. Judged TRUE: F(s) = ‖f‖_{L^∞[0,s]} is
monotone, f ≤ F a.e. (rational-level-set argument), F ≤ B(t₀) + ∫ aF on
[0,t₀], Picard iteration gives F ≤ B(t₀) exp(∫₀ˢ a).

## Consumption

Applications at 4059–4066 (with C·a), 4250–4256, 4617–4631 can supply all
hypotheses; the 4636 use on [t₀/2, t₀] needs a caller-side time shift (a
proof step of the caller, not a statement defect).

## Lean checks (transient, deleted)

Candidate elaborates; definitional checks of eLpNorm/MemLp/product; finiteness
of the L¹ norm on [0,t]; non-vacuity instance (f = b = 1, a = 0, T = 1); the
C·a application type-checks.

## Findings

Blocking: none. Non-blocking: the [0,T]-only formulation (as in source).
Author questions: none.
