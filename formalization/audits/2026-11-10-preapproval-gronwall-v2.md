# Pre-approval statement audit: `YangMillsGlobal.gronwall` v2 (`EReal.exp`)

- Date: 2026-11-10. Auditor: fresh independent subagent (Opus 5.5), not the
  author and not the v1 auditor.
- Target: candidate sha256 `8be2cfa55e5384347dac3f18dbe11819eac4f8052f8ce2650a623ce0c400a723`
  (scratchpad probe; untracked; hash re-verified before and after the audit),
  source `lemma:gronwall` lines 3551–3561 (source sha256 verified).
- Change from v1: conclusion factor `ENNReal.ofReal (Real.exp (eLpNorm a 1 μₜ).toReal)`
  → `EReal.exp (eLpNorm a 1 μₜ)` (coercion `ENNReal.toEReal`); import
  `Mathlib.Analysis.SpecialFunctions.Exp` → `Mathlib.Analysis.SpecialFunctions.Log.ERealExp`.

## Verdict

    DECLARATION_FIDELITY: PASS
    PROOF_STATUS: FROZEN_UNPROVED (pre-approval)

## Binder table

SOURCE 7 (`hf_nonneg`, `ha_nonneg`, `hb_nonneg`, `ha`, `hf`, `hb`, `h`),
STANDING 0, TYPING 4 (`T`, `f`, `a`, `b`), RULED 0, EXCESS 0. Order matches source.

## Semantic findings

- `EReal.exp := EReal.rec 0 (fun x => ofReal (Real.exp x)) ∞`; coercion is
  `ENNReal.toEReal` (⊤ ↦ ⊤), confirmed by `pp.coercions false` and `rfl`.
- Proved in Lean: finite x ⇒ `EReal.exp ↑x = ofReal (exp x.toReal)`;
  `EReal.exp ↑∞ = ∞`; L¹ norm on [0,t] finite from `ha`; RHS ≠ ∞; norms vanish
  at t = 0; non-vacuity witness (T = 1, f = b = 1, a = 0).
- 0·∞ cannot arise under `ha`; factor ≥ 1, never 0.
- Equivalent to v1 under `ha` (both directions checked); more robust if the norm
  were infinite.

## Truth

Judged TRUE: F(t) = ‖f‖_{L^∞[0,t]} monotone, f ≤ F a.e., Φ = β + ∫ aF absolutely
continuous with Φ' ≤ aΦ ⇒ F(t₀) ≤ β exp ‖a‖_{L¹[0,t₀]}. Exponential factor sharp
(f = eᵗ, a = b = 1).

## Consumption

4059–4066 (G_I notation), 4250–4256, 4617–4631: shapes match; the pointwise-
in-t recovery at 4617–4631 is a consumer-side step.

## Findings

Blocking: none. Non-blocking: no `T > 0` (harmless); pointwise recovery is the
consumer's step. Author questions: none.
