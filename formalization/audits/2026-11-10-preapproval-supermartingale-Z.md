# Pre-approval statement audit: `YangMillsGlobal.supermartingale_Z_bound`

- Date: 2026-11-10. Auditor: independent subagent (Opus 5.5), not the author.
- Target: candidate sha256 `ffe161aa618f5e14785e9ca75e1a81fd7c87f37f6b47700d198c32db22888bb3`
  (scratchpad probe; untracked), source `prelim:lem-Z-supermartingale-bound`
  lines 3668–3678.

## Verdict

    DECLARATION_FIDELITY: PASS
    PROOF_STATUS: FROZEN_UNPROVED (pre-approval)

## Binder table

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1–6 | `c K p`, `hc : 0 < c`, `hK : 1 ≤ K`, `hp : 3/2 < p` | SOURCE | 3669 |
| 7–12 | `r α`, `hr₀`, `hr : r < p - 1/2`, `hα₀`, `hα : α < min (p-r) 1` | SOURCE | 3673 (`hr` implied by `hα₀,hα` but stated) |
| 13 | `∃ C` after 1–12, before 14–22 | SOURCE (scope) | 3677 "C = C(α,c,p,r,K)" |
| 14–16 | `Ω : Type u`, `mΩ`, `P` + `IsProbabilityMeasure` | TYPING | implicit probability space |
| 17–18 | `𝒢 : Filtration ℕ mΩ`, `Z : ℕ → Ω → ℝ` | SOURCE | 3669 |
| 19 | `∀ m, Measurable[𝒢 m] (Z m)` | SOURCE | "adapted" |
| 20 | `∀ᵐ ω, ∀ m, 10 ≤ Z m ω` | SOURCE | 3669 |
| 21 | recursion hypothesis (condLExp form) | SOURCE (+R-001) | 3670–3672 |
| 22 | `∀ m : ℕ` in conclusion | SOURCE | 3673 |

SOURCE 19, STANDING 0, TYPING 3, RULED 0 (R-001 pending), EXCESS 0.

## Semantic findings

1. `condLExp`: junk branches (non-sub-σ-algebra, non-σ-finite trim) cannot
   occur (`𝒢.le m`; `SigmaFinite (P.trim _)` by `inferInstance`). Only ∀ᵐ
   statements are made, so version choice is irrelevant. Faithful reading of
   E[· | 𝒢] for nonnegative variables without integrability (value ∞ allowed).
2. `ofReal` clipping: equivalent a.s. to the real reading given Z ≥ 10 a.s.
   (negative RHS ⇒ both readings unsatisfiable on that event). Conclusion RHS
   is increasing in C, so `∃ C : ℝ` ⇔ `∃ C > 0`.
3. rpow/sqrt/log junk only on a null set; `∞ ^ (1/p) = ∞`; parses confirmed with `pp.parens`.
4. Quantifier order matches "C = C(α,c,p,r,K)" exactly; universe-fixing is TYPING.
5. `Measurable[𝒢 m]` checked by `Iff.rfl` to use `𝒢 m` (not ambient `mΩ`).

## Strength / truth

Same strength as the source. Judged TRUE via the source proof (3680–3787),
noting Jensen holds without integrability because H_m is concave, increasing,
nonnegative. Vacuous only when c ≳ 0.73·(K+10) (as in the source).

## Consumption

- `prelim:prop-X-supermartingale` (3825): feasible (W_m via `condLExp` is
  𝒢 m-measurable; finiteness a.s.; α := (1/2 + min(1,p−r))/2; consumer uses `max C 1`).
- `prelim:prop-stopping-time`: reuses R, A, B and the supermartingales (3686–3688,
  3701, 3725, 3741, 3872) — proof internals not exported by this statement.
  Graph must model them as separate nodes (non-blocking N1).

## Non-blocking findings

N1 stopping-time internals → graph nodes. N2 optional `0 < C` (equivalent).
N3 optional `Adapted` binder (equivalent). N4 keep redundant `hr` (source).
Author questions: none required for fidelity.
