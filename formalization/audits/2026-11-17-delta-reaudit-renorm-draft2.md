# Delta re-audit: `Renorm.lean.txt` draft 2 (applies F1)

Recorded by the Stream C orchestrator from the auditor's returned report. Date: 2026-11-17.
Auditor: the same independent Claude Opus 5.5 sub-agent as the pre-approval audit
(`2026-11-17-preapproval-renorm.md`), not the candidate author. Read-only: nothing in the repository
was edited (the two uncommitted records seen in `git status` are the orchestrator's). Probes in a
fresh `mktemp -d` directory, deleted. Lean run only as `nice -n 5 lake env lean <scratch file>`, one
process at a time.

**Verdict: PASS.** Draft 2 = draft 1 plus exactly the two F1 theorems; both are faithful to
L1108–1110, EXCESS 0, and TRUE (bodies filled in a probe copy, together with
`casimir_basis_indep`: all three close with axioms `[propext, Classical.choice, Quot.sound]` only).
Nothing in draft 1 changed status.

## Hashes (recomputed)

- Draft 1 `Renorm.draft1.lean.txt`: `c0d8211022a921c678aa5fd6a712e518f3747ba9efe3d7025edd60af976868ef`
  (matches; identical to the file of the first audit).
- Draft 2 `Renorm.lean.txt`: `de924ae63da203e406c65bc06afb3f93753a5427d355b6d45e96eae5aec138dd` (matches).

## (1) Diff draft 1 → draft 2

One hunk, `69a70,82`: 13 lines inserted after line 69 (right after `bil`), no deletions, no other
change: a docstring + `theorem inner_bil (S : YMHSetting n 𝔤 V) (u v : V) (h : 𝔤) :
inner ℝ (bil S (u ⊗ₜ[ℝ] v)) h = inner ℝ u (S.ρStar h v) := by sorry`, a blank line, a docstring +
`theorem bil_unique (S : YMHSetting n 𝔤 V) (L : V ⊗[ℝ] V →ₗ[ℝ] 𝔤) (hL : ∀ (u v : V) (h : 𝔤),
inner ℝ (L (u ⊗ₜ[ℝ] v)) h = inner ℝ u (S.ρStar h v)) : L = bil S := by sorry`, a blank line. Both
statement texts are character-for-character those proposed and proved in P3. 150 lines (limit
1500); module form unchanged.

## (2) Fidelity and five-bin tables

Source L1108–1110: "𝐁 : V ⊗ V → 𝔤 is the linear map uniquely determined by the relation
⟨𝐁(u⊗v),h⟩_𝔤 = ⟨u,ρ_*(h)v⟩_V". `inner_bil` is the relation; `bil_unique` the uniqueness. Together:
`bil S` is "the linear map uniquely determined by" the relation. Tensor order and inner-product
argument order are the source's.

**`inner_bil`**

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1–3 | `{n} {𝔤 V}` | TYPING | Setting 1.1 (A-003) |
| 4–9 | the six instances on 𝔤 and V | TYPING | Setting 1.1 (ii), (iii) |
| 10 | `(S : YMHSetting n 𝔤 V)` | STANDING | frozen `ymhSetting_v1` (A-003) |
| 11 | `(u v : V)` | SOURCE | L1110 |
| 12 | `(h : 𝔤)` | SOURCE | L1110 |

Counts: SOURCE 2 (u v one binder group), STANDING 1, TYPING 9, RULED 0, **EXCESS 0**.

**`bil_unique`**

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1–3 | `{n} {𝔤 V}` | TYPING | Setting 1.1 |
| 4–9 | the six instances | TYPING | Setting 1.1 |
| 10 | `(S : YMHSetting n 𝔤 V)` | STANDING | A-003 |
| 11 | `(L : V ⊗[ℝ] V →ₗ[ℝ] 𝔤)` | SOURCE | "the linear map V ⊗ V → 𝔤", L1108 (encoding per R-027 Q6) |
| 12 | `(hL : ∀ u v h, ⟪L (u ⊗ₜ v), h⟫ = ⟪u, ρ_*(h) v⟫)` | SOURCE | "uniquely determined by the relation", L1108–1110 |

Counts: SOURCE 2, STANDING 1, TYPING 9, RULED 0, **EXCESS 0** (`hL` is the source's defining
relation, not a proof step or bridge).

Both TRUE: in a probe copy `inner_bil` closes by `simp [bil]`; `bil_unique` by
`apply TensorProduct.ext'; intro u v; apply ext_inner_right ℝ; intro h; rw [hL, inner_bil]`;
`#print axioms` for both `[propext, Classical.choice, Quot.sound]`.

## (3) Elaboration of draft 2

On a byte-identical scratch copy (sha256 re-verified): exactly four diagnostics, all
`declaration uses 'sorry'`, at lines 45 (`mollifierClass_nonempty`), 72 (`inner_bil`), 78
(`bil_unique`), 104 (`casimir_basis_indep`); no other warnings or errors. Forbidden-construct grep:
only those four `sorry` lines (46, 74, 81, 110).

## (4) Status changes and other checks

- `casimir_basis_indep` (F2): planned to be proved and sealed in the same landing. The P9/P10 proof
  re-checked against draft 2's exact statement, with only draft 2's imports. It uses the helper
  `sum_bilin_onb_eq` (general orthonormal-basis trace identity), which in the sealed form must live
  in a proved provider/helper module under a distinct name (HARD RULE 2) or be inlined in the
  provider proof, not in the frozen candidate text.
- `inner_bil` / `bil_unique`: one-line proofs need nothing beyond `bil`'s module imports. For
  sealing, guard rule 1 (R-019): these anchors and `casimir_basis_indep` must be imported by the
  root module before the gate runs.
- `mollifierClass_nonempty` stays DRAFT_SORRY; F3 unchanged.
- All 14 declarations of draft 1 byte-identical: their verdicts stand. F4–F9 remain NOTEs; F8 resolved
  by the author's decision (keep the tactic proofs and the candidate's imports on `bil`'s module).

## Findings

- **D1 (NOTE).** The proof of `casimir_basis_indep` needs `sum_bilin_onb_eq`: place it in a proved
  provider/helper module (or inline it), outside the frozen text. Proof text in the first audit's F2,
  re-verified against draft 2.
- **D2 (NOTE).** In the sealing landing, add `inner_bil`, `bil_unique`, `casimir_basis_indep` to the
  root module before `scripts/check_all.sh` (R-019 guard rule 1).

No BLOCKING or NON-BLOCKING findings.
