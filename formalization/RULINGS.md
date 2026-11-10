# Author rulings

A ruling is binding only once the author has approved it; its ID is cited in
the RULED bin of statement audits. Proposed rulings are not in force.

| ID | Status | Scope | Ruling |
|---|---|---|---|
| R-001 | PROPOSED | conditional expectations of nonnegative random variables throughout (first use: `prelim:lem-Z-supermartingale-bound`) | E[X \| 𝒢] for X ≥ 0 means the generalized ℝ≥0∞-valued conditional expectation (Mathlib `MeasureTheory.condLExp`); no integrability is assumed unless the source states it. |
| R-002 | PROPOSED | pilot scope / split policy | Each pilot source lemma is one joint anchor (`NOT_SPLIT`). |

## Author approvals of exact declarations

| ID | Date | Anchor | What was approved |
|---|---|---|---|
| A-001 | 2026-11-10 | `gronwall_v1` → `YangMillsGlobal.gronwall` | The exact frozen file text shown in session 1 (v2 statement with `EReal.exp`; candidate sha256 `8be2cfa5…a723`), one joint anchor for `lemma:gronwall` (`NOT_SPLIT`), body `by sorry` until sealed. Author: "Ok, I approve the Gronwall statement." |
| A-002 | 2026-11-10 | `supermartingale_Z_bound_v1` → `YangMillsGlobal.supermartingale_Z_bound` | The exact candidate text `formalization/candidates/SupermartingaleZ.lean.txt` (sha256 `ffe161aa…bb3`), as written: literal `∃ C : ℝ` (no `0 < C` conjunct), binder names as shown (`hr₀`, `hα₀`, …), conditional expectations as `condLExp` for this anchor; one joint anchor (`NOT_SPLIT`); body `by sorry` until sealed. Author: "Ok, I approve the statement of the supermartingale result". The campaign-wide ruling R-001 remains PROPOSED. |
