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
