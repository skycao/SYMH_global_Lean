# Author rulings

A ruling is binding only once the author has approved it; its ID is cited in
the RULED bin of statement audits. Proposed rulings are not in force.

| ID | Status | Scope | Ruling |
|---|---|---|---|
| R-001 | APPROVED 2026-11-10 | conditional expectations of nonnegative random variables throughout `Yang-Mills_Global.tex` (first use: `prelim:lem-Z-supermartingale-bound`) | Default reading: E[X \| 𝒢] for X ≥ 0 means the generalized ℝ≥0∞-valued conditional expectation (Mathlib `MeasureTheory.condLExp`); no integrability is assumed unless the source states it. Every statement is still individually audited and approved; a different reading for a specific result needs its own explicit ruling. Author: "make condLExp the default in this paper." |
| R-002 | APPROVED 2026-11-11 | pilot scope / split policy | Each pilot source lemma (`lemma:gronwall`, `prelim:lem-Z-supermartingale-bound`) is one joint anchor (`NOT_SPLIT`). Author: "yes" (2026-11-11). |
| R-003 | APPROVED 2026-11-11 | `prelim:lem-Z-supermartingale-bound` (and §3.5) | K is a real constant (K ≥ 1), not the dyadic K of the notation section (L2532). The frozen `K : ℝ` is the intended reading. Author: "K is a real constant". |
| R-004 | APPROVED 2026-11-11 | `prelim:lem-Z-supermartingale-bound` | Keep the premise p > 3/2 as stated in the source, although the proof only needs p > r + 1/2. Author: "you can keep the p > 3/2 condition". |
| R-005 | APPROVED 2026-11-11 | `prelim:lem-Z-supermartingale-bound#step1-asymptotics` | The source asserts Step 1 (choice of R, A) without computation (graph SOURCE_GAP); the formalization's proof (`YangMillsGlobal.zLemma_exists_R_A`) is an acceptable way to close it. Author: "it is acceptable that the formalization accepts the proof". |
| R-006 | APPROVED 2026-11-11 | `lemma:gronwall` | Keep the frozen statement as is: T ranges over all reals (T ≤ 0 gives vacuous/trivial cases), and ‖·‖_{L^∞} is the essential supremum (Mathlib `eLpNorm _ ∞`). Author: "you can keep the current range of T and L^∞ as the essential supremum". |

## Author approvals of exact declarations

| ID | Date | Anchor | What was approved |
|---|---|---|---|
| A-001 | 2026-11-10 | `gronwall_v1` → `YangMillsGlobal.gronwall` | The exact frozen file text shown in session 1 (v2 statement with `EReal.exp`; candidate sha256 `8be2cfa5…a723`), one joint anchor for `lemma:gronwall` (`NOT_SPLIT`), body `by sorry` until sealed. Author: "Ok, I approve the Gronwall statement." |
| A-002 | 2026-11-10 | `supermartingale_Z_bound_v1` → `YangMillsGlobal.supermartingale_Z_bound` | The exact candidate text `formalization/candidates/SupermartingaleZ.lean.txt` (sha256 `ffe161aa…bb3`), as written: literal `∃ C : ℝ` (no `0 < C` conjunct), binder names as shown (`hr₀`, `hα₀`, …), conditional expectations as `condLExp` for this anchor; one joint anchor (`NOT_SPLIT`); body `by sorry` until sealed. Author: "Ok, I approve the statement of the supermartingale result". At the time of A-002 the campaign-wide ruling R-001 was still PROPOSED; it was APPROVED later the same day (see the R-001 row). |
