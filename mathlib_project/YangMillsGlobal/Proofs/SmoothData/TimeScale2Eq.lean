module

public import YangMillsGlobal.Frozen.SmoothData.TimeScale2

/-!
# Provider for the frozen anchor `timeScale2_eq_v1`

This module will prove `YangMillsGlobal.Proofs.timeScale2_eq`, the exact statement of the frozen
anchor `YangMillsGlobal.timeScale2_eq` (`YangMillsGlobal/Frozen/SmoothData/TimeScale2Eq.lean`,
source L1994–1996; R-030 (7)). Route (pre-approval audit): two smooth flows from A agree on
[0, ∞) by the uniqueness half of `existsUnique_isSmoothYMFlowFrom` (A-010), and the L1995 formula
reads B only on [0, t]. The proof waits until that anchor is PROVED (HARD RULE 4).

QUARANTINED while the anchor is `DRAFT_SORRY`: no module other than the frozen
anchor may import this module or mention its export.
-/

public section

namespace YangMillsGlobal.Proofs

end YangMillsGlobal.Proofs

end
