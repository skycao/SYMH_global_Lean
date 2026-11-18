module

public import YangMillsGlobal.Frozen.Renorm.MollifierClass

/-!
# Provider for the frozen anchor `mollifierClass_nonempty_v1`

This module will prove `YangMillsGlobal.Proofs.mollifierClass_nonempty`, the exact statement of
the frozen anchor `YangMillsGlobal.mollifierClass_nonempty`
(`YangMillsGlobal/Frozen/Renorm/MollifierClassNonempty.lean`, source L1679–1685; R-027 Q2).
Planned witness: t ↦ `Real.smoothTransition (t - 1)` (pre-approval audit F3: the derivative
bound needs explicit estimates up to order 20).

QUARANTINED while the anchor is `DRAFT_SORRY`: no module other than the frozen
anchor may import this module or mention its export.
-/

public section

namespace YangMillsGlobal.Proofs

end YangMillsGlobal.Proofs

end
