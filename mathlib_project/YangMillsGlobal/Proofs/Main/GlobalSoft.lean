module

public import YangMillsGlobal.Frozen.InvNorm.GaugeInvNorm
public import YangMillsGlobal.Frozen.Main.IsGlobalSYMHSol

/-!
# Provider for the frozen anchor `global_soft_v1`

This module will prove `YangMillsGlobal.Proofs.global_soft`, the exact statement of the frozen
anchor `YangMillsGlobal.global_soft` (`YangMillsGlobal/Frozen/Main/GlobalSoft.lean`,
`thm:global_soft`, L1940–1954; R-029). Source proof: L15366–15369 (the global iteration scheme,
`main:thm-covariant-local`, `prop:modified-iteration-uniform-bounds`,
`prop:det-time-energy-bound`). Proof obligations are listed in `formalization/PROGRESS.md`
(main theorems paragraph).

QUARANTINED while the anchor is `DRAFT_SORRY`: no module other than the frozen
anchor may import this module or mention its export.
-/

public section

namespace YangMillsGlobal.Proofs

end YangMillsGlobal.Proofs

end
