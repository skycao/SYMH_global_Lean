module

public import YangMillsGlobal.Frozen.Main.IsGlobalSYMHSol
public import YangMillsGlobal.Frozen.Main.IsSmoothRoughSplit
public import YangMillsGlobal.Frozen.Noise.IsCylindricalWiener
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.SmoothData.CovEnergy
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNorm
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNormCurv

/-!
# Provider for the frozen anchor `global_hard_v1`

This module will prove `YangMillsGlobal.Proofs.global_hard`, the exact statement of the frozen
anchor `YangMillsGlobal.global_hard` (`YangMillsGlobal/Frozen/Main/GlobalHard.lean`,
`thm:global_hard`, L2229–2249; R-031). Source proof: L15366–15367 (the modified global iteration
scheme, `defn:time_steps_mod`, `main:thm-covariant-local`,
`prop:modified-iteration-uniform-bounds`, `le:linear_mod_conditional_moments`). Proof obligations
beyond the paper (measurability, pre-approval audit F6) are listed in `formalization/PROGRESS.md`
(main theorems paragraph).

QUARANTINED while the anchor is `DRAFT_SORRY`: no module other than the frozen
anchor may import this module or mention its export.
-/

public section

namespace YangMillsGlobal.Proofs

end YangMillsGlobal.Proofs

end
