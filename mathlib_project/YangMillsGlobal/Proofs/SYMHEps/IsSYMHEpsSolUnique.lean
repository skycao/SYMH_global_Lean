module

public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.SYMHEps.IsSYMHEpsSol

/-!
# Provider for the frozen anchor `isSYMHEpsSol_unique_v1`

This module will prove `YangMillsGlobal.Proofs.isSYMHEpsSol_unique`, the exact statement of the
frozen anchor `YangMillsGlobal.isSYMHEpsSol_unique`
(`YangMillsGlobal/Frozen/SYMHEps/IsSYMHEpsSolUnique.lean`, source L1716; R-014, R-028 (7)).
The source asserts uniqueness without a proof (pre-approval audit F3): a duality argument with
the backward adjoint covariant heat equation likely needs subcritical source-derivative bounds
for the kernels (`formalization/source-notes/stream-e.md`, answer to Q2).

QUARANTINED while the anchor is `DRAFT_SORRY`: no module other than the frozen
anchor may import this module or mention its export.
-/

public section

namespace YangMillsGlobal.Proofs

end YangMillsGlobal.Proofs

end
