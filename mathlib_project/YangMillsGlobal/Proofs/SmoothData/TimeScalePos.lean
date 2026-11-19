module

public import YangMillsGlobal.Frozen.Setting.TorusProj
public import YangMillsGlobal.Frozen.SmoothData.TimeScale1
public import YangMillsGlobal.Frozen.SmoothData.TimeScale2

/-!
# Provider for the frozen anchor `timeScale_pos_v1`

This module will prove `YangMillsGlobal.Proofs.timeScale_pos`, the exact statement of the frozen
anchor `YangMillsGlobal.timeScale_pos` (`YangMillsGlobal/Frozen/SmoothData/TimeScalePos.lean`,
source L1986–1998; R-030 (8)). T^{(1)}(A, 0) > 0 is elementary (‖F_A‖_{L²} < ∞ for smooth A).
T^{(2)}(A) > 0 needs the flow uniqueness (A-010), or existence with the uniform energy-identity
bound 2∫_0^t‖∇^*F_B‖² ≤ ‖F_A‖² over all flows B from A (pre-approval audit F3, F4).

QUARANTINED while the anchor is `DRAFT_SORRY`: no module other than the frozen
anchor may import this module or mention its export.
-/

public section

namespace YangMillsGlobal.Proofs

end YangMillsGlobal.Proofs

end
