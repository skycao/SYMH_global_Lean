module

public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.IsYEquivariant

/-!
# Provider for the frozen anchor `weighted_dyadicDuhamel_bilinear_commutator_le_v1`

This module will prove `YangMillsGlobal.Proofs.Section7.weighted_dyadicDuhamel_bilinear_commutator_le`,
the exact statement of the frozen anchor
`YangMillsGlobal.Section7Draft.weighted_dyadicDuhamel_bilinear_commutator_le`
(`YangMillsGlobal/Frozen/Section7/WeightedDyadicDuhamelBilinearCommutator.lean`,
`kernel:lem-commutator-integral`, L8736–8742; A-025, R-040). The internal steps are tracked on #105:
the frozen-cutoff value and gradient bounds, the a priori bound on `G`, and the integral identity
and trace (`LocalTheory/FrozenCutoffDuhamel.lean`), then the integral core with its Y wrapper
(`LocalTheory/DuhamelBilinearCommutator.lean`).

QUARANTINED while the anchor is `DRAFT_SORRY`: no module other than the frozen
anchor may import this module or mention its export.
-/

public section

namespace YangMillsGlobal.Proofs.Section7

end YangMillsGlobal.Proofs.Section7

end
