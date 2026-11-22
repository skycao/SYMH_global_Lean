# A-009 initial-class Yang–Mills uniqueness seal audit

Independent source review `9011e66f-edeb-4948-9d96-36e6b9df9122` passed on the integrated proof. The provider restricts both flows to time at most one, constructs their DeTurck paths on a common positive slab, and compares those paths using their common initial trace. The forward gauge equation identifies the two gauges. Cancelling the common action gives equality of the original flows on the short slab. Smooth uniqueness extends it to the original terminal time.

Independent seal review `86180760-6423-4323-8b6b-36cadf7dfac3` checked the pinned source, the A-009 statement and approval, the binders and carriers, all 24 definition-closure hashes, and the root import and manifest. The final candidate uses the guard’s fully qualified provider application with the five explicit arguments in order. The approved prefix and suffix match their registered hashes.

| Audited file | SHA-256 |
| --- | --- |
| `Frozen/Initial/IsInitialClassFlowUnique.lean` | `c323324a50d4817b3125898a0c0b04fe45c7281abe8ae1543de12da79a0c396c` |
| `Proofs/Initial/IsInitialClassFlowUnique.lean` | `ddf134b8f5dda817f90c5248a5d056e3d7d552fe4c0897f2c365dd30f67acab5` |
| `YMFlow/Gauge/ChartDeTurckPath.lean` | `04de152fba4fffa1bdc69c99cefd6f73d19fb66828ce24ded42a2ea717bd443c` |
| `YMFlow/Gauge/ChartUniqueness.lean` | `da7469c28a0ae783da44fb832edb7c58c7a57312ba4b7a026bd4a4d0d9d95482` |
| `frozen-anchors.json` | `19b9f4ce669b6664f0203b07fa4524f498e5e9892dc56ca198d80224e7b5d525` |

The statement is at TeX lines 6325–6331 and its proof is at lines 6600–6617. The focused build, frozen-anchor guard and reviewed source graph check passed. All 27 exact declaration and axiom checks passed, including the registered provider and the frozen export. Their only axioms are `propext`, `Classical.choice` and `Quot.sound`.

Recomputing the exported theorem with `scripts/abi_hash.py` gave `52247f0719ddb6cf628ab5576813cafce72a6ff18060be5a650c03277eed5f84`, matching the A-009 manifest.

The independent seal reviewer rechecked the corrected provider application, audit record, and all verification logs in the same review session and found both review findings resolved.
