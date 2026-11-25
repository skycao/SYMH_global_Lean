# Proof audits, wave 32 (#105)

An independent Claude Opus 5.5 agent audited the job, read-only. It did not write the code.

## J138: the deterministic block sums (PASS WITH NOTES)

The job adds two files:
- `LocalTheory/RoughVariationOfConstants.lean` (new, 337 lines);
- `LocalTheory/LocalDeterministicReconstruction.lean` (new, 373 lines).

They prove `Proofs.hasSum_localDetY_deterministicBlocks`: at every positive time, the
deterministic blocks of the local map sum over the admissible dyadic scales to yInl C + yInr H
(TeX L7896–7914). They also prove two public lemmas, `scalar_duhamel_of_uniformZeroInitialTrace`
and `curved_duhamel_of_uniformZeroInitialTrace`: variation of constants on a background that is
smooth only at positive times, for a field with uniform zero initial trace.

**Checks.**
- **Statement and hygiene.** The statement is the brief's fixed text. There are no forbidden
  constructs and no name clashes. `#print axioms` gives standard axioms only, and `leanchecker`
  exited 0 on both modules.
- **The r ↓ 0 limit.** Integrability is proved from an integrable majorant and the unit
  heat-kernel mass, not assumed. The initial face tends to 0 by the uniform zero trace.
- **The curved kernel bound.** It comes from the frozen kernel predicate and the initial-class
  curvature loss, and needs only κ < 1. No estimate enters as a hypothesis.
- **The Higgs part.** It uses `deterministicHiggs_affineRemainder_hasUniformZeroInitialTrace` at
  weight 2κ, with the premise `IsDeterministicBackground S (2κ)`. The landed
  `isDeterministicBackground_roughDataWeight_of_lossFactor_lt_top` supplies that premise.
- **Block identification.** It uses the lag partition and the source-time partition over exactly
  the admissible scales. No block is dropped and no junk block is added.
- **Non-vacuity.** Every hypothesis is used, and the hypotheses together are what the §5 witness
  provides.

**Notes.** The zero-trace Duhamel limits partly parallel the landed smooth-background versions
in `YMFlow/RoughBackgroundCovariantDuhamel.lean` and `YMFlow/RoughBackgroundScalarDuhamel.lean`. The
new versions are not duplicates: they work for a background that is smooth only at positive
times and for a general skew action, and they also return the integrability. A private
slice-derivative helper resembles existing ones; it could be tidied later.
