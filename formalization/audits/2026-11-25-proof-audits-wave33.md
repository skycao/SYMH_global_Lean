# Proof audits, wave 33 (#105)

An independent Claude Opus 5.5 agent audited the job, read-only. It did not write the code.

## J140: two assembly adapters for `covariant_local_wellposedness` (PASS WITH NOTES)

`LocalTheory/LocalAssemblyAdapters.lean` (new, 137 lines) proves two adapters. The worker chose
their statements, and the audit checked that they fit the assembly.
- **`Proofs.isDeterministicBackground_of_local_loss_smallness`.** The frozen loss premise gives:
  - a class-2κ deterministic background;
  - the loss bound in the form T7 needs.
- **`Proofs.exists_deterministicSystemSol_with_strong_trace_of_local_data`.** The frozen data
  premises give:
  - the all-rough Higgs split and its size bound;
  - a §5 pair with finite continuity norms and the strong 𝒞^{−κ} trace of the same H;
  - a class-2κ linear propagation.

**Checks.**
- **Hypothesis text.** The hypotheses are copied word for word from the frozen
  `covariant_local_wellposedness`. Their quantifier order lets the assembly take the minimum of
  the horizons.
- **Assembly probe.** A scratch probe with the frozen binders derived every consumer slot in its
  exact form from the two adapters. The consumers are `hasSum_localDetY_deterministicBlocks`, T7
  and the cutoff-classical step.
- **Soundness.**
  - The all-rough split h₀ = 0 is the source's own choice in the proof of `main:thm-covariant-local`.
  - The strong trace comes from the same §5 witness call as the pair.
  - The 2κ propagation goes through `isCovHeatPropagation_mono_class`.
- **Rules and kernel.** HARD RULE 2 holds. `#print axioms` gives standard axioms only, and
  `leanchecker` exited 0.

**Notes.** When the cutoff-classical step lands, recheck that its strong-trace premise has the
same text. The assembly should pass this pair into T7's `∀ C H` branch, so that the trace and the
blocks refer to the same pair.

## Finding F-§8-rec

This wave also records the finding F-§8-rec in `formalization/FINDINGS.md`. The source never
proves that the regularized solution exists. It also leaves out the recovery of that solution
from the fixed point of Γ_ε. A research probe (J139) and its independent audit established both
gaps. Two jobs now in progress, 3a and 3b, close them internally.
