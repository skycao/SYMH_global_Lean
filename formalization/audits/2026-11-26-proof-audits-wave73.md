# Proof audits, wave 73: #98 J9 and J8

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited.

## J263 — completed-step moments (`Global/ModifiedCompleted{Kernels,Bands,Moments}.lean`)

Verdict: **PASS WITH NOTES**.

- **Statement: OK.** `modifiedCompletedGoal_internal_thm (S : YMHSetting n 𝔤 V) :
  modifiedCompletedGoal.{uLaw, _, _} S` uses the sheet's definitions unchanged. Every public
  declaration has an "Internal" docstring. Every conditional helper is discharged inside the job.
- **Hard step: OK.**
  - The point moments are taken at lag R/2. The outgoing field is the incoming terminal
    distribution paired with the outgoing kernel slice. That pairing is a Wiener integral of the
    composed kernel with a Chapman–Kolmogorov heat majorant, and its variance is O(log((c+b)/b)). The
    landed Gaussian moment lemma gives √p growth.
  - The band supremum comes from heat-kernel L^q→L^∞ smoothing with q = max(p, 64/κ) and Fubini.
    No chaining is needed.
  - The constant depends only on S and κ and is fixed before ρ, δ and the run.
- **Fidelity: OK.**
  - Conditioning is at `connectionPartialHistory` at the planned midpoint, which is at least as strong
    as L14717–14719.
  - The endpoint norms are identified exactly with the frozen global norms.
  - The dominating event is the conull smoothness event rather than a size-certified one. This is
    valid through the sealed `tau_smallness`, as the source argues at L14709.
- **Notes:**
  - `exists_completed_fixed_bands_internal` takes two loss guards as hypotheses without an `_of_`
    name; `eventually_completedLossGuards_internal` proves both;
  - `exists_completedConnection_pointMoment_internal` is public and unused.
- **Integrity: OK.** Files are 821, 1186 and 990 lines. The import closure contains no `DRAFT_SORRY`
  anchor or its provider. Every local `MeasurableSpace` override is reset before any a.e. statement.

## J270 — modified energy expansion (`Global/ModifiedEnergyExpansion.lean`)

Verdict: **PASS WITH NOTES**.

- **Statement: OK.** `modifiedExpansionGoal_internal_thm (S : YMHSetting n 𝔤 V) :
  modifiedExpansionGoal.{uLaw, _, _} S`. All three helpers are private.
- **Fidelity: OK.** This is the proof of `pr:expansion_iteration_mod` (L14514–14518).
  - The repeated step applies the landed ordinary C6 at the modified split. J7 and J6 supply its
    basic-bound and remainder hypotheses.
  - The linear term is identified exactly through `TermData`.
  - The initial step uses the crude clause of the deterministic iteration energy bound.
  - The transfer is already in the modified split. J5b's energy change across the transfer is
    combined only in K, as the sheet intends.
- **Constants: OK.** Every constant is fixed before δ.
- **Integrity: OK.**

## Lead's checks

- #632, #633 and #635 (collaborator PRs): files within the scope of #104 and #108; no frozen file;
  no forbidden construct.
- The four theorem headers that #633 rewrote keep their statements; only the proofs changed from
  tactic to term form.
- The full gate on the combined state (`main` `1b59562` + #632 + #635 + #633 + this wave;
  `scripts/check_all.sh`, CHECK-ALL OK).
