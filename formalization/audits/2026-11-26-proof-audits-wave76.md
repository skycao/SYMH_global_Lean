# Proof audits, wave 76: #98 F

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited.

## J273 — rare errors (`Global/ModifiedRareErrors{,Two}.lean`)

Verdict: **PASS WITH NOTES**.

- **Statement: OK.** `rareErrorsGoal_internal_thm (S : YMHSetting n 𝔤 V) : rareErrorsGoal.{uLaw, _, _} S`
  adds no hypothesis, and neither file defines anything new.
  - The conditional assembly `rareErrorsGoal_of_unrestrictedForecast` takes E's exact goal, and E's
    theorem discharges it.
  - Every other `…_of_…` helper on the path is discharged by unconditional results: J7, J9, J10,
    J12, E and C3.
- **Fidelity: OK.** With Lean `j = m+1` read as TeX `m`, the six fixed rows match the source:
  `le:Decmod_rare_event`, `e:taumod_rare_event1/2`, `e:Lmod_expectation_bound`, and the two
  discards.
  - The integer-cap event stays literal.
  - J12's three branches and the `agreeᶜ` decomposition are used. The level-excess bound at `H j`
    is applied before the tower.
  - G's restricted measurability masks the `H j`-measurable parameters to `whole j`.
  - The constants are chosen before δ and the run. J12's and C3's constants do not depend on δ.
- **Coarser envelopes:** energy ≤ M·τ^−40 and |first| ≤ M·τ^−12, against τ^−10 and τ^−2 in the
  source. They are internal only and absorbed by C3's inverse moments of every order, so the output
  rows are exactly the fixed ones.
- **Notes:**
  - `rareErrors_integer_cap_cases` is public but unused;
  - one private measurability lemma repeats one in G;
  - the level-moment row uses a different, valid route (recorded in PROGRESS).
- **Integrity: OK.** The import graph with E and G is acyclic, and no in-flux file is imported.

## Lead's checks

- #646 (collaborator PR):
  - it adds only `InvNorm/GaugeInvNormSlabHiggs.lean`, in the scope approved on #104;
  - it touches no frozen file and has no forbidden construct.
- The full gate on the combined state (`main` `d8ba080` + #646 + this wave; `scripts/check_all.sh`).
