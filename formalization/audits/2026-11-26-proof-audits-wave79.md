# Proof audit, wave 79: #98 interior-time remainder export

One independent Claude Opus 5.5 audit, read-only. The auditor did not write the job it audited.

## J281 — interior-time remainder (`Global/ModifiedInteriorRemainder.lean`)

Verdict: **PASS WITH NOTES**.

- **Statement: OK.** The prefix of `interiorRemainderGoal` matches `ForModifiedRuns` token for token,
  except that `∃ Crem > 0` comes before δ₀, ρ and δ.
  - Its hypotheses are data only.
  - `u` and `τ` are those of `RunStepData`. Through `IsClosedStep`, the two differences are the
    source's `A_rem(t)` and `φ_rem(t)` (L15398–15402).
  - There is one a.e. event per step for all `t ∈ (0, τ]`, endpoint included.
  - The exponent matches L9230 at `T = τ`, and the norm is the plain sup norm on `C(Torus2, _)`.
  - The statement is not vacuous: `u` is pinned by `IsClosedStep`, and `0 < τ` holds a.e.
- **Fidelity: OK.**
  - The sealed `localPropMain` is applied at `T := τ`. Its constant depends only on χ, C₀, γ₀ and ϰ.
  - `T ≤ T₀` follows from τ ≤ cap ≤ ε ≤ ε₀.
  - The prepared-slab facts are restricted from the cap to τ, and the enhanced-data hypotheses come
    from `certifiedAt`.
  - The cutoff amplitude bound is a supremum over all of (0, τ]. It is passed to the uniform limit,
    which is identified with the actual remainder, so every interior slice is covered.
  - The coefficient thresholds and δ₀ equal to 1 are legitimate, because the bound does not use them.
- **Integrity: OK.**
- **Notes:**
  - `0 < τ` is not restated (it comes from `RunStepData`);
  - the representatives are not exported as measurable in x or jointly continuous in t;
  - the exponent is positive in the eventual parameter regime;
  - the export covers every step.

## Lead's checks

The full gate on the combined state (`main` `dc3ee98` + this wave; `scripts/check_all.sh`): CHECK-ALL OK.
This line was added after the gate (documentation only).
