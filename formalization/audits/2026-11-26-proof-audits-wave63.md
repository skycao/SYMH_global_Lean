# Proof audits, wave 63: #100 stopped clauses of the C3–C7 packet

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited.

## J235 — packet C4 and C6 clauses

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- File: `Global/OrdinaryPacketC4C6.lean` (370 lines).
- Copies:
  - `remainderAt_internal` and `ordinaryStepEstimatesAt_internal` match the packet candidates exactly;
  - the weak variant differs only in `PreparedSlabBounds → PreparedSlabBoundsWeak`;
  - the C5-interface premise is word for word the contract conclusion.
- C4 is sound:
  - `WienerFull` plus `ae_ordinaryRestart_mem_of_ae_ae` put the stopped input in the event;
  - the closed step and its remainder bounds come from the uniform C4 core and closed-step identification;
  - Krem is uniform.
- C6 (weak) is genuine. The second stop is a stopping time, and C4 holds at both stops on one a.e. event, together with the incoming basic bounds and the energy/replacement.
  - The ρ-order is a quantifier artifact only: the constants of both ingredients do not use ρ.
- The exact C6 candidate is false. The worker's claim is correct, via J224's flat example (√(2π)) and a scratch reduction at σ ≡ 0.
- Forbidden constructs: none. Module form OK. The import closure (921 modules) avoids the DRAFT_SORRY anchors.
- Notes for the author review:
  - N1: restate the two ingredient interfaces with `∃ C` before `∀ ρ` (intro reordering only);
  - N2: the exact C6 needs the F-§11-slab-constant decision;
  - N3: the first two weak-C6 conjuncts are copied from the premise;
  - N4: δ₀ = 1 is unused, which is stronger than required.

## J236 — packet C7 and endpoint clauses

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- File: `Global/OrdinaryPacketC7.lean` (665 lines).
- Copies:
  - `expectationOneStepAt_internal` and `RestartEndpointAt_internal` are identical to the packet candidates;
  - the C5-interface premise conjunction is character-identical to the contract conclusion.
- Premises: data, preparation and the C5 conclusion only, with no smuggled estimates. ε₀ does not depend on Krough, and Cchange is fixed before δ and ρ, as the packet requires.
- C7 fidelity (TeX L13958–13965): it conditions on 𝓕_σ on the agreement event, with bound Cchange·(τ★★)⁻¹ and Cchange independent of δ. The proof is genuine: the fixed-history bound from the J233 controls, the fresh-law transfer through `signedRestartForecast_internal_thm`, and the identification with the forecast row on the agreement event.
- `RestartEndpointAt` is genuine: a stopping time, 𝓕_π-measurable next state, and a.s. identification of the endpoint split and its least index, consistent with `defn:time_steps`.
- Forbidden constructs: none. Module form OK. The import closure (1036 modules) avoids the DRAFT_SORRY anchors.
- Notes for the author review:
  - C7 relies on reading A of the signed conditional expectation;
  - the index equality in the agreement event is not needed for the bound;
  - several hypotheses are unused;
  - the universe of Ω is fixed at uLaw;
  - the result is conditional on the C5 interface (in progress).
