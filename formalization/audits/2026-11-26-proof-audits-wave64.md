# Proof audits, wave 64: #100 packet provability check

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited.

## J237 — packet provability check (option A, conditional on the C5 interface)

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- File: `Global/OrdinaryPacketCheck.lean` (1451 lines).
- Text:
  - `ordinaryRestartAtWeak_internal` matches the source-facing packet candidate token for token, except four clause renames, of which the C6 clause uses the option-A weak variant;
  - the binder order is exactly the candidate's;
  - `closeAndSelectContract` is identical to the C5 interface contract.
- Proof genuineness:
  - one `M` (from the C5 contract applied to the uniform preparation selection) serves all five clauses;
  - `LifetimeAtConclusion` comes from the random-state C3 theorem at the packet's ε;
  - the C6 constant `max Cb Ce` is fixed before δ and ρ, via local uniform re-proofs with no ρ;
  - `Cchange` is fixed before δ and ρ.
  The only premise is the C5 contract.
- No vacuity. Universes are handled soundly (Ω's universe is tied to the contract's `uLaw`).
- Forbidden constructs: none. Module form OK. The import closure (1075 modules) avoids the DRAFT_SORRY anchors and `OrdinaryCloseAndSelect*`.
- Notes for the author review: the result holds under option A of F-§11-slab-constant, and is conditional on the C5 interface (one lemma remains).
