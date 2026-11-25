# #102 freeze and seal (A-033, R-050), and the lollipop fixed-pole bound

All audits below were run by independent Claude Opus 5.5 agents, read-only. None of them wrote
what it audited.

## 1. Statement audits of the candidate (three rounds)

The approved text is git-ignored under `formalization/candidates/RoughBackground102/`. Its
`MANIFEST.sha256` has SHA-256 `df01c1503680fd8ef6d11595a600465b8e25e7301b8dcdfd3ded2fec9c54c2e5`.
The approval is in the [#102 comment](https://github.com/skycao/SYMH_global_Lean/issues/102#issuecomment-7172664957).

The candidate took three audit rounds:
- **Round 1: READY WITH FIXES.** The statement content was faithful clause by clause, and HARD
  RULE 2 held. But the candidate carried helper lemmas, and the guard allows one declaration per
  frozen file. Fix: the trace clause through the frozen `IsRepresentedBy`, and inline proof fields
  in `diagBlockLin`.
- **Round 2: NOT READY.** Splitting the text had dropped the anonymous local topology instance.
  That changed how the four matrix operators elaborate and broke operator-norm instances in a
  landed module. Fix: the named frozen `gaugeMatrixTopology`, plus targeted Mathlib imports.
- **Round 3: READY.** Every split file compiles on its own. The operator types are reducibly
  equal to the landed ones, and the norm instances synthesize.

## 2. Freeze-and-seal audit: PASS WITH NOTES

**Packet and frozen files.**
- All 23 packet hashes verify.
- Each of the 19 frozen definition files is its split file byte for byte, plus a one- or two-line
  header.
- Each of the 2 theorem files is its split file plus the markers and the provider import. The text
  from `theorem` to `:=` is byte-identical in the split, frozen and provider texts.

**Landed homes.**
- Exactly the moved declarations are removed. The frozen bodies equal the removed ones, except for
  the listed namespace moves, renames, `@[expose]` and the `diagBlockLin` fields.
- `attribute [local instance] gaugeMatrixTopology` replaces the anonymous local instance.
- The producer and the consumer of the new trace clause are adapted without new hypotheses.

**Providers.**
- They state exactly the frozen theorems.
- They carry the audited derivations (J130c `TypeCheck102`), without the trace transport, which is
  no longer needed.
- No DRAFT_SORRY anchor or provider is in either import closure.

**Manifest.**
- FROZEN-ANCHOR GUARD OK.
- Six ABI hashes were recomputed and match.
- Ids, exports, implementations, ranges (against the pinned TeX), NOT_SPLIT under R-050 and
  approval A-033 are correct.
- The DEPGRAPH hash matches.

**Kernel.**
- `#print axioms` gives standard axioms only.
- `leanchecker` exited 0 on both frozen theorem modules.

**Notes.**
- **N1.** The lollipop file (section 3) was added during the audit. It has its own audit, and the
  gate rebuilds the root.
- **N2.** The witness lemma `Proofs.RoughAdmissibleWitness.exists_gaugeInv_componentCurved_difference_zeroTrace`
  keeps its name. Its one dot-notation caller now names it explicitly.
- **N3.** The root import order is not alphabetical inside the groups. This is cosmetic.

## 3. J143, the lollipop fixed-pole bound: PASS

`YMFlow/RoughBackgroundLollipopFixedPole.lean` (new, 364 lines) proves
`Proofs.lollipop_fixedPole_l2_bound`, the fixed-pole L² bound in the proof of
`le:lollipop_difference` (L13119–13128).

**Checks.**
- The statement is the fixed statement of the brief.
- `#print axioms` gives standard axioms only, and `leanchecker` exited 0.

**Soundness.**
- The positive-start comparison is applied at p = 1 to heat-mollified, gauge-paired data, which
  are genuine classical solutions.
- The ε → 0 limit uses Fatou and the flat-heat approximate identity.
- The interpolation ‖Δ‖₂² ≤ ‖Δ‖_∞‖Δ‖₁ uses the sealed curved terminal Gaussian bound to get the
  (T − s)⁻¹ factor.
- The constants are fixed before the data.
- There is no ⊤ shortcut.

The file builds unchanged against the frozen witness.

## 4. Gate

`scripts/check_all.sh` printed CHECK-ALL OK on the landing tree. The run is recorded in the landing PR.
