# Independent pre-approval audit: layer 4a

Date: 2026-11-13. Auditor: independent frontier GPT-6 sub-agent `audit_layer4a`, not the
candidate author. Report recorded by the orchestrator. No candidate or repository edits
were made by the auditor.

Candidate: `formalization/candidates/Layer4a.lean.txt` (git-ignored).
SHA256: `d147f1281fa8aec93fc1a28dc14f30bbb2ef02e5e4308a6011a9775c8971401f`.

**Verdict: PASS WITH NOTES; no blocking findings within the stated layer-4a scope.**
This is a pre-approval audit, not human approval or a proof-status seal.

| Bin | Assessment |
|---|---|
| SOURCE | L1066–1067: smooth G-valued gauge maps and their closure in the α-Hölder topology. L3414–3415: smooth closure defining little Hölder regularity. L15659–15660 corroborates the closure convention. |
| RULED | R-012 and A-003 supply the matrix subgroup setting; R-013 supplies the torus and smoothness through its covering map. Standing finite-dimensional hypotheses come from the approved setting. |
| DEFINITIONAL | Supremum norm plus Mathlib's extended-valued Hölder seminorm; sequential approximation in this norm; explicit ambient finiteness; entrywise matrix norm; coercions through `gaugeMatrix`; predicates for the smooth and little Hölder groups. |
| EXCESS | None within the declared exponent ranges. Finiteness expresses membership in the ambient Hölder space. |
| MISSING | α=1, Ad, rough action, gauge equivalence, group-operation closure and continuity lemmas are deferred. This candidate is not the whole gauge-action layer. |

## Findings (all nonblocking)

1. Retain the scope restriction explicitly: the source reaches α=1, whereas this candidate
   covers 1/2 < α < 1. Both global-theorem uses (L1944/L2233) fit α=1−κ when 0 < κ < 1/2.
   Exact-text approval and ledger entries must preserve the deferred endpoint.
2. For 0 < α < 1, the classical Hölder norm gives the intended noninteger Besov–Hölder
   topology. The entrywise matrix norm and product quotient torus metric are valid concrete
   choices. Equivalence with other customary norms is supporting infrastructure.
3. The G-valued type of the approximating sequence correctly enforces closure of smooth
   gauge maps. Unrestricted matrix-valued approximants would not express this definition.
4. Subtypes/subgroups can be built later without changing these predicates. Multiplication,
   inversion, smooth inclusion, continuity and compatibility with negative-regularity fields
   remain proof work. No rough action is encoded or assumed here.
5. No junk-value defect found. Guards reject inadmissible exponents even for zero functions;
   admissible zero functions have zero norm; finite norm implies genuine Hölder regularity.
   At n=0, matrices and the gauge group are singletons, so norm zero does not identify
   distinct maps. The same reasoning applies to zero-dimensional coefficient spaces.

## Verification reported by the auditor

- Independently elaborated the unchanged candidate with `nice -n 5 lake env lean <candidate>`:
  exit 0. Module conventions and import surface comply with policy.
- A separate probe elaborated with exit 0: implicit signatures; `MetricSpace Torus2`;
  n=0 matrix norm instance; admissible zero norm; inadmissible exponent norm ∞; exclusion
  of α=1; positivity of admissible gauge exponent; gauge membership implies `MemHolder`;
  constant gauges smooth; norm of a constant map equals coefficient norm; constant gauges
  belong to the little Hölder gauge group in the admissible range.
- Axiom reports for all five definitions contain only `propext`, `Classical.choice`,
  `Quot.sound`.
- Sandbox warning `nice: setpriority: Operation not permitted` did not prevent completion.

Auditor scratch probe was at
`/var/folders/32/d77063gj57jbn19yy6pl6jcm0000gn/T/tmp.odfdWGHr/Audit.lean`.
The auditor deleted it with `apply_patch` and removed the empty scratch directory.

## 2026-11-14 — orchestrator addendum: requested identifier renaming

Sky Cao requested "please do the renaming", referring to `posHolderNorm` →
`holderNormLtOne` and `posHolderSpace` → `littleHolderSpaceLtOne`. The orchestrator
renamed both declarations and all references in the candidate. A mechanical comparison
against the prior candidate verified that these two substitutions are the only changes.

Renamed candidate sha256:
`6c38d6ab7135f145220eee49334fa6c240fc050e5068ad4cbcdba0c49fb58f4e`.
The renamed candidate re-elaborated with exit 0 using
`nice -n 5 lake env lean <scratch file>`. This addendum records an orchestrator check,
not a new independent audit. The original independent audit above applies to the original
hash and names. Exact-text human approval remains pending.

## 2026-11-14 — orchestrator addendum: approval and mechanical freeze completed

Sky Cao subsequently said "Ok, I approve" and authorized posting the approval record.
A-006 is recorded in `RULINGS.md`, with the exact renamed candidate reproduced in
[issue #9](https://github.com/skycao/SYMH_global_Lean/issues/9) and the
[approval comment](https://github.com/skycao/SYMH_global_Lean/issues/9#issuecomment-6878581154)
by `skycao`. Posted candidate verified byte-for-byte against sha256 `6c38d6ab…8f4e`.

Five whole-file SEALED definition anchors were created, with declaration blocks and shared
variables verbatim. Reduction reproduces the approved candidate's full hash. Narrowed imports
and explicit entrywise matrix-norm scopes were checked by targeted builds; ABI hashes computed
twice and identical. Manifest registers transitive frozen dependency closures; root exports all
five definitions. All pre-existing manifest entries and frozen files remain unchanged.

Verification: `scripts/check_all.sh` → CHECK-ALL OK (all success markers, standard axioms
only, 49 per-module replays); `scripts/kernel_replay.sh --full` → KERNEL-REPLAY OK
(fresh root closure covers all 50 project modules); reviewed source graph gate exit 0.
These are orchestrator integration checks, not a new independent audit or a source-theorem
proof claim. At completion of these checks, changes were uncommitted and unpushed;
subsequent landing authorization and status are recorded separately in the project ledgers.
