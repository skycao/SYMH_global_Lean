# Shared norms and parameters freeze audit

Bjoern Bringmann approved `SharedNorms.lean.txt` revision 3 with SHA-256
`9e8c959b3f188e185c13a3586330f766df3ba65f4c320f19933db44669643b1f`.
The same comment records decisions 1–20 about the definitions and their use.
[Author trace](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7084245436)

The source review paired each declaration with a specific range in the pinned
`Yang-Mills_Global.tex`. The curvature review checked the powers on the lag and
space weights, the sum over ordered coordinate words, the norm nesting, and the
Grönwall loss. The local-space review checked the cutoff, reference-time flows,
and the Y-valued carriers and equivariance. The review also records the order of
quantifiers for downstream uses of the threshold `C₀`.

Each of the 47 approved declaration blocks matches the candidate byte for byte
after removing its file header. The split has nine `Params`, nine `CurvNorm`, and
29 `Local` modules. The two derivative-word definitions formerly exported from
`Heat.IteratedCovariantKernelGradients` move into `Frozen/CurvNorm` and keep the old
import path through public re-exports. The independent import review traced all
47 definitions from the 21 build targets and checked the existing consumers of
the relocated declarations.

The registration review checked manifest keys, approval provenance, source-group
uniqueness, transitive definition dependencies, root imports, and the reviewed
graph's manifest pin. The graph points to the generated manifest digest.

The 21 targeted builds passed. A comparison of the 47 imported explicit types
reproduced every ABI hash. The imported definition bodies match the approved
candidate after normalizing display formatting and names for Lean-generated
proof arguments. The manifest's definition closures use the imported reports.
The two legacy names resolve when importing only the existing heat module.
The re-export probe also checked the derivative-word enumerations at lengths
zero and two. All 47 axiom reports use only standard axioms. The landing PR
records the reviewed graph, full build, and kernel replay for its tested revision.
