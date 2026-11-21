# Short-time rough covariant remainder and comparison

2026-11-21. Issue #102. Pinned source `Yang-Mills_Global.tex` at `54eeb35`, L6397–6416 and R-022.

| Implementation | SHA-256 | Independent source review |
| --- | --- | --- |
| `YMFlow/RoughBackgroundCovariantSmoothing.lean` | `5ee6a111059ff69cb9390ff14c44f3762693376a3bf4e9758463a421ec30dd9d` | Claude Opus `4411aeca-076b-4793-a09f-947e93d1fb0a`, PASS |
| `YMFlow/RoughBackgroundCovariantRemainder.lean` | `28e9f060a5540e417d3224732eb2f73508090b1c97d6b1f3f9a16de9ae1c4ef1` | Claude Opus `64d58b1a-a7ee-4a17-b351-d8853c23305c`, scoped PASS |
| `YMFlow/RoughBackgroundCovariantComparison.lean` | `82be19916517bfd298412179bb9135ba578399fb0909ded37a48820dd932ca90` | Claude Opus `64d58b1a-a7ee-4a17-b351-d8853c23305c`, scoped PASS |

The first module gives the weighted value and covariant first jet of the genuine curvature-kernel Duhamel integral. The second constructs a short-time rough mild solution, establishes its positive-time classical PDE and identifies its difference from the frozen linear propagation as the Duhamel integral with its actual nonlinear force. The adjoint pairing on positive windows and vanishing negative Hölder trace supply the initial-face limit.

The comparison module proves the quadratic and cubic weighted rates at orders zero and one for solutions with the stated joint positive-slab C² regularity. The separate early-time Hessian integral is Bochner integrable and satisfies the initial-slab curvature-loss bound. It uses source times strictly greater than zero. The constructed solution export provides pointwise spatial C². Joint slab C² for that solution, transferring the early Hessian to the derivative of the remainder, the late-window estimate and lifespan extension are separate obligations.

All three focused builds and 26 exact importing checks passed. Axiom output used only `propext`, `Classical.choice`, and `Quot.sound`. The source review did not exercise Lean or the full transitive quarantine checks. The combined landing gate will check the latter.
