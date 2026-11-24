# Seal audit for the Section 7 mixed kernel estimates

[Provider PR #474](https://github.com/skycao/SYMH_global_Lean/pull/474)
submitted both proofs at `e27759d4b1afeecc979f3772e1c7447482155506`.
They landed in `0d52bd321db091c2e3c7a094420bbec2e250fefc` after the
exact combined tree passed the landing gate. The importing probe checked the
two provider types against their frozen statements and checked the providers'
axiom dependencies.

A-020 approves `qB_mixed_all_derivatives_no_s_v1` and
`qB_mixed_all_derivatives_with_s_v1` under R-037. The prior independent
[statement audit](2026-11-23-sec78-exact-frozen-statement-audit.md)
covers their exact types. The proof review
`68345553-571b-4099-ab13-2e29d0defa23` checked the submitted head against
TeX L8441–8449 and L8451–8458. The separate seal review
`8f0a8600-9387-4b74-8cd9-d47bb640a511` checked the approved ABI, the
registration, the source interpretation, and the application of both providers
to `S`.

Both proofs use positive source times and the ordered covariant words.
The unlocalized, dyadic, and mollified rows retain the Gaussian rates and the
curvature factors. The second estimate adds the source time letter and the
corresponding parabolic derivative weights. The internal mixed-row bound
applies on a wider range of positive dyadic frequencies and specializes to
the frozen range.

The wrappers use the registered providers and preserve the statement ABI
and frozen prefix and suffix. The combined gate checks both wrappers in
the root import closure and prints their axiom dependencies.
