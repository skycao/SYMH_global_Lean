# Seal audit for the Section 7.2 Schauder estimates

[Provider PR #476](https://github.com/skycao/SYMH_global_Lean/pull/476)
supplies all eight proofs at `12de0dda174ab0ed7383cdbf103ece61d47876a5`.
[Landing PR #478](https://github.com/skycao/SYMH_global_Lean/pull/478)
contains that exact submission. Its importing probe compared each provider
type with the corresponding frozen theorem and checked their axiom dependencies.
The seal batch requires the verified landing and rechecks the resulting wrappers.

A-021 approves four unweighted and four weighted declarations. The exact
types and source interpretations are recorded in the
[independent statement audit](2026-11-23-sec7-schauder-exact-frozen-statement-audit.md).
Independent proof review `b798c42c-925a-4d03-b4f2-d6c97dc9868b` checked
the two kernel choices, the order of constants, the time and Hölder norms,
and the bilinear terms against TeX L8380–8612 and L8620–8700.

The proof uses a direct Hölder increment of the time primitive in the negative
regularity range. The lower endpoint is controlled before taking the limit in
the time integration by parts. The weighted proof uses a whole-slice
representative and sums the dyadic remainder. Both fit the approved statements.

The wrapper bodies call their registered providers with `S`. The eight
declaration types, frozen text hashes, and definition closures retain their
approved values. The seal adds the eight frozen imports to the root library.
