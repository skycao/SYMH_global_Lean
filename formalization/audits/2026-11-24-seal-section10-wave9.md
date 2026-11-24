# Seal audit for the §10 stochastic estimates

This audit is bound to Bjoern Bringmann’s submitted head
`6af6a66ae5c104bf7d01b2b9934575660944e252` and the ten frozen A-018
declarations. The candidate fills their registered proof regions using
the exact providers and adds the exports to the root module.
[Provider PR](https://github.com/skycao/SYMH_global_Lean/pull/436)

The submitted follow-up `b0a9af98f15c389d30bab7ad8ae7411880e5c463` changes
only docstrings in `CurlSquareDualityBound.lean` and `RefinedUhL2Forcing.lean`.
The integration includes that revision. The proof and statement audits
apply to the unchanged declarations.

- The three forced-response bounds use the stated L² forcing and
  positive-time evolution. The first proof gets the unit L² norm from
  the iterated integral. The derivative estimates treat the singular
  source endpoint through positive-window approximation and use the
  flat weighted energy bound where required.
- The curl-square expectation proof uses the dual norm and the actual
  forcing estimate. The smooth identity, cross-term expansion, and
  Higgs cross-term estimate keep the stated background split and time
  windows and use the pinned flat kernel and noise conventions.
- The decay, curl-square, and centered curl-square fluctuation
  estimates use the established moment and conditional-centering
  identities. The strict time ordering preserves the stated lag
  factors and all constants keep their approved quantifier order.

Independent Claude Opus reviews passed for the three response proofs
(`03a602b8-c12b-44b3-9fb4-3ab04dcdb5b4`), four expectation and cross-term
proofs (`1d1b7765-7321-4747-bfb5-8df407a23c4a`), and three fluctuation
proofs (`4d061235-0b68-4424-ab3e-b67abc673170`). Some provider
docstrings retain descriptions from the draft period. The seal keeps
the approved statement bytes and ABI. The exact exporting probes check
the ten pairs and the landing gate replays the kernel with the added
root imports.
