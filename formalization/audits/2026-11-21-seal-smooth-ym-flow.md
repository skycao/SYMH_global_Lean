# A-010 smooth Yang–Mills flow seal audit

Independent Claude Opus review `dc07ae17-3b4c-4d69-81b0-afb18b3783e0` checked the provider from [PR #144](https://github.com/skycao/SYMH_global_Lean/pull/144) and identified a duplicate export when imported with the covariant heat kernel. [PR #149](https://github.com/skycao/SYMH_global_Lean/pull/149) shares the torus spatial derivative and its projection identity from the torus C¹ module. Independent Claude Opus review `b95c15a3-d18f-4ff2-8a22-d96df758c24b` confirmed the definitions and public interfaces.

The final independent seal review `9f841454-e8ed-425d-9000-e17f1ed090ce` passed on the fully qualified provider application.

| Audited file | SHA-256 |
| --- | --- |
| `Frozen/Initial/ExistsUniqueSmoothYMFlowFrom.lean` | `53b313b55e84612f2dbee6b44315e6e2b7535698b60c82abda0e379e29690c91` |
| `Proofs/Initial/ExistsUniqueSmoothYMFlowFrom.lean` | `a3fb0328622c7144ed391ccf2fe11aaa11d313bc30a782d0ffc9cac9b8e4e1d2` |
| `frozen-anchors.json` | `466de8b59134ace77e14d80288f334f66dcbe8d984627134c4db02534b3a4077` |

The frozen theorem prefix, suffix, ABI field, definition closure and A-010 approval text match the approved version. The manifest changes the status of this anchor to `SEALED`, the root exports it, and the reviewed graph carries the manifest digest. The mathematical source is the pinned TeX L1095–1099 and L1976–1997. The provider gives local DeTurck existence, global continuation and uniqueness for the actual `IsSmoothYMFlowFrom` predicate. It includes the initial value and smoothness at time zero, and uniqueness at every nonnegative time. The provider import closure contains no draft theorem.

[PR #142](https://github.com/skycao/SYMH_global_Lean/pull/142) records the exact type, axiom output, and landing gate for the seal. Initial-class uniqueness remains in [#44](https://github.com/skycao/SYMH_global_Lean/issues/44).
