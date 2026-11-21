# A-008 rough covariant heat propagation seal audit

The independent Claude Opus seal review `84fe6bb0-1a2b-4f94-8874-92ff999968e4` passed for both approved declarations. Independent component reviews `3432543f-310d-44ea-b51f-538b18bd6d36`, `ad6c5b91-a166-4944-bdab-f5ce510bc15d` and `a7c295a0-46b6-4479-b3ae-9d7b7c4a2e85` checked the coefficient bounds, existence with the correct trace, and uniqueness in the full frozen class.

| Audited file under `mathlib_project/` | SHA-256 |
| --- | --- |
| `YangMillsGlobal/Frozen/Heat/ExistsUniqueCovHeatPropagation.lean` | `6ec717e15760811557dca3757332e2d9512534eaafff4da701419479a45c9418` |
| `YangMillsGlobal/Frozen/Heat/ExistsUniqueCovHeatPropagationCurv.lean` | `69929cbc73f7162c5130deff2ff5fa94904c49fc5d1d81bfdc6dbed7c810c554` |
| `YangMillsGlobal/Proofs/Heat/ExistsUniqueCovHeatPropagation.lean` | `23507c16d327a62b4acc1f3fc1929f0a027f20682dfd80d38c0a8edf4e44bee5` |
| `YangMillsGlobal/Proofs/Heat/ExistsUniqueCovHeatPropagationCurv.lean` | `e437952ba2fd2de5831a4252b54d353bbe5a26a41920b6e0dccc9aaa07e6de3d` |
| `frozen-anchors.json` | `547f7b766f9f83d400985d5a75fe9ac9b06cf7c823c68d1df152793ae01c20d1` |

Both prefixes, suffixes, approval records, ABI fields and definition closures match A-008. The anchor bodies apply their registered providers with all explicit arguments. The root exports the two anchors. The reviewed graph records the manifest digest.

The pinned source is TeX L6229–6243 and R-021. The short weighted Volterra construction uses the actual Fourier evolution of the little negative Hölder datum. Its correction tends to zero in the required trace, and positive-slab propagation extends the solution smoothly through the terminal face for every `T > 0`. Uniqueness uses the trace and weighted supremum bound of any two frozen witnesses. The scalar carrier uses `ρ_*`, and the curved carrier uses the bracket on one-forms and the actual curvature potential.

The approved background trace remains part of both theorem signatures. The coefficient argument uses the Yang–Mills evolution and weighted covariant-divergence estimate, and the curved proof also uses the weighted curvature estimate. The full report and exact importing checks belong to the landing for [#89](https://github.com/skycao/SYMH_global_Lean/issues/89).
