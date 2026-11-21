# A-008 covariant heat kernel seal audit

Independent Claude Opus seal review `74b6243f-daee-433a-aeba-77553862519e` returned **PASS WITH NOTES** on the two approved statements. The comparison parent was `21826122143b63184e85c6874ef0f22677a4c046`. The separately reviewed joint-smoothness argument and the exact wrapper checks cover the implementation that the root imports.

| Audited file | SHA-256 |
| --- | --- |
| `Frozen/Heat/ExistsUniqueCovHeatKernel.lean` | `16fa4aac2902b8e2b77438bf34e4cc20ca6b683180e4067d2574217e5477f964` |
| `Frozen/Heat/ExistsUniqueCovHeatKernelCurv.lean` | `e91dafd7bf7a06d8e1ca99d3014780cd5cbd1e506493d51e1f1d77f2df2b6f09` |
| `Proofs/Heat/ExistsUniqueCovHeatKernel.lean` | `ca07727e434373d95305b2fb9d3a027ea36b388b836fee0a359218da7c4f12fb` |
| `Proofs/Heat/ExistsUniqueCovHeatKernelCurv.lean` | `011905b9776950f9abb1bde7d79f2cef09f0f8a09ad34f2ab373c2774b7d9470` |
| `Heat/CovariantKernelExistence.lean` | `89887f5ef1b758e5855ce38167aa33b92154714cee25107e3a2625cc22786f3a` |
| `Heat/PositiveTimeEvolutionKernelSmooth.lean` | `6c7254c20027e576c97fc5acdfcb60ceda66aa00c6e3fdc49f3dbee6d9d50eba` |
| `frozen-anchors.json` | `747ef839aefcffa45f3f15df32063f668bee075347a78c865143bc5cfb65828e` |

Both theorem prefixes, suffixes, approval records, ABI fields and definition closures match the approved versions. Each proof body applies its registered provider, and the root exports both anchors. The reviewed graph carries the updated manifest digest.

The source is TeX L1440–1465 in the pinned blob `54eeb35`. R-021 fixes source and target as `(s,y)` and `(t,x)`, with `0 < s < t ≤ T`. The proof uses the normalized semigroup kernel with the prescribed smooth datum at `s`, the classical equation at interior times, and the torus integral over the source variable. The scalar carrier uses `ρ_*`. The curved carrier uses the approved adjoint one-form space and the exact `covLapCurv` potential. Uniqueness is on the approved domain. The dependencies reach the existing smooth evolution and uniqueness results with no draft anchor in their import closure.

The audit notes that A-008 retains the Yang–Mills background premise and uses the adjoint one-form carrier for the curved theorem. The construction works for any positive `T`, includes the terminal face, and retains the explicit `0 < T` binder. The frozen rough-propagation theorems are tracked in #89.
