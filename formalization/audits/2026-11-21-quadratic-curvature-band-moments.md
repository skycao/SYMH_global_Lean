# Quadratic and cubic curvature band moments

This partial delivery for [#106](https://github.com/skycao/SYMH_global_Lean/issues/106)
uses the actual lag-localized curvature kernel and the same cylindrical Wiener
process as the linear band construction in [#152](https://github.com/skycao/SYMH_global_Lean/pull/152).
The source is the pinned TeX, in particular the definition of the linear block
at L1886, the band convention at L2485–2487, and the quadratic and cubic
moments at L10995–11002.

| File | SHA-256 | Independent Claude Opus review |
| --- | --- | --- |
| `Stochastic/ResonantObjects.lean` | `750a892543c1ecb277cb0c99e6cf4bd0d13a8553923d464e207d8ee2da337d13` | `6d2eccda-1b49-47ac-9a87-d6c8983b6a32`, PASS |
| `Stochastic/QuadraticBandMoments.lean` | `65b07367d1949e566f9878783c3baec07342b4a6a4af6c4b9e96a4bb27ed40c7` | `d5bc28a1-855a-4d05-a11d-22967d1954c2`, PASS for the tested curvature second moments |
| `Stochastic/CubicBandMoments.lean` | `252e24db25edef431d6d726779eb36911afc13ce8137fc98b307ce4e35e149a4` | `74360271-2eec-4bf2-9917-2eb4b18e96ed`, PASS for the tested curvature second moments |

The covariance starts from the exact four-factor identity for cylindrical
integrals. Centering subtracts the within-time pairing and leaves both cross
pairings. The lag support yields a zero covariance when the two times are
separated by more than `R = 16 min(N₀⁻², N₁⁻²)`. The fixed-interval second
moment involves the ordinary sample integral of the jointly measurable
centered product and is bounded by `Δ min(Δ, 2R) M`, where `Δ` is the interval
length and `M` is the bound from the actual kernel rows.

The cubic covariance is the sum of the six pairings across the two Wick
triples. The jointly measurable same-Wiener cutoff limits give the tested
raw Wick product with the three within-time contractions subtracted. Its mean
is zero, and its covariance vanishes beyond
`R = 16 min(N₀⁻², N₁⁻², N₂⁻²)`. Both fixed-point and fixed-interval second
moments retain the three test norms and the curvature dependence.

The two 6981-job focused builds and all nine exact importing checks passed.
The only axioms reported were `propext`, `Classical.choice`, and
`Quot.sound`. Higher moments, vector-valued assembly, and the scalar/Higgs
and derivative cases of the source estimates remain in #106.
