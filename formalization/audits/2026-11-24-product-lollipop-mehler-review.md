# Product estimates, lollipop bounds, and Mehler kernel review

The reviews cover the exact submitted commits and compare the internal
statements with the pinned TeX. The landing report records the exact
importing type and axiom checks and the full kernel replay.

| Submission | Reviewed commit | Source |
|---|---|---|
| [#494](https://github.com/skycao/SYMH_global_Lean/pull/494) | `c2a4af8ecded11eb007626384397745742a0720b` | §7.3, TeX L8842–9180 |
| [#495](https://github.com/skycao/SYMH_global_Lean/pull/495) | `088f287fa8bf12feb40e05e17fd1fb9ef8376134` | Coordinate equation, TeX L7705–7714 |
| [#493](https://github.com/skycao/SYMH_global_Lean/pull/493) | `9ea1283d51f584207055cd6465305d2c501ec3dc` | L10841, L10891, and L11552–11659 |
| Mehler column and trace (#108) | `4774bb42f0caa3148bc375e349c6236507f641b8` | L5942–5973 |

The §7.3 review checked that the constants precede the block indices and
the data, the support-weight trades, the two Schauder routes, and the
nonnegative sums on the dyadic sectors. The per-pair results and the sector
sums can support assembly after the source-facing types have been reviewed.

The coordinate-velocity review confirmed the signs of the two covariant
equations and that both velocities are recovered on the same interior slice
with the original cutoff forcing. The limit construction still supplies the
initial trace and the remaining regularity clauses of the fixed-cutoff solution.

The lollipop review checked the fixed-terminal window subtraction and the
semigroup identity across separated terminal times. The latter applies to
a smoothed datum and its common event covers terminal space at fixed times.
The summation step needs the actual band moment bounds and cutoff
stabilization to give the linear limit.

The Mehler review checked the direction of inverse transport, the ray
curvature majorant, and the uniform Gaussian constants. The smooth
source-time-zero trace is identified by its right limit at a separated
terminal time. The transported derivative at source time zero and the
diagonal terminal-side trace are subsequent steps.
