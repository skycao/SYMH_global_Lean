# Findings ledger (candidate source errata, ambiguities, deviations)

Each entry: ID, pinned location, quoted text, evidence, status
(`OPEN` / `CONFIRMED_ERRATUM` / `NOT_AN_ERROR` / `AUTHOR_RULED`).
Repairs of the project's own Lean statements are not errata.

## F-001 — Time-zero regularity in the modified solution norm

**NOT_AN_ERROR** in the paper. In the pinned source `54eeb35`, Definition
`local:def-modified-solution-space` (L8271–8281) begins “Let $\alpha \in (-1,0)$.”
All the time regularity exponents in its supremum are then negative, so only
the primitive branch of `timeRegLrENorm` is used.

The docstring in `YangMillsGlobal/Frozen/Local/ModSolBlockNorm.lean` (L33–41)
says that the norm is “junk-safe for every α.” Björn reported a failure of
subadditivity at α = 0. At that exponent the supremum also
includes the time-zero value of each derivative word. Smoothness on `Ioc 0 T`
does not control the spatial derivatives of the value at time zero. Two
fields supported at time zero can each fail spatial differentiability at a
point while their sum is smooth and has a nonzero derivative there. The
totalized derivative therefore cannot be used as a linear operation at that
endpoint under the positive-time smoothness hypothesis alone.

Björn Bringmann confirmed that the §§7–8 uses concern the negative exponents
of the modified solution spaces. The frozen declaration stays as approved.
The #105 norm algebra uses the negative-exponent range for source
consumers. [Author confirmation and counterexample](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7091880564)

## F-002 — Internal bound for the propagated jump term

**OPEN** for implementation. In the pinned source `54eeb35`,
`e:vh_mod_3` (L12616–12626) treats the propagated jump
$e^{(t-\sigma)\Delta_B}J_\sigma$. The printed final bound includes
$(1+\mathcal F_{\sigma,0})^2$ and $\sigma^{1-\kappa}$.

For the translated slab beginning at $a$, Björn Bringmann confirmed the
stronger internal bound with the first factor omitted and the second
replaced by $(\sigma-a)^{1-\kappa}$. Issue #107 will derive the duality step
from the expectation identity and density and use the internal estimate to
derive the approved conclusion. [Author confirmation](https://github.com/skycao/SYMH_global_Lean/issues/107#issuecomment-7091880876)
