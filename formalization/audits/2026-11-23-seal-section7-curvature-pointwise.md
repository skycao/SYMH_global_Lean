# Seal audit for the §7 pointwise curvature bound

The frozen A-019 declaration at `YangMillsGlobal.Section7Draft.curvature_pointwise_in_time_bound`
states the estimate in TeX L8414–8432. The seal changes its registered proof
region to the provider from Bjoern Bringmann's submitted head
`a685a522b9f42c4b75cab05e4447576e3f5b1336`. The manifest retains its exact
statement ABI and both frozen text hashes. [Provider PR](https://github.com/skycao/SYMH_global_Lean/pull/413)

The independent source review passed. For `k = 0`, the provider uses the
order-zero curvature norm with the exact time factor. For `k ≥ 1`, it
evaluates the covariant heat energy estimate on `[t/2,t]`, uses the
two-dimensional curvature evolution, and bounds the ordered derivatives
on that slab by the original horizon's curvature norms. The time endpoint
uses the given within-slab regularity. The stated `T ≤ 1/128` comes from
the approved Section 7 setup, and the source constant is independent of
`t,T,B` after the setting and order are fixed.

The class-2κ helper on the same branch supplies the curvature and
covariant-divergence weights used in the linear evolution argument. The
shorter-horizon lemmas retain the dyadic floor hypothesis at the shortened
horizon. F-8c remains open for the trichotomy application.

The landing gate checks the provider against the approved type, audits the
provider and sealed wrapper's imported axioms, and replays the root closure
with the sealed anchor imported. Proof status is recorded on successful
landing.
