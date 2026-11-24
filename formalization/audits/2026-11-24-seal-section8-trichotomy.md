# Section 8.4 trichotomy seals

The two anchors use the existing A-020 approval and R-037. The approved source
ranges are TeX L10134–10137 for `trichotomy_two_v1` and L10137–10140 for
`trichotomy_three_v1`. [Submitted providers](https://github.com/skycao/SYMH_global_Lean/pull/482)
at `accb12dea7cbc28946858a729010ab84f0777934` supply both proofs.

Independent source reviews checked the quantifier order, the shared integrability
premises, the finite and infinite cases, and the dyadic exponent gains. For e2,
the proof constructs a comparable shorter interval that retains all three
frequency floors. The joint, divergence, and high-low branches then use the
Section 7 estimates. For e3, the two dyadic orders are handled before the
sector-specific exponent closure. The combined kernel uses the curvature-free
operator and the scalar propagator.

The importing probe for #482 checked the two provider types against the
approved declarations at both universes. All twenty new declarations use only
`propext`, `Classical.choice`, and `Quot.sound`. The seal applies the registered
providers inside the proof markers and adds both exports to the root module.
