# Positive-time classical background DeTurck solution

This partial delivery for [#102](https://github.com/skycao/SYMH_global_Lean/issues/102)
upgrades the actual weighted background mild solution landed in
[#151](https://github.com/skycao/SYMH_global_Lean/pull/151). The pinned TeX
source is the background equation and local construction at L6367–6499.

| File | SHA-256 | Independent Claude Opus review |
| --- | --- | --- |
| `YMFlow/RoughBackgroundRegularity.lean` | `bc394263fb2b2a5e7a87a12133e9d32679e22a16d54b39af301a1fd59c048ced` | `456361ba-324c-4d70-8465-fd8e997dcde4`, PASS |
| `YMFlow/RoughBackgroundLinearGain.lean` | `cb06def6d7f97f89ac77b916b201fe8ccb65fe727be58a15e52c75dc2da7f406` | `99bdbe99-4d8a-4cd0-9284-0a3b25e5446b`, PASS for the short-slab first-jet gain |
| `YMFlow/RoughBackgroundClassical.lean` | `3f0c15beb3c6017f113cf55e25327dc168a264d5ce621d90da0fdfa45810d888` | `4e14c9d7-b3ce-48fe-9463-80af8d62e13b`, PASS for the actual positive-time classical upgrade |
| `YMFlow/RoughBackgroundWeightedForce.lean` | `60ff2b1e3c7d05ac797d1c1dec9cd5588e26cf072590bcd59f2cff9911d5a209` | `2489cc87-2197-486a-af91-ded0145d1a14`, PASS for the actual weighted force estimate |

The mild solution restarts at a positive time by the flat heat semigroup law.
Differentiating in space via integration by parts gives the linear drift
equation for each actual spatial derivative. The short-slab fixed point and
uniqueness identify those derivatives with the improved jet paths. Compatibility
on overlapping slabs gives continuous second derivatives and a continuous
norm-valued Laplacian on the positive tail. The time-derivative theorem then
gives the actual background DeTurck equation through the terminal face, with
the same little negative Hölder trace at time zero.

The weighted force theorem proves integrability and estimates all five terms
of the actual background forcing norm at TeX L6414–6430. It is uniform where
the intermediate time in the Volterra terms ranges through the closed slab
and gives the quadratic and cubic time gains after multiplication by
`t^(κ/2)`.

The focused builds and 38 exact importing checks passed using only
`propext`, `Classical.choice`, and `Quot.sound`. Higher spatial regularity and
the weighted covariant remainder comparison remain tracked in #102.
