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

The mild solution restarts at a positive time by the flat heat semigroup law.
Differentiating in space via integration by parts gives the linear drift
equation for each actual spatial derivative. The short-slab fixed point and
uniqueness identify those derivatives with the improved jet paths. Compatibility
on overlapping slabs gives continuous second derivatives and a continuous
norm-valued Laplacian on the positive tail. The time-derivative theorem then
gives the actual background DeTurck equation through the terminal face, with
the same little negative Hölder trace at time zero.

The 6677-job focused build and 32 exact importing checks passed using only
`propext`, `Classical.choice`, and `Quot.sound`. Higher spatial regularity and
the quantitative weighted bounds remain tracked in #102.
