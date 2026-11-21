# Transport parametrix and the Mehler model

This partial delivery for [#108](https://github.com/skycao/SYMH_global_Lean/issues/108)
formalizes the transport construction, the signed cutoff product rule, and
the positive-time scalar Mehler equation in the pinned TeX.

| File | SHA-256 | Independent Claude Opus review |
| --- | --- | --- |
| `Heat/TransportParametrix.lean` | `61ef5ad35743ae70948c22874b1e41841919f1acf43781554ae3bf120ebe01e6` | `c57f02a6-7528-4bb8-9af7-e1fec013f707`, PASS |
| `Heat/RayTransport.lean` | `27386560e707357635a64d0912d4f47f43c939a0e6b068a2bf6c398456ddd298` | `c897edc3-7730-4ee6-868d-2209477e143d`, scoped PASS |
| `Heat/MehlerModel.lean` | `4836737e5d4335688318666edbce98b6bc37cbf7a2489071047fc45d55605892` | `c897edc3-7730-4ee6-868d-2209477e143d`, scoped PASS |
| `Heat/RadialTransport.lean` | `e41edf27163ac53d373d2c71ff928f1815f96aa1bab78f8770fef318c3e2808d` | `4ce39bf5-237d-45cc-bc2f-3fc06c221b7e`, scoped review |

At L3177–3260 the left transport ODE acts by minus the contraction of the
spatial connection. The chosen transport is isometric, unique, and
compatible with scaling the lag and displacement. Smooth dependence at a
positive interior lag and the ODE identify the endpoint radial derivative
on the straight lift. The minus sign cancels the plus action in the pinned
covariant derivative (L1052–1055), which is the radial cancellation at
L5193–5208. This is the short-ray ingredient for the cutoff formula.

At L5356–5459 the real Mehler formula solves its harmonic-oscillator
equation for positive time, including the zero-parameter case. The phased
function is defined with the pinned sign. The curvature action on one
forms is the signed rotation block, with its symmetry and signed
eigenvectors.

The focused builds and 34 exact importing checks passed using only the
standard Lean axioms. The full localized error estimates, distributional
trace, phased equation, and stationary comparison remain in #108.
