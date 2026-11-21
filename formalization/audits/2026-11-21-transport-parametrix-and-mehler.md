# Transport parametrix and the Mehler model

This partial delivery for [#108](https://github.com/skycao/SYMH_global_Lean/issues/108)
formalizes the transport construction, the signed cutoff product rule, and
the positive-time scalar Mehler equation in the pinned TeX.

| File | SHA-256 | Independent Claude Opus review |
| --- | --- | --- |
| `Heat/TransportParametrix.lean` | `61ef5ad35743ae70948c22874b1e41841919f1acf43781554ae3bf120ebe01e6` | `c57f02a6-7528-4bb8-9af7-e1fec013f707`, PASS |
| `Heat/RayTransport.lean` | `27386560e707357635a64d0912d4f47f43c939a0e6b068a2bf6c398456ddd298` | `c897edc3-7730-4ee6-868d-2209477e143d`, scoped PASS |
| `Heat/MehlerModel.lean` | `4836737e5d4335688318666edbce98b6bc37cbf7a2489071047fc45d55605892` | `c897edc3-7730-4ee6-868d-2209477e143d`, scoped PASS |
| `Heat/RadialTransport.lean` | `fe43f3d868e15ebbe1023d00761586a61bbf128157e6df6bfa90d9a52d33c65e` | `c9f8a00d-80fe-4d94-a9d8-c5077b334c9e`, PASS |
| `Heat/PhasedMehler.lean` | `8fbbd1ced43159a3204bc6a8b6f3bfcdea2dc425b8aee8076539b3b2af8c6f3a` | `9b253524-21f7-4990-a2a5-89bae37d552f`, PASS |
| `Heat/TransportInverse.lean` | `d42197f011de685cb784370d42c25a30ad51a399136ce9354461b6905e541bb3` | `9b253524-21f7-4990-a2a5-89bae37d552f`, PASS |

At L3177–3260 the left transport ODE acts by minus the contraction of the
spatial connection. The chosen transport is isometric, unique, and
compatible with scaling the lag and displacement. Smooth dependence at a
positive interior lag and the ODE identify the endpoint radial derivative
on the straight lift. Decomposing the radial direction gives the time and
covariant spatial derivative sum used at L5193–5208. The minus sign cancels
the plus action in the pinned covariant derivative (L1052–1055).
The isometry has a two-sided adjoint inverse.

At L5356–5459 the real Mehler formula solves its harmonic-oscillator
equation for positive time, including the zero-parameter case. The
complex phased function solves the positive-time angular equation, with
the phase orientation and the sign of the angular term in L5367–5377.
The curvature action on one forms is the signed rotation block, with
its symmetry and signed eigenvectors.

The focused builds and 56 exact importing checks passed using only the
standard Lean axioms. The full localized error estimates, distributional
traces, and stationary comparison remain in #108.
