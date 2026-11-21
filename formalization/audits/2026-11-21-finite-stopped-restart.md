# Finite stopped restart

This partial delivery for [#100](https://github.com/skycao/SYMH_global_Lean/issues/100)
formalizes the elapsed-time algebra and stopping-time step in the ordinary
iteration of the pinned TeX, L13618–13713.

`Global/RestartEndpoints.lean` has SHA-256 `cc61b3080215d3b88291c1d69c455c007e43ae6ef145206b6ba8ddc84a4fd67c`.
Independent Claude Opus source review `50773d88-c4ae-4bc3-b331-dab947d179a6`
passed, followed by verification `3deb72d6-e541-4b55-b29e-e23eba39fd90` of
the removal of trailing spaces on two lines. The final bytes were built and
checked again.

The shifted noise composed at two elapsed times agrees pathwise with the
single shift at their sum, including the infinite-time convention. The
finite endpoints accumulate the certified durations and are stopping times
when each duration is a stopping time on its elapsed filtration. That
filtration inherits right continuity from the original filtration, so the
existing certified lifetime is a stopping time for the elapsed clock. The
shifted noise is measurable on its elapsed filtration at each fixed time.

`Global/MeasurableRestartState.lean` has SHA-256
`d55ccc99c115d4902f763dd3f783357b3cc6c17ad0c41b990a237df2756cc4ad`.
Independent source review `8a4fa43b-132f-4f19-912f-e3dd415685ae` passed
for these ordinary restart ingredients. A strict-causal duration is read
from the clipped tested noise before its endpoint. A measurable causal
state update then gives measurability of the actual composed state in the
new stopped history, and induction gives the finite state chain.

Both focused builds and all 20 exact importing checks passed with only
the standard Lean axioms. Applying the composition theorem to the
source's admissible local solution and gluing it globally remains in #100.
