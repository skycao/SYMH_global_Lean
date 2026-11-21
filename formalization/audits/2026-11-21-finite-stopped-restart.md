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

The 6519-job focused build and all nine exact importing checks passed.
The declarations use only the standard Lean axioms. Construction of the
source's admissible restart states and their global gluing remains in #100.
