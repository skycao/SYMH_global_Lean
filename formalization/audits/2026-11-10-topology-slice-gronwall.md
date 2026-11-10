# Slice topology review: `lemma:gronwall` (2026-11-10)

Reviewer: `slice-review/opus-1` (fresh Opus 5.5 subagent; not the extractor/writer).
Spans re-read: Yang-Mills_Global.tex L3400–3600 (close reading L3549–3566);
pinned blob `git show 54eeb35:Yang-Mills_Global.tex` hash verified; whole-file,
`Library.bib`, `.bbl` grep for Gronwall/Grönwall/Bellman (no proof, no citation;
other occurrences are consumers L4059, L4256, L4631 or notation).

Verdicts:

    NODE lemma:gronwall: PASS
    NODE lemma:gronwall#omitted-proof: PASS
    ITEM inv:lemma:gronwall: PASS
    ITEM inv:lemma:gronwall#proof-region: PASS

Key judgements: `step` + `SOURCE_GAP` is the correct model (no bib key exists,
so `external` would invent a citation; a dependency-free root would hide the
gap); locators exact; frozen identity (manifest sha256 `aed74cc5…`, anchor
`gronwall_v1`, export, contract, ABI `ad70d845…`) matches; source-statement
fields reconstructed independently and match; coverage complete for the slice.

Optional fixes 1–4 applied verbatim by the writer (self-contained step fields;
NOTE without proof sketch; proof-region locator L3561–L3565; implicit-T note in
quantifiers). Item 5 (later slice): at L4631 the consumer supplies "f ∈ L^∞" via
uncited "classical short-time heat kernel estimates" → model as SOURCE_GAP
application there; L4256 applies the lemma inside a proof sketch → premise check.
