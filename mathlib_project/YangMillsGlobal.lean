module

public import YangMillsGlobal.Frozen.Prelim.Gronwall
public import YangMillsGlobal.Frozen.Prelim.SupermartingaleZ

/-!
# Formalization of "Yang–Mills–Higgs: global" (`Yang-Mills_Global.tex`)

Root module of the campaign library. It imports only production modules:
never a `DRAFT_SORRY` frozen anchor or a quarantined provider (see
`../AGENTS.md` and `frozen-anchors.json`).

## Proved (sealed, two-key) exports re-exported here

- `YangMillsGlobal.gronwall` (`lemma:gronwall`, anchor `gronwall_v1`)
- `YangMillsGlobal.supermartingale_Z_bound` (`prelim:lem-Z-supermartingale-bound`,
  anchor `supermartingale_Z_bound_v1`)
-/
