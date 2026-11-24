# Audit: guard masker fix (#96)

Independent audits (Claude Opus 5.5 subagents, not the author) of the masking change in
`scripts/check_frozen_anchors.py` and `scripts/check_lean_modules.py` on
`work/96-guard-masker-fix`.

- First audit (of `0f94ed8`): two regressions. A1: a `!`/`?` run before `'"'` could hide a
  later `sorry`. A2: `\u` must take exactly four hex digits. Both are fixed in `e26c30e`, with
  mutation cases.
- Delta audit (of `518cd9b..e26c30e`), below: **PASS WITH NOTES**. Its finding 3 lists older
  masking gaps that this change does not introduce: raw strings, `'"'` inside interpolated
  strings, `«…»` identifiers, and a spurious `"""` branch. Lean's own sorry warnings and the axiom
  audit still cover them in compiled code. They are left for a follow-up issue.

---

# Audit: guard masker change `518cd9b..e26c30e` (branch `work/96-guard-masker-fix`)

Auditor: independent Claude subagent (not the author). Nothing in any repository was edited.
Probes ran only on scratch copies of the scripts. No Lean process was run.

## Verdict: PASS WITH NOTES

The delta introduces no false negative that I could construct for realistic Lean code. On every
probe it strictly improves on both the base version (`518cd9b`) and the intermediate version
(`0f94ed8`). The two scripts now share an identical character-literal decision. The new mutation
cases are discriminating, and the stale case was repaired correctly. Several false-negative
classes remain, but all of them predate this change. They are listed below as notes for a
follow-up.

## Evidence

- `python3 scripts/test_guards.py` in `SYMH_verify2/mathlib_project` at `e26c30e` (clean tree):
  `GUARD-TESTS OK (53 cases)`, exit 0.
- `lint_forbidden.py`: `FORBIDDEN-LINT OK (750 files)`. `check_lean_modules.py`: exit 0.
  `check_frozen_anchors.py --root . --manifest frozen-anchors.json`: `FROZEN-ANCHOR GUARD OK`.
- `opens_char_literal` in the two scripts has identical bytecode, constants (apart from the
  docstring) and names, and `CHAR_LITERAL` has the same pattern in both.
- A comparison of old and new masks over all 750 repository `.lean` files, for both scripts:
  - `check_frozen_anchors` now exposes code in 85 files. These are the regions the old
    `∑'`/`∏'` bug had hidden, and all 3 linters still pass on them.
  - It hides newly in only 3 files, and only comment prose (for example `` `p'` `` and
    `‖∑' vᵢ‖ₑ` inside comments). The old masker had lost sync there and exposed comment text.
  - `check_lean_modules`: no change on repository files.
  - On repository files, the new masks of the two scripts agree on every non-space character.

## Probe results (the new version shows `theorem t` and `sorry` unless noted)

Correct: `h'`, `foo!`, `bar?`, `x'!`, `get!'`, `'a'`, `'\n'`, `'\x41'`, `'α'`, `'α'`,
`'\''`, `'"'`, `'\"'`, `'\\'`, `'-'`, `'/'`, a literal at the start of the file, `∑' n`,
`∑'n`, `∏'`, `∑' …, '"'`, `!'"'`, `?'"'`, `(!'"')`, `h!'"x"`, `f'`, `f''`, `f '' s`,
`(f '' s, 'a')`, `f ⁻¹' s`, `"a \" b"`, `"don't"`, `"a\\"`, `/- /- -/ sorry -/`,
`/-- ' " -/`, `-- it's "x`, `` `h' ``, `(2,'"')`, `'a'sorry`.
- The base version hid the code after `∑'`, `∏'` and `h!'"x"` (in `check_frozen_anchors`), and
  after `!'"'` (in `check_lean_modules`).
- The intermediate version `0f94ed8` hid the code after `!'"'` and `?'"'` in both scripts.
  That is audit finding A1, now fixed.

## Findings

1. **No delta-introduced false negative (FAIL-level: none).** The new rule refuses to open a
   literal only when the character before the `'` (or before a run of `!`/`?` ahead of it) is
   alphanumeric, `_` or `'`. Under the pinned lexer (`tokenFnAux` / `isIdRest`), that `'` belongs
   to an identifier in every realistic case, so Lean does not open a literal there either. The
   only divergences I found need contrived adjacency that does not occur in real code:
   - a number or a `λ`/`Π`/`Σ` token directly followed by `'"'` (`0'"'`, `λ'"' => …`);
   - two juxtaposed char literals `'a''"'`, which ordinary application rejects because it needs
     whitespace.

   All of these behave the same in the base version.
2. **False positives (notes only).** The masker opens a 3-character literal at a `'` that is
   really the end of a multi-character token (`∑'x'`, `∑'"'`). The blanked span holds one
   character and can never contain a keyword. In the `∑'"'` case the scan is more conservative
   than Lean, not less. Python's `isalnum` accepts `²` and `ᶜ` but rejects the Lean letter-like
   symbols `℘` and `℃`. All of these are harmless or contrived.
3. **Remaining false negatives, all pre-existing (unchanged by the delta; recommend a follow-up
   issue):**
   - (a) Raw strings: `r"\"` and `r#"a"b"#` lose string parity, so the next `theorem … := sorry`
     is hidden in both scripts.
   - (b) A char literal `'"'` inside a string interpolation, as in `s!"{'"'}"`: hidden in both
     scripts.
   - (c) An escaped identifier containing a quote, such as `def «a "»`: hidden in both scripts.
     A `«/-»` identifier would open a fake block comment in the same way.
   - (d) Only in `check_frozen_anchors` (and so in `lint_forbidden`): the `"""` triple-string
     branch. Lean 4 has no triple-quoted strings, so `"""a" (sorry) "x"""` lexes in Lean as
     `""`, `"a"`, `sorry`, `"x"`, `""`, but the guard masks all of it. `check_lean_modules` sees
     the `sorry`.

   Lean's own sorry warning and the axiom audit or kernel replay in `check_all.sh` still catch
   (a) to (d) in compiled declarations. The masker is a defense-in-depth layer.
4. **Masking parity between the scripts.** The character-literal decision is identical in both
   scripts. Two differences predate the delta and do not involve the literal logic:
   - `check_lean_modules` skips char literals without blanking them, which is harmless because
     the content is a single character;
   - only `check_frozen_anchors` has the `"""` branch (finding 3(d)).
5. **Mutation cases.** Each case tests what it claims. Run against the older checkers:
   - On the base checkers, "sorry/native_decide between two tsum notations" and "sealed export
     after a tsum notation is found" are BAD. The sealed-export case fails because
     "SEALED implementation export is not declared exactly once".
   - On `0f94ed8`, the two "after a bang and a quote char literal" cases are BAD.
   - All of these are ok at `e26c30e`.
   - The quote-literal cases and "char literals and tsum, no forbidden token" are regression and
     false-positive guards: they pass on every version.
   - Gap: the suite runs only `check_frozen_anchors` and `lint_forbidden`. The mirrored change in
     `check_lean_modules.py` is not exercised by any mutation case, so it rests on this audit's
     bytecode comparison and probes.
6. **Repaired stale case: a correct repair, not a weakening.**
   - On the current tree, dropping `ERealExp` from the draft-mode root alone is accepted by the
     guard. The old case was therefore stale, because
     `YangMillsGlobal/Analysis/IntegralGronwall.lean`, which is in the root closure, imports
     `ERealExp` directly.
   - With both imports dropped, the guard rejects for the intended reason:
     "DRAFT_SORRY anchor imports …ERealExp, which is not in the [root closure]".
   - `IntegralGronwall.lean` is not frozen and is not in any `definition_closure`, so the edit
     causes no hash drift.
   - One weakness: the case depends on the current set of modules importing `ERealExp`. A future
     module that imports it would make the case stale again silently. A more robust option would
     strip the import from every non-frozen module in the copy.

Probe files live in the session scratchpad (`guardprobe/`) and were deleted after the audit.
