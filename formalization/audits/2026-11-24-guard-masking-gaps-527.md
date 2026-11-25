# Audit: masking gaps in the guard and module check (#527)

This records the independent audit of job W29-J14 by a Claude Opus 5.5 subagent that did not write the change (read-only). Verdict: **PASS WITH NOTES**.

The shared masker in `scripts/check_frozen_anchors.py` is now also used by `lint_forbidden.py` and `check_lean_modules.py`. It closes the four gaps of #527:
- raw strings;
- `{…}` interpolation in `s!`/`m!`/`f!` strings;
- `«…»` identifiers;
- the spurious `"""` branch, which is removed.

The audit found no newly hidden forbidden token, and the masks of all 816 project files are unchanged. `scripts/test_guards.py` now has 69 cases. 11 of its 16 new cases detect the old bugs, and the suite now also runs `check_lean_modules.py`.

Non-blocking notes for a follow-up:
- strings interpolated without an `s!`/`m!`/`f!` prefix (`throwError "…"`, `println!`, `trace[…]`) are still treated as plain strings;
- a digit directly followed by a raw string, as in `f 2r"\"`, is still misread;
- `check_lean_modules.py` lacks the `sys.path.insert` that `lint_forbidden.py` has. It fails closed, and the form `check_all.sh` uses works.

No repository file uses any of these forms.

---

# Audit: shared guard masker (job W29-J14, issue #527)

Auditor: independent Claude subagent (Opus 5.5), not the author. No repository file was
edited. Probes ran only on copies of the scripts in `jobs/audit-J14-scratch/`. No Lean process
ran.

The audit object is the three snapshots in `jobs/snap-J14/`. They are byte-identical to the live
`mathlib_project/scripts/` copies. They are compared with `origin/main` (`d3e042c`), where these
three files equal `HEAD` (`dbe7278`). The only other script difference against `origin/main`,
`kernel_replay.sh`, is a newer upstream change and is not part of this job.

## Verdict: PASS WITH NOTES

- The new masker fixes all four items of #527: (a) raw strings, (b) `'"'` inside `s!`/`m!`/`f!`
  interpolation, (c) guillemet identifiers, and (d) the spurious `"""` branch.
- I found no regression on any re-probed earlier case.
- It gives identical masks on all 816 project `.lean` files.
- Its mutation cases are discriminating.
- The residual false negatives are all pre-existing. They lie outside the scope the issue set,
  and none occurs in the repository (finding 2).

## Evidence

- `python3 scripts/test_guards.py` (in `mathlib_project/`, live tree): `GUARD-TESTS OK (69 cases)`,
  exit 0. That is 70 `ok` lines: the as-is tree plus 69 cases, with 0 `BAD`.
- Exit codes were captured without pipes:
  - `python3 scripts/lint_forbidden.py .`: `FORBIDDEN-LINT OK (816 files)`, exit 0.
  - `python3 scripts/check_lean_modules.py`: `check_lean_modules: PASS (804 Lean files, 0
    comparator configurations)`, exit 0.
  - `python3 scripts/check_frozen_anchors.py --root . --manifest frozen-anchors.json`:
    `FROZEN-ANCHOR GUARD OK`, exit 0.
- Mask comparison of old and new (`compare.py`):
  - Over all 816 `.lean` files under `mathlib_project/` (excluding `.lake`), the old guard mask,
    the old module-checker mask and the new shared mask are identical. Old and new
    `check_lean_modules.declarations` are also identical on every file.
  - Over the full checkout (942 files, excluding `.git` and `.lake`), exactly 7 files changed,
    all in the ignored archive `.claude/local/prev-scratch/scan23/` (`Check.lean`, `Omit.lean`,
    `AuditStatements.lean`, `AuditStatements2.lean`, `Closure.lean`, `Closure2.lean`,
    `Closure3.lean`).
  - In each of the 7 files, the only change is old blank becoming visible code, namely the
    `{…}` expressions of `s!"…"` and `m!"…"` strings. Example: `IO.println s!"{t}: {ms.contains t}"`.
    Each change is correct and matches the worker's report.
- The new suite was also run against the old (`origin/main`) checkers, using a scratch tree with
  the old `check_frozen_anchors.py` and `check_lean_modules.py`:
  - All 10 new reject cases are `BAD` (accepted), and so is the accept case "modules: real
    exports after raw string" (rejected).
  - The other 5 new accept cases pass on both versions. They guard against false positives.
  - Every pre-existing case stayed `ok` as far as the run got: 56 `ok`, after which I stopped
    the run.

## Findings

1. **No false negative introduced by the change (FAIL-level: none).** I checked the new code
   against the pinned lexer: `Lean/Parser/Basic.lean` (`tokenFnAux`, `isRawStrLitStart`,
   `rawStrLitFnAux`, `identFnAux`), `Lean/Parser/StrInterpolation.lean` and
   `Init/Meta/Defs.lean` (`isLetterLike`, `isIdRest`).
   - **Raw strings.** The closing search for `"` followed by n `#` equals the
     `normalState`/`closingState` automaton, since the first such occurrence closes. The prefix
     rule rejects an `r` that continues an identifier in Lean: after an `isIdRest` character,
     after a `!`/`?` run that follows one, after `ident.` or `».`, and after a backquote.
     `IDENT_REST` equals Lean's `isLetterLike ∪ isSubScriptAlnum ∪ [A-Za-z0-9_']` exactly,
     including Latin-1 and Latin Extended-A.
   - **Interpolation.** The literal part honours `\` escapes, including `\{`. The expression part
     is masked by the main loop, so strings, char literals, comments, raw strings, guillemets
     and nested `s!` are each handled. Brace depth matches the term parser on valid code. The
     gap between `s!` and `"` may hold whitespace or comments, as Lean's token whitespace allows.
   - **Guillemets.** `«` starts an escaped identifier wherever Lean's tokenizer reaches it, and no
     Mathlib/Batteries/Aesop notation token contains `«` (grep). The contents up to the first
     `»` (`takeUntilFn`, newlines allowed) become `_`, so they are never tokens.
   - **Probes in the new version (sorry/`theorem` visible, or the contents correctly masked).**
     Every probe below was correct:
     - earlier cases: `h'`, `foo!`, `bar?`, `x'!`, `'"'`, `'\''`, `'\x41'`, `'α'`, `'α'`,
       `'\\'`, `'\"'`, `∑'`, `∏'`, `∑' …'"'`, `!'"'`, `?'"'`, `h!'"x"`, nested and doc comments,
       `-- it's "x`, `"a \" b"`, `"a\\"`, `"don't"`;
     - raw strings: `r"\"`, `r#"a"b"#`, `r##"a"#"b"##`, `r##"a"#b"##`, `r#"-- /- "#`,
       `f r "x"` (`r` as identifier), `bar"\""`, `x.r"\""`, `` `r"\"" ``, `«x».r"\""`,
       `(r"\")`, `/-x-/r"\"`, `"a"r"\"`, `?r"\"`, a multi-line raw string;
     - interpolation: `s!"{'"'}"` and its `m!`/`f!` forms, `s!"{"}"}"`, three-level nesting,
       `s!"{'{'}"`, `s!"{'}'}"`, `{ {x := 1}.x }`, `fun {α} => ({x | p x} : Set α)`, `\{`, a
       string gap `\`+newline, a space, block-comment or line-comment gap after `s!`, `--`
       inside an expression, a raw string or `«}»` inside an expression, `xs!"…"`,
       `x.s!"…"`, `{` in plain strings;
     - guillemets: `«a "»`, `«/-»`, `«--»`, `«'»`, `` `«a "» ``, a multi-line `«a\nb"»`;
     - triple quotes: the issue's exact `f """a" (sorry) "x"""`, and an unclosed `"""a"`;
     - other forbidden tokens: `native_decide` after `r#"""#`, `set_option maxHeartbeats`
       after nested interpolation, `axiom` after `«x"»`.

     Mask length and newline positions are preserved on every probe. String, raw-string,
     interpolation-literal, guillemet and comment contents holding `sorry` stay masked.
   - **Unterminated forms** (`r#"abc…`, `s!"abc…`, `«abc…`) now hide the rest of the file. The
     unterminated `«` is a new instance, since the old masker exposed its contents. Lean rejects
     all of these with a lexer error ("unterminated raw string literal" / "unterminated string
     literal" / "unterminated identifier escape"), so such a file cannot build. This is not a
     reachable false negative.

2. **Residual false negatives, all pre-existing and outside #527's stated scope (notes;
   recommend a follow-up).**
   - (a) Interpolated strings without a `s!`/`m!`/`f!` prefix. In the pinned core these are
     `throwError "…"`, `throwErrorAt r "…"`, `println! "…"`, `trace[c] "…"` and
     `Macro.trace[c] "…"`; Aesop adds `aesop_trace![…] "…"`. For example,
     `throwError "{'"'}"` followed by `theorem t : False := sorry` still hides the `sorry` in
     the old and the new version.
     - The issue's proposal names only `s!`/`m!`/`f!`.
     - No repository `.lean` file uses any of these forms: grep finds 0 hits for `throwError`,
       `println!`, `trace[`, `s!"`, `m!"`, `f!"`, `r"`, `r#"` and `«`.
     - All of them need meta monads. Lean's own `sorry` warning and the axiom audit still cover
       compiled code.
     - A cheap fix would be to treat a string as interpolated also after these keyword tokens.
   - (b) A digit immediately followed by a raw string, as in `f 2r"\"`. Lean lexes `2` and then
     the raw string `r"\"`, but the masker treats `r` as an identifier character and so opens an
     ordinary string. This needs a contrived adjacency, of the same class as `0'"'` in the
     previous audit.

3. **Masker sharing confirmed.**
   - `check_frozen_anchors.py` defines a module-level `code_mask`, and `Guard.code_mask =
     staticmethod(code_mask)` uses it.
   - `lint_forbidden.py` calls `Guard.code_mask` (line 54).
   - `check_lean_modules.py` does `from check_frozen_anchors import code_mask`. Its own masker
     and `opens_char_literal` were removed.
   - The probe confirms that the two entry points are the same code object.
   - Robustness note: unlike `lint_forbidden.py`, `check_lean_modules.py` does not insert its own
     directory into `sys.path`. It therefore fails with `ModuleNotFoundError` under
     `python3 -I`, or when it is imported from another directory. This fails closed, with exit 1
     and no false PASS. The form `check_all.sh` uses (`python3 scripts/check_lean_modules.py`)
     works. Adding the same `sys.path.insert` line would restore standalone use. Its docstring
     still advertises the module as a reusable building block.

4. **Declaration-name recovery is correct.**
   - `check_lean_modules.declarations` matches its regexes on the masked line and then slices the
     original source at the same offsets. This is sound because the mask preserves length and
     the masked text and the source are sliced with one shared running offset.
   - Probe result:
     - `namespace «Foo Bar».Baz` + `theorem «a b».c` gives `«Foo Bar».Baz.«a b».c`, as before.
     - `theorem «x"y»` now gives `«Foo Bar».Baz.«x"y»`; the old version lost this declaration.
   - `Guard.explicit_binder_names` on `(«h x» : P) (y z : Q) {w : R} [I] (k : «T y»)` now
     returns `['«h x»','y','z','k']`. The old version returned `['«h','x»',…]`.
   - The guard's own `DECL`/`NAMESPACE` regexes still do not accept `«` names, giving name `None`.
     This is unchanged from before, and no frozen anchor uses such names.

5. **Mutation cases test what they claim.**
   - Each of the 10 new reject cases fails on the old checkers and passes on the new ones.
     - The `sorry` cases are caught by the guard; `native_decide`, `set_option` and `axiom` are
       caught by the lint (`axiom` by guard and lint).
     - "modules: declaration text inside raw string" is caught by `modules` alone, for the
       intended reason: the challenge "does not declare public theorem ghost".
   - "modules: real exports after raw string" is rejected by the old module checker and accepted
     by the new one. It needs both the raw-string fix and the `«quoted " /-»` name recovery.
   - The 5 other accept cases are false-positive guards: forbidden words inside raw strings,
     interpolation literals and guillemets must stay masked.
   - The `INTERPOLATED` fixture exercises, in one case, three-level nesting, a comment gap
     containing `}`, `'"'` char literals, structure-instance braces and `\{`.
   - The new `modules()` runner closes the gap in the previous audit's finding 5, since the suite
     now exercises `check_lean_modules.py`.
   - Note: the fixtures are lexical only. They are not valid elaborating Lean, and they need not
     be (for example `""` applied to `"sorry axiom"`, or `m!` without a `Lean` import).

6. **Minor.** The `throwError`-class gap of finding 2(a) has no mutation case, which is
   consistent with its being out of scope. If the gap is fixed later, add a paired case.

Probe files (`probe.py`, `probe2.py`, `compare.py`, the old/new script copies and the old-checker
tree) lived in `jobs/audit-J14-scratch/` and were deleted after the audit (HARD RULE 8), along
with the temp copy left by the stopped run.
