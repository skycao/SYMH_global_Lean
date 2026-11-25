#!/usr/bin/env python3
"""Fail-closed local checker for an author-approved frozen-anchor manifest.

This tool verifies supplied baselines only.  It deliberately has no update,
accept, or rebaseline command: an author-approved successor is external work.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any

HEX = re.compile(r"^[0-9a-f]{64}$")
FQ = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+$")
MARKERS = ("FROZEN_ANCHOR_PREFIX_BEGIN", "FROZEN_ANCHOR_PROOF_BEGIN",
           "FROZEN_ANCHOR_PROOF_END", "FROZEN_ANCHOR_SUFFIX_BEGIN",
           "FROZEN_ANCHOR_SUFFIX_END")
# A complete Lean character literal: one character, a one-character escape, `\xHH` or `\uHHHH`
# (the escapes of the pinned Lean lexer, `quotedCharCoreFn`).
CHAR_LITERAL = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")
# The marker search skips ordinary code in bulk. Each marker is interpreted in
# the current lexical context.
CODE_MARKER = re.compile(r"""--|/-|['"«{}]|r#*"|[smf]!""")
STRING_MARKER = re.compile(r'["\\]')
INTERPOLATION_MARKER = re.compile(r'["\\{]')
INTERPOLATION_GAP = re.compile(r'\s*(--|/-|")')
# Lean's isIdRest, except !/? which can also be standalone operators.
IDENT_REST = re.compile(
    r"[A-Za-z0-9_'\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u017f"
    r"\u0391-\u039f\u03a1-\u03a2\u03a4-\u03a9\u03b1-\u03ba\u03bc-\u03fb"
    r"\u1d62-\u1d6a\u1f00-\u1ffe\u2080-\u2089\u2090-\u209c\u2100-\u214f"
    r"\u2c7c\U0001d49c-\U0001d59f]")


def opens_char_literal(text: str, index: int) -> bool:
    """Whether a Lean character literal starts at `index`.

    An apostrophe continues an identifier (`h'`, `f''`, `get!'`) when the character before it
    is alphanumeric, `_` or `'`; a run of `!`/`?` counts as part of that identifier only if the
    character before the run does. Otherwise (`∑'`, `!'"'`, start of file) a complete literal
    starts here.
    """
    if text[index] != "'" or not CHAR_LITERAL.match(text, index):
        return False
    start = index
    while start > 0 and text[start - 1] in "!?":
        start -= 1
    if start == 0:
        return True
    before = text[start - 1]
    return not (before.isalnum() or before in "_'")


def starts_string_prefix(code: list[str], index: int) -> bool:
    """Whether a potential string prefix is outside an identifier or name literal."""
    if index and code[index - 1] == "`":
        return False
    if index and code[index - 1] == ".":
        index -= 1
        if index and code[index - 1] == "»":
            return False
    while index and code[index - 1] in "!?":
        index -= 1
    return not index or IDENT_REST.fullmatch(code[index - 1]) is None


def code_mask(text: str) -> str:
    """Mask literal text and comments while retaining offsets and newlines.

    Interpolation expressions remain code. Escaped identifiers keep their
    delimiters, with underscores shielding their contents from token scans.
    """
    out = list(text)
    index, size = 0, len(text)
    # Each interpolated string has a frame. Zero means literal text, while a
    # positive number is the brace depth in its current expression.
    interpolations: list[int] = []

    def blank(start: int, end: int, fill: str = " ") -> None:
        for position in range(start, end):
            if out[position] != "\n":
                out[position] = fill

    def line_comment_end(start: int) -> int:
        newline = text.find("\n", start)
        return size if newline < 0 else newline

    def block_comment_end(index: int) -> int:
        depth = 1
        while index < size and depth:
            if text.startswith("/-", index):
                depth, index = depth + 1, index + 2
            elif text.startswith("-/", index):
                depth, index = depth - 1, index + 2
            else:
                index += 1
        return index

    def string_end(start: int, markers: re.Pattern[str]) -> int:
        while match := markers.search(text, start):
            if match.group() != "\\":
                return match.start()
            start = match.end() + 1
        return size

    def interpolated_quote(start: int) -> int | None:
        while match := INTERPOLATION_GAP.match(text, start):
            if match[1] == '"':
                return match.start(1)
            if match[1] == "--":
                start = line_comment_end(match.end())
            else:
                start = block_comment_end(match.end())
        return None

    while index < size:
        if interpolations and interpolations[-1] == 0:
            end = string_end(index, INTERPOLATION_MARKER)
            if end < size and text[end] == "{":
                blank(index, end)
                interpolations[-1] = 1
                index = end + 1
            else:
                end = min(end + 1, size)
                blank(index, end)
                interpolations.pop()
                index = end
            continue

        match = CODE_MARKER.search(text, index)
        if match is None:
            break
        start, index = match.span()
        marker = match.group()
        if marker == "--":
            index = line_comment_end(index)
            blank(start, index)
        elif marker == "/-":
            index = block_comment_end(index)
            blank(start, index)
        elif marker == "«":
            end = text.find("»", index)
            blank(index, size if end < 0 else end, "_")
            index = size if end < 0 else end + 1
        elif marker == "'":
            if opens_char_literal(text, start):
                index = CHAR_LITERAL.match(text, start).end()
                blank(start, index)
        elif marker == '"':
            index = min(string_end(index, STRING_MARKER) + 1, size)
            blank(start, index)
        elif marker.startswith("r"):
            if starts_string_prefix(out, start):
                closing = '"' + marker[1:-1]
                end = text.find(closing, index)
                index = size if end < 0 else end + len(closing)
                blank(start, index)
            else:
                index -= 1  # Revisit the quote as an ordinary string opener.
        elif marker in ("s!", "m!", "f!"):
            if starts_string_prefix(out, start) and (quote := interpolated_quote(index)) is not None:
                blank(index, quote + 1)
                interpolations.append(0)
                index = quote + 1
        elif interpolations:
            interpolations[-1] += 1 if marker == "{" else -1

    return "".join(out)


# Module-system imports: `public`, `meta` and `all` qualifiers are accepted.
IMPORT = re.compile(r"(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_.]*)\s*$")
DECL = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*"
    # YangMillsGlobal patch (2026-11-25): `local`/`scoped` attribute kinds, so that an anonymous
    # `local instance` or a `scoped instance` in a frozen file counts as a declaration.
    r"((?:(?:private|protected|public|noncomputable|unsafe|partial|nonrec|meta|local|scoped)\s+)*)"
    r"(theorem|lemma|def|abbrev|opaque|structure|class|inductive|axiom|constant|instance|example)\b"
    r"(?:\s+([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*))?"
)
NAMESPACE = re.compile(r"^[ \t]*namespace\s+([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)\b")
SECTION = re.compile(
    r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*((?:(?:public|private|noncomputable)\s+)*)"
    r"section(?:\s+[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)?[ \t]*$")
END = re.compile(r"^[ \t]*end(?:\s+[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)?[ \t]*$")
PLACEHOLDER = re.compile(r"\b(?:sorry|admit)\b")
MODULE_KEYWORD = re.compile(r"module(?![\w'.!?])")


def has_module_header(text: str) -> bool:
    """True when `module` is the first token after `--` and (nested) `/- -/` comments.

    A doc comment `/-- -/` or module doc `/-! -/` is a command: it cannot
    precede `module`.
    """
    index, size = 0, len(text)
    while index < size:
        if text[index].isspace() or text[index] == "\ufeff":
            index += 1
        elif text.startswith("--", index):
            newline = text.find("\n", index)
            index = size if newline < 0 else newline + 1
        elif text.startswith("/-", index) and not text.startswith(("/--", "/-!"), index):
            depth, index = 1, index + 2
            while index < size and depth:
                if text.startswith("/-", index):
                    depth, index = depth + 1, index + 2
                elif text.startswith("-/", index):
                    depth, index = depth - 1, index + 2
                else:
                    index += 1
        else:
            return MODULE_KEYWORD.match(text, index) is not None
    return False


class Guard:
    def __init__(self, root: Path, allow_non_module: bool = False,
                 root_module: str = "YangMillsGlobal") -> None:
        self.root = root.resolve()
        self.allow_non_module = allow_non_module
        self.root_module = root_module
        self.errors: list[str] = []
        self.allowed_sorry: dict[Path, set[tuple[int, int]]] = {}

    def fail(self, message: str) -> None:
        self.errors.append(message)

    @staticmethod
    def digest(data: str | bytes) -> str:
        raw = data.encode("utf-8") if isinstance(data, str) else data
        return hashlib.sha256(raw).hexdigest()

    @staticmethod
    def read_utf8(path: Path) -> str:
        """Decode UTF-8 without universal-newline normalization."""
        return path.read_bytes().decode("utf-8")

    code_mask = staticmethod(code_mask)

    def project_files(self) -> list[Path]:
        return [path for path in self.root.rglob("*.lean")
                if ".lake" not in path.parts and ".git" not in path.parts]

    def declarations(self, text: str) -> list[tuple[str | None, str, str | None, str | None]]:
        """Lexically resolve common declaration commands under simple namespaces.

        In a module a declaration is private unless it is marked `public` or
        lies in a `public section`; such a declaration is reported as
        `private`. `_root_.X` names X.
        """
        module = has_module_header(text)
        namespaces: list[str] = []
        blocks: list[tuple[str, int, str | None]] = []
        found: list[tuple[str | None, str, str | None, str | None]] = []
        for line in self.code_mask(text).splitlines():
            namespace = NAMESPACE.match(line)
            if namespace:
                parts = namespace.group(1).split(".")
                namespaces.extend(parts)
                blocks.append(("namespace", len(parts), None))
                continue
            section = SECTION.match(line)
            if section:
                words = section.group(1).split()
                visibility = "public" if "public" in words else "private" if "private" in words else None
                blocks.append(("section", 0, visibility))
                continue
            if END.match(line):
                if blocks:
                    block, count, _visibility = blocks.pop()
                    if block == "namespace" and count:
                        del namespaces[-count:]
                continue
            for declaration in DECL.finditer(line):
                modifiers, kind, name = declaration.groups()
                words = modifiers.split()
                default = next((visibility for _block, _count, visibility in reversed(blocks)
                                if visibility is not None), "private" if module else "public")
                private = "private" in words or ("public" not in words and default == "private")
                modifier = "private" if private else "protected" if "protected" in words else None
                if name is None:
                    fq_name = None
                elif name.startswith("_root_."):
                    fq_name = name[len("_root_."):]
                else:
                    fq_name = ".".join([*namespaces, *name.split(".")])
                found.append((modifier, kind, name, fq_name))
        return found

    def path(self, value: Any, label: str) -> Path | None:
        if not isinstance(value, str) or not value.endswith(".lean"):
            self.fail(f"{label}: must be a relative .lean path")
            return None
        candidate = (self.root / value).resolve()
        if self.root not in candidate.parents or candidate == self.root:
            self.fail(f"{label}: path escapes --root")
            return None
        if not candidate.is_file():
            self.fail(f"{label}: missing file {value}")
            return None
        return candidate

    def hash(self, value: Any, label: str) -> bool:
        if not isinstance(value, str) or not HEX.fullmatch(value):
            self.fail(f"{label}: expected 64 lowercase hexadecimal characters")
            return False
        return True

    def check(self, data: Any) -> None:
        if not isinstance(data, dict):
            self.fail("manifest: expected JSON object")
            return
        if set(data) != {"schema_version", "manifest_state", "seal_limits", "anchors"}:
            self.fail("manifest: schema has missing or unauthorized top-level fields")
        if data.get("schema_version") != 1:
            self.fail("manifest: unsupported or missing schema_version (only 1 is authorized)")
        if data.get("manifest_state") != "AUTHOR_APPROVED":
            self.fail("manifest: state must be AUTHOR_APPROVED")
        limits = data.get("seal_limits")
        if (not isinstance(limits, dict) or set(limits) != {"max_body_lines", "max_body_bytes"}
                or not isinstance(limits.get("max_body_lines"), int)
                or not isinstance(limits.get("max_body_bytes"), int)
                or limits["max_body_lines"] < 1 or limits["max_body_bytes"] < 1):
            self.fail("manifest: seal_limits must have positive max_body_lines and max_body_bytes")
            limits = {"max_body_lines": 1, "max_body_bytes": 1}
        anchors = data.get("anchors")
        if not isinstance(anchors, list) or not anchors:
            self.fail("manifest: anchors must be a nonempty array")
            return
        paths: set[str] = set()
        exports: set[str] = set()
        ids: set[str] = set()
        modules: dict[str, Path] = {}
        parsed: list[tuple[dict[str, Any], Path, Path | None]] = []
        for number, item in enumerate(anchors):
            if not isinstance(item, dict):
                self.fail(f"anchor[{number}]: expected object")
                continue
            path = self.check_entry(item, number, paths, exports, ids, limits)
            if path is None:
                continue
            modules[self.module_name(path)] = path
            implementation = None
            if item.get("kind") == "theorem":
                implementation = self.implementation_path(item, number)
                if implementation is not None:
                    modules[item["implementation"]["module"]] = implementation
            parsed.append((item, path, implementation))
        self.check_split_groups(anchors)
        self.check_import_graph(modules, parsed)
        self.check_draft_quarantine(parsed)
        self.check_import_lines()
        self.check_root_closure(parsed)
        self.check_all_sorries()
        self.check_forbidden_axioms_constants()

    def check_entry(self, anchor: dict[str, Any], number: int, paths: set[str],
                    exports: set[str], ids: set[str], limits: dict[str, int]) -> Path | None:
        label, kind, state = f"anchor[{number}]", anchor.get("kind"), anchor.get("state")
        if not isinstance(anchor.get("id"), str) or not anchor["id"]:
            self.fail(f"{label}.id: required nonempty string")
        elif anchor["id"] in ids:
            self.fail(f"{label}.id: duplicate anchor ID {anchor['id']}")
        else:
            ids.add(anchor["id"])
        if kind not in ("theorem", "definition"):
            self.fail(f"{label}.kind: must be theorem or definition")
        if state not in ("DRAFT_SORRY", "SEALED"):
            self.fail(f"{label}.state: must be DRAFT_SORRY or SEALED")
        common = {"id", "kind", "author_approval", "source", "contract", "path", "export",
                  "abi_sha256", "definition_closure", "state", "split_policy"}
        expected = (common | {"implementation", "prefix_sha256", "suffix_sha256", "draft_allowlist"}
                    if kind == "theorem" else common | {"full_file_sha256"})
        # YangMillsGlobal patch (2026-11-13): a definition anchor may list companion
        # instances (`companion_instances`) frozen in the same whole-file anchor.
        optional = {"companion_instances"} if kind == "definition" else set()
        if not expected <= set(anchor) <= expected | optional:
            self.fail(f"{label}: schema has missing or unauthorized fields")
        if kind == "definition" and state != "SEALED":
            self.fail(f"{label}: definition anchors must be SEALED whole-file anchors")
        for group, keys in (("author_approval", ("approved_by", "approved_at", "approval_ref", "approval_version")),
                            ("source", ("revision", "range")), ("contract", ("id", "version"))):
            value = anchor.get(group)
            if (not isinstance(value, dict) or set(value) != set(keys)
                    or any(not isinstance(value.get(key), str) or not value[key] for key in keys)):
                self.fail(f"{label}.{group}: missing or unauthorized approval/provenance fields")
        path_value, export = anchor.get("path"), anchor.get("export")
        if isinstance(path_value, str) and path_value in paths:
            self.fail(f"{label}.path: duplicate {path_value}")
        elif isinstance(path_value, str):
            paths.add(path_value)
        if not isinstance(export, str) or not FQ.fullmatch(export):
            self.fail(f"{label}.export: expected fully-qualified export")
        elif export in exports:
            self.fail(f"{label}.export: duplicate {export}")
        else:
            exports.add(export)
        if "companion_instances" in anchor:
            companions = anchor["companion_instances"]
            if (not isinstance(companions, list) or not companions
                    or not all(isinstance(name, str) and FQ.fullmatch(name) for name in companions)
                    or len(set(companions)) != len(companions)):
                self.fail(f"{label}.companion_instances: expected nonempty array of unique fully-qualified names")
            else:
                for name in companions:
                    if name in exports:
                        self.fail(f"{label}.companion_instances: duplicate export {name}")
                    exports.add(name)
        self.hash(anchor.get("abi_sha256"), f"{label}.abi_sha256")
        self.check_split_policy(anchor.get("split_policy"), f"{label}.split_policy")
        self.check_definition_closure(anchor, label)
        path = self.path(path_value, f"{label}.path")
        if path is None:
            return None
        raw = path.read_bytes()
        text = raw.decode("utf-8")
        if not self.allow_non_module and not has_module_header(text):
            self.fail(f"{label}: frozen file is not a module (the first token after comments must be `module`)")
        if kind == "definition":
            self.hash(anchor.get("full_file_sha256"), f"{label}.full_file_sha256")
            if self.digest(raw) != anchor.get("full_file_sha256"):
                self.fail(f"{label}: whole-file definition anchor hash drift")
            self.check_declaration(anchor, label, text, "definition")
            return path
        self.check_allowlist(anchor, label)
        bounds = self.check_theorem_region(anchor, label, text, limits)
        self.check_declaration(anchor, label, text, "theorem")
        implementation = anchor.get("implementation")
        if bounds is not None and isinstance(implementation, dict) and isinstance(implementation.get("module"), str):
            prefix = text[:bounds[0]]
            if implementation["module"] not in self.imports_text(prefix):
                self.fail(f"{label}: frozen prefix does not import declared implementation.module")
        return path

    def check_split_policy(self, policy: Any, label: str) -> None:
        keys = {"source_group", "mode", "ruling_ref"}
        if not isinstance(policy, dict) or set(policy) != keys:
            self.fail(f"{label}: require exactly source_group, mode, and ruling_ref")
            return
        if not isinstance(policy.get("source_group"), str) or not policy["source_group"]:
            self.fail(f"{label}.source_group: required nonempty string")
        if policy.get("mode") not in {"NOT_SPLIT", "INDEPENDENT_BY_AUTHOR"}:
            self.fail(f"{label}.mode: must be NOT_SPLIT or INDEPENDENT_BY_AUTHOR")
        if not isinstance(policy.get("ruling_ref"), str) or not policy["ruling_ref"]:
            self.fail(f"{label}.ruling_ref: required nonempty author ruling reference")

    def check_split_groups(self, anchors: list[Any]) -> None:
        groups: dict[str, list[dict[str, Any]]] = {}
        for anchor in anchors:
            if not isinstance(anchor, dict) or not isinstance(anchor.get("split_policy"), dict):
                continue
            policy = anchor["split_policy"]
            group = policy.get("source_group")
            if isinstance(group, str) and group:
                groups.setdefault(group, []).append(policy)
        for group, policies in groups.items():
            mode_values = [policy.get("mode") for policy in policies]
            ruling_values = [policy.get("ruling_ref") for policy in policies]
            if not all(isinstance(mode, str) for mode in mode_values):
                self.fail(f"split_policy source_group {group}: every mode must be a string")
                continue
            if not all(isinstance(ruling, str) and ruling for ruling in ruling_values):
                self.fail(f"split_policy source_group {group}: all entries must cite the same nonempty ruling_ref")
                continue
            modes, rulings = set(mode_values), set(ruling_values)
            if len(modes) != 1:
                self.fail(f"split_policy source_group {group}: all entries must use the same mode")
                continue
            if len(rulings) != 1:
                self.fail(f"split_policy source_group {group}: all entries must cite the same nonempty ruling_ref")
            mode = next(iter(modes))
            if mode == "INDEPENDENT_BY_AUTHOR" and len(policies) < 2:
                self.fail(f"split_policy source_group {group}: INDEPENDENT_BY_AUTHOR requires at least two entries")
            if mode == "NOT_SPLIT" and len(policies) != 1:
                self.fail(f"split_policy source_group {group}: NOT_SPLIT requires one joint constitutional anchor")

    def check_definition_closure(self, anchor: dict[str, Any], label: str) -> None:
        closure = anchor.get("definition_closure")
        if not isinstance(closure, list):
            self.fail(f"{label}.definition_closure: expected array")
            return
        paths: set[str] = set()
        for index, entry in enumerate(closure):
            entry_label = f"{label}.definition_closure[{index}]"
            if not isinstance(entry, dict) or set(entry) != {"path", "sha256"} or not isinstance(entry.get("path"), str):
                self.fail(f"{entry_label}: expected exactly path and sha256")
                continue
            if entry["path"] in paths:
                self.fail(f"{entry_label}: duplicate path")
            paths.add(entry["path"])
            path = self.path(entry["path"], f"{entry_label}.path")
            if self.hash(entry.get("sha256"), f"{entry_label}.sha256") and path:
                if self.digest(path.read_bytes()) != entry["sha256"]:
                    self.fail(f"{entry_label}: semantic definition hash drift")

    def check_allowlist(self, anchor: dict[str, Any], label: str) -> None:
        allow = anchor.get("draft_allowlist")
        if not isinstance(allow, dict) or set(allow) != {"frozen_paths", "audit_paths"}:
            self.fail(f"{label}.draft_allowlist: require exactly frozen_paths and audit_paths")
            return
        for field, marker in (("frozen_paths", "Frozen"), ("audit_paths", "Audit")):
            values = allow[field]
            if (not isinstance(values, list) or not all(isinstance(value, str) for value in values)
                    or len(values) != len(set(values))):
                self.fail(f"{label}.draft_allowlist.{field}: expected unique path array")
                continue
            for value in values:
                path = self.path(value, f"{label}.draft_allowlist.{field}")
                if path and marker not in path.parts:
                    self.fail(f"{label}.draft_allowlist.{field}: {value} is not an explicit {marker} location")

    def check_theorem_region(self, anchor: dict[str, Any], label: str, text: str,
                             limits: dict[str, int]) -> tuple[int, int] | None:
        positions = []
        for marker in MARKERS:
            found = [match.start() for match in re.finditer(re.escape(marker), text)]
            if len(found) != 1:
                self.fail(f"{label}: marker {marker} must occur exactly once")
                return None
            positions.append(found[0])
        if positions != sorted(positions):
            self.fail(f"{label}: proof-region markers are out of order")
            return None
        body_start = text.index("\n", positions[1]) + 1
        body_end = text.rfind("\n", 0, positions[2]) + 1
        # These two regions cover every byte except the mutable proof body.
        prefix, suffix, body = text[:body_start], text[body_end:], text[body_start:body_end]
        if self.hash(anchor.get("prefix_sha256"), f"{label}.prefix_sha256") and self.digest(prefix) != anchor["prefix_sha256"]:
            self.fail(f"{label}: frozen prefix hash drift (all bytes before proof body changed)")
        if self.hash(anchor.get("suffix_sha256"), f"{label}.suffix_sha256") and self.digest(suffix) != anchor["suffix_sha256"]:
            self.fail(f"{label}: frozen suffix hash drift (all bytes after proof body changed)")
        if anchor.get("state") == "DRAFT_SORRY":
            match = re.fullmatch(r"\s*by\s+(?P<sorry>sorry)\s*", body)
            if match is None:
                self.fail(f"{label}: DRAFT_SORRY body must be exactly the single authorized `by sorry`")
            else:
                path_value = anchor.get("path")
                if isinstance(path_value, str):
                    self.allowed_sorry.setdefault((self.root / path_value).resolve(), set()).add(
                        (body_start + match.start("sorry"), body_start + match.end("sorry")))
        else:
            implementation = anchor.get("implementation")
            export = implementation.get("export") if isinstance(implementation, dict) else None
            escaped = re.escape(export) if isinstance(export, str) else r"(?!)"
            # YangMillsGlobal patch (2026-11-10): a theorem whose hypotheses are binders
            # before the colon cannot be sealed by a bare `by exact P` (Lean does not
            # insert explicit arguments). Additionally accept `by exact P x1 ... xn`
            # where x1..xn are EXACTLY the anchor's explicit `(...)` binder names, all of
            # them, in declaration order. Nothing else is accepted.
            names = self.explicit_binder_names(text[:body_start])
            applied = escaped + "".join(r"\s+" + re.escape(name) for name in names)
            if not (re.fullmatch(r"\s*by\s+(?:exact\s+|simpa\s+using\s+)" + escaped + r"\s*", body)
                    or (names and re.fullmatch(r"\s*by\s+exact\s+" + applied + r"\s*", body))):
                self.fail(f"{label}: SEALED body must be trivial assembly of exactly implementation.export"
                          " (optionally applied to all explicit binder names in order)")
            lines = 0 if not body.strip() else body.strip().count("\n") + 1
            if lines > limits["max_body_lines"] or len(body.encode("utf-8")) > limits["max_body_bytes"]:
                self.fail(f"{label}: SEALED body exceeds configured short assembly limits")
        return body_start, body_end

    def explicit_binder_names(self, prefix: str) -> list[str]:
        """Names of the explicit `( ... : ...)` binders of the single frozen theorem header.

        YangMillsGlobal patch. Scans the masked prefix from the `theorem`/`lemma`
        keyword to the end, tracking bracket depth; at depth 0 each `(` group
        contributes the identifiers before its first top-level `:`. Implicit `{}`,
        strict-implicit and instance `[]` binders are skipped (they are not passed).
        """
        code = self.code_mask(prefix)
        match = re.search(r"(?m)^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*(?:(?:private|protected|public|noncomputable)\s+)*(?:theorem|lemma)\s+\S+", code)
        if match is None:
            return []
        names: list[str] = []
        depth, index, size = 0, match.end(), len(code)
        while index < size:
            char = code[index]
            if depth == 0 and char == ":" and not code.startswith(":=", index):
                break  # the theorem's own colon: binders end here
            if char == "(" and depth == 0:
                close, inner_depth = index + 1, 1
                while close < size and inner_depth:
                    inner_depth += {"(": 1, ")": -1}.get(code[close], 0)
                    close += 1
                group = code[index + 1:close - 1]
                head = group.split(":", 1)[0] if ":" in group else ""
                for name in re.finditer(r"\S+", head):
                    if "«" in name[0]:
                        names.append(prefix[index + 1 + name.start():index + 1 + name.end()])
                    else:
                        names.append(name[0])
                index = close
                continue
            if char in "({[⦃":
                depth += 1
            elif char in ")}]⦄":
                depth -= 1
            index += 1
        return names

    def check_declaration(self, anchor: dict[str, Any], label: str, text: str, kind: str) -> None:
        declarations = self.declarations(text)
        expected_export = anchor.get("export", "")
        # YangMillsGlobal patch (2026-11-13): a definition anchor's single primary
        # declaration may be a `def`, an `abbrev` or a `structure` (all transparent,
        # whole-file hashed); each manifest-listed companion must be a named, exported
        # `instance` declared exactly once. Nothing else may appear in the file.
        expected_kinds = {"def", "abbrev", "structure"} if kind == "definition" else None
        companions = anchor.get("companion_instances", []) if kind == "definition" else []
        if not isinstance(companions, list):
            companions = []
        for name in companions:
            matches = [d for d in declarations if d[3] == name]
            if len(matches) != 1 or matches[0][1] != "instance":
                self.fail(f"{label}: companion instance {name} must be declared exactly once as a named `instance`")
            elif matches[0][0] == "private":
                self.fail(f"{label}: companion instance {name} cannot be private")
        declarations = [d for d in declarations if not (d[1] == "instance" and d[3] in companions)]
        if len(declarations) != 1:
            self.fail(f"{label}: frozen file must contain exactly one top-level declaration total")
            return
        modifier, actual_kind, actual_name, actual_export = declarations[0]
        if modifier == "private":
            self.fail(f"{label}: frozen declaration cannot be private "
                      "(in a module, declare it in a `public section` or mark it `public`)")
        if actual_name is None:
            self.fail(f"{label}: frozen declaration must have a named export")
            return
        if actual_export != expected_export:
            self.fail(f"{label}: lexically resolved declaration name does not match fully qualified export")
        if expected_kinds and actual_kind not in expected_kinds:
            self.fail(f"{label}: definition anchor must declare `def`, `abbrev` or `structure`")
        if kind == "theorem" and actual_kind not in {"theorem", "lemma"}:
            self.fail(f"{label}: theorem anchor must declare theorem or lemma")

    def implementation_path(self, anchor: dict[str, Any], number: int) -> Path | None:
        label, value = f"anchor[{number}].implementation", anchor.get("implementation")
        if not isinstance(value, dict) or set(value) != {"module", "export"}:
            self.fail(f"{label}: require exactly module and export")
            return None
        module, export = value["module"], value["export"]
        if not isinstance(module, str) or not FQ.fullmatch(module):
            self.fail(f"{label}.module: expected fully-qualified module")
            return None
        if not isinstance(export, str) or not FQ.fullmatch(export):
            self.fail(f"{label}.export: expected fully-qualified export")
        path = self.path(module.replace(".", "/") + ".lean", f"{label}.module")
        if path is not None and anchor.get("state") == "SEALED" and isinstance(export, str):
            declarations = self.declarations(self.read_utf8(path))
            matches = [declaration for declaration in declarations
                       if declaration[0] != "private" and declaration[3] == export]
            if len(matches) != 1:
                self.fail(f"{label}.export: SEALED implementation export is not declared exactly once in implementation.module")
        return path

    def module_name(self, path: Path) -> str:
        return ".".join(path.relative_to(self.root).with_suffix("").parts)

    def imports_text(self, text: str) -> set[str]:
        return set(IMPORT.findall(self.code_mask(text)))

    def imports(self, path: Path) -> set[str]:
        return self.imports_text(self.read_utf8(path))

    def project_module_graph(self) -> tuple[dict[str, Path], dict[str, set[str]]]:
        modules = {self.module_name(path): path for path in self.project_files()}
        return modules, {module: {imp for imp in self.imports(path) if imp in modules}
                         for module, path in modules.items()}

    def check_import_graph(self, modules: dict[str, Path], parsed: list[tuple[dict[str, Any], Path, Path | None]]) -> None:
        project_modules, graph = self.project_module_graph()
        modules = {**project_modules, **modules}
        definition_paths = {str(path.relative_to(self.root)) for anchor, path, _ in parsed
                            if anchor.get("kind") == "definition"}
        for anchor, frozen, implementation in parsed:
            if anchor.get("kind") == "theorem" and implementation is not None:
                target, start = self.module_name(frozen), anchor["implementation"]["module"]
                todo, seen = [start], set()
                while todo:
                    current = todo.pop()
                    if current in seen:
                        continue
                    seen.add(current)
                    if current == target:
                        self.fail(f"{anchor['id']}: implementation module reverse-imports frozen anchor")
                        break
                    todo.extend(graph.get(current, ()))
            for entry in anchor.get("definition_closure", []):
                if isinstance(entry, dict) and entry.get("path") not in definition_paths:
                    self.fail(f"{anchor['id']}: definition_closure path is not a manifest definition anchor")

    def check_draft_quarantine(self, parsed: list[tuple[dict[str, Any], Path, Path | None]]) -> None:
        files = self.project_files()
        modules, graph = self.project_module_graph()
        for anchor, frozen, implementation in parsed:
            if anchor.get("kind") != "theorem" or anchor.get("state") != "DRAFT_SORRY":
                continue
            allow, approved = anchor.get("draft_allowlist", {}), {frozen.resolve()}
            if isinstance(allow, dict):
                for values in allow.values():
                    if isinstance(values, list):
                        approved.update((self.root / value).resolve() for value in values if isinstance(value, str))
            module, export = self.module_name(frozen), anchor.get("export", "")
            token = re.compile(r"(?<![A-Za-z0-9_.])" + re.escape(export) + r"(?![A-Za-z0-9_.])")
            implementation_data = anchor.get("implementation", {})
            provider_module = implementation_data.get("module", "")
            provider_export = implementation_data.get("export", "")
            provider_token = re.compile(
                r"(?<![A-Za-z0-9_.])" + re.escape(provider_export) + r"(?![A-Za-z0-9_.])")
            provider_approved = {frozen.resolve()}
            if implementation is not None:
                provider_approved.add(implementation.resolve())
            for path in files:
                resolved = path.resolve()
                code = self.code_mask(self.read_utf8(path))
                reachable: set[str] = set()
                todo = [self.module_name(path)]
                while todo:
                    current = todo.pop()
                    if current in reachable:
                        continue
                    reachable.add(current)
                    todo.extend(graph.get(current, ()))
                if resolved not in approved:
                    if module in reachable:
                        self.fail(f"{anchor['id']}: DRAFT_SORRY imported directly or transitively outside explicit frozen/audit allowlist: {path.relative_to(self.root)}")
                    if token.search(code):
                        self.fail(f"{anchor['id']}: DRAFT_SORRY used outside explicit frozen/audit allowlist: {path.relative_to(self.root)}")
                if resolved not in provider_approved:
                    if provider_module in reachable:
                        self.fail(f"{anchor['id']}: DRAFT provider imported directly or transitively outside its provider and frozen anchor: {path.relative_to(self.root)}")
                    if provider_token.search(code):
                        self.fail(f"{anchor['id']}: DRAFT provider export used outside its provider and frozen anchor: {path.relative_to(self.root)}")

    def check_root_closure(self, parsed: list[tuple[dict[str, Any], Path, Path | None]]) -> None:
        """YangMillsGlobal patch (2026-11-16, ruling R-019): the root module's import closure.

        `scripts/kernel_replay.sh --full` runs its only `--fresh` replay on the root closure.
        Rule 1: every SEALED anchor (theorem or definition) lies in the root closure (a sealed
        theorem's provider then does too, since the frozen prefix imports it). Rule 2: a
        DRAFT_SORRY theorem anchor imports only its own provider (by a plain, non-`public`,
        non-`meta` import, so the statement cannot see the provider's imports), project
        modules in the root closure, and external modules that the root closure imports
        directly, so the meaning of an approved draft statement rests only on files covered
        by the fresh replay. The root module itself holds only `module`, imports and comments.
        """
        root_path = self.root / (self.root_module.replace(".", "/") + ".lean")
        if not root_path.is_file():
            self.fail(f"root module {self.root_module}: missing file {root_path.relative_to(self.root)}")
            return
        for line in self.code_mask(self.read_utf8(root_path)).splitlines():
            if line.strip() and line.strip() != "module" and not IMPORT.fullmatch(line):
                self.fail(f"root module {self.root_module}: only `module`, imports and comments are allowed: {line.strip()[:60]}")
                break
        modules, graph = self.project_module_graph()
        reach: set[str] = set()
        todo = [self.root_module]
        while todo:
            current = todo.pop()
            if current in reach:
                continue
            reach.add(current)
            todo.extend(graph.get(current, ()))
        direct_external = {imp for module in reach if module in modules
                           for imp in self.imports(modules[module]) if imp not in modules}
        for anchor, frozen, _implementation in parsed:
            module = self.module_name(frozen)
            if anchor.get("state") == "SEALED" and module not in reach:
                self.fail(f"{anchor['id']}: SEALED anchor is outside the root closure of {self.root_module}")
            if anchor.get("kind") == "theorem" and anchor.get("state") == "DRAFT_SORRY":
                implementation = anchor.get("implementation")
                provider = implementation.get("module") if isinstance(implementation, dict) else None
                masked = self.code_mask(self.read_utf8(frozen))
                plain = re.compile(r"(?m)^\s*import\s+" + re.escape(str(provider)) + r"\s*$")
                if provider and len(plain.findall(masked)) != sum(1 for imp in IMPORT.findall(masked) if imp == provider):
                    self.fail(f"{anchor['id']}: DRAFT_SORRY anchor must import its provider {provider} by a plain `import`")
                for imp in sorted(self.imports(frozen)):
                    if imp == provider or imp in reach or (imp not in modules and imp in direct_external):
                        continue
                    self.fail(f"{anchor['id']}: DRAFT_SORRY anchor imports {imp}, which is not in the root"
                              f" closure of {self.root_module} (add external imports to the root module)")

    def comparator_challenges(self) -> set[Path]:
        """The Challenge file named by the `challenge_module` of each tracked `comparator.json`.

        A Comparator Challenge states its theorems with `sorry` by design; the comparator judges
        the Solution. The Challenge must differ from the `solution_module`, and no project module
        may import it, so its placeholders cannot flow into any proof.
        """
        found: set[Path] = set()
        configs = sorted(path for path in self.root.rglob("comparator.json")
                         if ".lake" not in path.parts and ".git" not in path.parts)
        if not configs:
            return found
        modules, graph = self.project_module_graph()
        for config in configs:
            label = str(config.relative_to(self.root))
            try:
                data = json.loads(config.read_text(encoding="utf-8"))
            except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
                self.fail(f"{label}: cannot read: {exc}")
                continue
            module = data.get("challenge_module") if isinstance(data, dict) else None
            if not isinstance(module, str) or not module or module == data.get("solution_module"):
                self.fail(f"{label}: challenge_module must be a module name other than solution_module")
                continue
            path = self.path(module.replace(".", "/") + ".lean", f"{label}: challenge_module")
            if path is None:
                continue
            importers = sorted(name for name, imports in graph.items() if module in imports)
            if importers:
                self.fail(f"{label}: Challenge module {module} is imported by {', '.join(importers)}")
                continue
            found.add(path)
        return found

    def check_import_lines(self) -> None:
        """YangMillsGlobal patch (2026-11-16, R-019): one import per line.

        Lean accepts several imports on one header line, which the line-based `IMPORT`
        regex (used by the quarantine and root-closure rules) would not see. Every
        `import` keyword outside comments and strings must belong to an `IMPORT` line.
        """
        keyword = re.compile(r"(?<![\w.'«])import(?![\w.'!?»])")
        for path in self.project_files():
            code = self.code_mask(self.read_utf8(path))
            if len(keyword.findall(code)) != len(IMPORT.findall(code)):
                self.fail(f"{path.relative_to(self.root)}: every import must stand on its own line"
                          " (`[public] [meta] import [all] Module`)")

    def check_all_sorries(self) -> None:
        challenges = self.comparator_challenges()
        for path in self.project_files():
            code = self.code_mask(self.read_utf8(path))
            allowed = self.allowed_sorry.get(path.resolve(), set())
            for match in PLACEHOLDER.finditer(code):
                authorized = match.group() == "sorry" and (
                    (match.start(), match.end()) in allowed or path.resolve() in challenges)
                if not authorized:
                    self.fail(f"unauthorized `{match.group()}` outside manifest-listed DRAFT proof region: {path.relative_to(self.root)}")

    def check_forbidden_axioms_constants(self) -> None:
        for path in self.project_files():
            for _modifier, kind, name, _export in self.declarations(self.read_utf8(path)):
                if kind in {"axiom", "constant"}:
                    label = name or "<anonymous>"
                    self.fail(f"project-owned `{kind}` command is forbidden: {path.relative_to(self.root)}:{label}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", required=True, type=Path)
    parser.add_argument("--manifest", required=True, type=Path)
    parser.add_argument("--allow-non-module", action="store_true",
                        help="accept non-module frozen files; only for a legacy repository awaiting its module port")
    parser.add_argument("--root-module", default="YangMillsGlobal",
                        help="the library root whose import closure the full kernel replay covers (R-019)")
    args = parser.parse_args(argv)
    try:
        data = json.loads(args.manifest.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        print(f"FROZEN-ANCHOR GUARD FAILED: cannot read manifest: {exc}", file=sys.stderr)
        return 2
    guard = Guard(args.root, allow_non_module=args.allow_non_module, root_module=args.root_module)
    guard.check(data)
    if guard.errors:
        print("FROZEN-ANCHOR GUARD FAILED:", file=sys.stderr)
        for error in guard.errors:
            print(f"- {error}", file=sys.stderr)
        return 1
    print("FROZEN-ANCHOR GUARD OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
