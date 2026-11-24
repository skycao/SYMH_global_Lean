# Focused-build checkpoints for a local landing run.
# Source from mathlib_project, inside the existing landing build lock.

landing_focus_check_targets() {
  local target
  for target in "$@"; do
    if ! git cat-file -e "HEAD:mathlib_project/${target//.//}.lean" 2>/dev/null; then
      printf 'The checked tree has no project module %s. Check the probe imports and targets.\n' "$target" >&2
      return 1
    fi
  done
}

landing_focus_signature() {
  local tree="$1" target="$2" sysroot lean_path
  local artifact=".lake/build/lib/lean/${target//.//}"
  local -a files=("$artifact.olean" "$artifact.trace")
  local ext

  [[ "$(git rev-parse 'HEAD^{tree}')" = "$tree" ]] || return 1
  git diff-index --quiet HEAD -- || return 1
  [[ -f "$artifact.olean" && -f "$artifact.trace" ]] || return 1
  sysroot="$(lake env printenv LEAN_SYSROOT)" || return 1
  lean_path="$(lake env printenv LEAN_PATH)" || return 1
  [[ -n "$sysroot" && -n "$lean_path" ]] || return 1
  for ext in olean.private olean.server; do
    if [[ -f "$artifact.$ext" ]]; then
      files+=("$artifact.$ext")
    fi
  done
  printf '%s\n' "$tree" "$(pwd -P)" "$target" "$sysroot" "$lean_path"
  if command -v sha256sum >/dev/null; then
    sha256sum -- "${files[@]}"
  else
    shasum -a 256 -- "${files[@]}"
  fi
}

landing_focus_matches() {
  local checkpoint="$1" tree="$2" target="$3" current
  [[ -r "$checkpoint" ]] || return 1
  current="$(landing_focus_signature "$tree" "$target")" || return 1
  printf '%s\n' "$current" | cmp -s "$checkpoint" -
}

landing_focus_record() {
  local checkpoint="$1" tree="$2" target="$3" current
  current="$(landing_focus_signature "$tree" "$target")" || return 1
  printf '%s\n' "$current" > "$checkpoint"
}
