#!/bin/sh
# Build the manuscript PDF reproducibly with a local TeX Live / TinyTeX installation.
# No shell escape, no auto-download, zero hard-coded private paths.
set -eu

cd "$(dirname "$0")"
src=$PWD
doc="sparse"

find_pdflatex() {
    if [ -n "${PDFLATEX:-}" ] && [ -x "$PDFLATEX" ]; then
        printf '%s\n' "$PDFLATEX"
        return 0
    fi
    if command -v pdflatex >/dev/null 2>&1; then
        command -v pdflatex
        return 0
    fi
    for cand in \
        "$HOME/Library/TinyTeX/bin/universal-darwin/pdflatex" \
        "$HOME/.TinyTeX/bin/x86_64-linux/pdflatex" \
        "$HOME/.TinyTeX/bin/aarch64-linux/pdflatex" \
        "/Library/TeX/texbin/pdflatex"; do
        if [ -x "$cand" ]; then
            printf '%s\n' "$cand"
            return 0
        fi
    done
    echo "Error: pdflatex not found in PATH or standard TeX Live / TinyTeX locations. Set PDFLATEX=/path/to/pdflatex." >&2
    exit 1
}

PDFLATEX_BIN=$(find_pdflatex)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

export TEXINPUTS="$src:"
export SOURCE_DATE_EPOCH=1797336000
export FORCE_SOURCE_DATE=1
export TZ=UTC

cd "$out"
prev_aux=""
for pass in 1 2 3 4; do
    "$PDFLATEX_BIN" -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode "$doc.tex" > build.log || {
        tail -40 build.log
        exit 1
    }
    cur_aux=""
    if [ -f "$doc.aux" ]; then
        cur_aux=$(cksum "$doc.aux")
    fi
    if [ "$pass" -ge 2 ] && [ -n "$prev_aux" ] && [ "$cur_aux" = "$prev_aux" ]; then
        break
    fi
    prev_aux="$cur_aux"
done

if grep -E '^(Overfull|Missing character|LaTeX Warning:|LaTeX Font Warning:|Package .+ Warning:|pdfTeX warning)' "$doc.log"; then
    echo "Error: LaTeX warnings or overfull boxes detected in $doc.log" >&2
    exit 1
fi

cp "$doc.pdf" "$src/$doc.pdf"
