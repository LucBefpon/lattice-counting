#!/bin/sh
# Deterministically build both papers with a local TeX Live / TinyTeX installation.
# No shell escape, no network access, zero hard-coded private paths.
set -eu

cd "$(dirname "$0")"
src=$PWD


PDFLATEX="${PDFLATEX:-pdflatex}"
if ! command -v "$PDFLATEX" >/dev/null 2>&1 && [ ! -x "$PDFLATEX" ]; then
    echo "Error: pdflatex not found ($PDFLATEX). Install TeX Live / TinyTeX or set PDFLATEX=/path/to/pdflatex." >&2
    exit 1
fi

out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

export TEXINPUTS="$src:"
export SOURCE_DATE_EPOCH=1797336000
export FORCE_SOURCE_DATE=1
export TZ=UTC

cd "$out"
for doc in helly fractional; do
prev_aux=""
for pass in 1 2 3 4; do
    "$PDFLATEX" -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode "$doc.tex" > build.log || {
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

if grep -E '^(Overfull|Missing character|LaTeX Warning:|LaTeX Font Warning:|Package .+ Warning:|pdfTeX warning)|There were undefined references|Citation .* undefined' "$doc.log"; then
    echo "Error: LaTeX warnings, undefined references/citations, or overfull boxes detected in $doc.log" >&2
    exit 1
fi

cp "$doc.pdf" "$src/$doc.pdf"

done
