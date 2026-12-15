#!/bin/sh
# Run with a local TeX Live / TinyTeX installation. No shell escape or auto-download.
set -eu
cd "$(dirname "$0")"
src=$PWD
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export TEXINPUTS="$src:" SOURCE_DATE_EPOCH=1797336000 FORCE_SOURCE_DATE=1 TZ=UTC
cd "$out"
for pass in 1 2 3; do
    pdflatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode reversals.tex > build.log || {
        tail -40 build.log
        exit 1
    }
done
if grep -E '^(Overfull|Missing character|LaTeX Warning:|LaTeX Font Warning:|Package .+ Warning:|pdfTeX warning)' reversals.log; then
    exit 1
fi
cp reversals.pdf "$src/reversals.pdf"
