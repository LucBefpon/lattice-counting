#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lean --version
lean -j1 -DwarningAsError=true -o "$out/Triangle.olean" Triangle.lean
LEAN_PATH="$out" leanchecker --fresh Triangle
