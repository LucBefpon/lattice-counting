#!/usr/bin/env python3
"""Standalone Lean 4.36.0 compiler & fresh kernel checker for the 60 local Lean files
(53 baseline modules + 7 Followup bit-length modules) in this package.

Requires Lean 4.36.0 (`lean`, `leanchecker`) and compiled Mathlib4 `.olean` directories
passed via `--mathlib-path` (colon-separated `LEAN_PATH` entries).
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

EXPECTED_GITHASH = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
IMP_RE = re.compile(
    r"^\s*(?:(?:public|private|meta|all)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)",
    re.M,
)


def strip_lean_comments(text: str) -> str:
    out, i, n, depth, in_str = [], 0, len(text), 0, False
    while i < n:
        c = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth > 0:
            if c == "/" and nxt == "-":
                depth += 1
                i += 2
            elif c == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if c == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if c == "\\" and i + 1 < n:
                i += 2
            elif c == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if c == "/" and nxt == "-":
                depth = 1
                i += 2
            elif c == "-" and nxt == "-":
                while i < n and text[i] != "\n":
                    i += 1
            elif c == '"':
                in_str = True
                i += 1
            else:
                out.append(c)
                i += 1
    return "".join(out)


def find_toolchain() -> Path:
    candidates = [
        Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0",
    ]
    which_lean = shutil.which("lean")
    if which_lean:
        candidates.append(Path(which_lean).resolve().parent.parent)
    for tc in candidates:
        lean = tc / "bin/lean"
        if lean.is_file():
            gh = subprocess.check_output([str(lean), "--githash"], text=True).strip()
            if gh == EXPECTED_GITHASH:
                return tc
    sys.exit(f"Lean 4.36.0 (githash {EXPECTED_GITHASH}) not found.")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--mathlib-path",
        required=True,
        help="Path (or os.pathsep-separated paths) to compiled Mathlib4 .olean directories",
    )
    ap.add_argument(
        "--out-dir",
        help="Output directory for compiled .olean files (default: temporary directory removed on exit)",
    )
    ap.add_argument("--workers", type=int, default=3, help="Concurrent Lean workers (default 3)")
    ap.add_argument("--skip-leanchecker", action="store_true", help="Skip leanchecker --fresh")
    args = ap.parse_args()

    lean_dir = Path(__file__).resolve().parent
    tc = find_toolchain()
    lean = str(tc / "bin/lean")
    leanchecker = str(tc / "bin/leanchecker")

    # Discover all 60 local .lean modules
    mods: dict[str, Path] = {}
    for p in sorted(lean_dir.rglob("*.lean")):
        rel = p.relative_to(lean_dir).with_suffix("")
        mods[".".join(rel.parts)] = p
    deps: dict[str, set[str]] = {}
    for name, p in mods.items():
        imps = IMP_RE.findall(strip_lean_comments(p.read_text(encoding="utf-8", errors="replace")))
        deps[name] = {d for d in imps if d in mods}

    tmp_obj = None
    if args.out_dir:
        out_dir = Path(args.out_dir).resolve()
        out_dir.mkdir(parents=True, exist_ok=True)
    else:
        tmp_obj = tempfile.TemporaryDirectory(prefix="threshold-lean-verify-")
        out_dir = Path(tmp_obj.name)

    try:
        env = {
            **os.environ,
            "LEAN_PATH": os.pathsep.join([str(out_dir), args.mathlib_path, str(tc / "lib/lean")]),
            "LEAN_NUM_THREADS": "2",
        }
        env.pop("LEAN_SRC_PATH", None)

        indeg = {m: len(deps[m]) for m in mods}
        rdeps: dict[str, list[str]] = {m: [] for m in mods}
        for m, ds in deps.items():
            for d in ds:
                rdeps[d].append(m)
        ready = sorted([m for m, k in indeg.items() if k == 0])
        done, t0 = 0, time.monotonic()

        def build_one(m: str) -> str:
            rel = mods[m].relative_to(lean_dir)
            target = out_dir / rel.with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            r = subprocess.run(
                [lean, "-j2", "-o", str(target), str(rel)],
                env=env,
                cwd=lean_dir,
                capture_output=True,
                text=True,
            )
            if r.returncode != 0:
                raise RuntimeError(f"Failed {m}:\n{r.stdout}\n{r.stderr}")
            return r.stdout + r.stderr

        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            inflight = {}
            while ready or inflight:
                while ready and len(inflight) < args.workers:
                    m = ready.pop(0)
                    inflight[pool.submit(build_one, m)] = m
                done_futs, _ = wait(inflight.keys(), return_when=FIRST_COMPLETED)
                for f in done_futs:
                    m = inflight.pop(f)
                    out_txt = f.result()
                    if m == "Followup.Audit" and out_txt.strip():
                        print("--- Followup.Audit ---", flush=True)
                        print(out_txt.strip(), flush=True)
                    elif out_txt.strip():
                        print(f"[warn {m}] {out_txt.strip()}", flush=True)
                    done += 1
                    for nxt in rdeps[m]:
                        indeg[nxt] -= 1
                        if indeg[nxt] == 0:
                            ready.append(nxt)
                    ready.sort()
        print(f"Compiled {done}/{len(mods)} local modules in {time.monotonic() - t0:.1f}s", flush=True)

        if not args.skip_leanchecker:
            print("Running leanchecker --fresh Followup.Audit ...", flush=True)
            r = subprocess.run(
                [leanchecker, "--fresh", "Followup.Audit"],
                env=env,
                capture_output=True,
                text=True,
            )
            if r.returncode != 0:
                sys.exit(f"leanchecker FAILED:\n{r.stdout}\n{r.stderr}")
            print("PASS leanchecker --fresh Followup.Audit", flush=True)
    finally:
        if tmp_obj is not None:
            tmp_obj.cleanup()


if __name__ == "__main__":
    main()
