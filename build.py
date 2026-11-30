#!/usr/bin/env python3
"""Recheck the complete Lean project with bounded certificate concurrency."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
import argparse
import shutil
import subprocess
import sys
import time

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--jobs", type=int, default=2, help="parallel certificate modules (default: 2)")
parser.add_argument("--lake", default="lake", help="path to the Lean 4.24.0 Lake executable")
args = parser.parse_args()
if args.jobs < 1:
    parser.error("--jobs must be positive")
lake = shutil.which(args.lake)
if not lake:
    parser.error("Lake was not found. Install the toolchain named in lean-toolchain, or pass --lake.")

def run(command):
    return subprocess.run([lake, *command], cwd=root, check=False)

if run(["build", "Spider.Certificates"]).returncode:
    raise SystemExit(1)

targets = sorted([p.stem for p in (root / "Spider").glob("CertificateData[0-9]*.lean")] +
                 [p.stem for p in (root / "Spider").glob("BridgeData[0-9]*.lean")])

def certificate(target):
    start = time.monotonic()
    proc = subprocess.run([lake, "build", f"Spider.{target}"], cwd=root,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    return target, proc.returncode, time.monotonic() - start, proc.stdout

failed = []
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    for completed in as_completed([pool.submit(certificate, name) for name in targets]):
        name, status, elapsed, output = completed.result()
        print(f"{name}: exit={status}, elapsed={elapsed:.1f}s", flush=True)
        if status:
            print(output, flush=True)
            failed.append(name)
if failed:
    raise SystemExit(f"Certificate modules failed: {failed}")

if run(["build", "Spider"]).returncode:
    raise SystemExit(1)
raise SystemExit(run(["env", "lean", "Audit.lean"]).returncode)
