"""Verify the frozen source manifest and inspect the actual Lean axiom reports.

Pass --live to build and run the inspections on the local checkout as well.
"""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
EVIDENCE = ROOT / "evidence"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPLAY = [
    "CVQKD.Discrete.OpticalScore", "CVQKD.Discrete.Radial.Endpoint",
    "CVQKD.Discrete.Abort.Security", "CVQKD.Discrete.Refined.Security",
    "CVQKD.Discrete.Ledger.Targets",
]
LEAN = ["lake", "env", "lean", "-j1", "-DautoImplicit=false", "-DwarningAsError=true"]


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def verify_files():
    pairs = [line.split("  ", 1) for line in (EVIDENCE / "SHA256SUMS").read_text().splitlines()]
    names = {path for _, path in pairs}
    modules = {".".join(f.relative_to(ROOT / "formal").with_suffix("").parts)
               for f in (ROOT / "formal").rglob("*.lean")}
    listed = {p for p in names if p.startswith("formal/")}
    require(len(names) == len(pairs), "Duplicate paths in manifest")
    require({"formal/" + m.replace(".", "/") + ".lean" for m in modules} == listed,
            "Incomplete source coverage")
    for expected, path in pairs:
        actual = hashlib.sha256((ROOT / path).read_bytes()).hexdigest()
        require(actual == expected, "File differs from recorded input: " + path)
    print(f"Matched {len(modules)} modules and {len(pairs)-len(modules)} other files.")
    return modules


def axiom_reports(log):
    pairs = re.findall(r"^'(.+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",
                       log, re.M)
    reports = {}
    for name, text in pairs:
        axioms = {s.strip() for s in text.split(",") if s.strip()}
        require(name not in reports, "Duplicate axiom report for " + name)
        require(axioms <= ALLOWED, f"Unexpected axioms for {name}: {axioms-ALLOWED}")
        reports[name] = axioms
    return reports


def inspect(modules, all_log, endpoint_log, replay):
    loaded = re.findall(r"^MODULE\t(\S+)$", all_log, re.M)
    require(set(loaded) == modules and len(loaded) == len(modules), "Import coverage mismatch")
    reports = axiom_reports(all_log)
    require(re.findall(r"^DECLARATIONS\t(\d+)$", all_log, re.M) == [str(len(reports))],
            "Axiom report count mismatch")
    safety = re.findall(r"^PROJECT_SAFETY_PASSED\t(\d+)\t(\d+)\t(\d+)$", all_log, re.M)
    require(len(safety) == 1 and sum(map(int, safety[0][:2])) == len(reports),
            "Missing or incomplete safety audit")
    endpoints = axiom_reports(endpoint_log)
    requested = re.findall(r"^#print axioms (\S+)$", (ROOT / "scripts/Check.lean").read_text(), re.M)
    require(set(requested) == set(endpoints) and len(endpoints) == 7, "Missing endpoint")
    for name in requested:
        require(reports.get(name) == endpoints[name], "Inconsistent reports for " + name)
    require(sorted(re.findall(r"^replaying (\S+)$", replay, re.M)) == sorted(REPLAY),
            "Kernel replay coverage mismatch")
    print(f"Verified {len(reports)} axiom reports, {len(endpoints)} selected results "
          f"and {len(REPLAY)} replayed modules.")


def saved(name):
    data = (EVIDENCE / (name + ".log")).read_text()
    require(data.startswith("$ ") and data.endswith("\nexit 0\n"), "Incomplete log: " + name)
    return data


def run(cmd):
    print("$", *cmd, flush=True)
    return subprocess.check_output(cmd, cwd=ROOT, text=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--live", action="store_true", help="also run Lake, Lean and leanchecker")
    args = parser.parse_args()
    modules = verify_files()
    print("Inspecting saved reports.")
    require("Build completed successfully" in saved("build"), "Build did not complete")
    inspect(modules, saved("all-axioms"), saved("endpoints"), saved("replay"))
    if args.live:
        subprocess.run(["lake", "build", "CVQKD"], cwd=ROOT, check=True)
        statements = run(LEAN + ["scripts/Check.lean"])
        print(statements)
        closure = run(LEAN + ["scripts/Closure.lean"])
        axioms = run(LEAN + ["scripts/AllAxioms.lean"])
        replay = run(["lake", "env", "leanchecker", "--verbose"] + REPLAY)
        inspect(modules, closure + "\n" + axioms, statements, replay)
