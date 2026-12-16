#!/usr/bin/env python3
"""Check the published manifest and run the pinned build and kernel replay."""
from hashlib import sha256
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "lean"))
import verify2


def recorded_snapshot(name: str) -> list[str]:
    if not re.fullmatch(r"[a-zA-Z0-9_-]+", name):
        raise SystemExit("Invalid snapshot name")
    folder = ROOT / "checks"
    endpoints = (folder / f"{name}.modules").read_text().split()
    record = (folder / f"{name}.log").read_text()
    graph, paths = verify2.local_graph([], endpoints)
    expected = set(re.findall(r"^\[\d+/\d+\] (\S+)", record, re.M))
    if set(graph) != expected:
        raise SystemExit("Recorded and local module lists disagree")
    h = sha256()
    for module in sorted(graph):
        p = paths[module]
        if ROOT not in p.resolve().parents:
            raise SystemExit(f"Missing bundled source: {module}")
        h.update(module.encode() + b"\0" + sha256(p.read_bytes()).digest())
    if f"Local source digest {h.hexdigest()}" not in record:
        raise SystemExit("Source hash differs from recorded snapshot")
    if record.count("joint kernel replay complete") != 2 or "All requested checks passed" not in record:
        raise SystemExit("Incomplete verification record")
    print(f"{name}  {len(graph)} modules  SHA-256 {h.hexdigest()}", flush=True)
    return endpoints


def main() -> None:
    current = (ROOT / "checks/default").read_text().strip()
    if sys.argv[1:2] == ["--audit"]:
        if len(sys.argv) > 3:
            raise SystemExit("Usage: python3 verify.py --audit [snapshot]")
        recorded_snapshot(sys.argv[2] if len(sys.argv) == 3 else current)
        return
    if not any(x.split("=")[0] in ("--module", "--track", "--help", "-h") for x in sys.argv[1:]):
        for entry in recorded_snapshot(current):
            sys.argv.extend(["--module", entry])
    verify2.main()


if __name__ == "__main__":
    main()
