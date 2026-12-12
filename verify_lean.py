"""Build the Lean library, check the printed claims and replay every declaration."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def need(condition, reason):
    if not condition:
        raise SystemExit(reason)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--fetch", action="store_true", help="get the imported Mathlib cache")
    cli.add_argument("--record", type=Path, help="write a new directory of verification logs")
    opts = cli.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    ledger = []

    def report(s):
        print(s, flush=True)
        ledger.append(s)

    def invoke(*cmd):
        print("$ " + " ".join(cmd), flush=True)
        run = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True, encoding="utf-8")
        if run.returncode:
            sys.exit(run.stdout + f"\nExit code {run.returncode}")
        return run.stdout.rstrip()

    modules = sorted((ROOT / "Signed").glob("*.lean"))
    lean_files = [ROOT / "Signed.lean"] + modules
    audit = ROOT / "Audit.lean"
    sources = lean_files + [audit, ROOT / "Replay.lean", Path(__file__).resolve(),
                             ROOT / "lake-manifest.json", ROOT / "lean-toolchain",
                             ROOT / "lakefile.toml"]
    digests = []
    for file in sources:
        data = file.read_bytes()
        name = file.relative_to(ROOT).as_posix()
        digests.append(f"{hashlib.sha256(data).hexdigest()}  {name}")
        if file in lean_files:
            # An extra source check. The independent kernel and axiom tests below
            # are authoritative, including for generated and private declarations.
            forbidden = r"\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|opaque)\b"
            need(not re.search(forbidden, data.decode("utf-8")), f"Review {name}")

    root_imports = (ROOT / "Signed.lean").read_text("utf-8").splitlines()
    expected = [f"import Signed.{file.stem}" for file in modules]
    need(expected and expected == root_imports, "Signed.lean must import every module once")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text("utf-8"))
    revision = next(d["rev"] for d in manifest["packages"] if d["name"] == "mathlib")
    report("Toolchain: " + (ROOT / "lean-toolchain").read_text("utf-8").strip())
    report("Mathlib: " + revision)
    report("Project source modules: " + str(len(modules)) + " plus Signed.lean")
    if opts.fetch:
        deps = sorted({line.split()[1] for file in modules
                       for line in file.read_text("utf-8").splitlines()
                       if line.startswith("import Mathlib.")})
        invoke("lake", "exe", "cache", "get", *deps)

    build = invoke("lake", "build", "Signed")
    report("lake build Signed: PASS")
    report(invoke("lake", "env", "lean", "--version"))
    actual = invoke("git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD")
    need(actual == revision, "Unexpected Mathlib checkout")
    outputs = invoke("lake", "env", "lean", "Audit.lean")
    claims = re.findall(r"^#print axioms (Signed\.\S+)", audit.read_text("utf-8"), re.M)
    statements = re.findall(r"^#check (Signed\.\S+)", audit.read_text("utf-8"), re.M)
    need(claims and statements == claims and len(claims) == len(set(claims)),
         "Each audited statement must be printed and audited once")
    for claim in claims:
        match = re.search(rf"'{re.escape(claim)}' depends on axioms: \[([^]]*)\]", outputs)
        need(match, f"Missing axiom output for {claim}")
        need(set(match[1].split(", ")) <= ALLOWED, f"Unexpected dependency in {claim}")
    report(f"lake env lean Audit.lean: PASS ({len(claims)} named statements)")
    replay = invoke("lake", "env", "lean", "--run", "Replay.lean")
    need(replay.endswith("PASS kernel replay and transitive axiom audit"), "Replay incomplete")
    for file in modules:
        need(f"PASS Signed.{file.stem} |" in replay, f"Replay missed {file.name}")
    report("lake env lean --run Replay.lean")
    report(replay)
    if opts.record:
        opts.record.mkdir(parents=True, exist_ok=False)
        for filename, content in (("run.txt", "\n".join(ledger)), ("axioms.txt", outputs),
                                  ("source.sha256", "\n".join(sorted(digests))),
                                  ("build.txt", build)):
            (opts.record / filename).write_bytes((content + "\n").encode("utf-8"))


if __name__ == "__main__":
    main()
