"""Build, export every theorem and replay its closed dependency graph.

Run with the Lean version specified in lean-toolchain and Python 3.10+.
Use --all to include the extra checkers from the official Lean distribution.
Only generated temporary files are removed at exit.
"""
import argparse
import json
import sys
import subprocess
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
from audit_environment import ROOT, STANDARD, inspect_environment


def inspect_export(path, expected):
    names = {0: ""}
    found = set()
    axioms = set()
    with path.open("rb") as stream:
        for raw in stream:
            if not raw.startswith((b'{"in":', b'{"axiom":', b'{"thm":')):
                continue
            data = json.loads(raw)
            if "in" in data:
                part = data.get("str") or data["num"]
                parent = names[part["pre"]]
                name = part["str"] if "str" in part else str(part["i"])
                names[data["in"]] = (parent + "." if parent else "") + name
            elif "axiom" in data:
                axioms.add(names[data["axiom"]["name"]])
            elif "thm" in data:
                found.add(names[data["thm"]["name"]])
    missing = set(expected) - found
    if missing:
        raise ValueError(f"Missing exported theorems: {sorted(missing)}")
    if axioms - STANDARD:
        raise ValueError(f"Unexpected axioms: {sorted(axioms - STANDARD)}")
    print(f"Export verified: {len(expected)} theorem roots. Axioms: {sorted(axioms)}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="Run all six bundled checker binaries")
    args = parser.parse_args()
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "Audit.lean"], cwd=ROOT, check=True)
    names = inspect_environment()
    with tempfile.TemporaryDirectory(prefix="lean-replay-") as folder:
        export = Path(folder).resolve() / "proofs.ndjson"
        config = export.with_name("nanoda.json")
        # The audited kernel names can exceed the Windows command-line limit.
        # Use the pinned exporter API with the same closed list of roots.
        root_file = export.with_name("roots.txt")
        root_file.write_text("\n".join(names)+"\n", encoding="utf-8", newline="\n")
        with export.open("wb") as f:
            subprocess.run(["lake", "env", "lean", "--run", "ExportRoots.lean", str(root_file)],
                           cwd=ROOT, stdout=f, check=True)
        inspect_export(export, names)
        commands = [["leanchecker", "--from-export", export]]
        if args.all:
            config.write_text(json.dumps({
                "use_stdin": False,
                "export_file_path": str(export),
                "permitted_axioms": sorted(STANDARD),
                "unpermitted_axiom_hard_error": True,
                "num_threads": 4,
                "nat_extension": True,
                "string_extension": True,
            }), encoding="utf-8")
            commands += [
                ["leanchecker-paranoid", "--from-export", export],
                ["lean4lean", "--import", export],
                ["nanoda_bin", config],
                ["con-leche", export],
                ["con-ron", export],
            ]
        for command in commands:
            print(f"Running {command[0]} ...", flush=True)
            subprocess.run(["lake", "env", *command], cwd=ROOT, check=True)
        print(f"OK  {len(commands)} checkers accepted the export.", flush=True)


if __name__ == "__main__":
    main()
