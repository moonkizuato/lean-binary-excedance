"""Build, export every theorem and replay its closed dependency graph.

Run with the Lean version specified in lean-toolchain and Python 3.10+.
Use --all to include the extra checkers from the official Lean distribution.
Only generated temporary files are removed at exit.
"""
import argparse
import json
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def theorem_names():
    """All theorem declarations in this project's simple namespace layout."""
    names = []
    for path in sorted((ROOT / "SequenceProofs").glob("*.lean")):
        stack = []
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            elif line.startswith("end "):
                if stack.pop() != line.split()[1]:
                    raise ValueError(f"Namespace mismatch in {path.name}")
            elif match := re.match(r"^(?:@\[[^]]+\] )?theorem +(\S+)", line):
                names.append(".".join(stack + [match[1]]))
        if stack:
            raise ValueError(f"Unclosed namespace in {path.name}")
    if not names or len(names) != len(set(names)):
        raise ValueError("Missing or duplicate theorem name")
    audit = (ROOT / "Audit.lean").read_text(encoding="utf-8")
    expected = {"SequenceProofs." + s for s in re.findall(r"^#print axioms (\S+)", audit, re.M)}
    if not expected or not expected.issubset(names):
        raise ValueError(f"Audit list and source disagree: {expected.difference(names)}")
    return names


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
    names = theorem_names()
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "Audit.lean"], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory(prefix="lean-replay-") as folder:
        export = Path(folder).resolve() / "proofs.ndjson"
        config = export.with_name("nanoda.json")
        with export.open("wb") as f:
            subprocess.run(["lake", "env", "leanexport", "SequenceProofs", "--", *names],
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
