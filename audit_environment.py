"""Audit compiled modules, proof placeholders and each source theorem's axioms.

Run with Python 3.10+ and the project's pinned Lean toolchain. No extra
packages or saved exports are required. For kernel replay use replay.py.
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
from replay import ROOT, STANDARD, theorem_names


# In addition to named source theorems, check compiler-generated bodies in
# every imported project module, including the main entry point.
INSPECT = """import Lean
import SequenceProofs

open Lean
run_cmd do
  let env ← getEnv
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if (`SequenceProofs).isPrefixOf mod then
      IO.println s!"MODULE {mod}"
      for ci in md.constants do
        match ci with
        | .axiomInfo val => throwError "project axiom {val.name}"
        | .thmInfo val =>
          if val.value.hasSorry then throwError "placeholder in {val.name}"
          IO.println s!"THEOREM {val.name}"
        | .defnInfo val =>
          if val.value.hasSorry then throwError "placeholder in {val.name}"
        | .opaqueInfo val =>
          if val.value.hasSorry then throwError "placeholder in {val.name}"
        | _ => pure ()
"""

AXIOM_LINE = re.compile(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
)


def inspect_output(output, expected, modules):
    seen, compiled, deps = set(), set(), {}
    for line in output.splitlines():
        if line.startswith("MODULE "):
            seen.add(line.removeprefix("MODULE "))
        elif line.startswith("THEOREM "):
            compiled.add(line.removeprefix("THEOREM "))
        elif match := AXIOM_LINE.fullmatch(line):
            name, raw = match.groups()
            if name in deps:
                raise ValueError(f"Duplicate axiom report for {name}")
            deps[name] = set(raw.split(", ")) if raw else set()
            if deps[name] - STANDARD:
                raise ValueError(f"Unexpected axioms in {name}: {sorted(deps[name] - STANDARD)}")
        elif line.strip():
            raise ValueError(f"Unexpected Lean output: {line}")
    if seen != modules:
        raise ValueError(f"Module list differs from sources: {sorted(seen ^ modules)}")
    if expected - compiled:
        raise ValueError(f"Missing compiled theorems: {sorted(expected - compiled)}")
    if set(deps) != expected:
        raise ValueError(f"Axiom reports differ from sources: {sorted(set(deps) ^ expected)}")
    print(f"OK  {len(seen)} modules including the root. No project axiom or placeholder.")
    print(f"OK  {len(expected)} named source theorems with compiled bodies and axiom reports.")
    for ax in sorted(STANDARD):
        print(f"{ax}: {sum(ax in v for v in deps.values())}")
    print(f"No axioms: {sum(not v for v in deps.values())}")


def main():
    expected = set(theorem_names())
    modules = {"SequenceProofs"} | {
        "SequenceProofs." + p.stem for p in (ROOT / "SequenceProofs").glob("*.lean")
    }
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory(prefix="sequence-audit-") as folder:
        source = Path(folder) / "Inspect.lean"
        reports = "".join(f"#print axioms {n}\n" for n in sorted(expected))
        source.write_text(INSPECT + "\n" + reports, encoding="utf-8")
        run = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
            cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        if run.returncode:
            sys.stdout.buffer.write(run.stdout)
            run.check_returncode()
        inspect_output(run.stdout.decode("utf-8"), expected, modules)


if __name__ == "__main__":
    main()
