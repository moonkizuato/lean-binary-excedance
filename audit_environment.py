"""Check the compiled project, including its private helper theorems.

Run with Python 3.10+ and the Lean toolchain pinned by this project.
For kernel replay of the same declarations, run replay.py.
"""
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


# Lean knows how private names were encoded. Keep the full kernel name for
# leanexport and the source name for matching. Check generated bodies too.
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
          let src := (privateToUserName? val.name).getD val.name
          let axioms ← collectAxioms val.name
          IO.println (Json.mkObj [
            ("name", toJson val.name.toString),
            ("source", toJson src.toString),
            ("axioms", toJson (axioms.map (·.toString))) ]).compress
        | .defnInfo val =>
          if val.value.hasSorry then throwError "placeholder in {val.name}"
        | .opaqueInfo val =>
          if val.value.hasSorry then throwError "placeholder in {val.name}"
        | _ => pure ()
"""


def source_declarations():
    """Read this project's named declarations and their expected visibility."""
    decls = {}
    modules = {"SequenceProofs"}
    for path in sorted((ROOT / "SequenceProofs").glob("*.lean")):
        module = "SequenceProofs." + path.stem
        modules.add(module)
        stack = []
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            elif line.startswith("end "):
                if not stack or stack.pop() != line.split()[1]:
                    raise ValueError(f"Namespace mismatch in {path.name}")
            elif m := re.match(r"^(?:@\[[^]]+\] )?(private )?(?:theorem|lemma) +(\S+)", line):
                name = ".".join(stack + [m[2]])
                key = (module, name)
                if key in decls:
                    raise ValueError(f"Duplicate theorem in {module}: {name}")
                decls[key] = bool(m[1])
        if stack:
            raise ValueError(f"Unclosed namespace in {path.name}")
    public = {name for (_, name), private in decls.items() if not private}
    audit = (ROOT / "Audit.lean").read_text(encoding="utf-8")
    checks = re.findall(r"^#check (\S+)", audit, re.M)
    reports = re.findall(r"^#print axioms (\S+)", audit, re.M)
    if not checks or checks != reports or len(checks) != len(set(checks)):
        raise ValueError("Audit.lean needs one matching axiom report per checked statement")
    missing = {"SequenceProofs." + name for name in checks} - public
    if missing:
        raise ValueError(f"Audit.lean names are missing or private: {sorted(missing)}")
    return decls, modules


def inspect_output(output, expected, modules):
    seen, roots, deps = set(), {}, {}
    module = None
    for line in output.splitlines():
        if line.startswith("MODULE "):
            module = line.removeprefix("MODULE ")
            seen.add(module)
            continue
        if not line.strip():
            continue
        item = json.loads(line)
        name, src = item["name"], item["source"]
        axioms = set(item["axioms"])
        if axioms - STANDARD:
            raise ValueError(f"Unexpected axioms in {name}: {sorted(axioms - STANDARD)}")
        key = (module, src)
        if key not in expected:
            continue  # Compiler-generated lemmas are not source roots.
        if expected[key] != (name != src):
            raise ValueError(f"Visibility mismatch: {key}")
        if key in roots or name in deps:
            raise ValueError(f"Duplicate compiled theorem: {name}")
        roots[key] = name
        deps[name] = axioms
    if seen != modules:
        raise ValueError(f"Module list differs from sources: {sorted(seen ^ modules)}")
    missing = expected.keys() - roots.keys()
    if missing:
        raise ValueError(f"Missing compiled theorems: {sorted(missing)}")
    private = sum(expected.values())
    print(f"OK  {len(seen)} modules including the root. No project axiom or placeholder.")
    print(f"OK  {len(roots)} named theorems: {len(roots)-private} public, {private} private.")
    for ax in sorted(STANDARD):
        print(f"{ax}: {sum(ax in v for v in deps.values())}")
    print(f"No axioms: {sum(not v for v in deps.values())}", flush=True)
    return [roots[key] for key in expected]


def inspect_environment():
    """Return the checked kernel names, including private dependencies."""
    expected, modules = source_declarations()
    with tempfile.TemporaryDirectory(prefix="sequence-audit-") as folder:
        source = Path(folder) / "Inspect.lean"
        source.write_text(INSPECT, encoding="utf-8")
        run = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
            cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        if run.returncode:
            sys.stdout.buffer.write(run.stdout)
            run.check_returncode()
        return inspect_output(run.stdout.decode("utf-8"), expected, modules)


if __name__ == "__main__":
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    inspect_environment()
