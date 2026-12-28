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
LIBRARIES = ("SequenceProofs", "Sharp", "WordBases")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


# Lean knows how private names were encoded. Keep the full kernel name for
# leanexport and the source name for matching. Check generated bodies too.
INSPECT = """import Lean
import SequenceProofs
import Sharp
import WordBases

open Lean
run_cmd do
  let env ← getEnv
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if (`SequenceProofs).isPrefixOf mod || (`Sharp).isPrefixOf mod || (`WordBases).isPrefixOf mod then
      IO.println s!"MODULE {mod}"
      for ci in md.constants do
        if ci.isAxiom then throwError "project axiom {ci.name}"
        if ci.isUnsafe then throwError "unsafe declaration {ci.name}"
        if ci.type.hasSorry then throwError "placeholder in type of {ci.name}"
        if let some body := ci.value? (allowOpaque := true) then
          if body.hasSorry then throwError "placeholder in {ci.name}"
          let src := (privateToUserName? ci.name).getD ci.name
          let axioms ← collectAxioms ci.name
          IO.println (Json.mkObj [
            ("name", toJson ci.name.toString),
            ("source", toJson src.toString),
            ("isTheorem", toJson ci.isTheorem),
            ("axioms", toJson (axioms.map (·.toString))) ]).compress
"""


def source_declarations():
    """Read this project's named declarations and their expected visibility."""
    decls = {}
    modules = set()
    paths = [ROOT / f"{lib}.lean" for lib in LIBRARIES]
    paths.extend(path for lib in LIBRARIES for path in (ROOT / lib).rglob("*.lean"))
    for path in sorted(paths):
        module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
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
    # Audit.lean opens SequenceProofs. The Sharp statements use qualified names.
    missing = {name for name in checks if name not in public and "SequenceProofs." + name not in public}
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
        name = item["name"]
        axioms = set(item["axioms"])
        if axioms - STANDARD:
            raise ValueError(f"Unexpected axioms in {name}: {sorted(axioms - STANDARD)}")
        if not item["isTheorem"]:
            continue
        src = item["source"]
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
    print(f"OK  {len(seen)} modules including all library roots. No project axiom or placeholder.")
    print(f"OK  {len(roots)} named theorems: {len(roots)-private} public, {private} private.")
    for lib in LIBRARIES:
        print(f"{lib}: {sum(mod.split('.')[0] == lib for mod, _ in roots)} theorem roots")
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
