#!/usr/bin/env python3
"""Audit the Task 29 declarations and the submission wrapper after lake build."""
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]

AUDIT = r'''module

AUDIT_IMPORTS
import Lean.Util.CollectAxioms

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← Lean.getEnv
  let modules ← IO.FS.lines "MODULE_LIST"
  let mut count := 0
  for mod in modules do
    let some idx := env.getModuleIdx? mod.toName | throwError "Missing module {mod}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty module {mod}"
    for name in names do
      for axiomName in ← Lean.collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} depends on unexpected axiom {axiomName}"
    count := count + names.size
  IO.println s!"Axiom audit passed for {count} declarations in {modules.size} modules."
'''

REPLAY = r'''
import LeanChecker

open Lean

unsafe def replaySubmission : IO Unit := do
  let modules := (← IO.FS.lines "MODULE_LIST").map String.toName
  let mut imports : Array Import := #[]
  let mut regions : Array (ModuleData × CompactedRegion) := #[]
  let mut constants : Std.HashMap Name ConstantInfo := {}
  for mod in modules do
    let base ← findOLean mod
    let mut paths := #[base]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let path := level.adjustFileName base
      if ← path.pathExists then paths := paths.push path
    let parts ← readModuleDataParts paths
    let some (exported, _) := parts[0]? | throw <| IO.userError s!"Missing {mod}"
    let some (data, _) := parts.back? | throw <| IO.userError s!"Missing {mod}"
    regions := regions ++ parts
    for dep in exported.imports do
      if !modules.contains dep.module && !imports.contains dep then
        imports := imports.push dep
    for name in data.constNames, info in data.constants do
      if constants.contains name then throw <| IO.userError s!"Duplicate declaration {name}"
      constants := constants.insert name info
  let (_, state) ← importModulesCore imports |>.run
  let env ← finalizeImport state imports {} 0 false false (isModule := true)
  for mod in modules do
    if (env.getModuleIdx? mod).isSome then throw <| IO.userError s!"Already loaded {mod}"
  discard <| env.toKernelEnv.replay constants
  IO.println s!"Kernel replay passed for {constants.size} declarations in {modules.size} modules ({regions.size} parts)."
  env.freeRegions

#eval replaySubmission
'''


def main() -> None:
    modules = sorted(".".join(path.relative_to(ROOT).with_suffix("").parts)
                     for path in (ROOT / "Spectrum" / "Task29").rglob("*.lean"))
    modules.append("Solution")
    with tempfile.TemporaryDirectory() as directory:
        scratch = Path(directory)
        module_list = scratch / "modules.txt"
        module_list.write_text("\n".join(modules) + "\n", encoding="utf-8")
        for filename, code in (("Audit.lean", AUDIT), ("Replay.lean", REPLAY)):
            probe = scratch / filename
            code = code.replace("MODULE_LIST", module_list.as_posix())
            if filename == "Audit.lean":
                code = code.replace("AUDIT_IMPORTS", "\n".join(f"import all {mod}" for mod in modules))
            probe.write_text(code, encoding="utf-8")
            subprocess.run(["lake", "env", "lean", str(probe)], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
