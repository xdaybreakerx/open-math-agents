"""Build the local proof modules from a pinned Formal Conjectures checkout."""

import os
from pathlib import Path
import re
import subprocess
import sys

PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
ROOT = Path(__file__).resolve().parent
OUTPUT = ROOT / ".build"
IMPORT = re.compile(r"^import\s+([\w.]+)", re.MULTILINE)


def module_path(root, module, suffix):
    return root.joinpath(*module.split(".")).with_suffix(suffix)


def build(module, done, env):
    if module in done:
        return
    source = module_path(ROOT, module, ".lean")
    for dependency in IMPORT.findall(source.read_text()):
        if module_path(ROOT, dependency, ".lean").is_file():
            build(dependency, done, env)
    target = module_path(OUTPUT, module, ".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(
        ["lean", f"--root={ROOT}", "-o", str(target), str(source)],
        env=env,
        check=True,
    )
    done.add(module)


if __name__ == "__main__":
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    if commit != PIN:
        sys.exit(f"Run this with lake env from Formal Conjectures at {PIN}.")
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(OUTPUT), env.get("LEAN_PATH")]))
    done = set()
    for module in sys.argv[1:] or ["BSDMomentReduction", "BSDTwistExample", "BSDLocalForms", "BSDSplitTwistConic"]:
        build(module, done, env)
