"""Check the checkpoint in a prepared formal-conjectures Lake environment."""

import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from graphlib import TopologicalSorter


def main():
    root = Path(__file__).resolve().parent
    imports = re.compile(r"^(?:public )?import\s+([\w.]+)", re.MULTILINE)
    files = sorted(root.glob("*.lean")) + sorted((root / "OMAReductions").glob("*.lean"))
    modules = {
        ".".join(path.relative_to(root).with_suffix("").parts): path for path in files
    }
    order = TopologicalSorter(
        {
            name: set(imports.findall(path.read_text(encoding="utf-8"))) & modules.keys()
            for name, path in modules.items()
        }
    )
    with tempfile.TemporaryDirectory(prefix="molloy-reed-check-") as directory:
        build = Path(directory)
        env = dict(os.environ, LEAN_PATH=directory + os.pathsep + os.environ.get("LEAN_PATH", ""))
        for name in order.static_order():
            relative = modules[name].relative_to(root)
            source = build / relative
            source.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(modules[name], source)
            print(name, flush=True)
            subprocess.run(
                ["lean", "-DwarningAsError=true", "-o", str(relative.with_suffix(".olean")), str(relative)],
                cwd=build, env=env, check=True,
            )
        for source in sorted((root / "submission").glob("*.lean")):
            print(source.name, flush=True)
            shutil.copyfile(source, build / source.name)
            subprocess.run(
                ["lean", "-DwarningAsError=true", source.name], cwd=build, env=env, check=True,
            )


if __name__ == "__main__":
    main()
