"""Compile the Lean examples and verify the theorem index in the prime-characteristic README."""

from pathlib import Path
import re
import subprocess


NAMESPACE = "HereditaryAtomicity.PrimeCounterexample"
README = Path("HereditaryAtomicity/PrimeCounterexample/README.md")
ROW = re.compile(r"\| \[(\w+)\]\(\1\.lean\) \| `([\w.]+)` \|")


def check_lean(source):
    subprocess.run(
        ["lake", "env", "lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
         "-DwarningAsError=true", "--stdin"],
        input=source, text=True, check=True,
    )


def main():
    source = README.read_text(encoding="utf-8")
    examples = re.findall(r"^```lean[ \t]*\n(.*?)^```[ \t]*$", source, re.MULTILINE | re.DOTALL)
    if not examples:
        raise SystemExit(f"No Lean example found in {README}")
    for example in examples:
        check_lean(example)

    rows = [match.groups() for line in source.splitlines() if (match := ROW.fullmatch(line))]
    if len(rows) != 5 or len({theorem for _, theorem in rows}) != 5:
        raise SystemExit(f"Expected five distinct indexed theorems in {README}")
    imports = [f"import {NAMESPACE}.{module}" for module, _ in rows]
    checks = ["open Lean in", "run_cmd do"]
    for module, theorem in rows:
        checks += [
            f"  unless (← findModuleOf? ``{NAMESPACE}.{theorem}) == some `{NAMESPACE}.{module} do",
            f'    throwError "The index should point to the defining module of {theorem}"',
        ]
    check_lean("\n".join(imports + checks) + "\n")
    print(f"Compiled {len(examples)} README code block(s) and verified the defining "
          f"modules of {len(rows)} indexed theorems.")


if __name__ == "__main__":
    main()
