"""List the transitive cache roots imported directly by this checkout."""
from pathlib import Path
import re

def roots():
    imports = set()
    for directory in ("UMP", "OAI", "tests", "scripts"):
        for path in Path(directory).rglob("*.lean"):
            imports.update(re.findall(r"^\s*(?:public +)?import +(?:all +)?(Mathlib(?:\.\w+)*)",
                                      path.read_text(encoding="utf-8"), re.M))
    return sorted(imports)

if __name__ == "__main__":
    print(*roots(), sep="\n")
