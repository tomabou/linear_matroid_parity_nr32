"""Check the proof manifests and the recorded Lean audit without building."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def verify(message, condition):
    if not condition:
        raise SystemExit(message)


def read_manifest(name):
    rows = (ROOT / name).read_text(encoding="utf-8").splitlines()
    files = {}
    for row in rows:
        digest, filename = row.split("  ", 1)
        path = ROOT / filename
        verify(f"Invalid file in {name}: {filename}",
               filename not in files and not path.is_symlink() and
               path.is_file() and ROOT in path.resolve().parents)
        verify(f"Hash mismatch: {filename}", sha256(path.read_bytes()).hexdigest() == digest)
        files[filename] = digest
    return files


def main():
    base = read_manifest("sources.sha256")
    proof = read_manifest("PROOF-SHA256SUMS")
    extras = {"sources.sha256", "UnitCostReview.lean", "tests/check_paper.py",
              "scripts/check_files.py", "scripts/verify.sh", "examples/Paper.lean"}
    verify("Proof inventory differs from release and review inputs",
           proof.keys() == set(base) | extras)
    modules = {"UMP.lean"}
    for subdir in ("OAI", "UMP"):
        modules.update(p.relative_to(ROOT).as_posix() for p in (ROOT/subdir).rglob("*.lean"))
    names = {p[:-5].replace("/", ".") for p in modules}
    verify("Incomplete Lean library", modules <= base.keys() and
           {"UMP.UnitGreedy", "UMP.UnitWidth", "UMP.UnitDeterministic"} <= names)
    log = (ROOT / "docs/replay-archives.txt").read_text(encoding="utf-8")
    for name in ["UnitCostReview.lean", "sources.sha256"]:
        verify("Log does not identify " + name, proof[name] in log[:1300])
    entries = re.findall(r"^checked (\S+) (\d+) (\d+)$", log, re.M)
    verify("Audit coverage mismatch", Counter(m for m, _, _ in entries) == Counter(names))
    totals = tuple(sum(int(record[index]) for record in entries) for index in (1, 2))
    verify("Audit count mismatch",
           f"{len(names)} modules, {totals[0]} declarations, {totals[1]} theorems" in log[:1300])
    for decl in ["UMP.any_field_core", "UMP.real_core", "UMP.deterministic_unit_cost",
                 "UnitCostReview.checkCore", "UnitCostReview.checkAll"]:
        verify("Missing result for " + decl,
               f"'{decl}' depends on axioms: [propext, Classical.choice, Quot.sound]" in log)
    verify("Missing kernel replay", "replaying UMP with --fresh" in log and
           "Both theorems, full source audit and fresh replay passed." in log)
    print(f"Checked {len(proof)} inputs and the recorded inventory of {len(names)} modules.")
    print("File and log checks only. No Lean compilation in this step.")


if __name__ == "__main__":
    main()
