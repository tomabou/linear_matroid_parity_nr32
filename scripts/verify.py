"""Verify both mathematical modules and the coverage of the public audit."""
from argparse import ArgumentParser
from pathlib import Path
from hashlib import sha256
from subprocess import run, PIPE, STDOUT
import os
import re

root = Path(__file__).resolve().parents[1]
os.chdir(root)
parser = ArgumentParser()
parser.add_argument("--fresh", action="store_true", help="replay into an empty Lean environment")
parser.add_argument("--release", action="store_true", help="require both closed unit-cost algorithm theorems")
parser.add_argument("--record", action="store_true", help="write reviewed source hashes only")
parser.add_argument("--archives", action="store_true", help="use bootstrap.py package overrides")
args = parser.parse_args()
if args.archives:
    if not Path(".lake/overrides.json").exists():
        parser.error("run scripts/bootstrap.py first")
    if Path(".lake/lean/bin/lake").exists():
        os.environ["PATH"] = str(root / ".lake/lean/bin") + os.pathsep + os.environ["PATH"]
if args.record and (args.fresh or args.release):
    parser.error("use --record by itself")

files = sorted([Path("UMP.lean"), *Path("UMP").rglob("*.lean"), *Path("OAI").rglob("*.lean")])
tests = [Path("tests/Examples.lean"), Path("tests/Regressions.lean")]
pins = tests + list(map(Path, ["lean-toolchain","lakefile.toml","lake-manifest.json","replay.sh",
                      "scripts/Audit.lean","scripts/Release.lean.in","scripts/verify.py",
                      "scripts/bootstrap.py","scripts/mathlib_imports.py","scripts/dist.sha256","LICENSES/OAI-ORIGIN","LICENSES/OAI-Apache-2.0.txt"]))
expected = {'.'.join(p.with_suffix('').parts) for p in files}
for p in files + pins:
    if not p.is_file() or p.is_symlink():
        raise SystemExit(f"missing regular file {p}")
record = "".join(f"{sha256(p.read_bytes()).hexdigest()}  {p.as_posix()}\n" for p in sorted(files + pins))
manifest = Path("sources.sha256")
if args.record:
    manifest.write_text(record,encoding="utf-8")
    print("Recorded proof inputs. No proof check ran.")
    raise SystemExit()
if not manifest.is_file() or manifest.read_text(encoding="utf-8") != record:
    raise SystemExit("Proof input hash mismatch. Review the changes, then use bash replay.sh --record.")

def command(*cmd, capture=False, source=None):
    if args.archives and cmd[0] == "lake":
        cmd = ("lake", "--packages=.lake/overrides.json", *cmd[1:])
    print("+", *cmd, flush=True)
    proc = run(cmd, text=True, encoding="utf-8", stdout=PIPE if capture else None,
               stderr=STDOUT, input=source)
    if capture:
        print(proc.stdout, end="", flush=True)
    proc.check_returncode()
    return proc.stdout

command("lake", "build")
output = command("lake", "env", "lean", "-DwarningAsError=true", "scripts/Audit.lean", capture=True)
checked = set(re.findall(r"^checked (\S+) \d+ \d+$", output, flags=re.M))
if checked != expected:
    raise SystemExit(f"Coverage mismatch. Missing {sorted(expected-checked)}, extra {sorted(checked-expected)}")
for test in tests:
    command("lake", "env", "lean", "-DwarningAsError=true", str(test))
if args.release:
    command("lake", "env", "lean", "-DwarningAsError=true", "--stdin",
            source=Path("scripts/Release.lean.in").read_text(encoding="utf-8"))
if args.release or args.fresh:
    command("lake", "env", "leanchecker", "-v", "--fresh", "UMP")
if args.release:
    print("Both theorems, full source audit and fresh replay passed.")
else:
    print("Development verification passed. The release statements were not requested.")
