"""Optional Git-free source bootstrap on Linux x86-64, Python >=3.11."""
import os
import platform
import hashlib
import shutil
import sys
import json
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
os.chdir(root)
dist = root / ".lake" / "dist"
dist.mkdir(exist_ok=True, parents=True)
hashes = {name: digest for digest, name in
          (line.split() for line in Path("scripts/dist.sha256").read_text().splitlines())}
tool = Path("lean-toolchain").read_text().strip().split(":")[-1]
if tool != "v4.34.1":
    sys.exit("Refresh the Linux distribution checksum for the new toolchain first.")
packages = root / ".lake" / "packages"
packages.mkdir(exist_ok=True)
manifest = json.loads(Path("lake-manifest.json").read_text())
over = root / ".lake" / "overrides.json"


def run(*cmd):
    print("+", *cmd[:6], flush=True)
    subprocess.run(cmd, check=True)


def install(url, filename, destination):
    stamp = destination / ".source-digest"
    expected = hashes[filename]
    if destination.exists():
        if stamp.is_file() and stamp.read_text() == expected:
            return
        sys.exit(f"Will not replace existing {destination}. Use a clean copy for this bootstrap.")
    archive = dist / filename
    if not archive.exists():
        tmp = archive.with_suffix(".part")
        run("curl", "-fLsS", "--retry", "3", "-o", tmp, url)
        tmp.replace(archive)
    with archive.open("rb") as handle:
        if hashlib.file_digest(handle, "sha256").hexdigest() != expected:
            sys.exit(f"Distribution checksum mismatch for {archive}.")
    with TemporaryDirectory(dir=dist) as folder:
        run("tar", "-xf", archive, "--strip-components=1", "-C", folder)
        Path(folder, ".source-digest").write_text(expected)
        Path(folder).rename(destination)


if not shutil.which("lake") or "--local-lean" in sys.argv:
    if (platform.system(), platform.machine()) != ("Linux", "x86_64"):
        sys.exit("Install the toolchain from lean-toolchain via elan first.")
    install(f"https://github.com/leanprover/lean4/releases/download/{tool}/lean-{tool[1:]}-linux.tar.zst",
            "lean.tar.zst", root / ".lake" / "lean")
    os.environ["PATH"] = str(root / ".lake" / "lean" / "bin") + os.pathsep + os.environ["PATH"]

for p in manifest["packages"]:
    name = p["name"]
    repo = p.pop("url").removeprefix("https://github.com/").removesuffix(".git")
    rev = p.pop("rev")
    if not re.fullmatch(r"[0-9a-f]{40}", rev):
        sys.exit(f"Unpinned source {name}.")
    install(f"https://codeload.github.com/{repo}/tar.gz/{rev}", name+".tgz", packages / name)
    del p["inputRev"], p["subDir"]
    p.update(type="path", dir=f".lake/packages/{name}")
over.write_text(json.dumps(manifest,indent=2)+"\n")
lake = ["lake", "--packages=.lake/overrides.json"]
run(*lake, "env", "lean", "--version")
run(*lake, "build", "cache")
from mathlib_imports import roots
imports = roots()
run(*lake, "env", "bash", "-ec",
    'cd .lake/packages/mathlib && .lake/build/bin/cache get "$@"', "cache", *sorted(imports))
for sub in (packages / "mathlib" / ".lake" / "packages").glob("*"):
    if (sub / ".lake").is_dir() and (packages / sub.name).is_dir():
        shutil.copytree(sub / ".lake", packages / sub.name / ".lake", dirs_exist_ok=True)
print("Ready for bash replay.sh --archives")
