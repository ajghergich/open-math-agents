"""Check source hashes, compile every proof module and inspect the final theorem."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

root = Path(__file__).resolve().parent
sources = root / "A340708F"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--fetch-cache", action="store_true", help="download matching Mathlib imports first")
args = parser.parse_args()
os.chdir(root)
files = sorted(sources.rglob("*.lean"))
hashes = {}
for line in (root / "proof.sha256").read_text().splitlines():
    digest, rel = line.split("  ", 1)
    hashes[root / rel] = digest
if set(files) != hashes.keys():
    raise SystemExit("The proof file list differs from the manifest.")
for path in files:
    if hashlib.sha256(path.read_bytes()).hexdigest() != hashes[path]:
        raise SystemExit(f"Changed proof source: {path}")
catalog = (root / "vendor/catalog-statement.lean").read_text()
statement = (sources / "Statement.lean").read_text()
if hashlib.sha256(catalog.encode()).hexdigest() != "90e17fa40623a685ac4e96428811ad9fa869231c10da1c3f7326cc16f52fb510":
    raise SystemExit("Catalog statement hash mismatch.")
body = catalog.split("import Mathlib\n", 1)[1].split("theorem main :", 1)[0]
if body not in statement or "theorem main :" in statement:
    raise SystemExit("The frozen statement definitions differ.")
version = subprocess.check_output(["lake","env","lean","--version"], text=True)
if "version 4.27.0," not in version:
    raise SystemExit(f"Wrong Lean version: {version}")
print(version.strip(), flush=True)
imports = {p: re.findall(r"^import\s+([\w.]+)\s*$", p.read_text(), re.M) for p in files}
external = sorted({mod for mods in imports.values() for mod in mods if not mod.startswith("A340708F.")})
if args.fetch_cache:
    subprocess.run(["lake","exe","cache","get",*external], check=True)
subprocess.run(["lake","build",*external], check=True)
base = subprocess.check_output(["lake","env","printenv","LEAN_PATH"], text=True).strip()
lean = subprocess.check_output(["lake","env","which","lean"], text=True).strip()
ordered = []
seen = set()
def visit(p):
    if p in seen:
        return
    seen.add(p)
    for mod in imports[p]:
        if mod.startswith("A340708F."):
            visit(root.joinpath(*mod.split(".")).with_suffix(".lean"))
    ordered.append(p)
visit(sources/"Controls.lean")
visit(sources/"Main.lean")
if set(files) != set(ordered):
    raise SystemExit("The manifest includes a module outside the proof and controls.")
with tempfile.TemporaryDirectory(prefix="resistor-check-",dir=root/".lake") as tmp:
    tmp = Path(tmp)
    env = {**os.environ, "LEAN_PATH": str(tmp) + os.pathsep + base, "LEAN_NUM_THREADS":"1"}
    remaining = len(ordered)
    for i, p in enumerate(ordered, 1):
        rel = p.relative_to(root)
        dest = (tmp / rel).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        print(f"[{i}/{remaining}] {rel}", flush=True)
        start = time.monotonic()
        subprocess.run([lean,"-j1","-DwarningAsError=true","-o",dest,p],env=env,check=True)
        print(f"  passed in {time.monotonic()-start:.1f} s",flush=True)
    audit = """import A340708F.Main
open OMA.S_oeis_a340708
example : IsGreatest (Denominators 19) 22233 ∧ IsGreatest (Denominators 20) 39918 :=
  OMA.S_oeis_a340708.main
#print axioms OMA.S_oeis_a340708.main
"""
    output = subprocess.check_output([lean,"-j1","-DwarningAsError=true","--stdin"],env=env,text=True,input=audit)
    print(output, end="")
    match = re.search(r"'OMA\.S_oeis_a340708\.main' depends on axioms: \[([^\]]*)\]",output)
    if not match or {x.strip() for x in match.group(1).split(",")} != {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("The final theorem did not report the expected axioms.")
print("Verified both exact maxima against the catalog definitions.")
