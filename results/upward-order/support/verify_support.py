"""Check the 40 supporting modules and replay all declared axiom queries.
Run with 'lake env python3 -B verify_support.py' using Lean 4.36.0 and Mathlib.
"""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

here = Path(__file__).resolve().parent
lean = os.environ.get("LEAN_BIN", "lean")
paths = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
allowed = {"propext", "Classical.choice", "Quot.sound"}


def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def audit(out, names):
    deps = re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]", out)
    deps += [(n, "") for n in re.findall(r"'([^'\n]+)' does not depend on any axioms", out)]
    remaining = [n for n, _ in deps]
    check(len(remaining) == len(names), "unexpected query count\n" + out)
    for query in sorted(names, key=len, reverse=True):
        actual = next((v for v in remaining if v == query or v.endswith("." + query)), None)
        check(actual is not None, "missing declaration " + query)
        remaining.remove(actual)
    for name, raw in deps:
        check({a.strip() for a in raw.split(",") if a.strip()} <= allowed, name + " " + raw)
    return deps


entries = re.findall(r"^([a-zA-Z0-9]+\.lean) (\d+) ([a-f0-9]{64})$",
                     (here / "manifest.txt").read_text(encoding="utf-8"), re.M)
check(len(entries) == len({name for name, _, _ in entries}) == 40, "invalid manifest")
with tempfile.TemporaryDirectory(prefix="blue-support-") as tmp:
    folder = Path(tmp)
    env = dict(os.environ, TMPDIR=tmp, LEAN_PATH=os.pathsep.join([tmp] + paths))

    def run(*args):
        p = subprocess.run([lean, *args], cwd=folder, env=env, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        check(p.returncode == 0, " ".join(args) + "\n" + p.stdout)
        return p.stdout

    version = run("--version").strip()
    check("version 4.36.0," in version, "requires Lean 4.36.0")
    print(version)
    strict = "-DwarningAsError=true"
    imports, checks = [], []
    for filename, count, sha in entries:
        content = (here / filename).read_bytes()
        check(hashlib.sha256(content).hexdigest() == sha, "source changed: " + filename)
        body = content.decode("utf-8")
        check(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", body), filename)
        requested = re.findall(r"^#print axioms\s+([\w.']+)", body, re.M)
        check(len(requested) == int(count), "wrong query count: " + filename)
        (folder / filename).write_bytes(content)
        mod = Path(filename).stem
        output = run(strict, "-o", mod + ".olean", filename)
        checks.extend(audit(output, requested))
        imports.append("import " + mod)
        print("OK", filename, count, flush=True)
    check(len(checks) == 234, "wrong total")
    queries = ["#print axioms " + n for n, _ in checks]
    (folder / "Joint.lean").write_text("\n".join(imports + queries) + "\n", encoding="utf-8")
    joint = run(strict, "Joint.lean")
    replayed = audit(joint, [n for n, _ in checks])
    check(sorted(replayed) == sorted(checks), "different dependencies after import")
    print(joint.strip())
    print("OK: 40 modules, 234 queries during compilation and again after joint import.")
