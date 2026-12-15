"""Offline check. Run with Lean 4.36.0 and Mathlib on LEAN_PATH."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import tempfile

here = Path(__file__).resolve().parent
lean = os.environ.get("LEAN_BIN", "lean")
paths = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()

def payload(path):
    return json.loads((here / path).read_text(encoding="utf-8"))

batch = payload("four-tasks.json")
tasks = batch["tasks"]
check(batch["desk"] == "odd-perfect" and len(tasks) == 4, "invalid batch")
for key, task in zip("ABCD", tasks):
    check(payload("single/" + key + ".json") == dict(desk="odd-perfect", **task),
          "single and batch statements differ: " + key)
bridge = payload("optional/bridge.json")
check(bridge.pop("desk") == "odd-perfect", "wrong bridge desk")
items = tasks + [bridge]
check(len(set(t["id"] for t in items)) == 5, "repeated ID")
src = (here / "UpwardSplit.lean").read_text(encoding="utf-8")
check(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", src), "forbidden token")
parent = src.split("def Original : Prop := ", 1)[1].split("\n\ndef HighCap", 1)[0]
check(digest(parent) == "d27cbdaaef63cdc4d3a0bd0235c6b71d54b77bb646871f9f6a91219de5ade5f3",
      "parent changed")
for name, task in zip(["HighCap", "RimCap", "ThinCap", "PackingCap"], tasks):
    check("def " + name + " : Prop := " + task["statement"] + "\n" in src, "changed: " + name)
check("theorem certificate : (" + bridge["statement"] + ")" in src, "bridge changed")
stmts = [t["statement"] for t in items] + [parent]
check("theorem frozen_join :\n(" + ") →\n(".join(stmts[:4]+[parent]) + ") := by" in src,
      "premises changed")
names = ["UpwardSplit." + n for n in re.findall(r"^theorem (\w+)", src, re.M)]
check(len(names) == len(set(names)) == 31, "wrong theorem count")
allowed = {"propext", "Classical.choice", "Quot.sound"}

def audit(output):
    deps = re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]", output)
    deps += [(n, "") for n in re.findall(r"'([^'\n]+)' does not depend on any axioms", output)]
    check(sorted(n for n,_ in deps) == sorted(names), "missing or repeated #print output\n"+output)
    for name, raw in deps:
        check({v.strip() for v in raw.split(",") if v.strip()} <= allowed, name + ": " + raw)
    return dict(deps)

with tempfile.TemporaryDirectory(prefix="blue-split-") as temp:
    folder = Path(temp)
    env = dict(os.environ, TMPDIR=temp, LEAN_PATH=os.pathsep.join([temp] + paths))
    def run(*args):
        p = subprocess.run([lean, *args], cwd=folder, env=env, capture_output=True, text=True)
        out = p.stdout + p.stderr
        check(p.returncode == 0, " ".join(args) + "\n" + out)
        return out
    version = run("--version").strip()
    print(version)
    check("version 4.36.0" in version, "requires Lean 4.36.0")
    print("UpwardSplit.lean SHA-256", digest(src))
    for key, body in zip("ABCDEP", stmts):
        print(key, "statement SHA-256", digest(body))
    (folder / "UpwardSplit.lean").write_text(src, encoding="utf-8")
    bodies = "import Mathlib\n\nnamespace FrozenTests\n" + "".join(
        "\ndef " + key + " : Prop := " + body + "\n" for key, body in zip("ABCDEP", stmts)
    ) + "\nend FrozenTests\n"
    (folder / "Statements.lean").write_text(bodies, encoding="utf-8")
    replay = """import UpwardSplit
import Statements
open FrozenTests
example : P ↔ A ∧ B ∧ C ∧ D := UpwardSplit.exact_split
example : A → B → C → D → P := UpwardSplit.frozen_join
example : E := UpwardSplit.certificate
""" + "".join("#print axioms " + n + "\n" for n in names)
    (folder / "Replay.lean").write_text(replay, encoding="utf-8")
    strict = "-DwarningAsError=true"
    out = run(strict, "-o", "UpwardSplit.olean", "UpwardSplit.lean")
    first = audit(out)
    print("Proof compilation and axiom check OK")
    run(strict, "-o", "Statements.olean", "Statements.lean")
    print("A-D, optional E and parent P elaborated from literal bodies with import Mathlib")
    second = audit(run(strict, "Replay.lean"))
    check(first == second, "axiom sets changed on import")
    print("Replay OK: P iff A and B and C and D; A -> B -> C -> D -> P; E")
    print(out.strip())
    print("OK:",len(names),"theorems, source and import, standard axioms only")
