"""Build the standalone Lean snapshot and check its two source indexes."""
import argparse
import collections
import concurrent.futures as futures
import csv
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / 'src'


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def modules():
    graph = {}
    for path in sorted(SOURCE.rglob("*.lean")):
        name = ".".join(path.relative_to(SOURCE).with_suffix("").parts)
        require(re.fullmatch(r"[A-Za-z0-9_.]+", name), name)
        require(not path.is_symlink() and name not in graph, path)
        imports = set()
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.lstrip().startswith("import "):
                require(re.fullmatch(r"import [A-Za-z0-9_.]+", line), path)
                imports.add(line.split()[1])
        graph[name] = imports - {"Init", "Lean"}
    require(sum(m.startswith("Dogma.") for m in graph) == 4852, "Check Dogma modules")
    require(len(graph) == 5087, "Missing or extra modules")
    for name, deps in graph.items():
        require(deps <= graph.keys(), (name, deps - graph.keys()))
    return graph


def read_tables():
    def rows(name, fields):
        with (ROOT / name).open(encoding="utf-8", newline="") as f:
            r = csv.DictReader(f, delimiter="\t")
            require(r.fieldnames == fields, name)
            return list(r)

    items = rows("index.tsv", ["id", "stage", "section", "page", "assessment"])
    ids = {r["id"] for r in items}
    require(len(ids) == len(items) == 1564, "Check index")
    print("Assessments", dict(collections.Counter(r["assessment"] for r in items)))
    refs = rows("proofs.tsv", ["id", "theorem"])
    pairs = {(r["id"], r["theorem"]) for r in refs}
    require({i for i, _ in pairs} == ids, "Unmatched IDs")
    require(len(refs) == len(pairs) == 38026, "Check proof references")
    names = {name for _, name in pairs}
    require(all(re.fullmatch(r"Dogma[.][A-Za-z0-9_.']+", n) for n in names), "Check names")
    return sorted(names)


def build(graph, jobs, out, lean):
    def compile_one(name):
        path = Path(*name.split("."))
        target = (out / path).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        lean(["-o", target, path.with_suffix(".lean")])
        require(target.is_file(), name)

    children = collections.defaultdict(list)
    for child, parents in graph.items():
        for parent in parents:
            children[parent].append(child)
    remaining = {m: len(ps) for m, ps in graph.items()}
    todo = collections.deque(m for m in graph if not remaining[m])
    count = 0
    active = {}
    with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        while todo or active:
            while todo and len(active) < jobs:
                name = todo.popleft()
                active[pool.submit(compile_one, name)] = name
            done, _ = futures.wait(active, return_when=futures.FIRST_COMPLETED)
            for task in done:
                task.result()
                count += 1
                for child in children[active.pop(task)]:
                    remaining[child] -= 1
                    if not remaining[child]:
                        todo.append(child)
                if count % 100 == 0 or count == len(graph):
                    print(f"{count}/{len(graph)} modules", flush=True)
    require(count == len(graph), "Cyclic imports")


def verify_names(graph, names, lean):
    imports = "".join(f"import {m}\n" for m in sorted(graph))
    check = """
import Lean
open Lean Elab Command
set_option maxHeartbeats 50000000
run_cmd do
  let env ← getEnv
  let lines ← IO.FS.lines "../proofs.tsv"
  for row in lines[1:] do
    let name := (row.splitOn "\\t").getLast!
    match env.find? name.toName with
    | some (.thmInfo _) => pure ()
    | _ => throwError "Missing theorem {name}"
"""
    lean(["--stdin"], imports + check)
    print(f"Verified {len(names)} distinct theorem names, 38026 references, 1564 IDs.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", type=int, default=2, help="parallel Lean processes")
    args = parser.parse_args()
    require(args.j > 0, "Use a positive job count")
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True)
    require("version 4.8.0," in version, "Select Lean 4.8.0")
    print(version.strip(), flush=True)
    names = read_tables()
    graph = modules()
    with tempfile.TemporaryDirectory(prefix="dogma-") as tmp:
        env = {**os.environ, "LEAN_PATH": tmp}

        def lean(args, src=None):
            p = subprocess.run(["lean", "-j1", *args], cwd=SOURCE, env=env,
                               input=src, text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT)
            if p.returncode or "sorryAx" in p.stdout or "uses 'sorry'" in p.stdout:
                raise SystemExit(f"Lean failed for {args[-1]}\n{p.stdout[-4000:]}")

        build(graph, args.j, Path(tmp), lean)
        verify_names(graph, names, lean)


if __name__ == "__main__":
    main()
