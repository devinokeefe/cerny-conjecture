"""Build the standalone Lean proof reader. Uses only Python's standard library."""
import argparse
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def extract():
    """Read local constants and their source ranges from Lean after building."""
    subprocess.run(["lake", "build", "Cerny"], cwd=ROOT, check=True)
    completed = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "tools/reader/Graph.lean"],
        cwd=ROOT, stdout=subprocess.PIPE, check=False,
        text=True, encoding="utf-8",
    )
    if completed.returncode:
        print(completed.stdout)
        completed.check_returncode()
    declarations = {}
    for line in completed.stdout.splitlines():
        if not line.strip():
            continue
        mod, (name, (kind, (start, (stop, uses)))) = json.loads(line)
        info = (mod, kind, start, stop, sorted(uses))
        if name in declarations:
            # A generated constant can appear in more than one module.
            if start or info[1:] != declarations[name][1:]:
                raise ValueError(f"Inconsistent declaration for {name}")
            continue
        declarations[name] = info
    return declarations


def render(declarations):
    order = sorted(declarations, key=lambda s: (s.casefold(), s))
    index = {name: i for i, name in enumerate(order)}
    modules = sorted({info[0] for info in declarations.values()})
    numbers = {m: i for i, m in enumerate(modules)}
    sources = []
    for mod in modules:
        src = ROOT / (mod.replace(".", "/") + ".lean")
        sources.append(src.read_text(encoding="utf-8"))
    sizes = [src.count("\n") + 1 for src in sources]
    records = []
    for name in order:
        mod, kind, start, stop, uses = declarations[name]
        i = numbers[mod]
        if not 0 <= start <= stop <= sizes[i]:
            raise ValueError(f"Invalid source range for {name} in {mod}")
        records.append([name, i, kind, start, stop, sorted(index[n] for n in uses)])

    template = (HERE / "template.html").read_text(encoding="utf-8")
    if template.count("@@DATA@@") != 1:
        raise ValueError("Expected one place for the dataset in the template.")
    navigation = template.split("const group=[", 1)[1].split("const descriptions", 1)[0]
    for name in re.findall(r"\['((?:Cerny|DFA)\.[^']+)'", navigation):
        if name not in index:
            raise ValueError(f"Unknown navigation target {name}")
    payload = json.dumps([records, modules, sources], ensure_ascii=False, separators=(",", ":"))
    # Do not let an embedded comment or string literal terminate the data tag.
    payload = payload.replace("<", r"\u003c")
    payload = payload.replace("\u2028", r"\u2028").replace("\u2029", r"\u2029")
    print(f"Indexed {len(order)} declarations in {len(modules)} contributing files "
          f"with {sum(len(row[5]) for row in records)} references.")
    return template.replace("@@DATA@@", payload)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "output", nargs="?", type=Path, default=ROOT / ".lake" / "proof-reader.html",
        help="HTML destination. Defaults to .lake/proof-reader.html.",
    )
    args = parser.parse_args()
    if args.output.suffix.lower() != ".html" or args.output.resolve() == HERE / "template.html":
        parser.error("Choose a new .html file for the reader.")
    html = render(extract())
    args.output.parent.mkdir(exist_ok=True, parents=True)
    args.output.write_bytes(html.encode("utf-8"))
    print(f"Wrote {args.output}")


if __name__ == "__main__":
    main()
