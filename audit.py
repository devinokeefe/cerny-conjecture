"""Record unresolved source terms and inspect compiled Lean dependencies."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from zipfile import ZIP_DEFLATED, ZipFile, BadZipFile

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
REPORT = Path("GAPS.md")
STUBS = "Cerny.Theorems"
INPUTS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
          "Audit.lean", "audit.py")
ARCHIVES = Path(".audit-snapshots")


def sources():
    files = [Path("Cerny.lean"), *sorted(Path("Cerny").rglob("*.lean"))]
    return {p: p.read_text(encoding="utf-8-sig") for p in files}


def build_files():
    return {name: Path(name).read_bytes() for name in INPUTS}


def fingerprint(data, inputs=None):
    h = hashlib.sha256()
    for blob in (inputs if inputs is not None else build_files()).values():
        h.update(blob)
    for p, s in data.items():
        h.update(p.as_posix().encode() + b"\0" + s.encode("utf-8") + b"\0")
    return h.hexdigest()[:16]


def archive(data, inputs, stamp):
    """Keep exact audit inputs independently of the Lake build cache."""
    if fingerprint(data, inputs) != stamp:
        raise RuntimeError("Snapshot does not match the build input.")
    ARCHIVES.mkdir(exist_ok=True)
    path = ARCHIVES / f"{stamp}.zip"
    blobs = {**inputs, **{p.as_posix(): s.encode("utf-8") for p, s in data.items()}}
    if not path.exists():
        with ZipFile(path, "x", compression=ZIP_DEFLATED) as out:
            for name, blob in blobs.items():
                out.writestr(name, blob)
    with ZipFile(path) as rest:
        if (sorted(rest.namelist()) != sorted(blobs)
                or any(rest.read(name) != blob for name, blob in blobs.items())):
            raise RuntimeError(f"Archive mismatch in {path}, left intact.")
    return path


def code_lines(text):
    """Strip comments and strings for source hints. Lean checks dependencies."""
    depth = 0
    quote = False
    for line in text.splitlines():
        out, i = [], 0
        while i < len(line):
            two = line[i:i+2]
            if quote:
                if line[i] == "\\":
                    i += 2
                    continue
                if line[i] == '"':
                    quote = False
            elif two == "/-":
                depth += 1
                out.append(" ")
                i += 2
                continue
            elif depth:
                if two == "-/":
                    depth -= 1
                    i += 2
                    continue
            elif two == "--":
                break
            elif line[i] == '"':
                quote = True
            else:
                out.append(line[i])
            i += 1
        yield "".join(out)


def source_scan(data):
    gaps, axioms, issues = [], [], []
    for p, text in data.items():
        last = "(outside a named declaration)"
        for n, bare in enumerate(code_lines(text), 1):
            decl = re.search(r"\b(?:theorem|lemma|def|example|instance|opaque)\s+([\w'.]+)", bare)
            if decl:
                last = decl[1]
            place = f"[{p.name} line {n}]({p.as_posix()}#L{n})"
            for term in re.findall(r"\b(?:sorryAx|sorry|admit)\b", bare):
                gaps.append(f"{place} · {last} · {term}")
            for term in re.findall(r"^\s*(?:(?:private|public|protected)\s+)?(?:axiom|constant)\s+([\w'.]+)", bare):
                axioms.append(f"{place} · {term}")
            if p.parent != Path(".") and re.match(
                r"^\s*(?:public\s+)?import\s+(?:Cerny\s*$|Cerny\.Theorems\b)", bare
            ):
                issues.append(f"{place} imports an aggregate or the open targets")
    return gaps, axioms, issues


def lake(*args):
    env = os.environ.copy()
    folder = Path.home() / ".elan" / "bin"
    if (folder / "lake.exe").exists():
        env["PATH"] = str(folder) + os.pathsep + env.get("PATH", "")
    exe = shutil.which("lake", path=env.get("PATH")) or "lake"
    result = subprocess.run([exe, *args], env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, encoding="utf-8",
                            errors="replace")
    if result.returncode:
        print(result.stdout, file=sys.stderr)
        raise RuntimeError("Lake command failed. See the build log.")
    return result.stdout


def inspected(data, issues):
    lake("build", "Cerny")
    result = lake("env", "lean", "Audit.lean")
    modules, added, deps, complete = set(), [], [], False
    for line in result.splitlines():
        if not line.startswith("CEN|"):
            continue
        _, kind, *fields = line.split("|")
        if kind == "module":
            modules.add(fields[0])
        elif kind == "axiom":
            added.append(" · ".join(fields))
        elif kind == "depends":
            deps.append(" · ".join(fields))
            if fields[0] != STUBS or fields[2] != "sorryAx":
                issues.append(f"Check dependency of {fields[1]} on {fields[2]}")
        elif kind == "complete":
            complete = True
    if not complete:
        raise RuntimeError("No audit completion marker from Lean.")
    expected = {".".join(p.with_suffix("").parts) for p in data}
    for mod in sorted(expected - modules):
        issues.append(f"Missing from compiled index — {mod}")
    return modules, sorted(added), sorted(deps)


def section(title, entries, none="None found."):
    return ["", "## " + title, ""] + (["* " + v for v in entries] or [none])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source-only", action="store_true")
    ap.add_argument("--strict", action="store_true", help="Fail on any remaining gap")
    args = ap.parse_args()
    data = sources()
    inputs = build_files()
    stamp = fingerprint(data, inputs)
    gaps, axioms, issues = source_scan(data)
    modules, added, deps = set(), [], []
    if not args.source_only:
        try:
            modules, added, deps = inspected(data, issues)
        except (OSError, RuntimeError) as e:
            issues.append(str(e))
    current = sources()
    current_inputs = build_files()
    current_stamp = fingerprint(current, current_inputs)
    if current_stamp != stamp:
        for name in INPUTS:
            if inputs[name] != current_inputs[name]:
                issues.append(f"Edited during inspection — {name} needs a new check")
        for p in sorted(set(current) | set(data)):
            if data.get(p) != current.get(p):
                issues.append(f"Edited during inspection — {p.as_posix()} needs a new check")
        gaps, axioms, now_issues = source_scan(current)
        issues.extend(x for x in now_issues if x not in issues)
    snapshot = None
    if modules and not issues and not added and not axioms:
        try:
            snapshot = archive(data, inputs, stamp)
        except (OSError, RuntimeError, BadZipFile) as e:
            issues.append(f"Could not verify source archive — {e}")
    checked = bool(modules) and not issues
    summary = (f"Inspected {len(modules)} compiled modules." if modules else
               "Source inventory only. Compiled audit pending.")
    if issues:
        summary += " See the audit issues for pending checks."
    lines = [
        "# Lean proof gaps",
        "",
        f"Source {current_stamp}. Build input {stamp}. {summary}",
        "",
        "A successful build allows unfinished proofs. The source search lists potential "
        "placeholders and declarations. The compiled check inspects all project constants "
        "with Lean's collectAxioms, excluding propext, Classical.choice and Quot.sound "
        "from the dependency report. It includes dependencies inherited from other lemmas.",
        "",
        "Open mathematical steps without a Lean declaration are tracked in [the ledger](LEDGER.md).",
    ]
    if snapshot:
        lines += ["", "Verified local source archive "
                  f"[{snapshot.name}]({snapshot.as_posix()})."]
    lines += section("Source placeholders", gaps)
    lines += section("Source axiom declarations", axioms)
    lines += section("Added axioms found by Lean", added, "None found." if modules else "Pending.")
    lines += section("Declarations with other dependencies", deps,
                     "None found." if modules else "Pending.")
    lines += section("Audit issues", issues)
    if modules:
        lines += section("Compiled modules", sorted(modules))
    content = "\n".join(lines) + "\n"
    if not REPORT.exists() or REPORT.read_text(encoding="utf-8") != content:
        REPORT.write_text(content, encoding="utf-8")
    print(summary, f"{len(gaps)} source placeholders, {len(axioms)} axiom declarations, "
          f"{len(deps)} flagged dependencies and {len(issues)} issues.")
    if issues or axioms or added:
        return 1
    if args.strict and (gaps or deps or not checked):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
