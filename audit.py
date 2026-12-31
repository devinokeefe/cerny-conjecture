"""Build the proof, inspect transitive axioms and check the direct word theorem."""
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
DIRECT = "verification/Direct.lean"
INPUTS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
          "Audit.lean", DIRECT, "audit.py")
ARCHIVES = Path(".audit-snapshots")


def sources():
    files = [Path("Cerny.lean"), *sorted(Path("Cerny").rglob("*.lean"))]
    return {p: p.read_bytes() for p in files}


def build_files():
    return {name: Path(name).read_bytes() for name in INPUTS}


def file_map(data, inputs):
    return {**inputs, **{p.as_posix(): blob for p, blob in data.items()}}


def fingerprint(data, inputs):
    """Include relative names and exact bytes, including any line endings."""
    h = hashlib.sha256()
    for name, blob in sorted(file_map(data, inputs).items()):
        h.update(name.encode("utf-8") + b"\0")
        h.update(hashlib.sha256(blob).digest())
    return h.hexdigest()[:16]


def archive(data, inputs, stamp):
    """Keep exact audit inputs independently of the Lake build cache."""
    if fingerprint(data, inputs) != stamp:
        raise RuntimeError("Snapshot does not match the build input.")
    ARCHIVES.mkdir(exist_ok=True)
    path = ARCHIVES / f"{stamp}.zip"
    blobs = file_map(data, inputs)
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
            if p.parts[0] == "Cerny" and re.match(
                r"^\s*(?:public\s+)?import\s+(?:Cerny\s*$|Cerny\.Theorems\b)", bare
            ):
                issues.append(f"{place} imports a project index")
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
    print("Building Cerny ...", flush=True)
    lake("build", "Cerny")
    print("Checking the statement on arbitrary finite state types ...", flush=True)
    direct = lake("env", "lean", "-DwarningAsError=true", DIRECT)
    print(direct, end="")
    if "'Direct.short_reset' depends on axioms:" not in direct:
        issues.append("Missing axiom report for Direct.short_reset")
    print("Tracing the dependencies of all compiled declarations ...", flush=True)
    result = lake("env", "lean", "-DwarningAsError=true", "Audit.lean")
    counts = {"theorems": 0, "decls": 0, "closure": 0}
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
        elif kind in counts:
            counts[kind] = int(fields[0])
        elif kind == "complete":
            complete = True
    if not complete or not (0 < counts["theorems"] <= counts["decls"] <= counts["closure"]):
        raise RuntimeError("Incomplete declaration audit from Lean.")
    expected = {".".join(p.with_suffix("").parts) for p in data}
    for mod in sorted(expected - modules):
        issues.append(f"Missing from compiled index — {mod}")
    for mod in sorted(modules - expected):
        issues.append(f"Compiled module without a matching source — {mod}")
    return modules, sorted(added), sorted(deps), counts


def scan(data, inputs):
    checkers = {Path(name): inputs[name] for name in ("Audit.lean", DIRECT)}
    texts = {p: blob.decode("utf-8-sig") for p, blob in {**data, **checkers}.items()}
    return source_scan(texts)


def section(title, entries, none="None found."):
    return ["", "## " + title, ""] + (["* " + v for v in entries] or [none])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source-only", action="store_true")
    ap.add_argument("--strict", action="store_true", help="Fail on any remaining gap")
    ap.add_argument("--replay", action="store_true",
                    help="Replay the library and dependencies in a fresh Lean kernel")
    args = ap.parse_args()
    if args.source_only and (args.strict or args.replay):
        ap.error("--source-only cannot certify a strict check or kernel replay")
    data = sources()
    inputs = build_files()
    stamp = fingerprint(data, inputs)
    gaps, axioms, issues = scan(data, inputs)
    counts = {}
    replayed = False
    modules, added, deps = set(), [], []
    if not args.source_only:
        try:
            modules, added, deps, counts = inspected(data, issues)
            if args.replay and not (issues or added or axioms or gaps or deps):
                print("Replaying Cerny and its dependencies in a fresh kernel ...", flush=True)
                print(lake("env", "leanchecker", "--fresh", "Cerny"), end="")
                replayed = True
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
        gaps, axioms, now_issues = scan(current, current_inputs)
        issues.extend(x for x in now_issues if x not in issues)
    snapshot = None
    if modules and not (issues or added or axioms or gaps or deps):
        try:
            snapshot = archive(data, inputs, stamp)
        except (OSError, RuntimeError, BadZipFile) as e:
            issues.append(f"Could not verify source archive — {e}")
    if modules:
        summary = (
            f"Inspected {len(modules)} compiled modules with {counts['decls']} distinct "
            f"declarations, including {counts['theorems']} theorem declarations. "
            f"Traced {counts['closure']} distinct names including dependencies."
        )
    else:
        summary = "Source inventory only. Compiled audit pending."
    if replayed:
        summary += " Fresh kernel replay passed."
    if issues:
        summary += " See the audit issues for pending checks."
    lines = [
        "# Lean verification report",
        "",
        f"Source {current_stamp}. Build input {stamp}. {summary}",
        "",
        "A successful build allows unfinished proofs. The source search lists potential "
        "placeholders and declarations. The compiled check follows references in "
        "the types and values of all library declarations, including private ones. "
        "It reports every project axiom and every dependency on an axiom outside "
        "propext, Classical.choice and Quot.sound.",
        "",
        "The direct check uses a transition function and List.foldl in "
        "[verification/Direct.lean](verification/Direct.lean). It separately checks "
        "that proof with Lean.collectAxioms. The counts include automatically generated "
        "declarations. The executable checks cover the Lean proof. The separate "
        "prose argument requires mathematical review.",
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
    print(summary, f"{len(gaps)} source placeholders, {len(axioms)} source axioms, "
          f"{len(added)} compiled axioms, {len(deps)} flagged dependencies, "
          f"{len(issues)} audit issues.")
    if issues or axioms or added or gaps or deps:
        return 1
    if args.strict and (not modules or (args.replay and not replayed)):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
