#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Check the package sources and audit the mapped theorems after a Lake build."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[1]
COPYRIGHT = "-- Copyright (C) Dave Goel 2026--now. See LICENSE."
COLUMNS = "paper_claim paper_section lean_declaration scope_class scope_notes comparator".split()
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FROZEN = "FROZEN_STATEMENTS_SHA256SUMS"
PROBE = "PrintAxioms.lean"
CHALLENGE = "RegistryChallenge.lean"
INPUTS = ["CLAIM_MAP.tsv", "comparator.json", "lakefile.toml", "lake-manifest.json", "lean-toolchain"]
FORBIDDEN = re.compile(r"\b(?:admit|sorryAx|axiom|native_decide|unsafe|implemented_by|extern|csimp|"
                       r"ofReduceBool|ofReduceNat|run_cmd|run_tac|run_meta)\b")


class Claim(NamedTuple):
    line: int
    name: str
    scope: str
    comparator: str


def read_map(root):
    lines = (root / "CLAIM_MAP.tsv").read_text(encoding="utf-8").splitlines()
    if not lines or lines[0].split("\t") != COLUMNS:
        raise ValueError("CLAIM_MAP.tsv header must be " + "\t".join(COLUMNS))
    rows = {}
    for number, line in enumerate(lines[1:], 2):
        where = f"CLAIM_MAP.tsv line {number}"
        fields = line.split("\t")
        if len(fields) != len(COLUMNS):
            raise ValueError(f"{where} needs six tab-separated fields")
        label, section, name, scope, _, flag = fields
        if not label.strip() or not section.strip() or flag not in ("yes", "no"):
            raise ValueError(f"{where} needs a claim, section and yes/no comparator flag")
        if not re.fullmatch(r"Nematic(?:\.[^\W\d][\w']*)+", name):
            raise ValueError(f"{where} invalid declaration {name!r}")
        if name in rows:
            raise ValueError(f"{where} duplicate {name} from line {rows[name].line}")
        if not re.fullmatch(r"PROVED(?: GIVEN \S.*)?", scope):
            raise ValueError(f"{where} invalid scope_class {scope!r}")
        rows[name] = Claim(number, name, scope, flag)
    if not any(row.comparator == "yes" for row in rows.values()):
        raise ValueError("CLAIM_MAP.tsv needs at least one compared declaration")
    return list(rows.values())


def unique_object(pairs):
    if len(dict(pairs)) != len(pairs):
        raise ValueError("duplicate key in comparator.json")
    return dict(pairs)


def match_list(field, values, expected):
    if not isinstance(values, list) or not all(isinstance(item, str) for item in values):
        raise ValueError(f"Expected a list of names for {field}")
    actual = set(values)
    if len(actual) != len(values):
        raise ValueError(f"duplicate entry in {field}")
    if actual != expected:
        raise ValueError(f"{field} missing {sorted(expected - actual)}, extra {sorted(actual - expected)}")


def comparator(data, compared):
    config = json.loads(data, object_pairs_hook=unique_object)
    if (not isinstance(config, dict) or config.get("challenge_module") != "RegistryChallenge"
            or config.get("solution_module") != "RegistrySolution"):
        raise ValueError("Expected RegistryChallenge and RegistrySolution in comparator.json")
    if "enable_nanoda" in config:
        raise ValueError("Omit enable_nanoda for paranoid comparison on Lean 4.37.1")
    match_list("permitted_axioms", config.get("permitted_axioms"), STANDARD)
    match_list("definition_names", config.get("definition_names"), set())
    match_list("theorem_names", config.get("theorem_names"), set(compared))


def code_only(text):
    """Mask ordinary strings, line comments and nested block comments in these sources."""
    token = re.compile(r'--[^\n]*|/-|"(?:\\.|[^"\\])*"')
    block = re.compile(r'/-|-/')
    depth = offset = 0
    parts = []
    while match := (block if depth else token).search(text, offset):
        parts.append(text[offset:match.start()] if not depth else "")
        parts.append(" ")
        depth += (match[0] == "/-") - (match[0] == "-/")
        offset = match.end()
    if depth:
        raise ValueError("Unclosed Lean comment")
    parts.append(text[offset:])
    return "".join(parts)


def declarations(code, challenge):
    """Read the package's unindented theorem commands and their enclosing namespaces."""
    scope = []
    for command in re.split(r"(?m)(?=^\S)", code):
        head = re.match(r"(?:@\[[^\n]*?\] +)?(?:(?:public|noncomputable|protected) +)*"
                        r"(namespace|section|end|theorem|lemma)\b(?:[ \t]+([\w.']+))?", command)
        if not head:
            continue
        kind, local = head.groups()
        if kind in ("namespace", "section"):
            scope.append(local if kind == "namespace" else "")
        elif kind == "end":
            if scope:
                scope.pop()
        elif local:
            name = ".".join(part for part in [*scope, local] if part)
            if challenge and not re.search(r":=\s*(?:by\s+)?sorry\s*\Z", command):
                raise ValueError(f"{CHALLENGE} expected a sorry body for {name}")
            yield name


def source_paths(folder):
    for item in sorted(folder.iterdir()):
        if item.name in {".git", ".lake"}:
            continue
        if item.is_symlink():
            raise ValueError(f"Unexpected symbolic link {item}")
        if item.is_dir():
            yield from source_paths(item)
        elif item.suffix == ".lean":
            yield item


def scan_source(path, data, compared):
    text = data.decode("utf-8")
    # The token check deliberately includes comments, even in the Challenge.
    if found := FORBIDDEN.search(text):
        raise ValueError(f"{path} contains {found[0]}")
    holes = len(re.findall(r"\bsorry\b", text))
    code = code_only(text).strip()
    if not re.match(r"module[ \t]*\n", code) or len(text.splitlines()) > 10000:
        raise ValueError(f"{path} needs a module header and at most 10000 lines")
    deps = re.findall(r"(?m)^(?:public +)?import[ \t]+([\w.]+)", code)
    if any(dep in {"RegistryChallenge", "RegistrySolution", "PrintAxioms"} for dep in deps):
        raise ValueError(f"Unexpected package import in {path}")
    names = list(declarations(code, path == CHALLENGE))
    if path == CHALLENGE:
        if any(dep.split(".")[0] == "Nematic" for dep in deps):
            raise ValueError(f"{path} must be independent of the solution library")
        match_list(CHALLENGE, names, set(compared))
        if holes != len(compared):
            raise ValueError(f"{CHALLENGE} expected one sorry per compared theorem")
    elif holes:
        raise ValueError(f"{path} contains sorry")
    return deps, names


def scan_library(files, mapped, compared):
    imports, theorems = {}, set()
    for path, data in files.items():
        if not path.endswith(".lean"):
            continue
        deps, names = scan_source(path, data, compared)
        if path not in {CHALLENGE, "RegistrySolution.lean"}:
            imports[path[:-5].replace("/", ".")] = deps
            theorems.update(names)
    solution = code_only(files.get("RegistrySolution.lean", b"").decode()).split()
    if CHALLENGE not in files or solution != ["module", "public", "import", "Nematic"]:
        raise ValueError("Expected a Challenge and a RegistrySolution that publicly imports Nematic")
    if absent := mapped - theorems:
        raise ValueError(f"Missing theorem or lemma in sources: {sorted(absent)}")
    check_imports(imports)


def check_imports(imports):
    pending, reached = ["Nematic"], set()
    while pending:
        module = pending.pop()
        if module in reached:
            continue
        if module not in imports:
            raise ValueError(f"Missing module {module}")
        reached.add(module)
        pending.extend(dep for dep in imports[module] if dep.startswith("Nematic."))
    if missing := imports.keys() - reached:
        raise ValueError(f"Modules outside the Nematic build: {sorted(missing)}")


def query(names):
    lines = [COPYRIGHT, "module", "", "import Nematic", ""]
    for name in names:
        lines.extend([f"#check @{name}", f"#print axioms {name}"])
    return "\n".join(lines) + "\n"


def prepare(root, replacement=None):
    rows = read_map(root)
    compared = [row.name for row in rows if row.comparator == "yes"]
    files = {name: (root / name).read_bytes() for name in INPUTS}
    if replacement is not None:
        files["comparator.json"] = replacement
    for name, data in files.items():
        if not data.strip():
            raise ValueError(f"Empty input {name}")
    comparator(files["comparator.json"], compared)
    files.update((path.relative_to(root).as_posix(), path.read_bytes())
                 for path in source_paths(root) if path != root / PROBE)
    scan_library(files, {row.name for row in rows}, compared)
    files[PROBE] = query(compared).encode()
    sums = "".join(f"{hashlib.sha256(data).hexdigest()}  lean/{path}\n"
                   for path, data in sorted(files.items()))
    return rows, {PROBE: files[PROBE], FROZEN: sums.encode()}


def inspect(root):
    rows, expected = prepare(root)
    for name, content in expected.items():
        actual = (root / name).read_bytes()
        if actual != content:
            changed = set(content.splitlines()) - set(actual.splitlines())
            example = min(changed, default=b"unexpected order or extra lines").decode()
            raise ValueError(f"{name} differs from the package inputs. Expected {example}")
    return rows


REPORT = re.compile(
    r"^'([\w.']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)[ \t]*$",
    re.MULTILINE,
)


def parse_reports(output, expected):
    results = {}
    for match in REPORT.finditer(output):
        name, body = match.groups()
        if name in results:
            raise ValueError(f"duplicate axiom report for {name}")
        names = [] if body is None else [item.strip() for item in body.split(",")]
        if len(set(names)) != len(names) or not set(names) <= STANDARD:
            raise ValueError(f"Unexpected axiom list for {name}: {names}")
        results[name] = sorted(names)
    match_list("Lean axiom reports", list(results), set(expected))
    return results


def run_probe(names, filename, source=None):
    result = subprocess.run(["lake", "env", "lean", filename], cwd=ROOT, input=source,
                            stdout=subprocess.PIPE, encoding="utf-8")
    try:
        result.check_returncode()
        return parse_reports(result.stdout, names)
    except (ValueError, subprocess.CalledProcessError):
        print(result.stdout, file=sys.stderr)
        raise


def audit(rows):
    compared = [row.name for row in rows if row.comparator == "yes"]
    other = [row.name for row in rows if row.comparator == "no"]
    reports = run_probe(compared, PROBE)
    if other:
        reports.update(run_probe(other, "--stdin", query(other)))
    return reports


def markdown(rows, reports):
    count = sum(row.comparator == "yes" for row in rows)
    lines = [
        "# Axiom dependencies", "",
        f"Lean reports below cover all {len(rows)} declarations in [the claim map](CLAIM_MAP.tsv). "
        f"The comparator roster contains {count} of them. Each line number refers to the map.", "",
        "Each dependency list must be a subset of `propext`, `Classical.choice` and `Quot.sound`. "
        "Explicit hypotheses remain part of the theorem even when the list is empty. "
        "See the scope and notes in the map for the assumptions.", "",
        "## Reproduce the check", "",
        "Start with a fresh checkout, Bash, Python 3.9 or later, Git and elan. "
        "From `lean/` run `bash scripts/check.sh`. Allow network access for the pinned toolchain, "
        "packages and mathlib cache on first use. The final line should be "
        "`PASS Build, source checks and mapped axiom reports.`", "",
        "The command checks the frozen inputs, scans the Lean sources, builds `Nematic` and "
        "`RegistrySolution`, runs `lake env lean PrintAxioms.lean` on the compared declarations "
        "and probes the remaining declarations through standard input. It compares the reports "
        "with this file. The source scan alone (`bash scripts/check.sh --scan`) runs without Lean.", "",
        "Run `lake comparator` and `lake comparator --paranoid` separately from the same directory "
        "to check the solution against `RegistryChallenge.lean`. Only the Challenge contains open "
        "proofs. Comparing the Lean statements with the paper requires reading them.", "",
        "For optional native replay run `bash scripts/kernel_replay.sh`. This repeats the build "
        "and audit, then runs `leanchecker` and `leanchecker-paranoid` on the compiled `Nematic` "
        "modules with one thread each. This step does not check a separate export or certify "
        "coverage of compiler-generated helpers.", "",
        "## Reports", "",
        "| Map line | Lean declaration | Scope | Comparator | Axioms |",
        "| ---: | --- | --- | --- | --- |",
    ]
    for row in rows:
        deps = ", ".join(f"`{name}`" for name in reports[row.name]) or "None"
        scope = "PROVED" if row.scope == "PROVED" else "PROVED GIVEN (see map)"
        lines.append(f"| {row.line} | `{row.name}` | {scope} | {row.comparator} | {deps} |")
    lines.extend(["", "Copyright (C) Dave Goel 2026–now. See LICENSE.", ""])
    return "\n".join(lines)


def test_reports():
    name = "Nematic.Example.result'"
    line = f"'{name}' depends on axioms: [Quot.sound,\n propext, Classical.choice]\n"
    empty = f"'{name}' does not depend on any axioms\n"
    if parse_reports(line, [name])[name] != sorted(STANDARD) or parse_reports(empty, [name])[name]:
        raise ValueError("Incorrect axiom set")
    for bad in ("", line + line, line.replace("propext", "sorryAx"), line.replace("propext", "Quot.sound"),
                line.removesuffix("]\n"), line + empty.replace(name, "extra")):
        try:
            parse_reports(bad, [name])
        except ValueError:
            continue
        raise ValueError("Accepted invalid axiom report")
    print("PASS Axiom report tests.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--test", action="store_true", help="exercise the report parser without Lean")
    mode.add_argument("--scan", action="store_true", help="check sources and frozen inputs without Lean")
    mode.add_argument("--markdown", action="store_true", help="print the audit of a built package")
    args = parser.parse_args()
    if args.test:
        return test_reports()
    rows = inspect(ROOT)
    if args.scan:
        count = sum(row.comparator == "yes" for row in rows)
        print(f"PASS Source checks for {len(rows)} declarations ({count} compared).")
        return
    report = markdown(rows, audit(rows)).encode()
    if args.markdown:
        sys.stdout.buffer.write(report)
    elif (ROOT / "AUDIT.md").read_bytes() != report:
        raise ValueError("AUDIT.md differs from the Lean reports")
    else:
        print("PASS Mapped axiom reports match AUDIT.md.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f"Audit failed: {error}")
