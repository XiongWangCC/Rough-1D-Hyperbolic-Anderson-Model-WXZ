"""Check the coverage locators for the units in the signed manuscript."""
from bisect import bisect_right
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import sys

SOURCE = "WXZ26_HAM_main.tex"
SOURCE_SHA256 = "2486ef8174f6a8e67752d9b541c6712746b3493fad6c2952b298e011e6f9cf64"
ENV = r"theorem|proposition|lemma|corollary|claim|definition|remark"
LABEL = re.compile(r"\\label\s*\{([^{}]+)\}")
REF = re.compile(r"\\(cite\w*|eqref|ref|pageref)\s*(?:\[[^\]]*\]\s*)*\{([^{}]+)\}", re.S)
BEGIN = re.compile(r"\\begin\{(" + ENV + r")\}")
HEADING = re.compile(r"^\s*\\(?:sub)*section\*?\{")
BIB = re.compile(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}")
LOCATOR = re.compile(r"(?m)^SOURCE: " + re.escape(SOURCE) + r"#[^\s]+@L(\d+)-L(\d+)$")


def slug(name):
    return re.sub(r"[^A-Za-z0-9._-]+", "-", name).strip("-") or "unit"


def inventory(raw):
    lines = [re.split(r"(?<!\\)%", line)[0] for line in raw.splitlines()]
    units = {}
    repetitions = Counter()

    def add(key, kind, first, last):
        key = "tex." + key
        repetitions[key] += 1
        unique = key if repetitions[key] == 1 else f"{key}.{repetitions[key]}"
        units[unique] = (kind, first, last)

    abstract = next(i for i, line in enumerate(lines, 1) if r"\begin{abstract}" in line)
    bibliography = next(i for i, line in enumerate(lines, 1) if r"\begin{thebibliography}" in line)
    add("preamble", "heading", 1, abstract - 1)
    body = "\n".join(lines[abstract - 1:bibliography - 1])
    newlines = [match.end() for match in re.finditer("\n", body)]

    def line_at(offset):
        return abstract + bisect_right(newlines, offset)

    for match in REF.finditer(body):
        citation = match[1].startswith("cite")
        prefix, kind = ("citation.", "citation") if citation else ("reference.", "display")
        for name in match[2].split(","):
            add(prefix + slug(name.strip()), kind, line_at(match.start()), line_at(match.end() - 1))
    for match in LABEL.finditer(body):
        add("label." + slug(match[1]), "display", line_at(match.start()), line_at(match.end() - 1))

    for first in range(abstract, bibliography):
        line = lines[first - 1]
        if HEADING.search(line):
            add("heading." + slug(line.split(r"\label")[0]), "heading", first, first)
        match = BEGIN.search(line)
        if match:
            environment = match[1]
            end_marker = r"\end{" + environment + "}"
            last = next(i for i in range(first, bibliography) if end_marker in lines[i - 1])
            label = LABEL.search("\n".join(lines[first - 1:min(first + 1, last)]))
            name = label[1] if label else line
            kind = "claim" if environment == "remark" else environment
            add("statement." + slug(name), kind, first, last)

    # Paragraphs also cover unlabeled displays, definitions and proof prose.
    first = None
    for line_number in range(abstract, bibliography + 1):
        if line_number < bibliography and lines[line_number - 1].strip():
            if first is None:
                first = line_number
        elif first is not None:
            content = " ".join(" ".join(lines[first - 1:line_number - 1]).split())
            key = sha256(content.encode()).hexdigest()[:12]
            add("paragraph." + key, "proof-region", first, line_number - 1)
            first = None

    entries = [(i, match[1]) for i, line in enumerate(lines, 1) if (match := BIB.search(line))]
    for (first, key), (following, _) in zip(entries, entries[1:] + [(len(lines) + 1, None)]):
        add("bibliography." + slug(key), "external", first, following - 1)
    return units


def main(root):
    raw = (root / SOURCE).read_bytes()
    if sha256(raw).hexdigest() != SOURCE_SHA256:
        raise ValueError("TeX snapshot has changed")
    units = inventory(raw.decode())
    coverage = (root / "lean/p03/DEPGRAPH_COVERAGE.md").read_text()
    found = {}
    for block in re.split(r"(?m)^ITEM: ", coverage)[1:]:
        key = block.splitlines()[0]
        if not key.startswith("tex."):
            continue
        if key in found:
            raise ValueError(f"Duplicate inventory record {key}")
        kind = re.search(r"(?m)^KIND: (\S+)$", block)
        location = LOCATOR.search(block)
        if not kind or not location:
            raise ValueError(f"Missing kind or manuscript locator in {key}")
        found[key] = (kind[1], int(location[1]), int(location[2]))
    if found != units:
        mismatched = sorted(key for key in units.keys() | found.keys() if units.get(key) != found.get(key))
        raise ValueError(f"Missing or mismatched inventory records: {mismatched}")
    print(f"{len(units)} TeX inventory records match {SOURCE} at {SOURCE_SHA256}.")


if __name__ == "__main__":
    root = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(__file__).resolve().parents[3]
    main(root)
