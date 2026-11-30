#!/usr/bin/env python3
"""Replay the exact-name P03 mirrors. Run with the pinned lake/lean on PATH.

Only the build of WXZ uses Lake's usual build directory. The staged instances
of signed source modules, all mirror .olean files, and ABI dumps live in a
temporary directory which is never added to the project's import path.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1]
REPO = LEAN.parent
MANIFEST = HERE.parent / "FROZEN_ANCHORS.json"
SIGNED = "5db582153375fcf4415042cef704b2625ecca6f0"
TEX_SHA = "2486ef8174f6a8e67752d9b541c6712746b3493fad6c2952b298e011e6f9cf64"
# id, frozen file stem, signed source module, signed export, declaration header/structure lines.
SPECS = (
    ("def_sol", "DefSol", "RandomField", "IsSkorokhodSolutionOn", 326, 347),
    ("thm_ham", "ThmHam", "GlobalSolvability", "optimalSolvability", 75, 75),
    ("thm_mom", "ThmMom", "ExactSolutionMoments", "momentTheoremFor", 94, 94),
    ("cor_mom", "CorMom", "ExactSolutionMoments", "solution_moment_corollary", 103, 111),
    ("ext_sol_unique", "ExtSolUnique", "GlobalSolvability", "uniqueSolutionOn_iff_lt_one", 61, 64),
    ("ext_mom", "ExtMom", "SmoothExtension", "solution_exact_moments_lt_one", 31, 33),
    ("ext_cor_mom", "ExtCorMom", "SmoothExtension", "solution_moment_corollary_lt_one", 37, 45),
    ("ext_sol", "ExtSol", "SmoothExtension", "solutionOn_iff_lt_one", 20, 21),
)
# Last complete signed command before the structure or after the last required provider.
STOPS = {"RandomField": 322, "GlobalSolvability": 77, "ExactSolutionMoments": 112, "SmoothExtension": 46}
SOLUTION = (
    "SpatialGaussianField", "SpatialGaussianField.noiseSigma", "SquareIntegrableField",
    "SquareIntegrableField.value", "GaussianDivergence", "NoiseObservable", "PolynomialDuality",
    "physicalConvolution", "RepresentsConvolution", "spectralSpace", "spectralMeasure",
    "spectralDensity", "fourierPositive", "waveKernel", "unitField",
)
MOMENTS = (
    "ExactMomentAsymptotics", "SquareIntegrableField.logMoment", "UnitProfile",
    "RepresentsSquaredProfile", "IsVariationalConstant", "leadingConstant", "VariationalConstant.optimizer",
    "MomentLimits.scale", "MomentLimits.jointFilter", "MomentLimits.JointLimit",
)
BEGIN = "-- FROZEN_ANCHOR_PROOF_BEGIN\n"
END = "-- FROZEN_ANCHOR_PROOF_END\n"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(args, cwd, env=None):
    result = subprocess.run(args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise SystemExit(f"{' '.join(map(str, args))} failed ({result.returncode})\n{result.stdout}")
    return result.stdout


def signed_module(module):
    return run(["git", "show", f"{SIGNED}:lean/WXZ/{module}.lean"], REPO).splitlines(keepends=True)


def stage_providers(tmp, env):
    folder = tmp / "P03Quarantine"
    folder.mkdir()
    for module, stop in STOPS.items():
        source = "".join(signed_module(module)[:stop]) + "\nend WXZ\n"
        # Free the exact export names for the frozen file, keeping the signed
        # proof terms and earlier declarations in their original namespace.
        for _, _, owner, export, _, _ in SPECS:
            if owner == module and module != "RandomField":
                source = re.sub(rf"\b{export}\b", f"p03Signed_{export}", source)
        path = folder / f"{module}.lean"
        path.write_text(source)
        run(["lean", "-j", "2", "-o", path.with_suffix(".olean"), path], tmp, env)


def semantics(node):
    if node == "def_sol":
        return SOLUTION
    details = ("IsSkorokhodSolutionOn",) + SOLUTION
    if node == "ext_sol":
        return details
    if node in {"ext_sol_unique", "thm_ham"}:
        return details + ("EqualOnHorizon",) + (("OptimalSolvability",) if node == "thm_ham" else ())
    return details + MOMENTS + (("MomentTheoremFor",) if node == "thm_mom" else ())


def dump_command(path, name, owner, node, draft):
    deps = ", ".join("`WXZ." + n for n in semantics(node))
    return f'run_cmd P03Audit.dump {json.dumps(str(path))} `WXZ.{name} `{owner} [{deps}] {str(draft).lower()}\n'


def compile_and_compare(tmp, env):
    stage_providers(tmp, env)
    helper = tmp / "Inspect.lean"
    helper.write_bytes((HERE / "Inspect.lean.in").read_bytes())
    run(["lean", "-o", "Inspect.olean", helper], tmp, env)
    original = tmp / "Signed.lean"
    original.write_text("""import WXZ
import Inspect
open Lean Elab Command
run_cmd do
  for m in (← getEnv).header.moduleNames do
    if (`P03Quarantine).isPrefixOf m || (`p03).isPrefixOf m then
      throwError "production imports isolated module {m}"
""" + "".join(
        dump_command(tmp / f"{node}.signed", export, "WXZ." + module, node, False)
        for node, _, module, export, _, _ in SPECS))
    run(["lean", "-j", "2", original], tmp, env)
    result = {}
    for node, stem, module, export, start, end in SPECS:
        data = (HERE / f"{stem}.lean").read_text()
        draft = node != "def_sol"
        command = "".join(signed_module(module)[start-1:end])
        if draft:
            command = command.split(" :=")[0] + " :=\n"
            prefix, rest = data.split(BEGIN)
            body, suffix = rest.split(END)
            require(prefix.endswith(command) and body == "by sorry\n", f"{node}: signed header/draft drift")
            result[node] = {"prefix_sha256": sha((prefix + BEGIN).encode()), "suffix_sha256": sha((END + suffix).encode())}
        else:
            require(data.count(command) == 1, f"{node}: signed structure command drift")
            result[node] = {"full_file_sha256": sha(data.encode())}
        # Compile the unaltered anchor first, then inspect what importing it exposes.
        anchor = tmp / f"{stem}.lean"
        anchor.write_text(data)
        run(["lean", "-j", "2", "-o", f"{stem}.olean", anchor], tmp, env)
        audit = tmp / "AuditAnchor.lean"
        probe = dump_command(tmp / f"{node}.mirror", export, stem, node, draft)
        if draft:
            probe += dump_command(tmp / f"{node}.provider", "p03Signed_" + export, "P03Quarantine." + module, node, False)
        audit.write_text(f"import {stem}\nimport Inspect\n" + probe)
        run(["lean", "-j", "2", audit], tmp, env)
        mirror = (tmp / f"{node}.mirror").read_bytes()
        signed = (tmp / f"{node}.signed").read_bytes()
        require(mirror == signed, f"{node}: signed/frozen elaborated ABI mismatch")
        if draft:
            provider = json.loads((tmp / f"{node}.provider").read_bytes())
            actual = json.loads(signed)
            require(provider[0][0] == ["WXZ", "p03Signed_" + export], f"{node}: provider identity")
            provider[0][0] = actual[0][0]
            require(provider == actual, f"{node}: provider type or dependencies differ")
        result[node]["abi_sha256"] = sha(mirror)
        print(f"{node} {sha(mirror)}", flush=True)
    return result


def main():
    manifest = json.loads(MANIFEST.read_text())
    require(sha((REPO / "WXZ26_HAM_main.tex").read_bytes()) == TEX_SHA, "manuscript drift")
    # Public production modules and lockfiles used in the reference environment are pinned.
    run(["git", "diff", "--exit-code", SIGNED, "--", "lean/WXZ", "lean/WXZ.lean", "lean/third-party",
         "lean/lakefile.toml", "lean/lake-manifest.json", "lean/lean-toolchain"], REPO)
    require("version 4.35.0," in run(["lean", "--version"], LEAN), "use the signed Lean 4.35.0 toolchain")
    require("P03Quarantine" not in run(["lake", "env", "printenv", "LEAN_PATH"], LEAN), "staged path in project")
    run(["lake", "build", "WXZ"], LEAN)
    with tempfile.TemporaryDirectory(prefix="p03-anchors-") as folder:
        tmp = Path(folder)
        env = dict(os.environ, LEAN_PATH=str(tmp) + os.pathsep + run(["lake", "env", "printenv", "LEAN_PATH"], LEAN).strip())
        actual = compile_and_compare(tmp, env)
    require([a["id"] for a in manifest["anchors"]] == list(actual), "anchor identities drift")
    for entry, (_, stem, module, name, _, _) in zip(manifest["anchors"], SPECS):
        node = entry["id"]
        require(entry["export"] == "WXZ." + name and entry["path"] == f"lean/p03/anchors/{stem}.lean",
                f"{node}: export/path mismatch")
        require(all(entry[k] == v for k, v in actual[node].items()), f"{node}: frozen hash drift")
        draft = node != "def_sol"
        require(entry["state"] == ("DRAFT_SORRY" if draft else "SEALED"), f"{node}: state mismatch")
        if draft:
            require(entry["implementation"] == {"module": "P03Quarantine." + module, "export": "WXZ.p03Signed_" + name}
                    and entry["draft_allowlist"] == {"frozen_paths": [], "audit_paths": []}, f"{node}: provider/allowlist")
        closure = [{"path": "lean/p03/anchors/DefSol.lean", "sha256": actual["def_sol"]["full_file_sha256"]}] if draft else []
        require(entry["definition_closure"] == closure, f"{node}: closure mismatch")
    print("8 signed/frozen ABIs match; 7 isolated draft bodies; 7 signed providers and the structure passed axiom audit.")


if __name__ == "__main__":
    main()
