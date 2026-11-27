#!/usr/bin/env python3
"""check-vectors.py: EIP-712 conformance vectors from two independent references.

For each case of vectors/cases.json (typed data in the eth_signTypedData JSON format), runs
eth-account (Python) and viem (JavaScript), fails if they disagree, and renders
Eip712/Vectors.lean: one `#guard` per expected value, which `lake build` evaluates.

    python3 scripts/check-vectors.py           # silent when both agree and Vectors.lean is current
    python3 scripts/check-vectors.py --write   # rewrite Eip712/Vectors.lean

The references are pinned in requirements-vectors.txt (.venv) and package-lock.json
(node_modules); both are (re)installed when their stamp differs.
Exit 1 with one line per problem.
"""
from __future__ import annotations

import argparse
import filecmp
import json
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CASES = ROOT / "vectors" / "cases.json"
LEAN = ROOT / "Eip712" / "Vectors.lean"
DOMAIN_ORDER = [("name", "string"), ("version", "string"), ("chainId", "uint256"),
                ("verifyingContract", "address"), ("salt", "bytes32")]


class Problem(Exception):
    pass


def run(cmd: list[str], **kw) -> str:
    out = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, **kw)
    if out.returncode != 0:
        raise Problem(f"{' '.join(cmd)} failed: {out.stderr.strip()[-2000:]}")
    return out.stdout


def ensure_references() -> None:
    venv = ROOT / ".venv"
    req = ROOT / "requirements-vectors.txt"
    if not (venv / "requirements.stamp").exists() or not filecmp.cmp(req, venv / "requirements.stamp", shallow=False):
        shutil.rmtree(venv, ignore_errors=True)
        run([sys.executable, "-m", "venv", str(venv)])
        run([str(venv / "bin" / "pip"), "install", "-q", "-r", str(req)])
        shutil.copy(req, venv / "requirements.stamp")
    mods = ROOT / "node_modules"
    lock = ROOT / "package-lock.json"
    if not (mods / "lock.stamp").exists() or not filecmp.cmp(lock, mods / "lock.stamp", shallow=False):
        run(["npm", "ci", "--silent", "--no-audit", "--no-fund"])
        shutil.copy(lock, mods / "lock.stamp")


# --- JSON -> Lean -------------------------------------------------------------------------

def lean_string(s: str) -> str:
    if any(ord(ch) < 0x20 for ch in s):
        raise Problem(f"control character in string {s!r}")
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def lean_bytes(h: str) -> str:
    b = bytes.fromhex(h.removeprefix("0x"))
    return "[" + ", ".join(f"0x{x:02x}" for x in b) + "]"


def lean_ty(typ: str, structs: set[str]) -> str:
    if typ.endswith("]"):
        i = typ.rindex("[")
        inner, size = typ[:i], typ[i + 1 : -1]
        return f"(.array {lean_ty(inner, structs)} {'none' if size == '' else f'(some {int(size)})'})"
    if typ in structs:
        return f"(.struct {lean_string(typ)})"
    for prefix, ctor in (("uint", "uint"), ("int", "int"), ("bytes", "fixedBytes")):
        if typ.startswith(prefix) and typ[len(prefix):].isdigit():
            return f"(.{ctor} {int(typ[len(prefix):])})"
    if typ in ("bool", "address", "bytes", "string"):
        return f".{typ}"
    raise Problem(f"unknown type {typ}")


def lean_val(types: dict, typ: str, v) -> str:
    if typ.endswith("]"):
        inner = typ[: typ.rindex("[")]
        return "(.array [" + ", ".join(lean_val(types, inner, x) for x in v) + "])"
    if typ in types:
        return "(.struct [" + ", ".join(lean_val(types, m["type"], v[m["name"]]) for m in types[typ]) + "])"
    if typ.startswith("uint"):
        return f"(.uint {int(v)})"
    if typ.startswith("int"):
        return f"(.int ({int(v)}))"
    if typ == "bool":
        return f"(.bool {'true' if v else 'false'})"
    if typ == "address":
        return f"(.address 0x{int(v, 16):040x})"
    if typ == "string":
        return f"(.string {lean_string(v)})"
    if typ == "bytes" or typ.startswith("bytes"):
        return f"(.{'bytes' if typ == 'bytes' else 'fixedBytes'} {lean_bytes(v)})"
    raise Problem(f"unknown type {typ}")


def lean_domain(case: dict) -> str:
    fields = [(m["name"], m["type"]) for m in case["types"]["EIP712Domain"]]
    if fields != [f for f in DOMAIN_ORDER if f[0] in case["domain"]]:
        raise Problem(f"{case['name']}: EIP712Domain fields are not the EIP's, in its order")
    d = case["domain"]
    parts = []
    if "name" in d:
        parts.append(f"name := some {lean_string(d['name'])}")
    if "version" in d:
        parts.append(f"version := some {lean_string(d['version'])}")
    if "chainId" in d:
        parts.append(f"chainId := some {int(d['chainId'])}")
    if "verifyingContract" in d:
        parts.append(f"verifyingContract := some 0x{int(d['verifyingContract'], 16):040x}")
    if "salt" in d:
        parts.append(f"salt := some {lean_bytes(d['salt'])}")
    return "{ " + ", ".join(parts) + " }"


def render(cases: list, expected: dict) -> str:
    out = [
        "import Eip712.Basic",
        "",
        "/-!",
        "# Conformance vectors",
        "",
        "Generated by `scripts/check-vectors.py --write` from `vectors/cases.json`; do not edit.",
        "Each expected value was computed by eth-account and by viem, which agreed.",
        "-/",
        "",
        "namespace Eip712.Vectors",
        "",
    ]
    for case in cases:
        n = case["name"].replace("-", "_")
        types = case["types"]
        structs = {k for k in types if k != "EIP712Domain"}
        e = expected[case["name"]]
        defs = ",\n   ".join(
            f"⟨{lean_string(k)}, [" + ", ".join(f"⟨{lean_ty(m['type'], structs)}, {lean_string(m['name'])}⟩"
                                                for m in v) + "]⟩"
            for k, v in types.items() if k != "EIP712Domain")
        primary = types[case["primaryType"]]
        fields = "[" + ", ".join(lean_val(types, m["type"], case["message"][m["name"]]) for m in primary) + "]"
        out += [
            f"/-! ### {case['name']}: {case['note']} -/",
            "",
            f"def {n}.defs : Types :=\n  [{defs}]",
            f"def {n}.domain : Domain := {lean_domain(case)}",
            f"def {n}.message : Message :=",
            f"  {{ defs := {n}.defs, primary := {lean_string(case['primaryType'])},",
            f"    fields := {fields} }}",
            "",
            f"#guard encodeType {n}.defs {lean_string(case['primaryType'])} = {lean_string(e['encodeType'])}",
            f"#guard typeHash {n}.defs {lean_string(case['primaryType'])} = {e['typeHash']}",
            f"#guard domainSeparator {n}.domain = {e['domainSeparator']}",
            f"#guard {n}.message.hash = {e['hashStruct']}",
            f"#guard digest {n}.domain {n}.message = {e['digest']}",
            "",
        ]
    out += ["end Eip712.Vectors", ""]
    return "\n".join(out)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--write", action="store_true", help="rewrite Eip712/Vectors.lean")
    args = ap.parse_args(argv)
    problems: list[str] = []
    text = ""
    try:
        ensure_references()
        cases = json.loads(CASES.read_text())
        ea = json.loads(run([str(ROOT / ".venv" / "bin" / "python"), "scripts/vectors-ethaccount.py", str(CASES)]))
        vi = json.loads(run(["node", "scripts/vectors-viem.mjs", str(CASES)]))
        for c in cases:
            for f in ("domainSeparator", "hashStruct", "digest"):
                if ea[c["name"]][f] != vi[c["name"]][f]:
                    problems.append(f"{c['name']}: {f}: eth-account {ea[c['name']][f]} != viem {vi[c['name']][f]}")
        text = render(cases, ea)
    except Problem as e:
        problems.append(str(e))
    if not problems:
        if args.write:
            LEAN.write_text(text)
        elif not LEAN.exists() or LEAN.read_text() != text:
            problems.append(f"{LEAN.relative_to(ROOT)} is stale: run scripts/check-vectors.py --write")
    for p in problems:
        print(p)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
