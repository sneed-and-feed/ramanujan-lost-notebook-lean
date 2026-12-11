#!/usr/bin/env python3
"""
Gate 2 Adversarial Audit Tool for the Ramanujan Lost Notebook Lean 4 formalization.

Verifies:
  1. Zero forbidden tokens (`sorry`, `sorryAx`, `admit`, `axiom`, `unsafe`,
     `implemented_by`, `native_decide`, `ofReduceBool`, `trustCompiler`) across
     `LostNotebook.lean` and `LostNotebook/**/*.lean` (comment- and string-aware).
  2. Catalog ID traceability: every `Catalog ID: LN_...` tag in non-Core Wave
     modules exists in `catalog/pages/*.json` with status `CAS_PASS`.
  3. Programmatic `#print axioms` audit: generates a temporary Lean 4 script
     (always cleaned up) invoked via `lake env lean` to inspect the axioms of all
     public theorems (and detect custom axioms / non-standard axioms in any
     declaration) across `LostNotebook*` modules, failing if any axiom outside
     `{propext, Classical.choice, Quot.sound}` appears.
  4. Writes concise JSON and Markdown audit reports under `catalog/audit_reports/`.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import re
import subprocess
import sys
import tempfile
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any


ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

FORBIDDEN_PATTERNS: list[tuple[str, re.Pattern[str]]] = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("sorryAx", re.compile(r"\bsorryAx\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"\baxiom\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("ofReduceBool", re.compile(r"\bofReduceBool\b")),
    ("trustCompiler", re.compile(r"\btrustCompiler\b")),
]

CATALOG_TAG_RE = re.compile(
    r"Catalog\s+IDs?\s*(?:\*\*|\*)?\s*:\s*([^\r\n]+)", re.IGNORECASE
)
LN_ID_RE = re.compile(r"\b(LN_[A-Za-z0-9_.\-]+)\b")
PUBLIC_DECL_RE = re.compile(
    r"^\s*(?:(?:protected|noncomputable|nonrec)\s+)*(theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)",
    re.MULTILINE,
)
NON_THEOREM_DECL_RE = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)*(def|abbrev|structure|inductive|class|instance|opaque|axiom)\b",
    re.MULTILINE,
)


@dataclass
class TokenViolation:
    file: str
    line: int
    col: int
    token: str
    snippet: str


@dataclass
class CatalogTagRecord:
    file: str
    line: int
    catalog_id: str
    associated_decl: str | None
    found_in_catalog: bool
    catalog_status: str | None
    catalog_source: str | None
    passed: bool
    reason: str | None = None


@dataclass
class AxiomViolation:
    module: str
    decl: str
    kind: str
    disallowed_axioms: list[str]
    all_axioms: list[str]


@dataclass
class TheoremAxiomEntry:
    module: str
    decl: str
    axioms: list[str]


def _is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in ("_", "'", "?", "!")


def strip_lean_comments_and_strings(text: str) -> str:
    """
    Strip Lean 4 line comments (`-- ...`), nested block comments (`/- ... -/`),
    string literals (`"..."`), and char literals (`'a'`, `'\\n'`) while preserving
    exact line and column coordinates (replacing stripped chars with spaces, keeping `\\n`).
    Guillemet identifiers (`«...»`) are preserved intact without triggering comments.
    """
    n = len(text)
    out: list[str] = []
    i = 0
    block_depth = 0

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        # Nested block comment start (also covers /-- and /-!)
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        # Line comment start
        if ch == "-" and nxt == "-":
            out.append("  ")
            i += 2
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
            continue

        # Guillemet identifier «...»
        if ch == "«":
            out.append(ch)
            i += 1
            while i < n:
                c = text[i]
                out.append(c)
                i += 1
                if c == "»":
                    break
            continue

        # String literal "..."
        if ch == '"':
            out.append(" ")
            i += 1
            while i < n:
                c = text[i]
                if c == "\\" and i + 1 < n:
                    out.append(" ")
                    out.append("\n" if text[i + 1] == "\n" else " ")
                    i += 2
                    continue
                if c == '"':
                    out.append(" ")
                    i += 1
                    break
                out.append("\n" if c == "\n" else " ")
                i += 1
            continue

        # Char literal (avoid primed identifiers like h', f'')
        if ch == "'" and (i == 0 or not _is_ident_char(text[i - 1])):
            matched_len = 0
            if i + 3 < n and text[i + 1] == "\\" and text[i + 3] == "'":
                matched_len = 4
            elif i + 2 < n and text[i + 1] not in ("'", "\\", "\n", "\r") and text[i + 2] == "'":
                matched_len = 3
            elif i + 1 < n and text[i + 1] == "\\":
                # Hex/unicode escape like '\x41' or '\u0041'
                end_q = text.find("'", i + 2, min(n, i + 10))
                if end_q != -1 and "\n" not in text[i:end_q]:
                    matched_len = end_q - i + 1
            if matched_len > 0:
                out.append(" " * matched_len)
                i += matched_len
                continue

        out.append(ch)
        i += 1

    return "".join(out)


def discover_lean_files(repo_root: Path, only_filters: list[str] | None = None) -> list[Path]:
    files: list[Path] = []
    root_mod = repo_root / "LostNotebook.lean"
    if root_mod.is_file():
        files.append(root_mod)
    ln_dir = repo_root / "LostNotebook"
    if ln_dir.is_dir():
        files.extend(sorted(ln_dir.rglob("*.lean")))
    if only_filters:
        norm_filters = [f.replace("\\", "/").strip("/") for f in only_filters]
        filtered: list[Path] = []
        for p in files:
            rel = p.relative_to(repo_root).as_posix()
            mod = path_to_module_name(repo_root, p)
            if any(
                rel == flt or rel.startswith(flt + "/") or mod == flt or mod.startswith(flt + ".")
                for flt in norm_filters
            ):
                filtered.append(p)
        return filtered
    return files


def is_core_or_root_file(repo_root: Path, path: Path) -> bool:
    rel = path.relative_to(repo_root).as_posix()
    if rel in ("LostNotebook.lean", "LostNotebook/Core.lean"):
        return True
    if rel.startswith("LostNotebook/Core/"):
        return True
    return False


def path_to_module_name(repo_root: Path, path: Path) -> str:
    rel = path.relative_to(repo_root).with_suffix("")
    return ".".join(rel.parts)


def audit_forbidden_tokens(repo_root: Path, lean_files: list[Path]) -> dict[str, Any]:
    violations: list[TokenViolation] = []
    for path in lean_files:
        raw = path.read_text(encoding="utf-8")
        raw_lines = raw.splitlines()
        stripped = strip_lean_comments_and_strings(raw)
        stripped_lines = stripped.splitlines()
        rel = path.relative_to(repo_root).as_posix()

        for line_idx, sline in enumerate(stripped_lines, start=1):
            for token_name, regex in FORBIDDEN_PATTERNS:
                for m in regex.finditer(sline):
                    snippet = raw_lines[line_idx - 1].strip() if line_idx <= len(raw_lines) else ""
                    violations.append(
                        TokenViolation(
                            file=rel,
                            line=line_idx,
                            col=m.start() + 1,
                            token=token_name,
                            snippet=snippet,
                        )
                    )

    return {
        "passed": len(violations) == 0,
        "files_scanned": len(lean_files),
        "violation_count": len(violations),
        "violations": [asdict(v) for v in violations],
    }


def _extract_catalog_entries(data: Any) -> list[dict[str, Any]]:
    if isinstance(data, list):
        return [x for x in data if isinstance(x, dict)]
    if isinstance(data, dict):
        for key in ("entries", "identities", "items", "catalog", "theorems", "results"):
            val = data.get(key)
            if isinstance(val, list):
                return [x for x in val if isinstance(x, dict)]
        # Dict keyed by LN_... IDs
        entries: list[dict[str, Any]] = []
        for k, v in data.items():
            if isinstance(v, dict) and str(k).startswith("LN_"):
                merged = dict(v)
                merged.setdefault("id", k)
                entries.append(merged)
        return entries
    return []


def _extract_entry_status(entry: dict[str, Any]) -> str | None:
    for key in ("status", "cas_status", "gate1_status", "verification_status"):
        val = entry.get(key)
        if isinstance(val, str) and val.strip():
            return val.strip()
    for nested_key in ("cas_result", "cas", "gate1"):
        nested = entry.get(nested_key)
        if isinstance(nested, dict):
            val = nested.get("status")
            if isinstance(val, str) and val.strip():
                return val.strip()
    return None


def load_catalog_index(repo_root: Path) -> tuple[dict[str, dict[str, Any]], list[str], list[str]]:
    """
    Load all `catalog/pages/*.json`.
    Returns: (id -> info dict, loaded_files, parse_errors).
    """
    catalog_dir = repo_root / "catalog" / "pages"
    index: dict[str, dict[str, Any]] = {}
    loaded_files: list[str] = []
    errors: list[str] = []

    if not catalog_dir.is_dir():
        return index, loaded_files, errors

    for json_path in sorted(catalog_dir.glob("*.json")):
        rel = json_path.relative_to(repo_root).as_posix()
        try:
            data = json.loads(json_path.read_text(encoding="utf-8"))
        except Exception as exc:
            errors.append(f"{rel}: JSON parse error: {exc}")
            continue
        loaded_files.append(rel)
        entries = _extract_catalog_entries(data)
        for entry in entries:
            cid = entry.get("id")
            if not isinstance(cid, str) or not cid.strip():
                continue
            cid = cid.strip()
            status = _extract_entry_status(entry)
            corrected_status = entry.get("corrected_cas_status")
            if isinstance(corrected_status, str):
                corrected_status = corrected_status.strip()
            else:
                corrected_status = None
            if cid in index and index[cid]["source"] != rel:
                errors.append(
                    f"Duplicate catalog ID {cid} in {index[cid]['source']} and {rel}"
                )
            index[cid] = {
                "id": cid,
                "status": status,
                "corrected_status": corrected_status,
                "source": rel,
                "book_page": entry.get("book_page"),
                "tier": entry.get("tier"),
            }

    return index, loaded_files, errors


def _find_next_decl(stripped_lines: list[str], start_line_1based: int, max_lookahead: int = 25) -> str | None:
    end = min(len(stripped_lines), start_line_1based + max_lookahead)
    for idx in range(start_line_1based - 1, end):
        line = stripped_lines[idx]
        m = PUBLIC_DECL_RE.match(line)
        if m:
            return m.group(2)
        if NON_THEOREM_DECL_RE.match(line):
            return None
    return None


def audit_catalog_traceability(repo_root: Path, lean_files: list[Path]) -> dict[str, Any]:
    catalog_index, loaded_files, catalog_errors = load_catalog_index(repo_root)
    wave_files = [p for p in lean_files if not is_core_or_root_file(repo_root, p)]

    tag_records: list[CatalogTagRecord] = []
    untagged_public_theorems: list[dict[str, Any]] = []
    violations: list[dict[str, Any]] = []

    for err in catalog_errors:
        violations.append({"type": "CATALOG_ERROR", "message": err})

    for path in wave_files:
        raw = path.read_text(encoding="utf-8")
        raw_lines = raw.splitlines()
        stripped_lines = strip_lean_comments_and_strings(raw).splitlines()
        rel = path.relative_to(repo_root).as_posix()

        tagged_decls_in_file: set[str] = set()

        for line_idx, line in enumerate(raw_lines, start=1):
            m = CATALOG_TAG_RE.search(line)
            if not m:
                continue
            ids = LN_ID_RE.findall(m.group(1))
            if not ids:
                violations.append(
                    {
                        "type": "MALFORMED_CATALOG_TAG",
                        "file": rel,
                        "line": line_idx,
                        "message": f"Catalog ID tag without valid LN_... identifier: {line.strip()}",
                    }
                )
                continue

            assoc_decl = _find_next_decl(stripped_lines, line_idx)
            if assoc_decl:
                tagged_decls_in_file.add(assoc_decl)
            else:
                for cid in ids:
                    entry = catalog_index.get(cid)
                    reason = (
                        f"Catalog ID '{cid}' is not attached to a public theorem/lemma "
                        "(do not tag unproved `def ... : Prop` statements with `Catalog ID:`)"
                    )
                    tag_records.append(
                        CatalogTagRecord(
                            file=rel,
                            line=line_idx,
                            catalog_id=cid,
                            associated_decl=None,
                            found_in_catalog=entry is not None,
                            catalog_status=entry["status"] if entry else None,
                            catalog_source=entry["source"] if entry else None,
                            passed=False,
                            reason=reason,
                        )
                    )
                    violations.append(
                        {
                            "type": "CATALOG_TAG_NOT_ON_THEOREM",
                            "file": rel,
                            "line": line_idx,
                            "catalog_id": cid,
                            "associated_decl": None,
                            "message": reason,
                        }
                    )
                continue

            for cid in ids:
                entry = catalog_index.get(cid)
                if entry is None:
                    rec = CatalogTagRecord(
                        file=rel,
                        line=line_idx,
                        catalog_id=cid,
                        associated_decl=assoc_decl,
                        found_in_catalog=False,
                        catalog_status=None,
                        catalog_source=None,
                        passed=False,
                        reason=f"Catalog ID '{cid}' not found in catalog/pages/*.json",
                    )
                    tag_records.append(rec)
                    violations.append(
                        {
                            "type": "MISSING_CATALOG_ID",
                            "file": rel,
                            "line": line_idx,
                            "catalog_id": cid,
                            "associated_decl": assoc_decl,
                            "message": rec.reason,
                        }
                    )
                else:
                    status = entry["status"]
                    corrected_status = entry.get("corrected_status")
                    is_pass = (status == "CAS_PASS") or (
                        status == "RAMANUJAN_SLIP" and corrected_status == "CAS_PASS"
                    )
                    if status == "CAS_PASS":
                        reason = None
                    elif is_pass:
                        reason = (
                            f"RAMANUJAN_SLIP with corrected_cas_status='CAS_PASS' in {entry['source']} "
                            "(verify Lean statement matches corrected formula)"
                        )
                    else:
                        reason = (
                            f"Catalog ID '{cid}' has status '{status}' "
                            f"(corrected_cas_status='{corrected_status}', expected 'CAS_PASS') in {entry['source']}"
                        )
                    rec = CatalogTagRecord(
                        file=rel,
                        line=line_idx,
                        catalog_id=cid,
                        associated_decl=assoc_decl,
                        found_in_catalog=True,
                        catalog_status=status,
                        catalog_source=entry["source"],
                        passed=is_pass,
                        reason=reason,
                    )
                    tag_records.append(rec)
                    if not is_pass:
                        violations.append(
                            {
                                "type": "CATALOG_STATUS_NOT_PASS",
                                "file": rel,
                                "line": line_idx,
                                "catalog_id": cid,
                                "associated_decl": assoc_decl,
                                "status": status,
                                "catalog_source": entry["source"],
                                "message": reason,
                            }
                        )

        # Inventory public `theorem` declarations without a Catalog ID tag (informational)
        for line_idx, sline in enumerate(stripped_lines, start=1):
            m = PUBLIC_DECL_RE.match(sline)
            if m and m.group(1) == "theorem":
                decl_name = m.group(2)
                if decl_name not in tagged_decls_in_file:
                    untagged_public_theorems.append(
                        {"file": rel, "line": line_idx, "decl": decl_name}
                    )

    cas_pass_count = sum(1 for v in catalog_index.values() if v.get("status") == "CAS_PASS")

    return {
        "passed": len(violations) == 0,
        "catalog_files_loaded": loaded_files,
        "catalog_entries_total": len(catalog_index),
        "catalog_entries_cas_pass": cas_pass_count,
        "wave_files_scanned": len(wave_files),
        "tagged_ids_checked": len(tag_records),
        "violation_count": len(violations),
        "violations": violations,
        "tags": [asdict(r) for r in tag_records],
        "untagged_wave_theorems": untagged_public_theorems,
    }


def _build_axiom_audit_lean_script(modules: list[str]) -> str:
    imports = ["import Lean"] + [f"import {m}" for m in modules]
    mod_literals = ", ".join(f"`{m}" for m in modules)

    script = "\n".join(imports) + f"""

open Lean

private def isAllowedAxiom (n : Name) : Bool :=
  n == `propext || n == `Classical.choice || n == `Quot.sound

private def isTargetModule (modName : Name) : Bool :=
  modName == `LostNotebook || Name.isPrefixOf `LostNotebook modName

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  let modNames := env.header.moduleNames
  let expectedMods : List Name := [{mod_literals}]
  for em in expectedMods do
    if !modNames.contains em then
      IO.println s!"AUDIT_MISSING_MOD|{{em}}"

  let mut thmCount : Nat := 0
  let mut checkedCount : Nat := 0

  for (declName, cinfo) in env.constants.map₁.toList do
    match env.getModuleIdxFor? declName with
    | none => pure ()
    | some modIdx =>
      let modName := modNames[modIdx.toNat]!
      if isTargetModule modName then
        checkedCount := checkedCount + 1
        let isPriv := isPrivateName declName
        let isInt := declName.isInternal || declName.isInternalDetail
        match cinfo with
        | .axiomInfo _ =>
          IO.println s!"AUDIT_CUSTOM_AXIOM|{{modName}}|{{declName}}"
        | .thmInfo _ =>
          let axioms ← Lean.Elab.Command.liftCoreM (Lean.collectAxioms declName)
          let axList := axioms.toList.map toString
          let axStr := ",".intercalate axList
          if !isPriv && !isInt then
            thmCount := thmCount + 1
            IO.println s!"AUDIT_THM|{{modName}}|{{declName}}|{{axStr}}"
          else
            let bad := axioms.toList.filter (fun a => !isAllowedAxiom a)
            if !bad.isEmpty then
              let badStr := ",".intercalate (bad.map toString)
              IO.println s!"AUDIT_NONSTD_DECL|private_or_aux_thm|{{modName}}|{{declName}}|{{badStr}}|{{axStr}}"
        | .defnInfo _ =>
          if !isInt then
            let axioms ← Lean.Elab.Command.liftCoreM (Lean.collectAxioms declName)
            let bad := axioms.toList.filter (fun a => !isAllowedAxiom a)
            if !bad.isEmpty then
              let badStr := ",".intercalate (bad.map toString)
              let axStr := ",".intercalate (axioms.toList.map toString)
              IO.println s!"AUDIT_NONSTD_DECL|defn|{{modName}}|{{declName}}|{{badStr}}|{{axStr}}"
        | _ => pure ()

  IO.println s!"AUDIT_COMPLETE|{{thmCount}}|{{checkedCount}}"
"""
    return script


def audit_axioms(repo_root: Path, lean_files: list[Path], timeout_s: int = 300) -> dict[str, Any]:
    modules = sorted({path_to_module_name(repo_root, p) for p in lean_files})
    if not modules:
        return {
            "passed": False,
            "error": "No Lean modules found under LostNotebook",
            "modules_audited": [],
            "public_theorems_audited": 0,
            "total_constants_checked": 0,
            "axioms_histogram": {},
            "violation_count": 1,
            "violations": [{"kind": "NO_MODULES", "message": "No Lean modules found under LostNotebook"}],
            "theorems": [],
        }

    script_src = _build_axiom_audit_lean_script(modules)
    tmp_path: Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="w",
            encoding="utf-8",
            prefix="lost_notebook_axiom_audit_",
            suffix=".lean",
            delete=False,
        ) as tf:
            tf.write(script_src)
            tmp_path = Path(tf.name)

        proc = subprocess.run(
            ["lake", "env", "lean", str(tmp_path)],
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_s,
        )
    except FileNotFoundError as exc:
        return {
            "passed": False,
            "error": f"Failed to execute `lake env lean`: {exc}",
            "modules_audited": modules,
            "public_theorems_audited": 0,
            "total_constants_checked": 0,
            "axioms_histogram": {},
            "violation_count": 1,
            "violations": [{"kind": "EXEC_ERROR", "message": str(exc)}],
            "theorems": [],
        }
    except subprocess.TimeoutExpired:
        return {
            "passed": False,
            "error": f"`lake env lean` axiom audit timed out after {timeout_s}s",
            "modules_audited": modules,
            "public_theorems_audited": 0,
            "total_constants_checked": 0,
            "axioms_histogram": {},
            "violation_count": 1,
            "violations": [{"kind": "TIMEOUT", "message": f"Timed out after {timeout_s}s"}],
            "theorems": [],
        }
    finally:
        if tmp_path is not None and tmp_path.exists():
            try:
                tmp_path.unlink()
            except OSError:
                pass

    theorems: list[TheoremAxiomEntry] = []
    violations: list[dict[str, Any]] = []
    axioms_histogram: dict[str, int] = {}
    complete_seen = False
    thm_count = 0
    checked_count = 0
    other_lines: list[str] = []

    for line in proc.stdout.splitlines():
        if line.startswith("AUDIT_THM|"):
            parts = line.split("|", 3)
            mod, decl, ax_str = parts[1], parts[2], parts[3] if len(parts) > 3 else ""
            axioms = [a for a in ax_str.split(",") if a]
            theorems.append(TheoremAxiomEntry(module=mod, decl=decl, axioms=axioms))
            for a in axioms:
                axioms_histogram[a] = axioms_histogram.get(a, 0) + 1
            bad = [a for a in axioms if a not in ALLOWED_AXIOMS]
            if bad:
                violations.append(
                    asdict(
                        AxiomViolation(
                            module=mod,
                            decl=decl,
                            kind="public_thm",
                            disallowed_axioms=bad,
                            all_axioms=axioms,
                        )
                    )
                )
        elif line.startswith("AUDIT_CUSTOM_AXIOM|"):
            parts = line.split("|", 2)
            mod, decl = parts[1], parts[2]
            violations.append(
                asdict(
                    AxiomViolation(
                        module=mod,
                        decl=decl,
                        kind="custom_axiom_decl",
                        disallowed_axioms=[decl],
                        all_axioms=[decl],
                    )
                )
            )
        elif line.startswith("AUDIT_NONSTD_DECL|"):
            parts = line.split("|", 5)
            kind, mod, decl = parts[1], parts[2], parts[3]
            bad = [a for a in parts[4].split(",") if a]
            all_ax = [a for a in parts[5].split(",") if a] if len(parts) > 5 else bad
            violations.append(
                asdict(
                    AxiomViolation(
                        module=mod,
                        decl=decl,
                        kind=kind,
                        disallowed_axioms=bad,
                        all_axioms=all_ax,
                    )
                )
            )
        elif line.startswith("AUDIT_MISSING_MOD|"):
            mod = line.split("|", 1)[1]
            violations.append(
                {"kind": "missing_module", "module": mod, "message": f"Module {mod} missing from Lean environment"}
            )
        elif line.startswith("AUDIT_COMPLETE|"):
            parts = line.split("|")
            complete_seen = True
            thm_count = int(parts[1]) if len(parts) > 1 else len(theorems)
            checked_count = int(parts[2]) if len(parts) > 2 else 0
        else:
            if line.strip():
                other_lines.append(line)

    stderr_trimmed = proc.stderr.strip()
    if proc.returncode != 0 or not complete_seen:
        violations.append(
            {
                "kind": "LEAN_EXEC_FAILED",
                "returncode": proc.returncode,
                "complete_seen": complete_seen,
                "stdout_tail": "\n".join(other_lines[-20:]),
                "stderr_tail": "\n".join(stderr_trimmed.splitlines()[-20:]),
            }
        )

    theorems.sort(key=lambda t: (t.module, t.decl))

    return {
        "passed": len(violations) == 0 and proc.returncode == 0 and complete_seen,
        "returncode": proc.returncode,
        "modules_audited": modules,
        "public_theorems_audited": thm_count if complete_seen else len(theorems),
        "total_constants_checked": checked_count,
        "axioms_histogram": dict(sorted(axioms_histogram.items())),
        "violation_count": len(violations),
        "violations": violations,
        "theorems": [asdict(t) for t in theorems],
        "stderr": stderr_trimmed if stderr_trimmed else None,
    }


def _git_head_info(repo_root: Path) -> str | None:
    try:
        proc = subprocess.run(
            ["git", "rev-parse", "--short", "HEAD"],
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            timeout=5,
        )
        if proc.returncode == 0:
            return proc.stdout.strip()
    except Exception:
        pass
    return None


def render_markdown_report(report: dict[str, Any]) -> str:
    overall = "PASS" if report["overall_passed"] else "FAIL"
    c1 = report["checks"]["forbidden_tokens"]
    c2 = report["checks"]["catalog_traceability"]
    c3 = report["checks"]["axioms"]

    lines: list[str] = [
        f"# Gate 2 Lean 4 Audit Report — **{overall}**",
        "",
        f"- **Timestamp (UTC)**: `{report['timestamp_utc']}`",
        f"- **Repository**: `{report['repo_root']}`",
        f"- **Git HEAD**: `{report['git_head'] or 'uncommitted / N/A'}`",
        f"- **Strict Mode**: `{report['strict']}`",
        "",
        "## Summary",
        "",
        "| Check | Status | Details |",
        "|---|---|---|",
        f"| 1. Forbidden Tokens | {'PASS' if c1['passed'] else 'FAIL'} | {c1['files_scanned']} `.lean` files scanned, {c1['violation_count']} violations |",
        f"| 2. Catalog ID Traceability | {'PASS' if c2['passed'] else 'FAIL'} | {c2['tagged_ids_checked']} tags checked across {c2['wave_files_scanned']} Wave files ({c2['catalog_entries_cas_pass']}/{c2['catalog_entries_total']} catalog entries `CAS_PASS`), {c2['violation_count']} violations |",
        f"| 3. `#print axioms` Audit | {'SKIPPED' if c3.get('skipped') else ('PASS' if c3['passed'] else 'FAIL')} | {c3.get('public_theorems_audited', 0)} public theorems across {len(c3.get('modules_audited', []))} modules, {c3.get('violation_count', 0)} violations |",
        "",
    ]

    if c1["violations"]:
        lines.append("## Check 1 Violations (Forbidden Tokens)")
        lines.append("")
        for v in c1["violations"]:
            lines.append(f"- `{v['file']}:{v['line']}:{v['col']}` — `{v['token']}`: `{v['snippet']}`")
        lines.append("")

    if c2["violations"]:
        lines.append("## Check 2 Violations (Catalog Traceability)")
        lines.append("")
        for v in c2["violations"]:
            loc = f"`{v['file']}:{v['line']}` — " if "file" in v and "line" in v else ""
            lines.append(f"- {loc}**{v['type']}**: {v['message']}")
        lines.append("")

    if c2.get("untagged_wave_theorems"):
        lines.append("## Informational: Untagged Public Wave Theorems")
        lines.append("")
        for u in c2["untagged_wave_theorems"]:
            lines.append(f"- `{u['file']}:{u['line']}` — `theorem {u['decl']}`")
        lines.append("")

    if not c3.get("skipped"):
        lines.append("## Check 3 Axioms Summary")
        lines.append("")
        hist = c3.get("axioms_histogram", {})
        if hist:
            lines.append("Axioms observed across public theorems:")
            lines.append("")
            for ax, cnt in hist.items():
                mark = "allowed" if ax in ALLOWED_AXIOMS else "**DISALLOWED**"
                lines.append(f"- `{ax}`: {cnt} ({mark})")
        else:
            lines.append("- No axioms depended upon (or 0 public theorems audited).")
        lines.append("")

        if c3.get("violations"):
            lines.append("## Check 3 Violations (Non-Standard Axioms / Execution Errors)")
            lines.append("")
            for v in c3["violations"]:
                if "decl" in v:
                    lines.append(
                        f"- `{v['module']}` / `{v['decl']}` ({v['kind']}): disallowed `{v['disallowed_axioms']}` (all: `{v['all_axioms']}`)"
                    )
                else:
                    lines.append(f"- `{v.get('kind', 'ERROR')}`: {json.dumps(v)}")
            lines.append("")

    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Gate 2 adversarial audit tool for Ramanujan Lost Notebook Lean 4 formalization."
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Path to the Lean 4 repository root (default: parent of tools/).",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Exit non-zero on any violation in Checks 1, 2, or 3.",
    )
    parser.add_argument(
        "--skip-axioms",
        action="store_true",
        help="Skip Check 3 (`lake env lean` axiom audit). Forbidden with --strict.",
    )
    parser.add_argument(
        "--report-dir",
        type=Path,
        default=None,
        help="Directory for JSON/Markdown audit reports (default: <repo-root>/catalog/audit_reports).",
    )
    parser.add_argument(
        "--report-name",
        type=str,
        default="audit_latest",
        help="Base filename (without extension) for reports (default: audit_latest).",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=300,
        help="Timeout in seconds for `lake env lean` axiom audit (default: 300).",
    )
    parser.add_argument(
        "--only",
        action="append",
        default=[],
        help="Optional relative path or Lean module prefix filter for per-slice milestone audits (repeatable; default: all LostNotebook modules).",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Print JSON summary to stdout.",
    )
    args = parser.parse_args(argv)

    if args.strict and args.skip_axioms:
        print("ERROR: --skip-axioms cannot be combined with --strict.", file=sys.stderr)
        return 2

    repo_root = args.repo_root.resolve()
    report_dir = (args.report_dir or (repo_root / "catalog" / "audit_reports")).resolve()
    lean_files = discover_lean_files(repo_root, args.only or None)

    c1 = audit_forbidden_tokens(repo_root, lean_files)
    c2 = audit_catalog_traceability(repo_root, lean_files)
    if args.skip_axioms:
        c3: dict[str, Any] = {
            "passed": True,
            "skipped": True,
            "modules_audited": [path_to_module_name(repo_root, p) for p in lean_files],
            "public_theorems_audited": 0,
            "violation_count": 0,
            "violations": [],
        }
    else:
        c3 = audit_axioms(repo_root, lean_files, timeout_s=args.timeout)

    overall_passed = bool(c1["passed"] and c2["passed"] and c3["passed"])

    report: dict[str, Any] = {
        "timestamp_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "repo_root": str(repo_root),
        "git_head": _git_head_info(repo_root),
        "strict": args.strict,
        "overall_passed": overall_passed,
        "checks": {
            "forbidden_tokens": c1,
            "catalog_traceability": c2,
            "axioms": c3,
        },
    }

    report_dir.mkdir(parents=True, exist_ok=True)
    json_path = report_dir / f"{args.report_name}.json"
    md_path = report_dir / f"{args.report_name}.md"
    json_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    md_path.write_text(render_markdown_report(report), encoding="utf-8")

    if args.json:
        print(json.dumps(report, indent=2))
    else:
        verdict = "PASS" if overall_passed else "FAIL"
        print(f"[Gate 2 Audit] {verdict}")
        print(
            f"  1. Forbidden tokens: {'PASS' if c1['passed'] else 'FAIL'} "
            f"({c1['files_scanned']} files, {c1['violation_count']} violations)"
        )
        print(
            f"  2. Catalog ID trace: {'PASS' if c2['passed'] else 'FAIL'} "
            f"({c2['tagged_ids_checked']} tags, {c2['violation_count']} violations)"
        )
        c3_label = "SKIPPED" if c3.get("skipped") else ("PASS" if c3["passed"] else "FAIL")
        print(
            f"  3. #print axioms:    {c3_label} "
            f"({c3.get('public_theorems_audited', 0)} public thms, {c3.get('violation_count', 0)} violations)"
        )
        print(f"  Reports written: {json_path} | {md_path}")

    if args.strict and not overall_passed:
        return 1
    return 0 if overall_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
