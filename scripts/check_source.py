#!/usr/bin/env python3
"""Fail closed on proof holes, unsafe definitions, missing modules, or moved pins."""
import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]


def code_only(source):
    # Mask nested Lean comments and escaped string literals, keeping line breaks.
    out = []
    i = 0
    depth = 0
    while i < len(source):
        if source.startswith('/-', i):
            depth += 1
            i += 2
        elif depth:
            if source.startswith('-/', i):
                depth -= 1
                i += 2
            else:
                out.append('\n' if source[i] == '\n' else ' ')
                i += 1
        elif source.startswith('--', i):
            j = source.find('\n', i)
            i = len(source) if j < 0 else j
        elif source[i] == '"':
            i += 1
            while i < len(source) and source[i] != '"':
                i += 2 if source[i] == '\\' else 1
            if i == len(source):
                raise ValueError('unterminated string')
            i += 1
        else:
            out.append(source[i])
            i += 1
    if depth:
        raise ValueError('unterminated block comment')
    return ''.join(out)


def git(path, *args):
    return subprocess.check_output(['git', '-C', str(path), *args], text=True).strip()


files = [ROOT/'Equipartitions.lean', *sorted((ROOT/'Equipartitions').rglob('*.lean'))]
modules = {'.'.join(f.relative_to(ROOT).with_suffix('').parts): f for f in files}
imports = {}
for mod, file in modules.items():
    code = code_only(file.read_text())
    forbidden = re.search(r"(?<![\w'])(sorryAx|sorry|admit|axiom|constant|unsafe|opaque|native_decide|ofReduceBool|ofReduceNat|implemented_by|extern|trustCompiler|skipKernelTC|elab|macro|syntax)(?![\w'])|#exit\b|\bpartial\s+def\b", code)
    if forbidden:
        raise SystemExit(f'Forbidden proof source token in {file}: {forbidden.group()}')
    imports[mod] = set(re.findall(r'(?m)^(?:public )?import (Equipartitions(?:\.\w+)*)\s*$', code))
def closure(module):
    seen = set()
    stack = [module]
    while stack:
        mod = stack.pop()
        if mod not in seen:
            seen.add(mod)
            stack.extend(imports[mod] - seen)
    return seen

seen = closure('Equipartitions')
if seen != set(modules):
    raise SystemExit(f'Unimported proof modules: {set(modules)-seen}')
for module in ['Equipartitions.Dual', 'Equipartitions.Partitions.Rigid',
               'Equipartitions.Partitions.Uniform', 'Equipartitions.Partitions.Mathlib']:
    forbidden = {m for m in closure(module) if m.startswith('Equipartitions.HalesJewett')
                 or m in {'Equipartitions.Partite', 'Equipartitions.Homogeneous',
                          'Equipartitions.Obstruction'}}
    if forbidden:
        raise SystemExit(f'Unnecessary Ramsey dependencies of {module}: {forbidden}')
print(f'SOURCE PASS: {len(files)} production files, all reachable, no forbidden proof tokens')
print('LAYER PASS: rigid surjections, uniform maps, mathlib partitions and ordinary dual Ramsey are independent of prescribed-density Hales-Jewett')
if '--source-only' in sys.argv:
    raise SystemExit(0)
manifest = json.loads((ROOT/'lake-manifest.json').read_text())
for dep in manifest['packages']:
    if dep['type'] != 'git':
        raise SystemExit(f'Non-Git dependency {dep["name"]}')
    directory = ROOT/manifest['packagesDir']/dep['name']
    head = git(directory, 'rev-parse', 'HEAD')
    if head != dep['rev'] or git(directory, 'status', '--porcelain', '--untracked-files=no'):
        raise SystemExit(f'Dependency source does not match locked revision: {dep["name"]}')
    if any(p.endswith('.lean') for p in git(directory, 'ls-files', '--others', '--exclude-standard').splitlines()):
        raise SystemExit(f'Untracked Lean source in dependency {dep["name"]}')
    print(f'PIN {dep["name"]} {head}')
