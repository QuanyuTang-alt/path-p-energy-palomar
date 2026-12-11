#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

python3 - <<'PY'
import json
from pathlib import Path
import re

root = Path.cwd()
files = [*root.glob('*.lean'), *Path('PathEnergy').rglob('*.lean'),
         *Path('verification').rglob('*.lean')]
for path in files:
    text = path.read_text(encoding='utf-8')
    assert not path.is_symlink(), path
    assert len(text.splitlines()) <= 10000, path
    assert re.match(r'\s*module\b', text), path
    if path.name != 'Challenge.lean':
        assert not re.search(r'^\s*(?:public\s+|private\s+)?(?:axiom|sorry|admit)\b|\bnative_decide\b', text, re.M), path
        assert not re.search(r'^\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?Challenge\b', text, re.M), path
challenge = Path('Challenge.lean').read_text(encoding='utf-8')
solution = Path('Solution.lean').read_text(encoding='utf-8')
assert len(challenge.splitlines()) <= 300 and len(challenge.encode()) <= 32768
assert re.findall(r'^public import (\S+)', challenge, re.M)
assert all(m.startswith('Mathlib.') for m in re.findall(r'^(?:public )?import (\S+)', challenge, re.M))
assert re.findall(r'^\s+sorry\b', challenge, re.M) == ['  sorry']
def signature(s):
    return s[s.index('theorem theorem_1_3 '):].split(' :=', 1)[0]
assert signature(challenge) == signature(solution), 'Challenge and Solution signatures differ'
config = json.loads(Path('comparator.json').read_text())
assert config == dict(challenge_module='Challenge', solution_module='Solution',
    theorem_names=['PathEnergy.theorem_1_3'], definition_names=[],
    permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'])
print(f'Source layout and matching statements checked ({len(files)} Lean files).')
PY

report=$(lake env lean verification/MainTheoremAudit.lean)
printf '%s\n' "$report"
for theorem in PathEnergy.path_minimality PathEnergy.theorem_1_3; do
  printf '%s\n' "$report" | grep -Fx "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" >/dev/null
done
