#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
command -v bwrap >/dev/null || { printf 'Usable Linux bubblewrap is required.\n' >&2; exit 2; }
prefix=$(lean --print-prefix)
test -x "$prefix/bin/con-ron"
config=$(mktemp "${TMPDIR:-/tmp}/path-energy-comparator.XXXXXX")
trap 'rm -f "$config"' EXIT
python3 - comparator.json "$config" "$prefix" <<'PY'
import json
from pathlib import Path
import sys
source, target, prefix = sys.argv[1:]
config = json.loads(Path(source).read_text())
assert 'external_kernels' not in config
config.pop('enable_nanoda', None)
config['external_kernels'] = {'con-ron': [f'{prefix}/bin/con-ron', '--jobs=4']}
Path(target).write_text(json.dumps(config) + '\n')
PY
lake comparator --config "$config"
