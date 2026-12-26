"""Check the output of Lean's #print axioms for all theorems in this file."""
from pathlib import Path
import re
import sys

source = Path('BoundedRuns.lean').read_text()
log = Path(sys.argv[1]).read_text()
if any(x in log for x in ('sorryAx', 'warning:', 'error:', 'failed')):
    raise SystemExit("Compiler diagnostic or unsupported dependency")
if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|partial)\b',source):
    raise SystemExit("Unexpected source construct")
names = re.findall(r"^(?:private )?theorem ([\w.']+)", source, re.M)
expected = ['RunShift.' + name for name in names]
inspections = re.findall(r'^#print axioms (\S+)', source, re.M)
if inspections != expected or not names or len(set(names)) != len(names):
    raise SystemExit("Incomplete or duplicate inspections")
reports = re.findall(
    r"^'(?:_private\.BoundedRuns\.\d+\.)?(RunShift\.[^']+)' "
    r"(?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",log,re.M)
if sorted(n for n,_ in reports) != sorted(expected):
    raise SystemExit("Axiom reports do not match the source")
for name, deps in reports:
    if deps and not set(deps.split(', ')) <= {'propext','Quot.sound','Classical.choice'}:
        raise SystemExit(f"Unexpected axioms for {name}: {deps}")
print(f"Verified all {len(reports)} axiom reports.")

