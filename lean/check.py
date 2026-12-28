"""Read the complete output of replay.sh from a file."""
from pathlib import Path
import re,sys
root=Path(__file__).parent
log=Path(sys.argv[1]).read_text()
mods=(root/'modules').read_text().split()
assert sorted(mods)==sorted(p.stem for p in root.glob('*.lean'))
for prefix in ('built ', 'replaying ', 'kernel OK '):
 assert re.findall('^'+prefix+r'(\w+)$',log,re.M)==mods
names=re.findall(r'^#print axioms (\S+)',(root/'Audit95.lean').read_text(),re.M)
records=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$",log,re.M)
assert [d for d,a in records]==names and len(set(names))==len(names)==186
assert 'RankThree95.exact95' in names
for name,ax in records:assert {x.strip() for x in ax.split(',') if x.strip()} <= {'propext','Quot.sound','Classical.choice'},name
assert 'sorryAx' not in log and 'error:' not in log
print(len(names),'declarations,',len(mods),'module replays, standard axioms only')
