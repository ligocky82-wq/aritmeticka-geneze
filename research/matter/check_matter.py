"""Source-level guard; transitive kernel audit is MatterAudit.lean."""
from pathlib import Path
import re
root = Path(__file__).resolve().parents[2]
src = (root / "Matter.lean").read_text()
code = re.sub(r"/-.*?-/|--[^\n]*", "", src, flags=re.S)
assert code.strip().startswith("import AritmetickaGeneze.GenesisII")
assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|obsN|obsD|alphaRefN|alphaRefD|empiricalBlocks|empiricalBlockCapacities)\b", code)
assert not re.search(r"^import .*Validation", code, flags=re.M)
print("PASS: Matter source guard")
