"""Source-level guard; transitive kernel audit is MatterAudit.lean."""
from pathlib import Path
import re
root = Path(__file__).resolve().parents[2]
for module, expected in (("Matter.lean", "import AritmetickaGeneze.GenesisII"),
                         ("MatterM03.lean", "import Matter"),
                         ("MatterM05.lean", "import MatterM03"),
                         ("MatterM06.lean", "import MatterM05")):
    src = (root / module).read_text()
    code = re.sub(r"/-.*?-/|--[^\n]*", "", src, flags=re.S)
    assert code.strip().startswith(expected), module
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|obsN|obsD|alphaRefN|alphaRefD|empiricalBlocks|empiricalBlockCapacities)\b", code), module
    assert not re.search(r"^import .*Validation", code, flags=re.M), module
print("PASS: Matter/M03/M05/M06 source guard")
