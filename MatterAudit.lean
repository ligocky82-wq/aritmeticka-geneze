import MatterM06
import Lean.Util.CollectAxioms

open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 10000

-- Same edge types as the pinned original Audit.lean/CollectAxioms.
def matterAuditEdges (env : Environment) (c : Name) : Array Name :=
  match env.checked.get.find? c with
  | some (ConstantInfo.defnInfo v) =>
      v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (ConstantInfo.thmInfo v) =>
      v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (ConstantInfo.opaqueInfo v) =>
      v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (ConstantInfo.ctorInfo v) => v.type.getUsedConstants
  | some (ConstantInfo.recInfo v) => v.type.getUsedConstants
  | some (ConstantInfo.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
  | _ => #[]

-- Audit every safe definition/theorem in Matter (not a selected sample).
run_cmd do
  let env ← getEnv
  let modules := #[`Matter, `MatterM03, `MatterM05, `MatterM06]
  let indices := modules.filterMap (fun m => env.getModuleIdx? m)
  unless indices.size == modules.size do throwError "Matter module missing"
  let mut roots : Array Name := #[]
  for (n, info) in env.constants do
    if (env.getModuleIdxFor? n).any (fun i => indices.contains i) then
      match info with
      | .thmInfo _ => roots := roots.push n
      | .defnInfo _ | .opaqueInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ =>
        unless info.isUnsafe do
          roots := roots.push n
      | _ => pure ()
  if roots.isEmpty then throwError "No Matter audit roots"
  let (_, st) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  let blocked : List Name :=
    [`Real, `Complex, `NNReal, `ENNReal, `EReal, `riemannZeta, `LSeries,
     `Nat.totient, `TASA.AppendixY.Spectrum, `UDG.Validation,
     `UDG.MassRatio.obsN, `UDG.MassRatio.obsD, `UDG.Chapter15.empiricalBlocks,
     `UDG.Chapter15.empiricalBlockCapacities]
  let mut violations : Array Name := #[]
  for n in st.visited do
    if blocked.any (fun p => p.isPrefixOf n) then
      violations := violations.push n
  -- Reverse dependency graph: for every affected root report a shortest
  -- path to a blocked declaration. The ban is unchanged; paths diagnose it.
  unless violations.isEmpty do
    let mut parents : Std.HashMap Name (Array Name) := {}
    for n in st.visited do
      for dep in matterAuditEdges env n do
        if st.visited.contains dep then
          let prev := parents.getD dep #[]
          parents := parents.insert dep (prev.push n)
    let mut reached : Std.HashSet Name := {}
    let mut nextHop : Std.HashMap Name Name := {}
    let mut queue := violations
    for n in violations do
      reached := reached.insert n
    let mut i := 0
    while i < queue.size do
      let child := queue[i]!
      i := i+1
      for parent in parents.getD child #[] do
        unless reached.contains parent do
          reached := reached.insert parent
          nextHop := nextHop.insert parent child
          queue := queue.push parent
    let mut affected := 0
    for root in roots do
      if reached.contains root then
        affected := affected+1
        let mut path := #[root]
        let mut cur := root
        for _ in [:queue.size] do
          match nextHop.get? cur with
          | none => break
          | some n =>
            path := path.push n
            cur := n
        logInfo m!"Blocked path: {String.intercalate " -> " (path.toList.map Name.toString)}"
    throwError m!"Forbidden dependency: {violations.size} declarations; {affected} affected roots"
  for n in st.axioms do
    unless [`propext, `Quot.sound, `Classical.choice].contains n do
      throwError m!"Unexpected axiom: {n}"
  let required : List Name :=
    [`TASA.GenesisRoot.step, `TASA.GenezeII.Phase.p, `TASA.GenezeII.Phase.q,
     `TASA.GenezeII.Phase.readFour, `TASA.GenezeII.Spectrum.fresh_iff_coprime,
     `TASA.GenezeII.Unified.native_address_birth, `TASA.GenezeII.Unified.natural_crt60,
     `TASA.gram6, `UDG.Chapter06.Dphase, `UDG.Chapter06.F]
  for n in required do
    unless st.visited.contains n do
      throwError m!"Missing direct Geneze II bridge in audited closure: {n}"
  logInfo m!"Matter roots {roots.size}; axioms {st.axioms}; no blocked dependencies"
