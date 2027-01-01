import MatterM05
import Lean.Util.CollectAxioms

open Lean
set_option maxHeartbeats 0

-- Audit every safe definition/theorem in Matter (not a selected sample).
run_cmd do
  let env ← getEnv
  let modules := #[`Matter, `MatterM03, `MatterM05]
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
  for n in st.visited do
    if blocked.any (fun p => p.isPrefixOf n) then
      throwError m!"Forbidden dependency: {n}"
  for n in st.axioms do
    unless [`propext, `Quot.sound, `Classical.choice].contains n do
      throwError m!"Unexpected axiom: {n}"
  let required : List Name :=
    [`TASA.GenesisRoot.step, `TASA.GenezeII.Phase.p, `TASA.GenezeII.Phase.q,
     `TASA.GenezeII.Phase.readFour, `TASA.GenezeII.Spectrum.fresh_iff_coprime,
     `TASA.GenezeII.Unified.native_address_birth, `TASA.GenezeII.Unified.natural_crt60,
     `TASA.gram6, `UDG.Chapter06.Dphase_action]
  for n in required do
    unless st.visited.contains n do
      throwError m!"Missing direct Geneze II bridge in audited closure: {n}"
  logInfo m!"Matter roots {roots.size}; axioms {st.axioms}; no blocked dependencies"
