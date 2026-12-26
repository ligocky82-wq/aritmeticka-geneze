import AritmetickaGeneze
import Lean.Util.CollectAxioms

open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 10000

-- The edge kinds mirror CollectAxioms.collect in the pinned Lean release.
def auditEdges (env : Environment) (c : Name) : Array (String × Array Name) :=
  match env.checked.get.find? c with
  | some (ConstantInfo.defnInfo v) =>
      #[("type", v.type.getUsedConstants), ("value", v.value.getUsedConstants)]
  | some (ConstantInfo.thmInfo v) =>
      #[("type", v.type.getUsedConstants), ("proof", v.value.getUsedConstants)]
  | some (ConstantInfo.opaqueInfo v) =>
      #[("type", v.type.getUsedConstants), ("value", v.value.getUsedConstants)]
  | some (ConstantInfo.ctorInfo v) => #[("type", v.type.getUsedConstants)]
  | some (ConstantInfo.recInfo v) => #[("type", v.type.getUsedConstants)]
  | some (ConstantInfo.inductInfo v) =>
      #[("type", v.type.getUsedConstants), ("constructors", v.ctors.toArray)]
  | _ => #[]

run_cmd do
  let env ← getEnv
  let roots : List Name := [
    `TASA.GenezeII.B,
    `TASA.GenezeII.Binv,
    `TASA.GenezeII.H,
    `TASA.GenezeII.H_image_parity,
    `TASA.GenezeII.H_square,
    `TASA.GenezeII.Inheritance.A0_absorbs,
    `TASA.GenezeII.Inheritance.A_absorbs,
    `TASA.GenezeII.Inheritance.B_stays_B_odd,
    `TASA.GenezeII.Inheritance.B_to_A_even,
    `TASA.GenezeII.Inheritance.address_count,
    `TASA.GenezeII.Inheritance.address_norm,
    `TASA.GenezeII.Inheritance.address_transport,
    `TASA.GenezeII.Inheritance.phaseIndex,
    `TASA.GenezeII.Inheritance.phase_table,
    `TASA.GenezeII.Inheritance.phase_transport,
    `TASA.GenezeII.Inheritance.polarity_transport,
    `TASA.GenezeII.Limits.discrete_precision,
    `TASA.GenezeII.Limits.gap_arbitrary_precision,
    `TASA.GenezeII.Limits.gap_le_reciprocal,
    `TASA.GenezeII.Limits.integer_gap_precision,
    `TASA.GenezeII.Limits.integer_squared_precision,
    `TASA.GenezeII.Limits.norm_separation_persists,
    `TASA.GenezeII.Limits.squared_error_exact,
    `TASA.GenezeII.Limits.squared_error_precision,
    `TASA.GenezeII.NativeResidual.native_capacity_repeat,
    `TASA.GenezeII.NativeResidual.native_capacity_zoom,
    `TASA.GenezeII.NativeResidual.residue_bound_exact,
    `TASA.GenezeII.NativeResidual.residue_determines_birth,
    `TASA.GenezeII.NativeResidual.residue_generation,
    `TASA.GenezeII.NativeResidual.residue_native_read,
    `TASA.GenezeII.Pair,
    `TASA.GenezeII.Phase.G,
    `TASA.GenezeII.Phase.G_energy,
    `TASA.GenezeII.Phase.G_fourth,
    `TASA.GenezeII.Phase.G_square,
    `TASA.GenezeII.Phase.Quad,
    `TASA.GenezeII.Phase.decodeFour,
    `TASA.GenezeII.Phase.determinant_adjacent,
    `TASA.GenezeII.Phase.dyadic_coeff,
    `TASA.GenezeII.Phase.dyadic_coeff_succ,
    `TASA.GenezeII.Phase.dyadic_exact_order,
    `TASA.GenezeII.Phase.dyadic_q_not_next,
    `TASA.GenezeII.Phase.dyadic_tick_half,
    `TASA.GenezeII.Phase.dyadic_tick_return,
    `TASA.GenezeII.Phase.energy,
    `TASA.GenezeII.Phase.four_scalar_ladders,
    `TASA.GenezeII.Phase.frozen_ladder,
    `TASA.GenezeII.Phase.iterG,
    `TASA.GenezeII.Phase.iter_energy,
    `TASA.GenezeII.Phase.mix,
    `TASA.GenezeII.Phase.mix_commutes_rightJ,
    `TASA.GenezeII.Phase.mix_energy,
    `TASA.GenezeII.Phase.mix_square,
    `TASA.GenezeII.Phase.norm_coordinates,
    `TASA.GenezeII.Phase.norm_tick,
    `TASA.GenezeII.Phase.p,
    `TASA.GenezeII.Phase.p_ladder,
    `TASA.GenezeII.Phase.p_odd,
    `TASA.GenezeII.Phase.p_step,
    `TASA.GenezeII.Phase.p_two,
    `TASA.GenezeII.Phase.pair_add,
    `TASA.GenezeII.Phase.phaseShift,
    `TASA.GenezeII.Phase.phase_four_blocks,
    `TASA.GenezeII.Phase.phase_four_table,
    `TASA.GenezeII.Phase.phase_period_four,
    `TASA.GenezeII.Phase.phase_shift_fourth,
    `TASA.GenezeII.Phase.phase_shift_square,
    `TASA.GenezeII.Phase.q,
    `TASA.GenezeII.Phase.q_ladder,
    `TASA.GenezeII.Phase.q_step,
    `TASA.GenezeII.Phase.q_two,
    `TASA.GenezeII.Phase.readFour,
    `TASA.GenezeII.Phase.read_inverse_four,
    `TASA.GenezeII.Phase.read_shift,
    `TASA.GenezeII.Phase.rightJ,
    `TASA.GenezeII.Phase.rightJ_energy,
    `TASA.GenezeII.Phase.rightJ_square,
    `TASA.GenezeII.Phase.rightPhase,
    `TASA.GenezeII.Phase.scale,
    `TASA.GenezeII.Phase.shift,
    `TASA.GenezeII.Phase.state,
    `TASA.GenezeII.Phase.tickMat,
    `TASA.GenezeII.Phase.tick_power,
    `TASA.GenezeII.Polarization.absolute_adjacent_gap,
    `TASA.GenezeII.Polarization.denominator_bound,
    `TASA.GenezeII.Polarization.denominator_growth,
    `TASA.GenezeII.Polarization.denominator_parity,
    `TASA.GenezeII.Polarization.denominator_positive,
    `TASA.GenezeII.Polarization.even_ratio_above_squared,
    `TASA.GenezeII.Polarization.four_state_ladder,
    `TASA.GenezeII.Polarization.gap,
    `TASA.GenezeII.Polarization.gap_decreases,
    `TASA.GenezeII.Polarization.gap_positive,
    `TASA.GenezeII.Polarization.gap_upper_bound,
    `TASA.GenezeII.Polarization.norm,
    `TASA.GenezeII.Polarization.norm_classes,
    `TASA.GenezeII.Polarization.norm_even,
    `TASA.GenezeII.Polarization.norm_flip,
    `TASA.GenezeII.Polarization.norm_nonzero,
    `TASA.GenezeII.Polarization.norm_odd,
    `TASA.GenezeII.Polarization.norm_separation,
    `TASA.GenezeII.Polarization.odd_ratio_below_squared,
    `TASA.GenezeII.Polarization.p_four_tick_ladder,
    `TASA.GenezeII.Polarization.phase_polarity_table,
    `TASA.GenezeII.Polarization.positive_state,
    `TASA.GenezeII.Polarization.q_four_tick_ladder,
    `TASA.GenezeII.Polarization.ratio,
    `TASA.GenezeII.Polarization.ratio_squared_defect,
    `TASA.GenezeII.Polarization.separator_only_origin,
    `TASA.GenezeII.Polarization.signed_adjacent_gap,
    `TASA.GenezeII.PrimePattern.birth_capacity_bound,
    `TASA.GenezeII.PrimePattern.birth_card,
    `TASA.GenezeII.PrimePattern.birth_is_first_address,
    `TASA.GenezeII.PrimePattern.births,
    `TASA.GenezeII.PrimePattern.evenMass,
    `TASA.GenezeII.PrimePattern.even_birth_is_odd,
    `TASA.GenezeII.PrimePattern.even_phase_card,
    `TASA.GenezeII.PrimePattern.even_phase_partition,
    `TASA.GenezeII.PrimePattern.even_phase_zero,
    `TASA.GenezeII.PrimePattern.finite_asymmetry,
    `TASA.GenezeII.PrimePattern.mem_births,
    `TASA.GenezeII.PrimePattern.mem_phaseBirths,
    `TASA.GenezeII.PrimePattern.oddMass,
    `TASA.GenezeII.PrimePattern.odd_phase_card,
    `TASA.GenezeII.PrimePattern.odd_prime_phase_card,
    `TASA.GenezeII.PrimePattern.odd_sector_unique,
    `TASA.GenezeII.PrimePattern.phaseBirths,
    `TASA.GenezeII.PrimePattern.phaseMass,
    `TASA.GenezeII.PrimePattern.phase_1_3_disjoint,
    `TASA.GenezeII.PrimePattern.phase_mass_A,
    `TASA.GenezeII.PrimePattern.phase_mass_B,
    `TASA.GenezeII.PrimePattern.prime_maximum,
    `TASA.GenezeII.PrimePattern.reflected_phase_card,
    `TASA.GenezeII.PrimePattern.reflection_coprime,
    `TASA.GenezeII.QH,
    `TASA.GenezeII.Spectrum.A_inherited,
    `TASA.GenezeII.Spectrum.B_inherited_even,
    `TASA.GenezeII.Spectrum.B_inherited_odd,
    `TASA.GenezeII.Spectrum.address_scale_in_range,
    `TASA.GenezeII.Spectrum.classA,
    `TASA.GenezeII.Spectrum.classA_form,
    `TASA.GenezeII.Spectrum.classA_zero,
    `TASA.GenezeII.Spectrum.classB,
    `TASA.GenezeII.Spectrum.classB_form,
    `TASA.GenezeII.Spectrum.classB_zero,
    `TASA.GenezeII.Spectrum.class_product,
    `TASA.GenezeII.Spectrum.class_sum,
    `TASA.GenezeII.Spectrum.common_divisor_earlier,
    `TASA.GenezeII.Spectrum.common_power_constraint,
    `TASA.GenezeII.Spectrum.coprime_fresh,
    `TASA.GenezeII.Spectrum.coprime_minimum_depth,
    `TASA.GenezeII.Spectrum.descendant_power,
    `TASA.GenezeII.Spectrum.even_tick_order,
    `TASA.GenezeII.Spectrum.fresh,
    `TASA.GenezeII.Spectrum.freshSectors,
    `TASA.GenezeII.Spectrum.fresh_iff_coprime,
    `TASA.GenezeII.Spectrum.fresh_sectors_card,
    `TASA.GenezeII.Spectrum.full_tick_order,
    `TASA.GenezeII.Spectrum.full_tick_return,
    `TASA.GenezeII.Spectrum.modulus_coordinates,
    `TASA.GenezeII.Spectrum.modulus_divisibility,
    `TASA.GenezeII.Spectrum.nativeCapacity,
    `TASA.GenezeII.Spectrum.native_bit_iff,
    `TASA.GenezeII.Spectrum.native_capacity_bound,
    `TASA.GenezeII.Spectrum.native_capacity_count,
    `TASA.GenezeII.Spectrum.native_capacity_prime,
    `TASA.GenezeII.Spectrum.native_capacity_read,
    `TASA.GenezeII.Spectrum.orbitModulus,
    `TASA.GenezeII.Spectrum.prime_maximal_birth,
    `TASA.GenezeII.Spectrum.rational_rotation_unit,
    `TASA.GenezeII.Spectrum.rotate,
    `TASA.GenezeII.Spectrum.rotation_energy,
    `TASA.GenezeII.Spectrum.rotation_residual,
    `TASA.GenezeII.Spectrum.sameAddress,
    `TASA.GenezeII.Spectrum.sameAddress_scale,
    `TASA.GenezeII.Spectrum.sector_address_range,
    `TASA.GenezeII.Spectrum.sector_decomposition,
    `TASA.GenezeII.Spectrum.sector_fresh,
    `TASA.GenezeII.Spectrum.sector_unique,
    `TASA.GenezeII.Spectrum.spectrum_disjoint,
    `TASA.GenezeII.Spectrum.spectrum_union,
    `TASA.GenezeII.Spectrum.subQuad,
    `TASA.GenezeII.Spectrum.tick_square_bridge,
    `TASA.GenezeII.Spectrum.w,
    `TASA.GenezeII.Spectrum.w_power,
    `TASA.GenezeII.U,
    `TASA.GenezeII.U_from_sum_difference,
    `TASA.GenezeII.U_left_inverse,
    `TASA.GenezeII.U_right_inverse,
    `TASA.GenezeII.Uinv,
    `TASA.GenezeII.Unified.Reg,
    `TASA.GenezeII.Unified.integer_crt60,
    `TASA.GenezeII.Unified.native_address_birth,
    `TASA.GenezeII.Unified.native_birth_bit,
    `TASA.GenezeII.Unified.native_mod30_projection,
    `TASA.GenezeII.Unified.native_mod30_read,
    `TASA.GenezeII.Unified.native_new_address_not_inherited,
    `TASA.GenezeII.Unified.native_prime_capacity,
    `TASA.GenezeII.Unified.native_primitive_bit,
    `TASA.GenezeII.Unified.native_primitive_transport,
    `TASA.GenezeII.Unified.natural_crt60,
    `TASA.GenezeII.Unified.project,
    `TASA.GenezeII.Unified.register,
    `TASA.GenezeII.Unified.register_joint_exact,
    `TASA.GenezeII.Unified.register_phase_read,
    `TASA.GenezeII.Unified.register_project20,
    `TASA.GenezeII.Unified.register_project30,
    `TASA.GenezeII.Unified.register_project4,
    `TASA.GenezeII.Unified.register_transport_addresses,
    `TASA.GenezeII.Unified.unified_generation,
    `TASA.GenezeII.algebra_core,
    `TASA.GenezeII.basis_inverse,
    `TASA.GenezeII.basis_inverse_other,
    `TASA.GenezeII.capState,
    `TASA.GenezeII.capacity_pell_intersection,
    `TASA.GenezeII.chain,
    `TASA.GenezeII.chain_history,
    `TASA.GenezeII.chain_nested,
    `TASA.GenezeII.chain_zero,
    `TASA.GenezeII.complement_product,
    `TASA.GenezeII.complement_reconstruct,
    `TASA.GenezeII.complement_sum,
    `TASA.GenezeII.cut,
    `TASA.GenezeII.det,
    `TASA.GenezeII.determinant_form,
    `TASA.GenezeII.finite_inverse,
    `TASA.GenezeII.full_return,
    `TASA.GenezeII.genealogy_defect,
    `TASA.GenezeII.inversePartial,
    `TASA.GenezeII.kept,
    `TASA.GenezeII.layer,
    `TASA.GenezeII.liftWord,
    `TASA.GenezeII.lift_prefix,
    `TASA.GenezeII.native_binary,
    `TASA.GenezeII.native_removed_lift,
    `TASA.GenezeII.native_signed_lift,
    `TASA.GenezeII.native_signed_prefix,
    `TASA.GenezeII.native_signed_square,
    `TASA.GenezeII.norm_intertwining,
    `TASA.GenezeII.orientation_flip,
    `TASA.GenezeII.pell_intertwining,
    `TASA.GenezeII.signed,
    `TASA.GenezeII.signedLift,
    `TASA.GenezeII.signedLift_injective,
    `TASA.GenezeII.signedPrefix,
    `TASA.GenezeII.signedResidue,
    `TASA.GenezeII.signed_capacity,
    `TASA.GenezeII.signed_capacity_dyadic,
    `TASA.GenezeII.signed_capacity_zero_iff,
    `TASA.GenezeII.signed_difference,
    `TASA.GenezeII.signed_layer_step,
    `TASA.GenezeII.signed_prefix_exact,
    `TASA.GenezeII.signed_residue_transport,
    `TASA.GenezeII.signed_square,
    `TASA.GenezeII.sum_difference_det,
    `TASA.GenezeII.unimodular_classification,
    `TASA.GenezeII.unique_nonnegative_step,
    `TASA.GenezeII.unitWord,
    `TASA.GenezeII.zoom_is_not_iteration
  ]
  for name in roots do
    unless (env.find? name).isSome do
      throwError m!"Missing native audit root: {name}"
  let (_, state) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  let forbidden : List Name :=
    [`Real, `Complex, `NNReal, `ENNReal, `EReal, `riemannZeta, `LSeries,
     `TASA.AppendixY.Spectrum, `Nat.totient]
  let mut blocked : Array Name := #[]
  let mut count : Nat := 0
  for name in state.visited do
    count := count + 1
    if forbidden.any (fun ns => ns.isPrefixOf name) then
      blocked := blocked.push name
  -- Export the exact checked-environment graph, including edge provenance.
  let mut graph : Array String := #["source\tentry\tdestination"]
  for name in roots do
    graph := graph.push s!"{name}\troot\t"
  for name in state.visited do
    graph := graph.push s!"{name}\tnode\t"
    for (kind, deps) in auditEdges env name do
      for dep in deps do
        graph := graph.push s!"{name}\t{kind}\t{dep}"
  for name in blocked do
    graph := graph.push s!"{name}\tblocked\t"
  IO.FS.writeFile "GenesisII.tsv" (String.intercalate "\n" graph.toList)
  logInfo m!"Native dependency roots: {roots.length}; visited declarations: {count}"
  logInfo m!"Forbidden declarations: {blocked.size}; full graph exported"
  unless blocked.isEmpty do
    throwError m!"Analytic dependencies found in native closure: {blocked}"
  logInfo "PASS: native declaration closure contains no forbidden analytic namespace"

run_cmd do
  let env ← getEnv
  let mods := #[`AritmetickaGeneze, `AritmetickaGeneze.Root, `AritmetickaGeneze.History, `AritmetickaGeneze.Words, `AritmetickaGeneze.Filters, `AritmetickaGeneze.GenesisII, `AritmetickaGeneze.Book]
  let indices := mods.filterMap (fun m => env.getModuleIdx? m)
  unless indices.size == mods.size do throwError "Missing module"
  let mut roots : Array Name := #[]
  let mut thms : Nat := 0
  let mut graph : Array String := #["source\tentry\tdestination"]
  -- Imported compiler-only specializations are not proof roots. Never
  -- filter the transitive closure: any axiom used there must be allowed.
  let mut ignored := 0
  for (n, info) in env.constants do
    if (env.getModuleIdxFor? n).any (fun idx => indices.contains idx) then
      match info with
      | .thmInfo _ =>
        thms := thms + 1
        roots := roots.push n
      | .defnInfo _ | .opaqueInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ =>
        unless info.isUnsafe do
          roots := roots.push n
      | _ => ignored := ignored + 1
  logInfo m!"Non-definition/non-theorem entries outside root set: {ignored}"
  if thms < 1529 then throwError "Missing theorems"
  if roots.isEmpty then throwError "Empty entry"
  let (_, st) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  let mut total : Nat := 0
  let mut watched : Nat := 0
  let mut critical : Array Name := #[]
  for n in st.visited do
    total := total + 1
    if [`Real,`Complex,`NNReal,`ENNReal,`EReal,`Nat.totient].any (fun p => p.isPrefixOf n) then
      watched := watched + 1
    if [`riemannZeta,`LSeries,`UDG.Validation,`UDG.MassRatio.obsN,`UDG.MassRatio.obsD].any (fun p => p.isPrefixOf n) then
      critical := critical.push n
    for (kind, deps) in auditEdges env n do
      for dep in deps do
        graph := graph.push s!"{n}\t{kind}\t{dep}"
  IO.FS.writeFile "Dependencies.tsv" (String.intercalate "\n" graph.toList)
  logInfo m!"Entry declarations {roots.size}, kernel theorems {thms}, visited {total}, watched {watched}, critical {critical.size}, axioms {st.axioms}"
  unless critical.isEmpty do throwError m!"Disallowed paths {critical}"
  for n in st.axioms do
    unless [`propext, `Quot.sound, `Classical.choice].contains n do
      throwError m!"Unexpected axiom {n}"
  let models := [`UDG.GeometricClosure.joint_readout, `UDG.GeometricClosure.gram_all, `UDG.GeometricClosure.blocks_orbit, `UDG.ResidualTransfer.both_directions, `UDG.ResidualTransfer.transfer_unique]
  let (_, ms) := ((models.forM Lean.CollectAxioms.collect).run env).run {}
  for n in ms.visited do
    if [`Real,`Complex,`NNReal,`ENNReal,`EReal,`Nat.totient].any (fun p => p.isPrefixOf n) then
      throwError m!"Review model dependency {n}"
  logInfo m!"Models passed. Axioms {ms.axioms}"
