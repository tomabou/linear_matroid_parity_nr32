import UMP
import Lean

/-! Inspect all constants, including generated and private declarations. -/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let trust : List Name := [`propext, `Classical.choice, `Quot.sound]
  for (m, md) in env.header.moduleNames.zip env.header.moduleData do
    if (`UMP).isPrefixOf m || (`OAI).isPrefixOf m then
      let mut count := 0
      for ci in md.constants do
        if let .axiomInfo _ := ci then throwError "unexpected axiom {ci.name} in {m}"
        for ax in ← collectAxioms ci.name do
          unless trust.contains ax do throwError "{m} uses {ax} through {ci.name}"
        if let .thmInfo _ := ci then count := count + 1
      IO.println s!"checked {m} {md.constants.size} {count}"

#print axioms UMP.Rect.Scalar.uniform
#print axioms UMP.Rect.Scalar.Tile.uniform
#print axioms UMP.HI.Face.Stair.Layout.bandComparisons_spec
#print axioms UMP.HI.Carry.tiledDrive_spec
#print axioms UMP.HI.Face.Stair.Logged.Compact.online_uniform
#print axioms UMP.UnitCost.Probe.test_spec
#print axioms UMP.UnitCost.rect_uniform
#print axioms UMP.UnitCost.Probe.solves_one
#print axioms UMP.UnitCost.target_iff
#print axioms UMP.UnitCost.writeSelection_spec
#print axioms UMP.Rect.Scalar.Queue.uniform
#print axioms UMP.HI.Reverse.Heads.Cells.recorded_spec
#print axioms UMP.HI.Face.Stair.Layout.cursor_readCharge
#print axioms UMP.HI.Carry.decode_le
#print axioms UMP.Stored.packedExchange_tight
#print axioms UMP.Observed.uniform
#print axioms UMP.HI.Carry.opening_le

-- Unit-cost call audit
/- Only follow definitions. Old specifications may occur in theorem
types. The test below rejects direct references to the earlier dense
solver from definitions reachable from the new run. It is a regression
check, and does not replace a proof of the execution cost. -/
private def auditCalls (env : Environment) (start : Name) (blocked : List Name) :
    IO (Array (Name × List Name)) := do
  let mut seen : NameSet := {}
  let mut queue := [(start,[start])]
  let mut hits := #[]
  while !queue.isEmpty do
    let (n,path) :: rest := queue | break
    queue := rest
    if seen.contains n then continue
    seen := seen.insert n
    if blocked.contains n then
      hits := hits.push (n,path.reverse)
    if let some (.defnInfo di) := env.find? n then
      for dep in di.value.getUsedConstants do
        unless seen.contains dep do queue := (dep,dep::path) :: queue
  return hits

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let reference := [`UMP.Dictionary.Three.Batch.Dense.get,`UMP.Dictionary.Three.Batch.Dense.pass,
    `UMP.Dictionary.Three.Batch.Dense.finish,`UMP.UnitBatch.Dense.finish,`UMP.UnitPhase.first,
    `UMP.UnitPhase.canAdd,`UMP.UnitPhase.sweep,`UMP.Reference.decideIndependent]
  let slow := [`List.lookup,`List.idxOf,`Finset.sort,`List.mergeSort,`Finset.powerset]
  for (start,blocked) in [(`UMP.UnitCost.Code.run,reference ++ slow),
      (`UMP.UnitCost.Handoff.run,reference),
      (`UMP.UnitCost.Complete.core,reference ++ [`UMP.UnitCost.Split.wrap,`UMP.UnitCost.Split.directory]),
      (`UMP.UnitCost.Complete.program,reference)] do
    unless (env.find? start).isSome do throwError "unknown entry point {start}"
    for (n,chain) in ← auditCalls env start blocked do
      throwError "unexpected dependency {n} via {chain}"

#print axioms UMP.UnitCost.Positions.compact_spec
#print axioms UMP.UnitOne.uniform
#print axioms UMP.UnitCost.Front.greedy
#print axioms UMP.UnitSecond.run_spec
#print axioms UMP.UnitCost.Prefix.uniform
#print axioms UMP.UnitCost.Prefix.solve_two
#print axioms UMP.UnitCost.Prefix.target_iff
#print axioms UMP.UnitCost.HIFork.schedule_eq
#print axioms UMP.UnitCost.HIFork.recorded_eq
#print axioms UMP.HI.Face.Stair.Logged.Compact.scalarRun_spec
#print axioms UMP.UnitCost.Handoff.uniform
#print axioms UMP.UnitCost.Boundary.rounds_spec
#print axioms UMP.UnitCost.Wall.at_hit


#print axioms UMP.UnitBatch.Greedy.prefix
#print axioms UMP.UnitSearch.fits_widthIndex
#print axioms UMP.UnitSearch.widthIndex_factor
#print axioms UMP.UnitLater.width_bound
#print axioms UMP.UnitCost.Complete.core_uniform
#print axioms UMP.UnitCost.Complete.core_certified
#print axioms UMP.any_field_core
#print axioms UMP.real_core
#print axioms UMP.UnitCost.Complete.certified
#print axioms UMP.deterministic_unit_cost
