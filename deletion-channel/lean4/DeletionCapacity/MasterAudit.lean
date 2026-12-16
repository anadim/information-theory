import Lean
import DeletionCapacity

/-! Run from the package root after building the umbrella. Check module ownership,
not declaration namespaces: private names and generated helpers count too. -/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let roots : Array (Name × System.FilePath) :=
    #[(`DeletionCapacity, "."), (`BDCFormal, "vendor/bdcformal"), (`BdcUpper, "vendor/bdcupper")]
  let mut modules := #[]
  for (root, src) in roots do
    let dir := src / root.toString
    if ← (dir.addExtension "lean").pathExists then
      modules := modules.push root
    if ← dir.isDir then
      for file in ← dir.walkDir do
        if file.extension == some "lean" then
          modules := modules.push (← moduleNameOfFileName file (some src))
  unless env.mainModule == `DeletionCapacity.MasterAudit && modules.contains env.mainModule do
    throwError "Run the audit from the package root"
  for mod in env.header.moduleNames do
    if roots.any (fun r => r.1 == mod.getRoot) && !modules.contains mod then
      throwError "Imported local module without source: {mod}"

  let headlines := #[
    ``DeletionCapacity.Structural.Information.stationary_attainment,
    ``DeletionCapacity.Structural.gapBill,
    ``DeletionCapacity.Structural.part1AnalyticInputs,
    ``DeletionCapacity.Structural.infinite_marker_rank,
    ``DeletionCapacity.Structural.marker_minors,
    ``DeletionCapacity.Structural.no_finite_predictive_rank,
    ``DeletionCapacity.Structural.no_finite_order_markov,
    ``DeletionCapacity.Structural.no_finite_hidden_state,
    ``DeletionCapacity.Structural.no_finite_run_length_markov,
    ``DeletionCapacity.Structural.part1_operational,
    ``DeletionCapacity.Structural.marker_gap,
    ``DeletionCapacity.Structural.run_gap,
    ``DeletionCapacity.Structural.WindowHierarchy.operational,
    ``DeletionCapacity.Structural.WindowHierarchy.theta_bounds,
    ``DeletionCapacity.Structural.WindowHierarchy.exponential_iff,
    ``DeletionCapacity.Structural.WindowHierarchy.adjacent_iff,
    ``DeletionCapacity.Structural.WindowHierarchy.Restart.restart,
    ``DeletionCapacity.Structural.WindowHierarchy.Restart.decomposition,
    ``DeletionCapacity.Structural.WindowHierarchy.fptas_bracket,
    ``DeletionCapacity.Structural.SplitObstruction.recover,
    ``DeletionCapacity.Structural.SplitObstruction.seam_identity,
    ``DeletionCapacity.Structural.SplitObstruction.obstruction,
    ``DeletionCapacity.Structural.CausalBellman.sandwich,
    ``DeletionCapacity.Structural.CausalBellman.shortage_diagonal,
    ``DeletionCapacity.Structural.CausalBellman.error_sharp,
    ``DeletionCapacity.Structural.CausalBellman.error_diagonal,
    ``DeletionCapacity.Structural.CausalBellman.exponential_iff,
    ``DeletionCapacity.Structural.CausalBellman.theta_iff,
    ``DeletionCapacity.Structural.CausalBellman.extend_edges,
    ``DeletionCapacity.Structural.CausalBellman.primal_eq,
    ``DeletionCapacity.Structural.CausalBellman.primal_sandwich,
    ``DeletionCapacity.Structural.CausalBellman.primal_exponential_iff,
    ``DeletionCapacity.Structural.RawMinorization.no_common,
    ``DeletionCapacity.Structural.RawMinorization.no_common_ae,
    ``DeletionCapacity.Structural.RawMinorization.Minorant.extinction,
    ``DeletionCapacity.Structural.RawMinorization.divergence,
    ``DeletionCapacity.Structural.RawMinorization.divergence_ae,
    ``DeletionCapacity.Structural.RawMinorization.oscillation_diverges,
    ``DeletionCapacity.Upper.SmallDSharp05.sharpened,
    ``DeletionCapacity.Upper.SmallDSharp10.sharpened,
    ``DeletionCapacity.Upper.Bounds.tenth_raw,
    ``DeletionCapacity.Upper.Bounds.survivor_antitone,
    ``DeletionCapacity.Upper.Bounds.survivor_limit,
    ``DeletionCapacity.Upper.Bounds.survivor_floor,
    ``DeletionCapacity.Upper.Bounds.all_d_bracket,
    ``DeletionCapacity.Upper.IntermediatePricing.Invoice.certified,
    ``DeletionCapacity.Upper.BelowFifth.sharpened,
    ``DeletionCapacity.Upper.BelowFifth.limsup_lt,
    ``DeletionCapacity.Upper.ThreeQuarters.sharpened,
    ``DeletionCapacity.Upper.Bounds.all_d]
  for decl in headlines do
    let .thmInfo _ ← getConstInfo decl | throwError "Not a theorem: {decl}"
    let deps ← Lean.collectAxioms decl
    unless deps.size == allowed.size && allowed.all deps.contains do
      throwError "{decl}: unexpected dependencies {deps}"
    logInfo m!"MasterAudit theorem {decl}: {deps}"

  let mut total := 0
  for mod in modules.qsort Name.lt do
    let decls ← if mod == env.mainModule then
      pure (env.constants.foldStage2 (fun names name _ => names.push name) #[])
    else
      let some idx := env.getModuleIdx? mod | throwError "Missing umbrella import: {mod}"
      pure env.header.moduleData[idx.toNat]!.constNames
    for decl in decls do
      if let .axiomInfo _ := ← getConstInfo decl then
        throwError "{mod}: axiom declaration {decl}"
      for ax in ← Lean.collectAxioms decl do
        unless allowed.contains ax do
          throwError "{mod}: {decl} depends on forbidden axiom {ax}"
    total := total + decls.size
    logInfo m!"MasterAudit module {mod}: {decls.size}"
  logInfo m!"MasterAudit checked {total} declarations across {modules.size} modules; allowed: {allowed}"
