import Marton

/-! Print and check the exact dependencies of the guarantees. Check the
entire imported project as well, including private certificate proofs.
Helpers may use fewer axioms, never additional ones. -/

open Lean Elab Command

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let results := #[
    ``Marton.two_receiver, ``Marton.weighted_pair, ``Marton.weighted,
    ``Marton.three_receiver, ``Marton.Cert.prices,
    ``Marton.Sig.cor_zero_iff, ``Marton.Cloud.entropy_formula,
    ``Marton.Seven.feasible_iff, ``Marton.Seven.sums_eq_entropy,
    ``Marton.DMBC.achieves_iff, ``Marton.DMBC.capacity_eq,
    ``Marton.DMBC.two_receiver, ``Marton.DMBC.two_witness,
    ``Marton.DMBC.weighted_pair, ``Marton.DMBC.weighted,
    ``Marton.DMBC.three_receiver, ``Marton.DMBC.seven_witness]
  for n in results do
    let id := mkIdent n
    elabCommand (← `(command| #print axioms $id:ident))
    let deps ← collectAxioms n
    unless deps == allowed do
      throwError "{n}: expected {allowed}, found {deps}"
  let h := (← getEnv).header
  let mut count : Nat := 0
  for mod in h.moduleNames, data in h.moduleData do
    if Name.isPrefixOf `Marton mod then
      for c in data.constants do
        if c.isAxiom then throwError "Unexpected axiom {c.name} in {mod}"
        let deps ← collectAxioms c.name
        if deps.any (fun a => !allowed.contains a) then
          throwError "Unexpected dependencies for {c.name}: {deps}"
        if c.isTheorem then count := count + 1
  logInfo m!"Checked all Marton declarations, including {count} theorem constants."
