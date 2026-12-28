import Melting
import Lean

/-! Check the transitive axioms of every declaration in the two local
libraries, including private declarations and generated lemmas. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  let mut used := NameSet.empty
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless [`Melting, `Orientation].contains mod.getRoot do continue
    modules := modules + 1
    IO.println s!"MODULE {mod}"
    for ci in data.constants do
      declarations := declarations + 1
      if ci.isTheorem then theorems := theorems + 1
      if let .axiomInfo _ := ci then throwError "Axiom {ci.name} declared by {mod}"
      let deps ← collectAxioms ci.name
      for ax in deps do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {mod}: {ci.name}"
        used := used.insert ax
      IO.println s!"  {ci.name} {deps.toList}"
  unless theorems > 0 ∧ allowed.all used.contains do
    throwError "Incomplete audit: {theorems} theorems, axioms {used.toList}"
  IO.println s!"Audited {declarations} declarations ({theorems} theorems) in {modules} modules."
  IO.println s!"Transitive axioms: {allowed}"

#check (Melting.two_step_melting : Melting.Theorem1)
#check (Melting.fine : Melting.Theorem2)
#check (Melting.fine_formula : Melting.Fine.ExplicitSpectrum)
#print axioms Melting.two_step_melting
#print axioms Melting.fine
#print axioms Melting.fine_formula
#print axioms Melting.comparisons
#print axioms Melting.u
#print axioms Melting.l
#print axioms Melting.Hot.liquid
#print axioms Melting.volume
#print axioms Melting.Fine.position
#print axioms Melting.Fine.six_lower
#print axioms Melting.Fine.six_upper
#print axioms Melting.Fine.elastic
#print axioms Melting.Fine.spectrum_limit
#print axioms Melting.Fine.transverse
#print axioms Melting.Fine.chi_bounds
#print axioms Melting.Fine.oscillation
#print axioms Melting.Fine.box_formula
#print axioms Melting.Fine.Formula.unique
#print axioms Melting.Fine.Formula.along
