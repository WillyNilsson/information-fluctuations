import Lean
import InformationUnification

/-! Audit compiled declarations of the independent research library. The
output records exact theorem types, rather than inferring proof status from
source text or a numerical diagnostic. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !(`InformationUnification).isPrefixOf mod then continue
    for name in data.constNames do
      let some info := env.find? name | throwError "Cannot inspect {name}"
      if let .axiomInfo _ := info then throwError "Local axiom {name}"
      let axs ← collectAxioms name
      for ax in axs do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Disallowed dependency {ax} in {name}"
      unless info.isTheorem do continue
      if env.isProjectionFn name || name.isInternal || isPrivateName name then continue
      if isReservedName env name then continue
      if let .str parent "congr_simp" := name then
        if env.contains parent then continue
      if let .str parent suffix := name then
        if suffix ∈ ["inj", "injEq", "sizeOf_spec"] then
          if let some (.ctorInfo _) := env.find? parent then continue
      let typ ← liftTermElabM do
        let fmt ← Meta.ppExpr info.type
        return fmt.pretty 100
      let row := Json.mkObj [
        ("module", toJson mod.toString),
        ("name", toJson name.toString),
        ("statement", toJson typ),
        ("axioms", toJson ((axs.map Name.toString).qsort (· < ·)))]
      IO.println ("AUDIT " ++ row.compress)
      count := count + 1
  if count == 0 then throwError "No public theorem found"
  IO.println s!"TOTAL {count}"
