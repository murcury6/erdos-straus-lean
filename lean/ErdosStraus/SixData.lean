import ErdosStraus.Certificate
import Lean

namespace ErdosStraus.Certificate.Six

open Lean Elab Term Meta

/-- Decode the witness data during elaboration, so that the kernel receives
ordinary natural numbers and lists. Only `Row.check` and its soundness
theorem establish validity, independently of how a table was produced. -/
elab "sixChunk% " base:num count:num packed:num : term => do
  let base := base.getNat
  let mut word := packed.getNat
  let mut rows := #[]
  for _ in [:count.getNat] do
    let mut fields := #[]
    for _ in [:7] do
      fields := fields.push (word % base)
      word := word / base
    let ds := fields.toList.drop 2
    let left := ds.take fields[0]!
    let right := ds.drop fields[0]!
    rows := rows.push (mkApp3 (mkConst ``Row.mk) (toExpr fields[1]!) (toExpr left) (toExpr right))
  unless word == 0 do throwError "extra digits after the final row"
  return ← mkListLit (mkConst ``Row) rows.toList

end ErdosStraus.Certificate.Six
