import ErdosStraus.GeometricShape

namespace ErdosStraus.Geometric

/-- Possible residues of an endpoint divisor according to its multiplicity. -/
def EndpointOK (c a : ℕ) : Prop :=
  match c with
  | 1 => a = 1
  | 2 => a%24=1 ∨ a%48=2
  | 3 => a%2=1 ∧ (a%3=1 ∨ a%9=3)
  | 4 => (a%2=1 ∧ a%3=1) ∨ (a%4=2 ∧ a%3=2) ∨ (a%8=4 ∧ a%3=1)
  | _ => False

instance (c a : ℕ) : Decidable (EndpointOK c a) := by
  unfold EndpointOK
  split <;> infer_instance

end ErdosStraus.Geometric
