-- M01 Unit fractions and prime reduction

-- M01.1 Exact lengths, splitting and scaling
import ErdosStraus.Basic
import ErdosStraus.Reductions

-- M01.2 Constructive witnesses and prime reduction
import ErdosStraus.Construction
import ErdosStraus.GeneralChildren

-- M01.3 The six possible residue classes for four
import ErdosStraus.Mordell

-- M01.T Scale the two witnesses at 538561 by every positive integer
-- check shifts/verify-erdos-straus-28-mod209.py
section
open ErdosStraus

-- The symbolic witness and scaling must preserve both exact lengths.
example {m : ℕ} (hm : 0 < m) :
    Egyptian 5 (m * 538561) 4 ∧ Egyptian 6 (m * 538561) 5 :=
  ⟨egyptian_scale hm example_538561.1, egyptian_scale hm example_538561.2⟩
end

#print axioms ErdosStraus.five_to_six
#print axioms ErdosStraus.egyptian_split
#print axioms ErdosStraus.egyptian_scale
#print axioms ErdosStraus.targets_of_prime_five
#print axioms ErdosStraus.construction_identity
#print axioms ErdosStraus.construction_targets
#print axioms ErdosStraus.example_538561
#print axioms ErdosStraus.mordell_classes
