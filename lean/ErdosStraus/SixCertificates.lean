import ErdosStraus.SixData

namespace ErdosStraus.Certificate.Six

/-- The common incoming modulus in the six-term-count checkpoint. -/
def parent : ℕ := 113374028357512146430129836716783744318516003484967893260602461353864252973380361291529039968872023197009771836917041603271383921538116620889028545918978023764800952880735910706275374954704250132275847068326423408000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem parent_eq : parent = 48 * 18918900 * ((List.range 500).filter Nat.Prime).prod := by
  decide +kernel

theorem liftPrime {q n : ℕ} (hn : 2 ≤ n) (hf : ¬ Egyptian 6 n 5)
    (hp : parent ∣ n-1) (r : List Row) (hq : 0 < q)
    (cnt : r.length = q-1) (ok : run 6 5 parent (1+parent) (parent*q) r = true) :
    q ∣ n-1 :=
  dvd_trans (dvd_mul_left q parent) (lift (by omega) hq hp hf r cnt ok)

end ErdosStraus.Certificate.Six
