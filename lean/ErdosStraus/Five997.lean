import ErdosStraus.Primorial500
import ErdosStraus.Primorial998
import ErdosStraus.Five499
import ErdosStraus.Tables.Fresh500to524
import ErdosStraus.Tables.Fresh525to549
import ErdosStraus.Tables.Fresh550to574
import ErdosStraus.Tables.Fresh575to599
import ErdosStraus.Tables.Fresh600to624
import ErdosStraus.Tables.Fresh625to649
import ErdosStraus.Tables.Fresh650to674
import ErdosStraus.Tables.Fresh675to699
import ErdosStraus.Tables.Fresh700to724
import ErdosStraus.Tables.Fresh725to749
import ErdosStraus.Tables.Fresh750to774
import ErdosStraus.Tables.Fresh775to799
import ErdosStraus.Tables.Fresh800to824
import ErdosStraus.Tables.Fresh825to849
import ErdosStraus.Tables.Fresh850to874
import ErdosStraus.Tables.Fresh875to899
import ErdosStraus.Tables.Fresh900to924
import ErdosStraus.Tables.Fresh925to949
import ErdosStraus.Tables.Fresh950to974
import ErdosStraus.Tables.Fresh975to999

namespace ErdosStraus
open Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- The necessary residue modulus for numerator five. -/
def B5 : ℕ := 18918900 * 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910

private theorem product_spec {a b c : ℕ} (h : ∃ z : ℕ, b=z ∧ a=c*z) : a=c*b := by
  obtain ⟨z,rfl,hz⟩ := h
  exact hz

theorem B5_eq_primorial : B5 = 18918900 * ((List.range 998).filter Nat.Prime).prod :=
  product_spec (a:=B5) (c:=18918900) (b:=((List.range 998).filter Nat.Prime).prod)
    ⟨19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910, primorial_998, rfl⟩

theorem B5_value : B5 = 370627695628673159527712266351046702373514821260321198490812621958225301172959135064510888048283337094046907405949022502681601793918375109705888872675642181608097178939752374988833791118251480040434745054054029057645005850718808496659498211671393177285155300853232629893084100991037704522420790281990708605172585397398343550999374805809790019038767159064949151689074707631628797705515504759320339679283107813971421978699000 := rfl

private theorem transport_seed {a b c x : ℕ} (h : c*b ∣ x) (w : ∃ z : ℕ, b=z ∧ a=c*z) :
    a ∣ x := by
  obtain ⟨z,rfl,rfl⟩ := w
  exact h

theorem failure_five_B5 {n : ℕ} (hn : 2 ≤ n) (hf : ¬ Egyptian 5 n 4) :
    B5 ∣ n-1 := by
  have h1 : 1 ≤ n := by omega
  have hp : 2361958924114836383961038264932994673302416739270164442929217944872171936945424193573521666018167149937703579935771700068153831698710762935188094706645375495100019851681998139714070311556338544422413480590133821000 ∣ n-1 :=
    transport_seed (a:=2361958924114836383961038264932994673302416739270164442929217944872171936945424193573521666018167149937703579935771700068153831698710762935188094706645375495100019851681998139714070311556338544422413480590133821000) (b:=((List.range 500).filter Nat.Prime).prod) (c:=18918900)
      (failure_five_499 hn hf) ⟨124846525121166472890127769845656706959834701767553316679575342375728606681436245953703527478773456698735316531921607496638484885416740029028542605893861455745313937474271661656548230159065196413238268640890, primorial_500, rfl⟩
  exact (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd hp (five_fresh_503 h1 hf hp)) (Nat.lcm_dvd (five_fresh_509 h1 hf hp) (five_fresh_521 h1 hf hp))) (Nat.lcm_dvd (Nat.lcm_dvd (five_fresh_523 h1 hf hp) (five_fresh_541 h1 hf hp)) (Nat.lcm_dvd (five_fresh_547 h1 hf hp) (Nat.lcm_dvd (five_fresh_557 h1 hf hp) (five_fresh_563 h1 hf hp))))) (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (five_fresh_569 h1 hf hp) (five_fresh_571 h1 hf hp)) (Nat.lcm_dvd (five_fresh_577 h1 hf hp) (five_fresh_587 h1 hf hp))) (Nat.lcm_dvd (Nat.lcm_dvd (five_fresh_593 h1 hf hp) (five_fresh_599 h1 hf hp)) (Nat.lcm_dvd (five_fresh_601 h1 hf hp) (Nat.lcm_dvd (five_fresh_607 h1 hf hp) (five_fresh_613 h1 hf hp)))))) (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (five_fresh_617 h1 hf hp) (five_fresh_619 h1 hf hp)) (Nat.lcm_dvd (five_fresh_631 h1 hf hp) (five_fresh_641 h1 hf hp))) (Nat.lcm_dvd (Nat.lcm_dvd (five_fresh_643 h1 hf hp) (five_fresh_647 h1 hf hp)) (Nat.lcm_dvd (five_fresh_653 h1 hf hp) (Nat.lcm_dvd (five_fresh_659 h1 hf hp) (five_fresh_661 h1 hf hp))))) (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (five_fresh_673 h1 hf hp) (five_fresh_677 h1 hf hp)) (Nat.lcm_dvd (five_fresh_683 h1 hf hp) (Nat.lcm_dvd (five_fresh_691 h1 hf hp) (five_fresh_701 h1 hf hp)))) (Nat.lcm_dvd (Nat.lcm_dvd (five_fresh_709 h1 hf hp) (five_fresh_719 h1 hf hp)) (Nat.lcm_dvd (five_fresh_727 h1 hf hp) (Nat.lcm_dvd (five_fresh_733 h1 hf hp) (five_fresh_739 h1 hf hp))))))) (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (five_fresh_743 h1 hf hp) (five_fresh_751 h1 hf hp)) (Nat.lcm_dvd (five_fresh_757 h1 hf hp) (five_fresh_761 h1 hf hp))) (Nat.lcm_dvd (Nat.lcm_dvd (five_fresh_769 h1 hf hp) (five_fresh_773 h1 hf hp)) (Nat.lcm_dvd (five_fresh_787 h1 hf hp) (Nat.lcm_dvd (five_fresh_797 h1 hf hp) (five_fresh_809 h1 hf hp))))) (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (five_fresh_811 h1 hf hp) (five_fresh_821 h1 hf hp)) (Nat.lcm_dvd (five_fresh_823 h1 hf hp) (five_fresh_827 h1 hf hp))) (Nat.lcm_dvd (Nat.lcm_dvd (five_fresh_829 h1 hf hp) (five_fresh_839 h1 hf hp)) (Nat.lcm_dvd (five_fresh_853 h1 hf hp) (Nat.lcm_dvd (five_fresh_857 h1 hf hp) (five_fresh_859 h1 hf hp)))))) (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (five_fresh_863 h1 hf hp) (five_fresh_877 h1 hf hp)) (Nat.lcm_dvd (five_fresh_881 h1 hf hp) (five_fresh_883 h1 hf hp))) (Nat.lcm_dvd (Nat.lcm_dvd (five_fresh_887 h1 hf hp) (five_fresh_907 h1 hf hp)) (Nat.lcm_dvd (five_fresh_911 h1 hf hp) (Nat.lcm_dvd (five_fresh_919 h1 hf hp) (five_fresh_929 h1 hf hp))))) (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (five_fresh_937 h1 hf hp) (five_fresh_941 h1 hf hp)) (Nat.lcm_dvd (five_fresh_947 h1 hf hp) (Nat.lcm_dvd (five_fresh_953 h1 hf hp) (five_fresh_967 h1 hf hp)))) (Nat.lcm_dvd (Nat.lcm_dvd (five_fresh_971 h1 hf hp) (five_fresh_977 h1 hf hp)) (Nat.lcm_dvd (five_fresh_983 h1 hf hp) (Nat.lcm_dvd (five_fresh_991 h1 hf hp) (five_fresh_997 h1 hf hp))))))))

/-- The entire interval through the exact modulus, including its endpoint. -/
theorem five_through_B5 {n : ℕ} (hn : 2 ≤ n) (hb : n ≤ B5) : Egyptian 5 n 4 := by
  by_contra hf
  have := Nat.le_of_dvd (show 0 < n-1 by omega) (failure_five_B5 hn hf)
  omega

/-- A nonresidual prime factor suffices even when n itself is 1 modulo B5. -/
theorem five_of_nonresidual_prime_factor {p n : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hd : p ∣ n) (hc : ¬ B5 ∣ p-1) : Egyptian 5 n 4 := by
  apply egyptian_of_dvd hn hd
  by_contra hf
  exact hc (failure_five_B5 hp.two_le hf)

theorem five_through_10_pow_422 {n : ℕ} (hn : 2 ≤ n) (hb : n ≤ 10^422) :
    Egyptian 5 n 4 := by
  by_contra hf
  have hle := Nat.le_of_dvd (show 0 < n-1 by omega) (failure_five_B5 hn hf)
  have hB : 10^422 < B5 := by decide +kernel
  omega

/-- Only existence at each prime in the residual class is still needed. -/
theorem targets_of_B5_residual
    (h : ∀ p : ℕ, p.Prime → B5 ∣ p-1 → Egyptian 5 p 4) : FiveTarget ∧ SixTarget := by
  apply targets_of_residual_primes (M := B5) _ h
  intro p hprime hmod
  by_contra hf
  exact hmod (failure_five_B5 hprime.two_le hf)

end ErdosStraus

