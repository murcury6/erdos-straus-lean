import ErdosStraus.SixTables.P4871
import ErdosStraus.SixTables.P4903
import ErdosStraus.SixTables.P4931
import ErdosStraus.SixTables.P4943
import ErdosStraus.SixTables.P4967
import ErdosStraus.SixTables.P4987
import ErdosStraus.SixTables.P4999
import ErdosStraus.SixCheckpoint
import ErdosStraus.SixModulus

namespace ErdosStraus
open Certificate.Six
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem failure_six_B6 {n : ℕ} (hn : 2 ≤ n) (hf : ¬ Egyptian 6 n 5) : B6 ∣ n-1 := by
  have hp := failure_six_parent hn hf
  rw [B6_value]
  exact (Nat.lcm_dvd
    (Nat.lcm_dvd
      (Nat.lcm_dvd
        (Nat.lcm_dvd
          (Nat.lcm_dvd
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                hp
                (block_503 hn hf hp))
              (Nat.lcm_dvd
                (block_619 hn hf hp)
                (block_727 hn hf hp)))
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_821 hn hf hp)
                (block_887 hn hf hp))
              (Nat.lcm_dvd
                (block_977 hn hf hp)
                (block_1039 hn hf hp))))
          (Nat.lcm_dvd
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_1103 hn hf hp)
                (block_1181 hn hf hp))
              (Nat.lcm_dvd
                (block_1237 hn hf hp)
                (block_1297 hn hf hp)))
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_1367 hn hf hp)
                (block_1433 hn hf hp))
              (Nat.lcm_dvd
                (block_1481 hn hf hp)
                (block_1523 hn hf hp)))))
        (Nat.lcm_dvd
          (Nat.lcm_dvd
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_1571 hn hf hp)
                (block_1613 hn hf hp))
              (Nat.lcm_dvd
                (block_1667 hn hf hp)
                (block_1721 hn hf hp)))
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_1759 hn hf hp)
                (block_1811 hn hf hp))
              (Nat.lcm_dvd
                (block_1871 hn hf hp)
                (block_1907 hn hf hp))))
          (Nat.lcm_dvd
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_1973 hn hf hp)
                (block_2003 hn hf hp))
              (Nat.lcm_dvd
                (block_2039 hn hf hp)
                (block_2083 hn hf hp)))
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_2113 hn hf hp)
                (block_2143 hn hf hp))
              (Nat.lcm_dvd
                (block_2207 hn hf hp)
                (block_2243 hn hf hp))))))
      (Nat.lcm_dvd
        (Nat.lcm_dvd
          (Nat.lcm_dvd
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_2281 hn hf hp)
                (block_2311 hn hf hp))
              (Nat.lcm_dvd
                (block_2351 hn hf hp)
                (block_2383 hn hf hp)))
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_2417 hn hf hp)
                (block_2459 hn hf hp))
              (Nat.lcm_dvd
                (block_2521 hn hf hp)
                (block_2549 hn hf hp))))
          (Nat.lcm_dvd
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_2591 hn hf hp)
                (block_2621 hn hf hp))
              (Nat.lcm_dvd
                (block_2659 hn hf hp)
                (block_2683 hn hf hp)))
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_2699 hn hf hp)
                (block_2719 hn hf hp))
              (Nat.lcm_dvd
                (block_2749 hn hf hp)
                (block_2789 hn hf hp)))))
        (Nat.lcm_dvd
          (Nat.lcm_dvd
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_2803 hn hf hp)
                (block_2843 hn hf hp))
              (Nat.lcm_dvd
                (block_2879 hn hf hp)
                (block_2909 hn hf hp)))
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_2953 hn hf hp)
                (block_2971 hn hf hp))
              (Nat.lcm_dvd
                (block_3019 hn hf hp)
                (block_3049 hn hf hp))))
          (Nat.lcm_dvd
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_3083 hn hf hp)
                (block_3121 hn hf hp))
              (Nat.lcm_dvd
                (block_3169 hn hf hp)
                (block_3203 hn hf hp)))
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_3229 hn hf hp)
                (block_3259 hn hf hp))
              (Nat.lcm_dvd
                (block_3307 hn hf hp)
                (Nat.lcm_dvd
                  (block_3329 hn hf hp)
                  (block_3347 hn hf hp))))))))
    (Nat.lcm_dvd
      (Nat.lcm_dvd
        (Nat.lcm_dvd
          (Nat.lcm_dvd
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_3371 hn hf hp)
                (block_3391 hn hf hp))
              (Nat.lcm_dvd
                (block_3433 hn hf hp)
                (block_3461 hn hf hp)))
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_3469 hn hf hp)
                (block_3511 hn hf hp))
              (Nat.lcm_dvd
                (block_3529 hn hf hp)
                (block_3541 hn hf hp))))
          (Nat.lcm_dvd
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_3559 hn hf hp)
                (block_3583 hn hf hp))
              (Nat.lcm_dvd
                (block_3613 hn hf hp)
                (block_3631 hn hf hp)))
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_3659 hn hf hp)
                (block_3677 hn hf hp))
              (Nat.lcm_dvd
                (block_3701 hn hf hp)
                (block_3727 hn hf hp)))))
        (Nat.lcm_dvd
          (Nat.lcm_dvd
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_3761 hn hf hp)
                (block_3779 hn hf hp))
              (Nat.lcm_dvd
                (block_3803 hn hf hp)
                (block_3833 hn hf hp)))
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_3853 hn hf hp)
                (block_3881 hn hf hp))
              (Nat.lcm_dvd
                (block_3911 hn hf hp)
                (block_3923 hn hf hp))))
          (Nat.lcm_dvd
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_3943 hn hf hp)
                (block_3989 hn hf hp))
              (Nat.lcm_dvd
                (block_4007 hn hf hp)
                (block_4021 hn hf hp)))
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_4051 hn hf hp)
                (block_4079 hn hf hp))
              (Nat.lcm_dvd
                (block_4099 hn hf hp)
                (Nat.lcm_dvd
                  (block_4129 hn hf hp)
                  (block_4153 hn hf hp)))))))
      (Nat.lcm_dvd
        (Nat.lcm_dvd
          (Nat.lcm_dvd
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_4177 hn hf hp)
                (block_4217 hn hf hp))
              (Nat.lcm_dvd
                (block_4231 hn hf hp)
                (block_4253 hn hf hp)))
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_4271 hn hf hp)
                (block_4289 hn hf hp))
              (Nat.lcm_dvd
                (block_4337 hn hf hp)
                (block_4357 hn hf hp))))
          (Nat.lcm_dvd
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_4391 hn hf hp)
                (block_4421 hn hf hp))
              (Nat.lcm_dvd
                (block_4447 hn hf hp)
                (block_4463 hn hf hp)))
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_4493 hn hf hp)
                (block_4517 hn hf hp))
              (Nat.lcm_dvd
                (block_4547 hn hf hp)
                (block_4567 hn hf hp)))))
        (Nat.lcm_dvd
          (Nat.lcm_dvd
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_4597 hn hf hp)
                (block_4637 hn hf hp))
              (Nat.lcm_dvd
                (block_4649 hn hf hp)
                (block_4663 hn hf hp)))
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_4691 hn hf hp)
                (block_4723 hn hf hp))
              (Nat.lcm_dvd
                (block_4751 hn hf hp)
                (block_4787 hn hf hp))))
          (Nat.lcm_dvd
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_4799 hn hf hp)
                (block_4817 hn hf hp))
              (Nat.lcm_dvd
                (block_4871 hn hf hp)
                (block_4903 hn hf hp)))
            (Nat.lcm_dvd
              (Nat.lcm_dvd
                (block_4931 hn hf hp)
                (block_4943 hn hf hp))
              (Nat.lcm_dvd
                (block_4967 hn hf hp)
                (Nat.lcm_dvd
                  (block_4987 hn hf hp)
                  (block_4999 hn hf hp)))))))))

theorem six_through_B6 {n : ℕ} (hn : 2 ≤ n) (hb : n ≤ B6) : Egyptian 6 n 5 := by
  by_contra hf
  have := Nat.le_of_dvd (by omega : 0 < n-1) (failure_six_B6 hn hf)
  omega

theorem six_through_10_pow_2142 {n : ℕ} (hn : 2 ≤ n) (hb : n ≤ 10^2142) : Egyptian 6 n 5 :=
  six_through_B6 hn (hb.trans six_power_bound)

end ErdosStraus
