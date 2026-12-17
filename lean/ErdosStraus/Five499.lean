import ErdosStraus.Mordell
import ErdosStraus.PowerTables
import ErdosStraus.Tables.PrimeBlock5
import ErdosStraus.Tables.Mixed150to199
import ErdosStraus.Tables.Linear150to199
import ErdosStraus.Tables.Mixed200to249
import ErdosStraus.Tables.Linear200to249
import ErdosStraus.Tables.Mixed250to299
import ErdosStraus.Tables.Linear250to299
import ErdosStraus.Tables.Mixed300to349
import ErdosStraus.Tables.Linear300to349
import ErdosStraus.Tables.Mixed350to399
import ErdosStraus.Tables.Linear350to399
import ErdosStraus.Tables.Mixed400to449
import ErdosStraus.Tables.Linear400to449
import ErdosStraus.Tables.Mixed450to499
import ErdosStraus.Tables.Linear450to499

namespace ErdosStraus
open Certificate
set_option maxRecDepth 12000
set_option maxHeartbeats 0

/-- Modulus after all the prime and prime-power certificates through 499. -/
theorem failure_five_499 {n : ℕ} (hn : 2 ≤ n) (hf : ¬ Egyptian 5 n 4) :
    18918900 * ((List.range 500).filter Nat.Prime).prod ∣ n-1 := by
  have h1 : 1 ≤ n := by omega
  have h := failure_five_through_149 h1 hf (failure_five_4200 hn hf)
  have hp := failure_five_prime_powers h1 hf (dvd_trans (by decide : 12033629407800 ∣ 89530941056356759203532544196950464112855031799611871824600) h)
  have h := five_step_157 h1 hf h
  have h := five_step_163 h1 hf h
  have h := five_step_167 h1 hf h
  have h := five_step_173 h1 hf h
  have h := five_step_179 h1 hf h
  have h := five_step_193 h1 hf h
  have h := five_step_197 h1 hf h
  have h := five_step_199 h1 hf h
  have h := five_step_223 h1 hf h
  have h := five_step_227 h1 hf h
  have h := five_step_229 h1 hf h
  have h := five_step_233 h1 hf h
  have h := five_step_239 h1 hf h
  have h := five_step_251 h1 hf h
  have h := five_step_257 h1 hf h
  have h := five_step_263 h1 hf h
  have h := five_step_269 h1 hf h
  have h := five_step_277 h1 hf h
  have h := five_step_283 h1 hf h
  have h := five_step_293 h1 hf h
  have h := five_step_307 h1 hf h
  have h := five_step_311 h1 hf h
  have h := five_step_313 h1 hf h
  have h := five_step_317 h1 hf h
  have h := five_step_337 h1 hf h
  have h := five_step_347 h1 hf h
  have h := five_step_349 h1 hf h
  have h := five_step_359 h1 hf h
  have h := five_step_367 h1 hf h
  have h := five_step_373 h1 hf h
  have h := five_step_379 h1 hf h
  have h := five_step_383 h1 hf h
  have h := five_step_389 h1 hf h
  have h := five_step_397 h1 hf h
  have h := five_step_409 h1 hf h
  have h := five_step_419 h1 hf h
  have h := five_step_421 h1 hf h
  have h := five_step_439 h1 hf h
  have h := five_step_443 h1 hf h
  have h := five_step_449 h1 hf h
  have h := five_step_457 h1 hf h
  have h := five_step_479 h1 hf h
  have h := five_step_487 h1 hf h
  have h := five_step_491 h1 hf h
  have h := five_step_499 h1 hf h
  have h := five_step_151 h1 hf h
  have h := five_step_181 h1 hf h
  have h := five_step_191 h1 hf h
  have h := five_step_211 h1 hf h
  have h := five_step_241 h1 hf h
  have h := five_step_271 h1 hf h
  have h := five_step_281 h1 hf h
  have h := five_step_331 h1 hf h
  have h := five_step_353 h1 hf h
  have h := five_step_401 h1 hf h
  have h := five_step_431 h1 hf h
  have h := five_step_433 h1 hf h
  have h := five_step_461 h1 hf h
  have h := five_step_463 h1 hf h
  have h := five_step_467 h1 hf h
  have he : Nat.lcm 7490791507269988373407666190739402417590082106053199000774520542543716400886174757222211648726407401924118991915296449798309093125004401741712556353631687344718836248456299699392893809543911784794296118453400 3794383856720457000 = 18918900 * ((List.range 500).filter Nat.Prime).prod := by decide
  rw [← he]
  exact Nat.lcm_dvd h hp

end ErdosStraus
