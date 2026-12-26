import OMAReductions.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a196660.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2521 (cases in [2372, 2521]). -/

namespace OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    haveI : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

private theorem exists_2372 (ho : Odd 2372) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2372) ∣ p + 1 ∧ p < 2372 * 2372 :=
  by exact absurd ho (by decide)
private theorem exists_2373 (ho : Odd 2373) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2373) ∣ p + 1 ∧ p < 2373 * 2373 :=
  ⟨9491, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2374 (ho : Odd 2374) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2374) ∣ p + 1 ∧ p < 2374 * 2374 :=
  by exact absurd ho (by decide)
private theorem exists_2375 (ho : Odd 2375) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2375) ∣ p + 1 ∧ p < 2375 * 2375 :=
  ⟨14249, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2376 (ho : Odd 2376) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2376) ∣ p + 1 ∧ p < 2376 * 2376 :=
  by exact absurd ho (by decide)
private theorem exists_2377 (ho : Odd 2377) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2377) ∣ p + 1 ∧ p < 2377 * 2377 :=
  ⟨57047, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2378 (ho : Odd 2378) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2378) ∣ p + 1 ∧ p < 2378 * 2378 :=
  by exact absurd ho (by decide)
private theorem exists_2379 (ho : Odd 2379) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2379) ∣ p + 1 ∧ p < 2379 * 2379 :=
  ⟨19031, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2380 (ho : Odd 2380) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2380) ∣ p + 1 ∧ p < 2380 * 2380 :=
  by exact absurd ho (by decide)
private theorem exists_2381 (ho : Odd 2381) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2381) ∣ p + 1 ∧ p < 2381 * 2381 :=
  ⟨28571, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2382 (ho : Odd 2382) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2382) ∣ p + 1 ∧ p < 2382 * 2382 :=
  by exact absurd ho (by decide)
private theorem exists_2383 (ho : Odd 2383) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2383) ∣ p + 1 ∧ p < 2383 * 2383 :=
  ⟨47659, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2384 (ho : Odd 2384) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2384) ∣ p + 1 ∧ p < 2384 * 2384 :=
  by exact absurd ho (by decide)
private theorem exists_2385 (ho : Odd 2385) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2385) ∣ p + 1 ∧ p < 2385 * 2385 :=
  ⟨9539, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2386 (ho : Odd 2386) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2386) ∣ p + 1 ∧ p < 2386 * 2386 :=
  by exact absurd ho (by decide)
private theorem exists_2387 (ho : Odd 2387) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2387) ∣ p + 1 ∧ p < 2387 * 2387 :=
  ⟨9547, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2388 (ho : Odd 2388) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2388) ∣ p + 1 ∧ p < 2388 * 2388 :=
  by exact absurd ho (by decide)
private theorem exists_2389 (ho : Odd 2389) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2389) ∣ p + 1 ∧ p < 2389 * 2389 :=
  ⟨47779, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2390 (ho : Odd 2390) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2390) ∣ p + 1 ∧ p < 2390 * 2390 :=
  by exact absurd ho (by decide)
private theorem exists_2391 (ho : Odd 2391) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2391) ∣ p + 1 ∧ p < 2391 * 2391 :=
  ⟨23909, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2392 (ho : Odd 2392) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2392) ∣ p + 1 ∧ p < 2392 * 2392 :=
  by exact absurd ho (by decide)
private theorem exists_2393 (ho : Odd 2393) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2393) ∣ p + 1 ∧ p < 2393 * 2393 :=
  ⟨23929, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2394 (ho : Odd 2394) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2394) ∣ p + 1 ∧ p < 2394 * 2394 :=
  by exact absurd ho (by decide)
private theorem exists_2395 (ho : Odd 2395) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2395) ∣ p + 1 ∧ p < 2395 * 2395 :=
  ⟨4789, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2396 (ho : Odd 2396) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2396) ∣ p + 1 ∧ p < 2396 * 2396 :=
  by exact absurd ho (by decide)
private theorem exists_2397 (ho : Odd 2397) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2397) ∣ p + 1 ∧ p < 2397 * 2397 :=
  ⟨4793, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2398 (ho : Odd 2398) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2398) ∣ p + 1 ∧ p < 2398 * 2398 :=
  by exact absurd ho (by decide)
private theorem exists_2399 (ho : Odd 2399) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2399) ∣ p + 1 ∧ p < 2399 * 2399 :=
  ⟨95959, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2400 (ho : Odd 2400) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2400) ∣ p + 1 ∧ p < 2400 * 2400 :=
  by exact absurd ho (by decide)
private theorem exists_2401 (ho : Odd 2401) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2401) ∣ p + 1 ∧ p < 2401 * 2401 :=
  ⟨4801, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2402 (ho : Odd 2402) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2402) ∣ p + 1 ∧ p < 2402 * 2402 :=
  by exact absurd ho (by decide)
private theorem exists_2403 (ho : Odd 2403) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2403) ∣ p + 1 ∧ p < 2403 * 2403 :=
  ⟨24029, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2404 (ho : Odd 2404) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2404) ∣ p + 1 ∧ p < 2404 * 2404 :=
  by exact absurd ho (by decide)
private theorem exists_2405 (ho : Odd 2405) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2405) ∣ p + 1 ∧ p < 2405 * 2405 :=
  ⟨9619, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2406 (ho : Odd 2406) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2406) ∣ p + 1 ∧ p < 2406 * 2406 :=
  by exact absurd ho (by decide)
private theorem exists_2407 (ho : Odd 2407) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2407) ∣ p + 1 ∧ p < 2407 * 2407 :=
  ⟨4813, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2408 (ho : Odd 2408) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2408) ∣ p + 1 ∧ p < 2408 * 2408 :=
  by exact absurd ho (by decide)
private theorem exists_2409 (ho : Odd 2409) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2409) ∣ p + 1 ∧ p < 2409 * 2409 :=
  ⟨4817, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2410 (ho : Odd 2410) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2410) ∣ p + 1 ∧ p < 2410 * 2410 :=
  by exact absurd ho (by decide)
private theorem exists_2411 (ho : Odd 2411) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2411) ∣ p + 1 ∧ p < 2411 * 2411 :=
  ⟨9643, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2412 (ho : Odd 2412) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2412) ∣ p + 1 ∧ p < 2412 * 2412 :=
  by exact absurd ho (by decide)
private theorem exists_2413 (ho : Odd 2413) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2413) ∣ p + 1 ∧ p < 2413 * 2413 :=
  ⟨48259, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2414 (ho : Odd 2414) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2414) ∣ p + 1 ∧ p < 2414 * 2414 :=
  by exact absurd ho (by decide)
private theorem exists_2415 (ho : Odd 2415) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2415) ∣ p + 1 ∧ p < 2415 * 2415 :=
  ⟨14489, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2416 (ho : Odd 2416) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2416) ∣ p + 1 ∧ p < 2416 * 2416 :=
  by exact absurd ho (by decide)
private theorem exists_2417 (ho : Odd 2417) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2417) ∣ p + 1 ∧ p < 2417 * 2417 :=
  ⟨24169, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2418 (ho : Odd 2418) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2418) ∣ p + 1 ∧ p < 2418 * 2418 :=
  by exact absurd ho (by decide)
private theorem exists_2419 (ho : Odd 2419) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2419) ∣ p + 1 ∧ p < 2419 * 2419 :=
  ⟨29027, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2420 (ho : Odd 2420) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2420) ∣ p + 1 ∧ p < 2420 * 2420 :=
  by exact absurd ho (by decide)
private theorem exists_2421 (ho : Odd 2421) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2421) ∣ p + 1 ∧ p < 2421 * 2421 :=
  ⟨33893, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2422 (ho : Odd 2422) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2422) ∣ p + 1 ∧ p < 2422 * 2422 :=
  by exact absurd ho (by decide)
private theorem exists_2423 (ho : Odd 2423) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2423) ∣ p + 1 ∧ p < 2423 * 2423 :=
  ⟨14537, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2424 (ho : Odd 2424) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2424) ∣ p + 1 ∧ p < 2424 * 2424 :=
  by exact absurd ho (by decide)
private theorem exists_2425 (ho : Odd 2425) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2425) ∣ p + 1 ∧ p < 2425 * 2425 :=
  ⟨14549, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2426 (ho : Odd 2426) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2426) ∣ p + 1 ∧ p < 2426 * 2426 :=
  by exact absurd ho (by decide)
private theorem exists_2427 (ho : Odd 2427) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2427) ∣ p + 1 ∧ p < 2427 * 2427 :=
  ⟨14561, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2428 (ho : Odd 2428) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2428) ∣ p + 1 ∧ p < 2428 * 2428 :=
  by exact absurd ho (by decide)
private theorem exists_2429 (ho : Odd 2429) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2429) ∣ p + 1 ∧ p < 2429 * 2429 :=
  ⟨29147, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2430 (ho : Odd 2430) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2430) ∣ p + 1 ∧ p < 2430 * 2430 :=
  by exact absurd ho (by decide)
private theorem exists_2431 (ho : Odd 2431) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2431) ∣ p + 1 ∧ p < 2431 * 2431 :=
  ⟨4861, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2432 (ho : Odd 2432) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2432) ∣ p + 1 ∧ p < 2432 * 2432 :=
  by exact absurd ho (by decide)
private theorem exists_2433 (ho : Odd 2433) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2433) ∣ p + 1 ∧ p < 2433 * 2433 :=
  ⟨19463, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2434 (ho : Odd 2434) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2434) ∣ p + 1 ∧ p < 2434 * 2434 :=
  by exact absurd ho (by decide)
private theorem exists_2435 (ho : Odd 2435) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2435) ∣ p + 1 ∧ p < 2435 * 2435 :=
  ⟨9739, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2436 (ho : Odd 2436) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2436) ∣ p + 1 ∧ p < 2436 * 2436 :=
  by exact absurd ho (by decide)
private theorem exists_2437 (ho : Odd 2437) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2437) ∣ p + 1 ∧ p < 2437 * 2437 :=
  ⟨14621, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2438 (ho : Odd 2438) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2438) ∣ p + 1 ∧ p < 2438 * 2438 :=
  by exact absurd ho (by decide)
private theorem exists_2439 (ho : Odd 2439) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2439) ∣ p + 1 ∧ p < 2439 * 2439 :=
  ⟨4877, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2440 (ho : Odd 2440) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2440) ∣ p + 1 ∧ p < 2440 * 2440 :=
  by exact absurd ho (by decide)
private theorem exists_2441 (ho : Odd 2441) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2441) ∣ p + 1 ∧ p < 2441 * 2441 :=
  ⟨117167, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2442 (ho : Odd 2442) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2442) ∣ p + 1 ∧ p < 2442 * 2442 :=
  by exact absurd ho (by decide)
private theorem exists_2443 (ho : Odd 2443) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2443) ∣ p + 1 ∧ p < 2443 * 2443 :=
  ⟨14657, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2444 (ho : Odd 2444) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2444) ∣ p + 1 ∧ p < 2444 * 2444 :=
  by exact absurd ho (by decide)
private theorem exists_2445 (ho : Odd 2445) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2445) ∣ p + 1 ∧ p < 2445 * 2445 :=
  ⟨4889, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2446 (ho : Odd 2446) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2446) ∣ p + 1 ∧ p < 2446 * 2446 :=
  by exact absurd ho (by decide)
private theorem exists_2447 (ho : Odd 2447) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2447) ∣ p + 1 ∧ p < 2447 * 2447 :=
  ⟨9787, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2448 (ho : Odd 2448) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2448) ∣ p + 1 ∧ p < 2448 * 2448 :=
  by exact absurd ho (by decide)
private theorem exists_2449 (ho : Odd 2449) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2449) ∣ p + 1 ∧ p < 2449 * 2449 :=
  ⟨29387, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2450 (ho : Odd 2450) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2450) ∣ p + 1 ∧ p < 2450 * 2450 :=
  by exact absurd ho (by decide)
private theorem exists_2451 (ho : Odd 2451) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2451) ∣ p + 1 ∧ p < 2451 * 2451 :=
  ⟨9803, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2452 (ho : Odd 2452) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2452) ∣ p + 1 ∧ p < 2452 * 2452 :=
  by exact absurd ho (by decide)
private theorem exists_2453 (ho : Odd 2453) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2453) ∣ p + 1 ∧ p < 2453 * 2453 :=
  ⟨9811, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2454 (ho : Odd 2454) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2454) ∣ p + 1 ∧ p < 2454 * 2454 :=
  by exact absurd ho (by decide)
private theorem exists_2455 (ho : Odd 2455) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2455) ∣ p + 1 ∧ p < 2455 * 2455 :=
  ⟨4909, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2456 (ho : Odd 2456) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2456) ∣ p + 1 ∧ p < 2456 * 2456 :=
  by exact absurd ho (by decide)
private theorem exists_2457 (ho : Odd 2457) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2457) ∣ p + 1 ∧ p < 2457 * 2457 :=
  ⟨14741, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2458 (ho : Odd 2458) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2458) ∣ p + 1 ∧ p < 2458 * 2458 :=
  by exact absurd ho (by decide)
private theorem exists_2459 (ho : Odd 2459) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2459) ∣ p + 1 ∧ p < 2459 * 2459 :=
  ⟨14753, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2460 (ho : Odd 2460) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2460) ∣ p + 1 ∧ p < 2460 * 2460 :=
  by exact absurd ho (by decide)
private theorem exists_2461 (ho : Odd 2461) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2461) ∣ p + 1 ∧ p < 2461 * 2461 :=
  ⟨19687, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2462 (ho : Odd 2462) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2462) ∣ p + 1 ∧ p < 2462 * 2462 :=
  by exact absurd ho (by decide)
private theorem exists_2463 (ho : Odd 2463) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2463) ∣ p + 1 ∧ p < 2463 * 2463 :=
  ⟨9851, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2464 (ho : Odd 2464) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2464) ∣ p + 1 ∧ p < 2464 * 2464 :=
  by exact absurd ho (by decide)
private theorem exists_2465 (ho : Odd 2465) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2465) ∣ p + 1 ∧ p < 2465 * 2465 :=
  ⟨9859, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2466 (ho : Odd 2466) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2466) ∣ p + 1 ∧ p < 2466 * 2466 :=
  by exact absurd ho (by decide)
private theorem exists_2467 (ho : Odd 2467) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2467) ∣ p + 1 ∧ p < 2467 * 2467 :=
  ⟨4933, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2468 (ho : Odd 2468) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2468) ∣ p + 1 ∧ p < 2468 * 2468 :=
  by exact absurd ho (by decide)
private theorem exists_2469 (ho : Odd 2469) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2469) ∣ p + 1 ∧ p < 2469 * 2469 :=
  ⟨4937, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2470 (ho : Odd 2470) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2470) ∣ p + 1 ∧ p < 2470 * 2470 :=
  by exact absurd ho (by decide)
private theorem exists_2471 (ho : Odd 2471) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2471) ∣ p + 1 ∧ p < 2471 * 2471 :=
  ⟨9883, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2472 (ho : Odd 2472) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2472) ∣ p + 1 ∧ p < 2472 * 2472 :=
  by exact absurd ho (by decide)
private theorem exists_2473 (ho : Odd 2473) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2473) ∣ p + 1 ∧ p < 2473 * 2473 :=
  ⟨49459, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2474 (ho : Odd 2474) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2474) ∣ p + 1 ∧ p < 2474 * 2474 :=
  by exact absurd ho (by decide)
private theorem exists_2475 (ho : Odd 2475) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2475) ∣ p + 1 ∧ p < 2475 * 2475 :=
  ⟨24749, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2476 (ho : Odd 2476) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2476) ∣ p + 1 ∧ p < 2476 * 2476 :=
  by exact absurd ho (by decide)
private theorem exists_2477 (ho : Odd 2477) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2477) ∣ p + 1 ∧ p < 2477 * 2477 :=
  ⟨9907, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2478 (ho : Odd 2478) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2478) ∣ p + 1 ∧ p < 2478 * 2478 :=
  by exact absurd ho (by decide)
private theorem exists_2479 (ho : Odd 2479) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2479) ∣ p + 1 ∧ p < 2479 * 2479 :=
  ⟨4957, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2480 (ho : Odd 2480) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2480) ∣ p + 1 ∧ p < 2480 * 2480 :=
  by exact absurd ho (by decide)
private theorem exists_2481 (ho : Odd 2481) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2481) ∣ p + 1 ∧ p < 2481 * 2481 :=
  ⟨9923, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2482 (ho : Odd 2482) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2482) ∣ p + 1 ∧ p < 2482 * 2482 :=
  by exact absurd ho (by decide)
private theorem exists_2483 (ho : Odd 2483) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2483) ∣ p + 1 ∧ p < 2483 * 2483 :=
  ⟨9931, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2484 (ho : Odd 2484) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2484) ∣ p + 1 ∧ p < 2484 * 2484 :=
  by exact absurd ho (by decide)
private theorem exists_2485 (ho : Odd 2485) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2485) ∣ p + 1 ∧ p < 2485 * 2485 :=
  ⟨4969, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2486 (ho : Odd 2486) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2486) ∣ p + 1 ∧ p < 2486 * 2486 :=
  by exact absurd ho (by decide)
private theorem exists_2487 (ho : Odd 2487) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2487) ∣ p + 1 ∧ p < 2487 * 2487 :=
  ⟨4973, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2488 (ho : Odd 2488) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2488) ∣ p + 1 ∧ p < 2488 * 2488 :=
  by exact absurd ho (by decide)
private theorem exists_2489 (ho : Odd 2489) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2489) ∣ p + 1 ∧ p < 2489 * 2489 :=
  ⟨24889, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2490 (ho : Odd 2490) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2490) ∣ p + 1 ∧ p < 2490 * 2490 :=
  by exact absurd ho (by decide)
private theorem exists_2491 (ho : Odd 2491) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2491) ∣ p + 1 ∧ p < 2491 * 2491 :=
  ⟨19927, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2492 (ho : Odd 2492) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2492) ∣ p + 1 ∧ p < 2492 * 2492 :=
  by exact absurd ho (by decide)
private theorem exists_2493 (ho : Odd 2493) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2493) ∣ p + 1 ∧ p < 2493 * 2493 :=
  ⟨14957, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2494 (ho : Odd 2494) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2494) ∣ p + 1 ∧ p < 2494 * 2494 :=
  by exact absurd ho (by decide)
private theorem exists_2495 (ho : Odd 2495) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2495) ∣ p + 1 ∧ p < 2495 * 2495 :=
  ⟨14969, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2496 (ho : Odd 2496) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2496) ∣ p + 1 ∧ p < 2496 * 2496 :=
  by exact absurd ho (by decide)
private theorem exists_2497 (ho : Odd 2497) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2497) ∣ p + 1 ∧ p < 2497 * 2497 :=
  ⟨4993, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2498 (ho : Odd 2498) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2498) ∣ p + 1 ∧ p < 2498 * 2498 :=
  by exact absurd ho (by decide)
private theorem exists_2499 (ho : Odd 2499) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2499) ∣ p + 1 ∧ p < 2499 * 2499 :=
  ⟨19991, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2500 (ho : Odd 2500) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2500) ∣ p + 1 ∧ p < 2500 * 2500 :=
  by exact absurd ho (by decide)
private theorem exists_2501 (ho : Odd 2501) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2501) ∣ p + 1 ∧ p < 2501 * 2501 :=
  ⟨30011, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2502 (ho : Odd 2502) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2502) ∣ p + 1 ∧ p < 2502 * 2502 :=
  by exact absurd ho (by decide)
private theorem exists_2503 (ho : Odd 2503) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2503) ∣ p + 1 ∧ p < 2503 * 2503 :=
  ⟨15017, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2504 (ho : Odd 2504) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2504) ∣ p + 1 ∧ p < 2504 * 2504 :=
  by exact absurd ho (by decide)
private theorem exists_2505 (ho : Odd 2505) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2505) ∣ p + 1 ∧ p < 2505 * 2505 :=
  ⟨5009, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2506 (ho : Odd 2506) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2506) ∣ p + 1 ∧ p < 2506 * 2506 :=
  by exact absurd ho (by decide)
private theorem exists_2507 (ho : Odd 2507) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2507) ∣ p + 1 ∧ p < 2507 * 2507 :=
  ⟨40111, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2508 (ho : Odd 2508) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2508) ∣ p + 1 ∧ p < 2508 * 2508 :=
  by exact absurd ho (by decide)
private theorem exists_2509 (ho : Odd 2509) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2509) ∣ p + 1 ∧ p < 2509 * 2509 :=
  ⟨15053, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2510 (ho : Odd 2510) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2510) ∣ p + 1 ∧ p < 2510 * 2510 :=
  by exact absurd ho (by decide)
private theorem exists_2511 (ho : Odd 2511) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2511) ∣ p + 1 ∧ p < 2511 * 2511 :=
  ⟨5021, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2512 (ho : Odd 2512) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2512) ∣ p + 1 ∧ p < 2512 * 2512 :=
  by exact absurd ho (by decide)
private theorem exists_2513 (ho : Odd 2513) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2513) ∣ p + 1 ∧ p < 2513 * 2513 :=
  ⟨15077, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2514 (ho : Odd 2514) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2514) ∣ p + 1 ∧ p < 2514 * 2514 :=
  by exact absurd ho (by decide)
private theorem exists_2515 (ho : Odd 2515) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2515) ∣ p + 1 ∧ p < 2515 * 2515 :=
  ⟨95569, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2516 (ho : Odd 2516) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2516) ∣ p + 1 ∧ p < 2516 * 2516 :=
  by exact absurd ho (by decide)
private theorem exists_2517 (ho : Odd 2517) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2517) ∣ p + 1 ∧ p < 2517 * 2517 :=
  ⟨10067, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2518 (ho : Odd 2518) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2518) ∣ p + 1 ∧ p < 2518 * 2518 :=
  by exact absurd ho (by decide)
private theorem exists_2519 (ho : Odd 2519) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2519) ∣ p + 1 ∧ p < 2519 * 2519 :=
  ⟨25189, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2520 (ho : Odd 2520) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2520) ∣ p + 1 ∧ p < 2520 * 2520 :=
  by exact absurd ho (by decide)
private theorem exists_2521 (ho : Odd 2521) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2521) ∣ p + 1 ∧ p < 2521 * 2521 :=
  ⟨45377, (by norm_num), by norm_num, by norm_num⟩

private theorem block_2372_2396 (n : ℕ) (hlo : 2372 ≤ n) (hhi : n ≤ 2396) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2372 h0
  · exact exists_2373 h0
  · exact exists_2374 h0
  · exact exists_2375 h0
  · exact exists_2376 h0
  · exact exists_2377 h0
  · exact exists_2378 h0
  · exact exists_2379 h0
  · exact exists_2380 h0
  · exact exists_2381 h0
  · exact exists_2382 h0
  · exact exists_2383 h0
  · exact exists_2384 h0
  · exact exists_2385 h0
  · exact exists_2386 h0
  · exact exists_2387 h0
  · exact exists_2388 h0
  · exact exists_2389 h0
  · exact exists_2390 h0
  · exact exists_2391 h0
  · exact exists_2392 h0
  · exact exists_2393 h0
  · exact exists_2394 h0
  · exact exists_2395 h0
  · exact exists_2396 h0
private theorem block_2397_2421 (n : ℕ) (hlo : 2397 ≤ n) (hhi : n ≤ 2421) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2397 h0
  · exact exists_2398 h0
  · exact exists_2399 h0
  · exact exists_2400 h0
  · exact exists_2401 h0
  · exact exists_2402 h0
  · exact exists_2403 h0
  · exact exists_2404 h0
  · exact exists_2405 h0
  · exact exists_2406 h0
  · exact exists_2407 h0
  · exact exists_2408 h0
  · exact exists_2409 h0
  · exact exists_2410 h0
  · exact exists_2411 h0
  · exact exists_2412 h0
  · exact exists_2413 h0
  · exact exists_2414 h0
  · exact exists_2415 h0
  · exact exists_2416 h0
  · exact exists_2417 h0
  · exact exists_2418 h0
  · exact exists_2419 h0
  · exact exists_2420 h0
  · exact exists_2421 h0
private theorem block_2422_2446 (n : ℕ) (hlo : 2422 ≤ n) (hhi : n ≤ 2446) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2422 h0
  · exact exists_2423 h0
  · exact exists_2424 h0
  · exact exists_2425 h0
  · exact exists_2426 h0
  · exact exists_2427 h0
  · exact exists_2428 h0
  · exact exists_2429 h0
  · exact exists_2430 h0
  · exact exists_2431 h0
  · exact exists_2432 h0
  · exact exists_2433 h0
  · exact exists_2434 h0
  · exact exists_2435 h0
  · exact exists_2436 h0
  · exact exists_2437 h0
  · exact exists_2438 h0
  · exact exists_2439 h0
  · exact exists_2440 h0
  · exact exists_2441 h0
  · exact exists_2442 h0
  · exact exists_2443 h0
  · exact exists_2444 h0
  · exact exists_2445 h0
  · exact exists_2446 h0
private theorem block_2447_2471 (n : ℕ) (hlo : 2447 ≤ n) (hhi : n ≤ 2471) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2447 h0
  · exact exists_2448 h0
  · exact exists_2449 h0
  · exact exists_2450 h0
  · exact exists_2451 h0
  · exact exists_2452 h0
  · exact exists_2453 h0
  · exact exists_2454 h0
  · exact exists_2455 h0
  · exact exists_2456 h0
  · exact exists_2457 h0
  · exact exists_2458 h0
  · exact exists_2459 h0
  · exact exists_2460 h0
  · exact exists_2461 h0
  · exact exists_2462 h0
  · exact exists_2463 h0
  · exact exists_2464 h0
  · exact exists_2465 h0
  · exact exists_2466 h0
  · exact exists_2467 h0
  · exact exists_2468 h0
  · exact exists_2469 h0
  · exact exists_2470 h0
  · exact exists_2471 h0
private theorem block_2472_2496 (n : ℕ) (hlo : 2472 ≤ n) (hhi : n ≤ 2496) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2472 h0
  · exact exists_2473 h0
  · exact exists_2474 h0
  · exact exists_2475 h0
  · exact exists_2476 h0
  · exact exists_2477 h0
  · exact exists_2478 h0
  · exact exists_2479 h0
  · exact exists_2480 h0
  · exact exists_2481 h0
  · exact exists_2482 h0
  · exact exists_2483 h0
  · exact exists_2484 h0
  · exact exists_2485 h0
  · exact exists_2486 h0
  · exact exists_2487 h0
  · exact exists_2488 h0
  · exact exists_2489 h0
  · exact exists_2490 h0
  · exact exists_2491 h0
  · exact exists_2492 h0
  · exact exists_2493 h0
  · exact exists_2494 h0
  · exact exists_2495 h0
  · exact exists_2496 h0
private theorem block_2497_2521 (n : ℕ) (hlo : 2497 ≤ n) (hhi : n ≤ 2521) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2497 h0
  · exact exists_2498 h0
  · exact exists_2499 h0
  · exact exists_2500 h0
  · exact exists_2501 h0
  · exact exists_2502 h0
  · exact exists_2503 h0
  · exact exists_2504 h0
  · exact exists_2505 h0
  · exact exists_2506 h0
  · exact exists_2507 h0
  · exact exists_2508 h0
  · exact exists_2509 h0
  · exact exists_2510 h0
  · exact exists_2511 h0
  · exact exists_2512 h0
  · exact exists_2513 h0
  · exact exists_2514 h0
  · exact exists_2515 h0
  · exact exists_2516 h0
  · exact exists_2517 h0
  · exact exists_2518 h0
  · exact exists_2519 h0
  · exact exists_2520 h0
  · exact exists_2521 h0

private theorem of_range (n : ℕ) (hlo : 2372 ≤ n) (hN : n ≤ 2521) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  rcases Nat.lt_or_ge n 2397 with h2397 | h2397
  · exact block_2372_2396 n hlo (Nat.lt_succ_iff.mp h2397) h0
  rcases Nat.lt_or_ge n 2422 with h2422 | h2422
  · exact block_2397_2421 n h2397 (Nat.lt_succ_iff.mp h2422) h0
  rcases Nat.lt_or_ge n 2447 with h2447 | h2447
  · exact block_2422_2446 n h2422 (Nat.lt_succ_iff.mp h2447) h0
  rcases Nat.lt_or_ge n 2472 with h2472 | h2472
  · exact block_2447_2471 n h2447 (Nat.lt_succ_iff.mp h2472) h0
  rcases Nat.lt_or_ge n 2497 with h2497 | h2497
  · exact block_2472_2496 n h2472 (Nat.lt_succ_iff.mp h2497) h0
  exact block_2497_2521 n h2497 hN h0

def H1 : Prop := ∀ n : ℕ, 2371 < n → n ≤ 2521 → Odd n → ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

def H2 : Prop := ∀ n : ℕ, 2521 < n → Odd n → ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2372 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2521
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
